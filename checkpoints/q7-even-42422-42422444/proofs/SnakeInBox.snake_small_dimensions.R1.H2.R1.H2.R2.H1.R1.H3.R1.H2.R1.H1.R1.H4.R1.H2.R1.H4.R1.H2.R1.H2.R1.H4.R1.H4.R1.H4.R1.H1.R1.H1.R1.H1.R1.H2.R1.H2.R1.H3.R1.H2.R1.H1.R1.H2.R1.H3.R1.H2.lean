import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31517 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035953267681312868) (lf 90117) (lf 90117)) (node (lf 1342130965958639626) (lf 9150485882748046737466) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14966972615) (lf 1130511269750145062) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 1044957169407737878) (lf 3252619) (lf 3252619))) (node (node (lf 900799099506311300) (lf 8486403077401597247512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925158) (lf 1026930673317609544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087635) (lf 138004280197194) (lf 6376087635) (lf 6376087635)) (node (lf 3522875) (lf 999890383050309670) (lf 3522875) (lf 3522875))) (node (node (lf 117108257235091) (lf 1008918478260535372) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 7674593206973476683784) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 4228128799) (lf 125351037190196) (lf 4228128799) (lf 4228128799)) (node (lf 110514274869385) (lf 1103490770423824406) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 6051207677487115059220) (lf 2056437) (lf 2056437)) (lf 1026920779659116598))) (node (node (node (lf 1138823) (lf 954857689203769368) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 1008916280579457096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322191048) (lf 1130514568553513002) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 909820588183601184) (lf 3260685) (lf 3260685))) (node (node (lf 13758505101) (lf 9150593950447406153752) (lf 13758505101) (lf 13758505101)) (node (lf 34638576050203) (lf 8412724216084984234060) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 134706148212846) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))) (node (node (lf 10671562903) (lf 1117015864433901664) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 137997836812296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1044942874816839688) (lf 135805189808295) (lf 135805189808295)) (lf 819738704125280280)) (node (node (lf 1297089471455674392) (lf 837769593363054646) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 58829979607107) (lf 1130511268944838682) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 1044939577087213588) (lf 2007269) (lf 2007269)) (lf 116561118584916))) (node (node (node (lf 1409392645) (lf 83569997676568) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 1117009268706312276) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 16846225592) (lf 5973385237) (lf 5973385237)) (node (lf 3277079) (lf 747687704002871332) (lf 3277079) (lf 3277079))) (node (node (lf 1695883) (lf 900819992575541302) (lf 1695883) (lf 1695883)) (node (lf 1581245) (lf 9150593983432754987092) (lf 1581245) (lf 1581245)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (node (lf 3342681) (lf 1044946176975650878) (lf 3342681) (lf 3342681))) (node (node (lf 48930482233353) (lf 1008908577555300404) (lf 48930482233353) (lf 48930482233353)) (node (lf 7822338331541218279556) (lf 1130525561656688652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 6051198665889813790732) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100067101958198)) (node (node (lf 15235113123) (lf 8265060179407863906358) (lf 15235113123) (lf 15235113123)) (node (lf 12248998395249496195084) (lf 138001863180320) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 25233924214) (lf 7305604289999667413014) (lf 25233924214) (lf 25233924214)) (lf 109960223211592))) (node (node (node (lf 1105927) (lf 8412553050711841521688) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 8265060189303468556360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104726) (lf 134705745264708) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 1812127763) (lf 12886311002) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 9150612004428334268512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474425541) (lf 101164196823048) (lf 128108474425541) (lf 128108474425541)) (node (lf 3441003) (lf 1044949476315889738) (lf 3441003) (lf 3441003))) (node (node (lf 10404369013426501148682) (lf 109958276907060) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15503843527) (lf 1130514567077117972) (lf 15503843527) (lf 15503843527)) (node (lf 7449960527) (lf 127552744325132) (lf 7449960527) (lf 7449960527)) (lf 109960491499572)) (node (node (lf 10847144912192639614982) (lf 9150620988537844842550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465223) (lf 1130507971080994852) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 101165136805910) (lf 2105533) (lf 2105533)) (lf 116555346771979)))) (node (node (node (node (lf 155659) (lf 1117018059967332363) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 1008908577555562554) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465225) (lf 1103496269055787046) (lf 5436465225) (lf 5436465225)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251))) (node (node (lf 106507) (lf 918817892907712536) (lf 106507) (lf 106507)) (node (lf 106115288719513) (lf 1117002666804592712) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107521051) (lf 134705745363024) (lf 6107521051) (lf 6107521051)) (node (lf 3350935) (lf 101166478983210) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235077) (lf 116559776006228) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161600707) (lf 138001058430984) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 765686709349597192) (lf 128108608643239) (lf 128108608643239)) (lf 3219847)) (node (node (lf 6375596059) (lf 1035951066443415604) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035269) (lf 1130517865746268182) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056439) (lf 1044917586854330388) (lf 2056439) (lf 2056439)) (lf 105565599653946))) (node (node (node (lf 1204363) (lf 94568201404440) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 954875284074168396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 138004279935018) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 15570763808) (lf 3211535) (lf 3211535))) (node (node (lf 13758734477) (lf 12886310964) (lf 13758734477) (lf 13758734477)) (node (lf 105016045559963) (lf 1026932872340865100) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 6124949611188743929864) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 1071965575314260038) (lf 3342667) (lf 3342667))) (node (node (lf 12282224791) (lf 1117019162968784998) (lf 12282224791) (lf 12282224791)) (node (lf 125907840311491) (lf 1103512759717183496) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 891787498916200456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 900803497418096664)) (node (node (lf 1335331) (lf 105565330817078) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 137999044771866) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147447) (lf 1044942875622146068) (lf 8121147447) (lf 8121147447)) (lf 123158187999239))) (node (node (node (lf 4630683653) (lf 7379517368183718068248) (lf 4630683653) (lf 4630683653)) (node (lf 12550824099) (lf 12885770330) (lf 12550824099) (lf 12550824099)) (node (lf 134154714497220) (lf 1130512370872401982) (lf 134154714497220) (lf 134154714497220)) (node (lf 3277083) (lf 127555698196516) (lf 3277083) (lf 3277083))) (node (node (lf 1433759) (lf 1008906383632629814) (lf 1433759) (lf 1433759)) (node (lf 1432179320012849182) (lf 9150621005030519259220) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15504023779) (lf 675614713043927048) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 1071984267414585406) (lf 3375461) (lf 3375461))) (node (node (lf 101715094446217) (lf 12885639220) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670172896167501956) (lf 1103464382010146836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941)) (lf 109962706608200)) (node (node (lf 6778429477) (lf 8265096208204882935862) (lf 6778429477) (lf 6778429477)) (node (lf 112713566560397) (lf 138002668584992) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956185273) (lf 936831191234117654) (lf 141303956185273) (lf 141303956185273)) (lf 109960223342664))) (node (node (node (lf 581639) (lf 900825488791502872) (lf 581639) (lf 581639)) (node (lf 101717107957927) (lf 954873078205808712) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1130514570432561222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326251) (lf 999900283486847014) (lf 3326251) (lf 3326251))) (node (node (lf 14161191059) (lf 12886311018) (lf 14161191059) (lf 14161191059)) (node (lf 106115624304824) (lf 1103458883646619656) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307766132933) (lf 74772696530952) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375473) (lf 1071971067906162768) (lf 3375473) (lf 3375473))) (node (node (lf 837756402512576650) (lf 1008918473160097844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 48933166964805) (lf 134705744871444) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040706222) (lf 7453250294686092181516) (lf 16040706222) (lf 16040706222)) (lf 123154362794036)) (node (node (lf 819750800901554310) (lf 954868686601748538) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1103496268921569316) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 7674701301061115166742) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 126450683035659)))) (node (node (node (node (lf 548883) (lf 136348502524010) (lf 548883) (lf 548883)) (node (lf 837765199746654346) (lf 1008908578226700346) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510223433) (lf 1130525563401519142) (lf 6510223433) (lf 6510223433)) (node (lf 3178761) (lf 127555698114586) (lf 3178761) (lf 3178761))) (node (node (lf 1155211) (lf 8265096191712208519192) (lf 1155211) (lf 1155211)) (node (lf 105565532897432) (lf 8486457149184428113996) (lf 105565532897432) (lf 105565532897432)) (node (lf 745557) (lf 134705073340504) (lf 745557) (lf 745557)) (node (lf 3260741) (lf 909820589123387434) (lf 3260741) (lf 3260741))) (node (node (lf 30238650343447) (lf 116559776137300) (lf 30238650343447) (lf 30238650343447)) (node (lf 8338874188302428700867) (lf 1130511267736879112) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 101164197281800) (lf 135805324288199) (lf 135805324288199)) (lf 3408255)) (node (node (lf 10671579287) (lf 125351439925300) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747652) (lf 138004279771158) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056419) (lf 7674584206371291693076) (lf 2056419) (lf 2056419)) (lf 102261695397899))) (node (node (node (lf 1597587) (lf 105563317239832) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 1035940077366984780) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 134703463465030) (lf 1745107) (lf 1745107)) (node (lf 3326223) (lf 127556502716448) (lf 3326223) (lf 3326223))) (node (node (lf 1216014782356865030) (lf 11543461940) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 9224227824150620029098) (lf 1008922871206723668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 5534689829625983565832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 114361558040656) (lf 3244369) (lf 3244369))) (node (node (lf 13745439023113) (lf 954863182198259764) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 137998104789004) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 936823495189987336) (lf 136904835899593) (lf 136904835899593)) (lf 83571944144920)) (node (node (lf 11208532131) (lf 1116998272918945846) (lf 11208532131) (lf 11208532131)) (node (lf 112163810721930) (lf 134701180551200) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130791) (lf 7674755343157132083220) (lf 16712130791) (lf 16712130791)) (lf 125357211607140))) (node (node (node (lf 11074084997) (lf 8412535036313332006936) (lf 11074084997) (lf 11074084997)) (node (lf 169328347856916) (lf 1035953271506518116) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967005383) (lf 138001460691006) (lf 14967005383) (lf 14967005383)) (node (lf 3277089) (lf 1044943976207532068) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 105565599924282) (lf 9731940489) (lf 9731940489)) (node (lf 106115691372719) (lf 123152416637018) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 7010438362724686807048) (lf 15504007331) (lf 15504007331)) (node (lf 3539301) (lf 936856480538820676) (lf 3539301) (lf 3539301))) (node (node (lf 828746454143238280) (lf 12885770292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217785703672605851654) (lf 1130493676355878932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999)) (lf 126455380754443)) (node (node (lf 125355869642914) (lf 1008906378532306998) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 138003608223776) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933496) (lf 738672808166719510) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 112159514902604))) (node (node (node (lf 1630343) (lf 1026926278358106136) (lf 1630343) (lf 1630343)) (node (lf 135802505339063) (lf 9150539933640156676168) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 1130525565549002822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473717) (lf 882796792335859750) (lf 3473717) (lf 3473717))) (node (node (lf 12013756563) (lf 109962706239560) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922744) (lf 1103464381204840456) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074085041039229092) (lf 7305649318299359805448) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 10335977612) (lf 1117004865827602484) (lf 10335977612) (lf 10335977612)) (node (lf 48933166964745) (lf 137998775877654) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963152) (lf 127555697999884) (lf 24696963152) (lf 24696963152)) (lf 9060565044)) (node (node (lf 8486322024707295297670) (lf 105565599383610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 134705745002532) (lf 7449862223) (lf 7449862223)) (node (lf 210014640521278) (lf 1044942875756363798) (lf 210014640521278) (lf 210014640521278)) (lf 136348770959450)))) (node (node (node (node (lf 1138821) (lf 837764098891923480) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 1116994970223198266) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 138001058709546) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 127554354970656) (lf 3326217) (lf 3326217))) (node (node (lf 1155085) (lf 1008889885857890328) (lf 1155085) (lf 1155085)) (node (lf 1116998273120780440) (lf 1026932871938129996) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 696397) (lf 138004682096728) (lf 696397) (lf 696397)) (node (lf 3227975) (lf 1071950177185234986) (lf 3227975) (lf 3227975))) (node (node (lf 10256632915856673923078) (lf 11543593050) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 55531042054213) (lf 1130514566271811592) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 7305793433487435923464) (lf 131407143526567) (lf 131407143526567)) (lf 11543830539)) (node (node (lf 14966579351) (lf 7379535399074901999670) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 1130494776270176282) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1859763) (lf 747678907909849108) (lf 1859763) (lf 1859763)) (lf 109964048785480))) (node (node (node (lf 872488965) (lf 83568923934744) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 1008922877649223764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 138002669437008) (lf 1728659) (lf 1728659)) (node (lf 3277077) (lf 127558247759904) (lf 3277077) (lf 3277077))) (node (node (lf 1433745) (lf 11543593012) (lf 1433745) (lf 1433745)) (node (lf 12953559227) (lf 1117009263874228308) (lf 12953559227) (lf 12953559227)) (node (lf 15101313232) (lf 6124985639985762959368) (lf 15101313232) (lf 15101313232)) (node (lf 3539285) (lf 130854232637528) (lf 3539285) (lf 3539285))) (node (node (lf 48929945346057) (lf 100062672109620) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 1130496974353940492) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 1071984263790706696) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1035911486239457304)) (node (node (lf 11476983971) (lf 900819988146356278) (lf 11476983971) (lf 11476983971)) (node (lf 5436448843) (lf 16443179040) (lf 5436448843) (lf 5436448843)) (node (lf 16577781943) (lf 127553281654804) (lf 16577781943) (lf 16577781943)) (lf 136352327852152))) (node (node (node (lf 13221601413) (lf 7379535382582227583000) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1117019164310962278) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1130514570298343492) (lf 14966907031) (lf 14966907031)) (node (lf 3260711) (lf 1071984265669754916) (lf 3260711) (lf 3260711))) (node (node (lf 1204243) (lf 1116994973712973882) (lf 1204243) (lf 1204243)) (node (lf 7084410014100092207262) (lf 1117019159478976602) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848542244) (lf 675614716802023432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 127556637098054) (lf 3457383) (lf 3457383))) (node (node (lf 50031738740763) (lf 109957203165236) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512067) (lf 134702523645972) (lf 13490512067) (lf 13490512067)) (node (lf 909415) (lf 8781316788803793485836) (lf 909415) (lf 909415)) (lf 136350985551883)) (node (node (lf 125355869642884) (lf 1008906379203444790) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 1130494776941264932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 1044928582104989718) (lf 2056429) (lf 2056429)) (lf 1117004865827602443))) (node (node (node (lf 110511187370117) (lf 7527172385566955733016) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642841239) (lf 1117002666804461640) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 1130534361642156102) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 1044943976341749798) (lf 3424567) (lf 3424567))) (node (node (lf 46732801155093) (lf 109962706370632) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033730115) (lf 134699301470216) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1044925282630533128) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 12617678988) (lf 1035944469373550644) (lf 12617678988) (lf 12617678988)) (node (lf 48933703852041) (lf 1130494776001740822) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 127552744783884) (lf 811059) (lf 811059)) (lf 105565330522119)) (node (node (lf 303113) (lf 900822186095870010) (lf 303113) (lf 303113)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 1044943975268007958) (lf 17248821441) (lf 17248821441)) (lf 1035951066443415563))))) (node (node (node (node (node (lf 155653) (lf 1035953265466703883) (lf 155653) (lf 155653)) (node (lf 1342130966965346314) (lf 918836584605384762) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16040714439) (lf 1103490771497566246) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 1071984264730230806) (lf 3260675) (lf 3260675))) (node (node (lf 900803497552822404) (lf 900803495471939608) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925142) (lf 9150611991234194735176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087627) (lf 1130534361910591562) (lf 6376087627) (lf 6376087627)) (node (lf 3244351) (lf 127554489614374) (lf 3244351) (lf 3244351))) (node (node (lf 14295408787) (lf 1026932876770050124) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 747672310840082440) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473785)) (node (node (lf 6375612447) (lf 7114276916) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035271) (lf 1130512368188047382) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007267) (lf 6124994653782087483412) (lf 2007267) (lf 2007267)) (lf 1116992772206690358))) (node (node (node (lf 1204359) (lf 94568201273368) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 1026930679088971848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8265082710607389065360) (lf 1130517867088445482) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293453) (lf 104465953177632) (lf 3293453) (lf 3293453))) (node (node (lf 11610988677) (lf 9150611964845915668504) (lf 11610988677) (lf 11610988677)) (node (lf 1414164371814629418) (lf 8486511192379956658252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 138004683096174) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 107764488273988) (lf 3195211) (lf 3195211))) (node (node (lf 12282175639) (lf 125355869159524) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853827) (lf 1130525561388253192) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394310) (lf 8781532959386884407304) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 837753097467133959)) (node (node (lf 158336117121054) (lf 9150422830154240180278) (lf 158336117121054) (lf 158336117121054)) (node (lf 99739700883462732043010058) (lf 1130512368456482842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 7305793440084505690132) (lf 2007253) (lf 2007253)) (lf 12885639175))) (node (node (node (lf 2483134469) (lf 1116976278525083672) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 123158187999322) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 134706147819630) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326231) (lf 1044926384021225508) (lf 3326231) (lf 3326231))) (node (node (lf 1302663) (lf 918834391085056054) (lf 1302663) (lf 1302663)) (node (lf 1548461) (lf 1026937270387376212) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 666607517547266056) (lf 6913040483) (lf 6913040483)) (node (lf 3211615) (lf 1044949475510583358) (lf 3211615) (lf 3211615))) (node (node (lf 84122774184073) (lf 109964048269364) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 134705744805900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 6124985642184786214924) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100067101990966)) (node (node (lf 8338730055520019054755) (lf 8412634131997808754742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 138001997414432) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 101165136347158) (lf 206716307161176) (lf 206716307161176)) (lf 1008916277022687304))) (node (node (node (lf 73735) (lf 8486340027006813945880) (lf 73735) (lf 73735)) (node (lf 11437512780695877238806) (lf 8412634141893413404744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254024700054) (lf 138004280148036) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 123158188621920) (lf 10134659219) (lf 10134659219)) (node (lf 860289795624386718) (lf 9150621011627589025888) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425509) (lf 855758700152094728) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457387) (lf 127556905533514) (lf 3457387) (lf 3457387))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486430125394151096454) (lf 1130517865612050452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 7453223273088327909388) (lf 7449927759) (lf 7449927759)) (lf 112159514787892)) (node (node (lf 100617059360931) (lf 1116992771199942710) (lf 100617059360931) (lf 100617059360931)) (node (lf 6376005711) (lf 1103489671851704356) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 127555698081814) (lf 2007277) (lf 2007277)) (lf 1117009263874179083)))) (node (node (node (node (lf 286731) (lf 126450951569419) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 1026922976333479994) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 1130517866820010022) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 1044928582373425178) (lf 3482023) (lf 3482023))) (node (node (lf 221195) (lf 8265060162915189489688) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 954875277229064268) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905995) (lf 138004280246352) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 127555698245674) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 1008922876307046484) (lf 14295408773) (lf 14295408773)) (node (lf 15235342531) (lf 1103486371437723656) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 855785093397463048) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 4228112407) (lf 123152416636980) (lf 4228112407) (lf 4228112407)) (node (lf 114912455598217) (lf 137998776336406) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 81369766297620) (lf 2023651) (lf 2023651)) (lf 1008908577555300359))) (node (node (node (lf 1335435) (lf 1116987275789402136) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 112163071672396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1008921229187940496) (lf 1130534359763107882) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 104459510726688) (lf 3244303) (lf 3244303))) (node (node (lf 7527046280383705464964) (lf 109962706092084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015911276699) (lf 9150611993433217990732) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 7231754255613330292744) (lf 6510338129) (lf 6510338129)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437))) (node (node (lf 6715326495144419672198) (lf 136350985551978) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377182403) (lf 1130534357481406472) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 1044943974328483848) (lf 136904835916005) (lf 136904835916005)) (lf 900803497686532120)) (node (node (lf 2885984291) (lf 1008911881861857334) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 1130525562596212762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974951) (lf 7674737328758622568468) (lf 974951) (lf 974951)) (lf 123158187999243))) (node (node (node (lf 4630814725) (lf 7527091320773662916632) (lf 4630814725) (lf 4630814725)) (node (lf 12550824083) (lf 136352327729242) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497172) (lf 1130514569895690302) (lf 134154714497172) (lf 134154714497172)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785))) (node (node (lf 1695903) (lf 1026920782142144566) (lf 1695903) (lf 1695903)) (node (lf 106115691405495) (lf 1117009263874359380) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7674737355146901635140) (lf 3391845) (lf 3391845))) (node (node (lf 828746454143238280) (lf 123158187999284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 1130485979774369812) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909)) (lf 109962706640968)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 16442392608) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315284712) (lf 82469277925398) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1117002667811340360))) (node (node (node (lf 1122439) (lf 918839887301017624) (lf 1122439) (lf 1122439)) (node (lf 101717107957911) (lf 8265096218100487585864) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 1103496271203270726) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375413) (lf 127555698212902) (lf 3375413) (lf 3375413))) (node (node (lf 10403111059) (lf 136352328155256) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231151800) (lf 1130480481410842632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474179749) (lf 127552475889672) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408241) (lf 1071984268622544976) (lf 3408241) (lf 3408241))) (node (node (lf 10403094669) (lf 1026932871938015284) (lf 10403094669) (lf 10403094669)) (node (lf 40136939708425) (lf 138004279754772) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 882806691430170636) (lf 131407076245678) (lf 131407076245678)) (lf 123154631229492)) (node (node (lf 1035923583015338118) (lf 105565599252538) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1130517866685792292) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 855766398478565398) (lf 7449862207) (lf 7449862207)) (lf 9060565082)))) (node (node (node (node (lf 548899) (lf 136347495776267) (lf 548899) (lf 548899)) (node (lf 837764100167843978) (lf 1026922976736215098) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502292552) (lf 134705745018918) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3211529) (lf 127553684307994) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 8412670144302153367576) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 954875278302806092) (lf 136352328261814) (lf 136352328261814)) (node (lf 745549) (lf 16443572312) (lf 745549) (lf 745549)) (node (lf 3342661) (lf 1044946175633473578) (lf 3342661) (lf 3342661))) (node (node (lf 84022336846697872777953286) (lf 1117009267364134996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1103490769484300296) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 127555697967112) (lf 135805324288167) (lf 135805324288167)) (lf 3441023)) (node (node (lf 12819095707) (lf 126450951569460) (lf 12819095707) (lf 12819095707)) (node (lf 936859236700815496) (lf 1130534358420930582) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056403) (lf 738671708655091732) (lf 2056403) (lf 2056403)) (lf 102263910383674))) (node (node (node (lf 1597603) (lf 900803493190074392) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 112163071803468) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 138001998348358) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 127556636950560) (lf 3178773) (lf 3178773))) (node (node (lf 1187979) (lf 123156845822004) (lf 1187979) (lf 1187979)) (node (lf 9224227824150620029082) (lf 1026937269984641108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 5682263782215928414216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260753) (lf 999913478834339920) (lf 3260753) (lf 3260753))) (node (node (lf 48929945346069) (lf 100061598367796) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853765) (lf 1103472078054785036) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020816129425608) (lf 1044949471886704648) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1008889888475185176)) (node (node (lf 11476967587) (lf 7822320307239519846454) (lf 11476967587) (lf 11476967587)) (node (lf 113263322349706) (lf 137999715434528) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040055) (lf 936830092259754004) (lf 2040055) (lf 2040055)) (lf 126456723202150))) (node (node (node (lf 13221568645) (lf 819738702179123224) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 125357211336804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967005335) (lf 1130525565012131902) (lf 14967005335) (lf 14967005335)) (node (lf 3293473) (lf 909817290588504100) (lf 3293473) (lf 3293473))) (node (node (lf 14026940557) (lf 900822191598796858) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 1117015860944044122) (lf 106115691372703) (lf 106115691372703)) (node (lf 1035953273856082082) (lf 7231799291609604079624) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359079) (lf 1044946177512521798) (lf 3359079) (lf 3359079))) (node (node (lf 101165338640520) (lf 136352327729204) (lf 101165338640520) (lf 101165338640520)) (node (lf 12027736542807803314182) (lf 1103473178103300116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960551) (lf 666609716570521612) (lf 7449960551) (lf 7449960551)) (lf 11543592971)) (node (node (lf 1026915284114751620) (lf 1026920777310224438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697860) (lf 16443572256) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058410180968632) (lf 828753600967917590) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1008918475777507404))) (node (node (node (lf 1122313) (lf 1035933477612863512) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 1008916274136957000) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 134705745281094) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522869) (lf 7674737338654227218470) (lf 3522869) (lf 3522869))) (node (node (lf 14161240211) (lf 1008916279237279816) (lf 14161240211) (lf 14161240211)) (node (lf 140750441906360) (lf 1130485978969063432) (lf 140750441906360) (lf 140750441906360)) (node (lf 9003056068993060733092) (lf 7453223270889304653832) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 12617728148) (lf 116554273030196) (lf 12617728148) (lf 12617728148)) (node (lf 48933703852101) (lf 1103472078725873686) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 7305793435686459179020) (lf 974947) (lf 974947)) (lf 9329000500)) (node (node (lf 319525) (lf 1116998273187381306) (lf 319525) (lf 319525)) (node (lf 14027448523) (lf 1103512761596231716) (lf 14027448523) (lf 14027448523)) (node (lf 210014103650366) (lf 7674737329858134196246) (lf 210014103650366) (lf 210014103650366)) (lf 1026943867054456839)))) (node (node (node (node (lf 1204357) (lf 105564660236312) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 918844288031883336) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 1130507971483648042) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 101166210138144) (lf 3178765) (lf 3178765))) (node (node (lf 147335430619140) (lf 1116976278525394968) (lf 147335430619140) (lf 147335430619140)) (node (lf 136352328261784) (lf 1035940071327088716) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 134705745477726) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 104465953390654) (lf 3260743) (lf 3260743))) (node (node (lf 10256632915856606773254) (lf 136350985551962) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 1103496267042521096) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7453367386077380771848) (lf 127008828350631) (lf 127008828350631)) (lf 94568201642008)) (node (node (lf 14966841503) (lf 837769592289312822) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691)) (lf 109964048818248))) (node (node (node (lf 1409359877) (lf 1008889885857579032) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1026937276158738516) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 16443179096) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 130857453862944) (lf 3162391) (lf 3162391))) (node (node (lf 1695889) (lf 136350985551924) (lf 1695889) (lf 1695889)) (node (lf 12685107373) (lf 8412724220483030745172) (lf 12685107373) (lf 12685107373)) (node (lf 17181712606) (lf 7231790284410349322248) (lf 17181712606) (lf 17181712606)) (node (lf 3178841) (lf 127558248497246) (lf 3178841) (lf 3178841))) (node (node (lf 18143619751945) (lf 105565598990388) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311429) (lf 1130507969470382092) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093896) (lf 5534689831825006821388) (lf 136355080093896) (lf 136355080093896)) (lf 1116976279532273688)) (node (node (lf 12013854883) (lf 9150485880549023481910) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 16845832224) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023607) (lf 1071938082557329428) (lf 2023607) (lf 2023607)) (lf 136352327884920))) (node (node (node (lf 11074183301) (lf 7527109335172172431384) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 136352327729258) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 1103496271069052996) (lf 16577716375) (lf 16577716375)) (node (lf 3408169) (lf 828755801064947750) (lf 3408169) (lf 3408169))) (node (node (lf 1543675923) (lf 109964049088584) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299327662) (lf 136347495776346) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539303) (lf 1071965570348023878) (lf 3539303) (lf 3539303))) (node (node (lf 50031738707987) (lf 1008916274136809524) (lf 50031738707987) (lf 50031738707987)) (node (lf 13893181639) (lf 138001058529300) (lf 13893181639) (lf 13893181639)) (node (lf 7449927759) (lf 1044917586317459468) (lf 7449927759) (lf 7449927759)) (lf 136350985707640)) (node (node (lf 1368103) (lf 8486529194683838267446) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 1130496975964553252) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056381) (lf 855785094336987158) (lf 2056381) (lf 2056381)) (lf 1117004867103031372))) (node (node (node (lf 110511187435657) (lf 7822320290746845429784) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617327796375) (lf 8412724213885960978504) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 1130517869235929162) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522871) (lf 1044946175365038118) (lf 3522871) (lf 3522871))) (node (node (lf 10182836929063844724740) (lf 1117002670294368328) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5570601027) (lf 137997836353544) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 1302559) (lf 116555346772020) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039078920) (lf 1130496975025029142) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 679987) (lf 1044957168736649228) (lf 679987) (lf 679987)) (lf 105565330522123)) (node (node (lf 162730271342600) (lf 8265042167208377647162) (lf 162730271342600) (lf 162730271342600)) (node (lf 13893198023) (lf 138001058676774) (lf 13893198023) (lf 13893198023)) (node (lf 141303889002688) (lf 1044946174291296278) (lf 141303889002688) (lf 141303889002688)) (lf 123152416636939))))) (node (node (node (node (node (lf 548869) (lf 125351439925259) (lf 548869) (lf 548869)) (node (lf 10994736881380117200906) (lf 8265060181606887161914) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040845519) (lf 1130512369261789222) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 127553683849242) (lf 3285391) (lf 3285391))) (node (node (lf 900803498022609030) (lf 9150485864056349065240) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9076626847213796245654) (lf 1035937872572366920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087579) (lf 1103503968455868496) (lf 6376087579) (lf 6376087579)) (node (lf 3277119) (lf 1071947978161979430) (lf 3277119) (lf 3277119))) (node (node (lf 10268876933) (lf 112161729626188) (lf 10268876933) (lf 10268876933)) (node (lf 15235326147) (lf 1130496974085505032) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 1044926382142177288) (lf 131407277777123) (lf 131407277777123)) (lf 3539321)) (node (node (lf 2080595991) (lf 136347495645236) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614601) (lf 1130514567211335702) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 7010438369321756573716) (lf 2007251) (lf 2007251)) (lf 1116992771199516683))) (node (node (node (lf 1335431) (lf 1008900884732313624) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1035937878343729224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 941365585509941392) (lf 138000118513706) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 114361557975072) (lf 3326221) (lf 3326221))) (node (node (lf 13758472325) (lf 9150620972045170425880) (lf 13758472325) (lf 13758472325)) (node (lf 1414164371814629402) (lf 1008918473831350348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 5460866824533992112136) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 127556503666756) (lf 3244363) (lf 3244363))) (node (node (lf 100615985488019) (lf 1117018063457157220) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907571876035) (lf 134705744773128) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 7453376393276635529224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 837753097467133963)) (node (node (lf 1297089471455674392) (lf 900825490804768822) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291179273090748661770) (lf 1130514567479771162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 7674728321559367811092) (lf 991351) (lf 991351)) (lf 12885639179))) (node (node (node (lf 4630618117) (lf 6863008534118911098904) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 125357211287642) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 138004682702958) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195163) (lf 765702102512386084) (lf 3195163) (lf 3195163))) (node (node (lf 1433735) (lf 954863188104085558) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 127556100227134) (lf 3277151) (lf 3277151))) (node (node (lf 101715094462613) (lf 112163071557684) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670170696942895236) (lf 1103512759985618956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 6272559594774731063308) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12886311047)) (node (node (lf 1351717) (lf 918834386655871030) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 138002265882656) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924184) (lf 855766396733489174) (lf 25233924184) (lf 25233924184)) (lf 1035937874518523976))) (node (node (node (lf 188423) (lf 837753100688637976) (lf 188423) (lf 188423)) (node (lf 11437512784544503480342) (lf 918844282260521032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830006422) (lf 1103512763743715396) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260715) (lf 936849888703545382) (lf 3260715) (lf 3260715))) (node (node (lf 10403094675) (lf 125357211877476) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 9150621013826612281444) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497681093) (lf 882780298318970888) (lf 130307497681093) (lf 130307497681093)) (node (lf 3539307) (lf 1071984268219891786) (lf 3539307) (lf 3539307))) (node (node (lf 12550660251) (lf 954875276826345524) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 137998642118676) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 828753600296828940) (lf 16040902862) (lf 16040902862)) (lf 9060433972)) (node (node (lf 127005338427555) (lf 900825491073204282) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 1103490771363348516) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 7231979443291280621590) (lf 2007229) (lf 2007229)) (lf 123154362794074)))) (node (node (node (node (lf 548875) (lf 1117019159478976523) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 102261695660090) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448841) (lf 134701315194918) (lf 5436448841) (lf 5436448841)) (node (lf 3547567) (lf 936849887898239002) (lf 3547567) (lf 3547567))) (node (node (lf 352267) (lf 8412634115505134338072) (lf 352267) (lf 352267)) (node (lf 136901614297241) (lf 8265096220299510841420) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 1103512764549021776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 7453367404769078444074) (lf 3195205) (lf 3195205))) (node (node (lf 954846693886673028) (lf 1026937274816561236) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 1130507969201946632) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 891813890416492552) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 6375596055) (lf 1117015860944044084) (lf 6375596055) (lf 6375596055)) (node (lf 128106595131529) (lf 1130525562327777302) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023635) (lf 127553281196052) (lf 2023635) (lf 2023635)) (lf 1035930175722176523))) (node (node (node (lf 1597579) (lf 819738698689445912) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1008918479602712652) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 138001461477438) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 127556100014112) (lf 3260687) (lf 3260687))) (node (node (lf 253963) (lf 112161729380404) (lf 253963) (lf 253963)) (node (lf 105015911211163) (lf 9150621000632472748108) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 7453115184498247565320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 127556906319946) (lf 3178833) (lf 3178833))) (node (node (lf 1253401) (lf 105565330522164) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 1103463281961631756) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608659657) (lf 909801897425715208) (lf 128108608659657) (lf 128108608659657)) (lf 918817895927611416)) (node (node (lf 2886000675) (lf 1026926280371372086) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 138004279803930) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974903) (lf 891794095985967124) (lf 974903) (lf 974903)) (lf 123158188351584))) (node (node (node (lf 9463472261) (lf 7822239225953552613400) (lf 9463472261) (lf 9463472261)) (node (lf 837769598262853778) (lf 1026943873228505184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 1103496270666399806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211553) (lf 7453367401470543560740) (lf 3211553) (lf 3211553))) (node (node (lf 1695919) (lf 100067101720630) (lf 1695919) (lf 1695919)) (node (lf 106115691405487) (lf 1026943867054456922) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 891820484265033796) (lf 3424613) (lf 3424613))) (node (node (lf 84122707067016) (lf 125357211287604) (lf 84122707067016) (lf 84122707067016)) (node (lf 56630151028807) (lf 1130488178797658132) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301)) (lf 11543461895)) (node (node (lf 125905692565637) (lf 954863183674900534) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 16845045792) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445854497302812360888) (lf 127553415413782) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1117002668079775816))) (node (node (node (lf 1237127) (lf 954868684320047128) (lf 1237127) (lf 1237127)) (node (lf 105015777091751) (lf 8412670170690432434248) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1130517868967493702) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))) (node (node (lf 12013723795) (lf 918844286689706056) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 1103463281693196296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497435301) (lf 828752500516749320) (lf 130307497435301) (lf 130307497435301)) (node (lf 3441009) (lf 130857453863000) (lf 3441009) (lf 3441009))) (node (node (lf 12684845205) (lf 1035940071326974004) (lf 12684845205) (lf 12684845205)) (node (lf 48933703852103) (lf 1130534358286712852) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726516)) (node (node (lf 1035927981061849222) (lf 1008911882130292794) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 134701180977188) (lf 6375989319) (lf 6375989319)) (node (lf 210014640652382) (lf 1044939577221431318) (lf 210014640652382) (lf 210014640652382)) (lf 7114276875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568200962072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 1035930175990972474) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573325) (lf 138004279902246) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 747687700647411744) (lf 3227913) (lf 3227913))) (node (node (lf 1400971) (lf 8486457120597125791768) (lf 1400971) (lf 1400971)) (node (lf 1116998273120780440) (lf 9150539935839179931724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794709) (lf 16846225496) (lf 794709) (lf 794709)) (node (lf 3162439) (lf 1044949474168406058) (lf 3162439) (lf 3162439))) (node (node (lf 10256524826167014998022) (lf 123156845822042) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7305766411889671651336) (lf 128108608413863) (lf 128108608413863)) (lf 3473791)) (node (node (lf 14966579355) (lf 1117019159478976564) (lf 14966579355) (lf 14966579355)) (node (lf 8560226109437932765320) (lf 137999044313114) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371)) (lf 1116994970222805003))) (node (node (node (lf 7158066364012550996100) (lf 918817891967991832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 1117004870659801164) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 138002266783818) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 127557308121120) (lf 3195157) (lf 3195157))) (node (node (lf 1187975) (lf 125355869110324) (lf 1187975) (lf 1187975)) (node (lf 9224227824150619963546) (lf 1035944469373599828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345490641) (lf 666607513789169672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342673) (lf 127557308973136) (lf 3342673) (lf 3342673))) (node (node (lf 18143619768329) (lf 1008906378532012084) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 1103473177566429196) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093924) (lf 127552476348424) (lf 136355080093924) (lf 136355080093924)) (lf 1008889888743620632)) (node (node (lf 12013838499) (lf 900819987072614454) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 137999849668640) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 1044949472692011028) (lf 16712130743) (lf 16712130743)) (lf 12885770247))) (node (node (node (lf 10000375941) (lf 9150404799263056248856) (lf 10000375941) (lf 10000375941)) (node (lf 1387137825643986964) (lf 1117018064799334500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14161600663) (lf 138004280098878) (lf 14161600663) (lf 14161600663)) (node (lf 3326241) (lf 127554355396644) (lf 3326241) (lf 3326241))) (node (node (lf 14026940553) (lf 1008908582655885370) (lf 14026940553) (lf 14026940553)) (node (lf 105015911309487) (lf 125351439925338) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 936857580050448454) (lf 3408231) (lf 3408231))) (node (node (lf 101165338624136) (lf 918844280247222324) (lf 101165338624136) (lf 101165338624136)) (node (lf 12027736546106405347334) (lf 1130494775867523092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 909419) (lf 8191020978444014092300) (lf 909419) (lf 909419)) (lf 11543863402)) (node (node (lf 125355399856260) (lf 100062672404534) (lf 125355399856260) (lf 125355399856260)) (node (lf 936861435992506508) (lf 138004682096672) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056379) (lf 7305658333195195957270) (lf 2056379) (lf 2056379)) (lf 1008918476045942860))) (node (node (node (lf 4899151881) (lf 105563317682200) (lf 4899151881) (lf 4899151881)) (node (lf 135802102669479) (lf 1026930672914874440) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 138004280164422) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359031) (lf 891803991590617126) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 1026930677746794568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 1103466580228128776) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 7674584199774221926408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 12617728140) (lf 1008922871206674484) (lf 12617728140) (lf 12617728140)) (node (lf 44535120437257) (lf 1130493676490096662) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 7453367388276404027404) (lf 974899) (lf 974899)) (lf 136348502523956)) (node (node (lf 2617548809) (lf 7527172404258653405242) (lf 2617548809) (lf 2617548809)) (node (lf 14027448519) (lf 1130534359360454692) (lf 14027448519) (lf 14027448519)) (node (lf 17249018081) (lf 891795195497594902) (lf 17249018081) (lf 17249018081)) (lf 1026943869403299936)))) (node (node (node (node (lf 1335429) (lf 900814493675225112) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 954873085050912840) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1130511270018580522) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 891803990382395424) (lf 3195149) (lf 3195149))) (node (node (lf 1207006482449645572) (lf 8412724187497681911832) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1531963) (lf 112157300310092) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 138004280361054) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 127556101013566) (lf 3342663) (lf 3342663))) (node (node (lf 100615582834835) (lf 1026943871886327904) (lf 100615582834835) (lf 100615582834835)) (node (lf 97926090784102505085681668) (lf 1130517864806744072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 7674728314962298044424) (lf 135805726941383) (lf 135805726941383)) (lf 94568201674776)) (node (node (lf 53328528793625) (lf 8264979114614571089974) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979623499) (lf 138001058578458) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 1044928581970771988) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112163072073804))) (node (node (node (lf 2483101701) (lf 1026904284635496472) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1035944475413495892) (lf 3691421747) (lf 3691421747)) (node (lf 5704933445) (lf 138003608961118) (lf 5704933445) (lf 5704933445)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543))) (node (node (lf 1302667) (lf 837769597792239670) (lf 1302667) (lf 1302667)) (node (lf 1548475) (lf 8486511196778003169364) (lf 1548475) (lf 1548475)) (node (lf 140752589668560) (lf 7305577260705321746440) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227993) (lf 130857454469230) (lf 3227993) (lf 3227993))) (node (node (lf 48930482233365) (lf 900822184887795764) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377182341) (lf 1130512367516958732) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080077512) (lf 5682263784414951669772) (lf 136355080077512) (lf 136355080077512)) (lf 11543830580)) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 138001460477984) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 1044957169273520148) (lf 2039929) (lf 2039929)) (lf 918844280247222279))) (node (node (node (lf 13221666949) (lf 7822257240352062128152) (lf 13221666949) (lf 13221666949)) (node (lf 11437260579116744491030) (lf 7822338331533634011208) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830104774) (lf 138001863344196) (lf 135254830104774) (lf 135254830104774)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321))) (node (node (lf 1812111379) (lf 112163072344140) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299327646) (lf 8486529217773582450784) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603336999258325028) (lf 738665108095631368) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 1071984267951456326) (lf 3359083) (lf 3359083))) (node (node (lf 10404224882845061103626) (lf 1026930672914726964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15503794375) (lf 1130507970007253012) (lf 15503794375) (lf 15503794375)) (node (lf 909391) (lf 7453178237092054122508) (lf 909391) (lf 909391)) (lf 100064618266676)) (node (node (lf 3691307043) (lf 1026920777712959542) (lf 3691307043) (lf 3691307043)) (node (lf 1695823) (lf 134702523777060) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 891813891356016662) (lf 2105589) (lf 2105589)) (lf 1035944471588290644))) (node (node (node (lf 684626317392527492) (lf 8265042148516679974936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105015642742935) (lf 1008916274808094792) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481672) (lf 138002265997386) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3359035) (lf 936839987864404006) (lf 3359035) (lf 3359035))) (node (node (lf 10182981044251920580612) (lf 954875282731991116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 1103472077786349576) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 7231871349203642138632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 2214846491) (lf 1117009263874179124) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614661) (lf 138001058545686) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 1071984264059142156) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900819990092513334)) (node (node (lf 1400875) (lf 8412616119798322495546) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130507971215212582) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 1044949472826228758) (lf 3187075) (lf 3187075)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 548871) (lf 1117018060974129252) (lf 548871) (lf 548871)) (node (lf 96218878664867) (lf 954865382698156090) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 1130514568285077542) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 1138699) (lf 7822338305145354944536) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 9150620998433449492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586635) (lf 1130525566220091472) (lf 6107586635) (lf 6107586635)) (node (lf 3309887) (lf 1071984265803972646) (lf 3309887) (lf 3309887))) (node (node (lf 14295441557) (lf 1117004869317623884) (lf 14295441557) (lf 14295441557)) (node (lf 13624729795) (lf 134702523547656) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7453250292487068925960) (lf 128108608643271) (lf 128108608643271)) (lf 3187075)) (node (node (lf 4228112411) (lf 1026943867054456884) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 1103496267982045206) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 675621313871790100) (lf 2007219) (lf 2007219)) (lf 105565598990343))) (node (node (node (lf 1597575) (lf 1026915283241828376) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 109964048547912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1008921229322190992) (lf 1130525563669954602) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 12348751904) (lf 3162383) (lf 3162383))) (node (node (lf 112711552835717) (lf 1116976278525526040) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414162721943142426) (lf 9150593979034708475980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 6051162634893771505672) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260747) (lf 127556637884486) (lf 3260747) (lf 3260747))) (node (node (lf 12282159251) (lf 126455380787302) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289283) (lf 138004279656456) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 7674737322161552801800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105563317010439)) (node (node (lf 158336117121048) (lf 954868686333313078) (lf 158336117121048) (lf 158336117121048)) (node (lf 99740291233317385788735498) (lf 1130517866014703642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 882786896731209748) (lf 8121147495) (lf 8121147495)) (lf 12886040666))) (node (node (node (lf 2483200005) (lf 864791194214252568) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 126456722931802) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130511271360757822) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244315) (lf 101166076330020) (lf 3244315) (lf 3244315))) (node (node (lf 1695879) (lf 100067101589558) (lf 1695879) (lf 1695879)) (node (lf 4228341815) (lf 1035944469642133588) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 1044916486537379848) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 1071961172301512766) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462601) (lf 116561118134324) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 828743704692031500) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12886310923)) (node (node (lf 55528894275619) (lf 954863182601158710) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871749) (lf 134704133701664) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956300009) (lf 882787994900365334) (lf 141303956300009) (lf 141303956300009)) (lf 1035937872303685643))) (node (node (node (lf 319495) (lf 9150422813661565763608) (lf 319495) (lf 319495)) (node (lf 105015777091763) (lf 9150503904843137646664) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 1130534361507938372) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3309867) (lf 101166210547750) (lf 3309867) (lf 3309867))) (node (node (lf 12013707411) (lf 126456723505254) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744825) (lf 1117019159479009382) (lf 141300197744825) (lf 141300197744825)) (node (lf 125909316706469) (lf 891787497707929608) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 127557308186704) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 112156226453556) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453701) (lf 1130525562193559572) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902830) (lf 7453232280287582666764) (lf 16040902830) (lf 16040902830)) (lf 9328869428)) (node (node (lf 127005875298467) (lf 918839889582719034) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1130514568150859812) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 7305766419586253045782) (lf 1941693) (lf 1941693)) (lf 123154631229530)))) (node (node (node (node (lf 286739) (lf 1117019160754192486) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 8412724206189379584058) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 137999850078246) (lf 6510223437) (lf 6510223437)) (node (lf 3383707) (lf 101165405241370) (lf 3383707) (lf 3383707))) (node (node (lf 614411) (lf 9150503878454858579992) (lf 614411) (lf 614411)) (node (lf 136902151184537) (lf 8412670172889455689804) (lf 136902151184537) (lf 136902151184537)) (node (lf 794715) (lf 1130534362313244752) (lf 794715) (lf 794715)) (node (lf 3227973) (lf 1044943976610185258) (lf 3227973) (lf 3227973))) (node (node (lf 1237015) (lf 1035944474071318612) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1103489669972656136) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 936849886690279432) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 6375858207) (lf 1035953265466703924) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035209) (lf 134705744887830) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023603) (lf 6125057704176870785044) (lf 2023603) (lf 2023603)) (lf 102263641948218))) (node (node (node (lf 1335443) (lf 837753097467363352) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 1026932878112227404) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 134703329247300) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 107758045659168) (lf 3293455) (lf 3293455))) (node (node (lf 647199) (lf 116559775957044) (lf 647199) (lf 647199)) (node (lf 102816351084699) (lf 1117004865827848268) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 630578720528236552) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 1071967774337515594) (lf 3211601) (lf 3211601))) (node (node (lf 18143619768341) (lf 900819985864507444) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840344261) (lf 1130484879725854732) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 1044946173351772168) (lf 136904835915977) (lf 136904835915977)) (lf 954846692946640920)) (node (node (lf 3422904355) (lf 105565330948150) (lf 3422904355) (lf 3422904355)) (node (lf 113263389532298) (lf 1130534358689366042) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798647) (lf 1044943975133790228) (lf 7986798647) (lf 7986798647)) (lf 125357211574372))) (node (node (node (lf 10000343173) (lf 819738701105381400) (lf 10000343173) (lf 10000343173)) (node (lf 169328347856932) (lf 1117015865776078944) (lf 169328347856932) (lf 169328347856932)) (node (lf 134154714382484) (lf 1130517868430622782) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244321) (lf 1044942876695887908) (lf 3244321) (lf 3244321))) (node (node (lf 7600842271574581133446) (lf 1116992774689718326) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691405471) (lf 1035951066443415642) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 1044943978355015748) (lf 3457381) (lf 3457381))) (node (node (lf 101165338640532) (lf 126456722931764) (lf 101165338640532) (lf 101165338640532)) (node (lf 12027628456416746422278) (lf 137998641659924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307430383788) (lf 7453151215494289850380) (lf 130307430383788) (lf 130307430383788)) (lf 125355869397092)) (node (node (lf 94569074278532) (lf 9150539923744552026166) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 134705073340448) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410315284664) (lf 1071939182068498454) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 112159246467148))) (node (node (node (lf 1368199) (lf 105563317551128) (lf 1368199) (lf 1368199)) (node (lf 105015777091735) (lf 954873079279550536) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 138001997561926) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 7305793449980110340134) (lf 3424565) (lf 3424565))) (node (node (lf 14161207443) (lf 954873083708735560) (lf 14161207443) (lf 14161207443)) (node (lf 140750441922748) (lf 1130484879457419272) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041039229124) (lf 7231862342004387381256) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457393)) (node (node (lf 12684796045) (lf 112157300195380) (lf 12684796045) (lf 12684796045)) (node (lf 44535120453641) (lf 1130488178931875862) (lf 44535120453641) (lf 44535120453641)) (node (lf 909393) (lf 936849886958714892) (lf 909393) (lf 909393)) (lf 126450682724363)) (node (node (lf 1035927981531652230) (lf 1026926280639807546) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1130525563267301412) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 8781505945485701529622) (lf 210014640652350) (lf 210014640652350)) (lf 136347495645195)))) (node (node (node (node (lf 1106053) (lf 819749700382408728) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 9150620990736868098106) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1130534359494672422) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 882795691481792544) (lf 3260681) (lf 3260681))) (node (node (lf 1663115) (lf 9150539907251877609496) (lf 1663115) (lf 1663115)) (node (lf 136351858475160) (lf 1008918473160212556) (lf 136351858475160) (lf 136351858475160)) (node (lf 794701) (lf 134706147213400) (lf 794701) (lf 794701)) (node (lf 3211591) (lf 127554758049834) (lf 3211591) (lf 3211591))) (node (node (lf 10256632912558071889926) (lf 125355869110362) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55530505183301) (lf 1103492968507588616) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 855758701897170952) (lf 131407143526599) (lf 131407143526599)) (lf 83571943604235)) (node (node (lf 12819095703) (lf 136347495776308) (lf 12819095703) (lf 12819095703)) (node (lf 1044945627757707400) (lf 1130493676758532122) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795)) (lf 109964048269319))) (node (node (node (lf 1089541) (lf 954846689523826712) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 116561118183508) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 134704134553680) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 15569977376) (lf 3227925) (lf 3227925))) (node (node (lf 1302673) (lf 126455380754484) (lf 1302673) (lf 1302673)) (node (lf 9224218816401005428890) (lf 116555346821204) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589668560) (lf 6051198663690790535176) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473749) (lf 15570763864) (lf 3473749) (lf 3473749))) (node (node (lf 48930482233367) (lf 1026920777309929524) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377247941) (lf 1130494775330652172) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542600) (lf 1071931485487562760) (lf 128108541542600) (lf 128108541542600)) (lf 1026904286984699928)) (node (node (lf 15235063971) (lf 8412616117599299239990) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 138000118136864) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 999880487445659668) (lf 2023655) (lf 2023655)) (lf 12885770251))) (node (node (node (lf 11074117765) (lf 864793393237540888) (lf 11074117765) (lf 11074117765)) (node (lf 169328347742228) (lf 126456722964582) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577716423) (lf 1130534361105285182) (lf 16577716423) (lf 16577716423)) (node (lf 3227943) (lf 1071946878650351652) (lf 3227943) (lf 3227943))) (node (node (lf 114358941221000) (lf 102266124976186) (lf 114358941221000) (lf 114358941221000)) (node (lf 105015911309471) (lf 1117018059967332442) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542276) (lf 7674521149379438624776) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 1044949476047454278) (lf 3424615) (lf 3424615))) (node (node (lf 1269787) (lf 954873077803057204) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1130496974890811412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 1044916486805815308) (lf 7449960527) (lf 7449960527)) (lf 136350985674872)) (node (node (lf 1026915284114751620) (lf 8412724203990356328502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 1103473179177041956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105595) (lf 747680007421476886) (lf 2105595) (lf 2105595)) (lf 1035940071326973963))) (node (node (node (lf 9740205143286557491204) (lf 1116998270905679896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015642841255) (lf 109958277054536) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 1103512763877933126) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408183) (lf 8191246172719034187814) (lf 3408183) (lf 3408183))) (node (node (lf 1220629) (lf 1035937877001551944) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1130488177992351752) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 738665111585325064) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424627)) (node (node (lf 103364428988556) (lf 1026937269984591924) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933166948361) (lf 1103473178237517846) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 1044942875085275148) (lf 811091) (lf 811091)) (lf 136347495333899)) (node (node (lf 319497) (lf 7822320309438543102010) (lf 319497) (lf 319497)) (node (lf 14966989007) (lf 1130496976098770982) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 8191246163922941165590) (lf 17249018049) (lf 17249018049)) (lf 1026943869671735392)))) (node (node (node (node (lf 1597573) (lf 918828892184739864) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 109964048416840) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 1130512369530224682) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 1071947978161569824) (lf 3244301) (lf 3244301))) (node (node (lf 11611021453) (lf 8486511163792654336024) (lf 11611021453) (lf 11611021453)) (node (lf 34638576115755) (lf 1117004865827717196) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087583) (lf 1130534363252768862) (lf 6376087583) (lf 6376087583)) (node (lf 3457353) (lf 909834889216999492) (lf 3457353) (lf 3457353))) (node (node (lf 10268893331) (lf 123156845903968) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 134699301928968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 882780299661443080) (lf 131407143297191) (lf 131407143297191)) (lf 83572212269080)) (node (node (lf 158331889238040) (lf 8412553067204515938358) (lf 158331889238040) (lf 158331889238040)) (node (lf 58829979639883) (lf 1130507970409906202) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 127555698065428) (lf 2040053) (lf 2040053)) (lf 116561118134279))) (node (node (node (lf 4630585349) (lf 1035911484024455192) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 116561118314580) (lf 3959857203) (lf 3959857203)) (node (lf 5973385285) (lf 16443572408) (lf 5973385285) (lf 5973385285)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927))) (node (node (lf 1433739) (lf 105565331488822) (lf 1433739) (lf 1433739)) (node (lf 12953559213) (lf 1008922871877861460) (lf 12953559213) (lf 12953559213)) (node (lf 17181712592) (lf 7453151213295266594824) (lf 17181712592) (lf 17181712592)) (node (lf 3277145) (lf 1044943977952362558) (lf 3277145) (lf 3277145))) (node (node (lf 48929945329673) (lf 954865381221548084) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172896167502018) (lf 1130514566540247052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 666609712812425228) (lf 61030076604459) (lf 61030076604459)) (lf 11543863348)) (node (node (lf 12013887651) (lf 918834385582129206) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 134703328296992) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 1071984264596013076) (lf 206716307161176) (lf 206716307161176)) (lf 954873081225707592))) (node (node (node (lf 13221798021) (lf 837753099614896152) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 918844281186779208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 1130525565414785092) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522857) (lf 882806693175001126) (lf 3522857) (lf 3522857))) (node (node (lf 5570207763) (lf 116561118855252) (lf 5570207763) (lf 5570207763)) (node (lf 864796144299262110) (lf 1026943867457142880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 195719848296484) (lf 747672307484590088) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 936859779073704010) (lf 3391851) (lf 3391851))) (node (node (lf 10404368998033136959498) (lf 1035937872303685684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15503777987) (lf 1103489670777962516) (lf 15503777987) (lf 15503777987)) (node (lf 7449960551) (lf 882782497342226444) (lf 7449960551) (lf 7449960551)) (lf 109960223064116)) (node (node (lf 6912663591) (lf 1035927976967716918) (lf 6912663591) (lf 6912663591)) (node (lf 5436465227) (lf 138001058660388) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 936849887629803542) (lf 2105581) (lf 2105581)) (lf 1035944469373550603))) (node (node (node (lf 7379382255801213173892) (lf 8412616101106624823320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135801968320663) (lf 9150593976835685220424) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 1130525565817438282) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3391803) (lf 1044949473899970598) (lf 3391803) (lf 3391803))) (node (node (lf 10268876947) (lf 112161729495116) (lf 10268876947) (lf 10268876947)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 7305658325498614562824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 2214846487) (lf 123151745499188) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147973) (lf 1130507970141470742) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023669) (lf 675621310113693716) (lf 2023669) (lf 2023669)) (lf 954863185621057590)) (node (node (lf 1342104577679573002) (lf 900822187169611834) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16040714443) (lf 1103489671985922086) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 127553415872534) (lf 3219847) (lf 3219847)) (lf 1117015860944044043))))))
set_option maxRecDepth 524288 in
private def p31517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309c610808b000f03841f8848d000d3dee2ea8fea8c1f176c2ec85d50c1e3fe40488f7b1faa08cc1118feb837208527eacf7b17ea3fe47ea85930b12305c0fa8b2b188a328c035804d00fa02041c38f89828e118a7bdcff91faa183c10b8057185602347c480c302f6066c0cb8193193e2e4c5d78fb500ca02c47bd8c1703ee2cac03e812d1fd53dee037823303623dec0f44fd7830a044a7e2c23305093e267c48bd49f2314b40ea4f899f8a3f5c06280cd0466305c033900116563ffc096900304b231141378b9319323e44089863b0bfa192c0d084a9095e3e22801cfd7018a08cc60b900116563ffc09680671f8a3f8c0a3819f1726192c7c885fd0c760452800cfd704663e7a7ffcff900ae3f5403e4fd79ff2183c10b8c2b00ae3f542ed85d70baa0b8c16f82f305123f5c5958ffd80d601f27fdc19302e93fe67f8860e9fef1c243224ff5825a067a7f8c5db0bb21754113822b012a08bc7f84fd58c1e176c2ec85d5016602e47ea82271fe708ac7f8c1b304293f562ea80b701720b7c7d585db0bae03441798fd516553c961da8f4707920f1463c8c67191e01a41f082f706ce3fbc64f83fd094e12a479246958e0e1a527f7c3e100d20624353c0b10c0b18ac3008699069d001e0af86450c9217fc30286290d4e02c400383a29fdb17f432581a09fd703840328fda9f37176c2eb85d51f353fa60cf8fe781623f967e0864a9fc7176c2eb85d51fc30bcc16d4fd780c63f140468fd70336065c0c98c9f17262ebc7da81351fbf03847eec0b11fb718ac7ecc6010c7e04527ebc5d505c63f561368f9e9f9f015c2ed80d1039e01f4017814902e63f1e0c98f869f77052403e4f778bb605ca3a6c64d0c6b1c2431a460f988a1d3430785d503a22fd40f98c171f7609b4171474d9eee1d327ddc60f0466305c0f981d117e91d363a68fc70b2616240cd81970326327c5c98baf01c23eec7e74fd38baa3f2604a8fc89fa30f141d74f9181b203847c84f31812e3cc27e7cc831f9b3d1c2334fcb8e221b7e38586de9f8717547e14fc9845e08427e3cfc517a907460e8801d03b13f160bd85d502fa05fc5d78b931f63024c7e14f89894e327a307c60f1f623e227e1c0eb02d13f0638386269f7f129c7dec4a903453eee5d78fb5011612340af86451f7317fc7dbc62901613ed61f683e91f6731e47a38c829f63175406180c505c53e263078fab058a3ec41198c1703ee2cac7cb80811df23e227d8c60f0baa0b8c7d7c19b032e3eb62c984649f5717547d4c0b71f4f02e41714fa580de3e8e1198fa1836207a27cfc1f7182d3e7603580828ddf01bc11981b103d5182e30586ee9f3702e47ccc2f305bd3e5e2ec85910b02014402984f49f2716947b085ee8c1f328c7c18f930c1e24aa7c9cf831f1232642eb85890b02173c146852b04de2e4c7c9881d026e2f527c9cc991f26323c1b6837318f2319c03882ff1f013e4e64c85d90b2216047c98c7900e23c6c7c084f51f2b007c01981ce9f270dc41b48b2b18ce3e3e0298f188c1f3e0c48d82c51f12164c2c48f8f0ae21ba430786dd0e1a17cc2f7849b0ae61504230848d032e049c7c8cf87175d3e3e3ab88fb19321764203836d06e60de42068c7918ce2cac4838f4700a60f5c7c5c0d101013e267c48f8b0a62244c7c6c49112353e2e2ec85d70b2216242c084ef0b960cbc192892b12361d6c48383b1073a320a7c4c5930b020cc42244f878baa3e1604981689f070b1477c4f818b2616241b1840108c13dfe17f85d71e360d8c20084b69df3169477c4f7d8e1a183c37d8f789ef709b46224f798b4a170216ec5930b12118a16dc2dd01920b6a7bbc19b0326327c2428bae8cf7168c19684488c1b183433d4f75854a19f430786fb0b813d567aa867c9ee7168c2e74f71837606f42ce4f6f8b3e14bc2e54f6d9eb23d867b0870c9ed7048c14240a181420f6a7b4c6fb0c1e1c347b3c5a50be13d9637e8f638e1619b27b0c60f0df6170a7afc5b50b3e17dc14585ce9ebb16942e14f5b9e6600d27acc5ad0be119d638786749eaf168c218810708953d56387866a9ea708f412846f78dee15f2304c6090cf209827a8c5d505660ad4124820e8cdf1c043374f4f845a083a7a6c549066e0f4a215c5ed0ae21c3438786e88843108405d842a9e9716842244f49803600c41a043ab860e0eaa7a3c09707f60c1c1d945d38bea174a15bc5d505760ada7a2c5d5056d3d0e2d985d09e830afc2f44f3f86da34aa79ec0710b6e0d8a79dc69b1e731b9c3204f3786c6144628385110b393cd606080c700693cce0da81b70b393cc61fe83b29e5f16cc2e54f2d880a033a795c58b0b2e1182794c06b071e0202793c06b071a0202792c34f08261a5438386ac8757025c1fd83aa88cb1624230445f88ca163422f4f238bae12fa790c4b50bd13c7e1fb8429016e129a78ecb19091a2c8a789c09706023c4a78dc3f500e20df417f83629e3301ac06a8f178716020278ac06b01aa0e2c03f4f1387860fcc1d54f118a9a164c2c28f0f858617a2786c2c10bd13c2e11882109e130e742a24f078b821364782c6fd0d971c2c3654f038b261614780c54d0bd13bfe07981729dfb105c20f80ce9df7169429485511df317042f786fb1def1c3c3864ef58b2e16342938523046a07a2779c5a90b853bc6219843500693bbe2068411154d) (ReplayFast.packedGroup 6 0x41b47f041dd87f2033a0ecc1dd0c0208dc7d790691eee41c41369041160607e45ec8c1500b6073c01781d8a083013c820507183ba180411b85d520df402c171504d87da0fa4826506d8a3e119a835c5d5032e09bc17150698c0208dc2ea81931f8e0b8c017801b04da410458181cf20af07e45ec5049846e15a2808c0e51f8d3ebe0ee8faf0c013f4e0d881ce83bb176c0ee82371fa641240a49011032605ca808c5d5202141267e981dd046e415c820c06b00fa02ec2b44fd38bb63f4c00d8fc720b2015c0ba4faf846e17547d74fd383ba08dc2ea8fd31f5f3ebc808c2e305120b7a7cbc06d032e3e5a7e9cfd31f8e07dc82c8b2703b3176c2c0859302e604340ec84eb0891402e06585689fa700bc0e7905896a30f742b441dd96a207727e7cbc502fe2e127aad0331ea93e5e137812a9eab01ac7cb41dd83ba175448c88d703e605647aa4f97924e051c1378fab00f93d562ea88d7058a22e45bac23f1ea92d462aa860e924f41045b7817d16e1158e0bd8bb702fa05fc5cd8fc316f507760fb860f03b63f4c0ee8b052016249a0eec1f303ba020c096860f0bfa019c7e981491f2e2f6c5ba8b51011a06b406d90110ac53e5e041814900d6176c7cb456380ce18b432c80b10ac607827cbcfcf02f1077630782591f563f4c0f981f703ba3e5c5828bdb1852403c8154f9780ce02342aa855d1f7119863838660810716242ff860f0c0217f404185258b26118a041c06b0c1e149403e808301aa0e1c82445258c1e14941c38385209114967cb801f00d6001c2ea85910b12021405b80b901763eac16f8363051614f42924f8b81a201f259ec3ef07d60f941ee806b167a40c459f8c7b070a01347c545ff8c1e18040fb85ff20170fac1f7901e8bff183c30081f700ce001c8348b05011a02c431485ff0cc6402c835492780ce183c04680b10c5217fc33181ad124d41ae0d6808d124f16442c482010a7e2c6480f8f4709f614a4493500b835a02347f882010a7e2c647e8900aa0d3175404a822f04223fc410b9058a0cf30847a38c1ea0cb0ebc59e83b520c700e404e50618df2195a82fc0e1201941765bd8b57160a416e0988112a0b307cc0fb8afe979315bc5e450578bb6006c0268fc702e917f62ea819704de0b8c1178fc31faa17f282ac64f0c2b1be430a45fd9f8601b42ed85fd20aa04aa2fec12d028e415c2fe864b033e07dc57d505780ce189c05883eb07de07dc80fcb191e8e2c52300c60f000e413c80f860100da065c7e1826f17322ed40be9057025604b40a38b0300c63fa282bcfc30bb6415607181728c03001c80f8b790c0205fc5da50478ade302a80fc5d5010e022c0468b9917ee064c80f4601800e2de4032860f209e02c431586010c7e2ed48238137181d411e823905380ca0452828c135033d413e1f583ef209b301c7a38c04a01b0194806504781b203848234f55849e3d54152504b8e1e19f2824c56f1915411e7e38b98a08b032c1714b3d812e3d1c1d78b3d078a31b2821cf650b8141060bf8185172940fe336824ea07b301c27d8c688c3b1c2430e503b9dee1b2281cc7090cc5249e2aa8926a06f05f481ac0b1013a189c383861aa067176c026804f02ed3f461f98fd0a0630fac1f78c688c0f1a7405886070c6140be300902d8c5602c2815c56f184540a605883510c56409e37c8698a04b019c0348c04a04713ec8104fd181223f427f0c5db0bae17542ca8589050a3f82810c2fd06ad407e7c3822f202b00bc10a4feb845e08527e1c0931f852df67a38c70800f001c7f88fd31fd62df460c50098c7e044a5bec60f000e3fac119806f0bb6175c2ea808d05e60b6c16f825904fa02dc0bd819b03262df45dd9009202a04b4097807d009e2d6a80bcba31e8e2e92807c0511e5130e62b78c389ff7013c03e4ff9812e0fcc0674feb8466176c2ea826d1ff60b8a003c23300de001c0d88ff9000e08cc30785db0bae17547f5900f02f6066c0cb819305e60b6c12c9016a03b40640585013a02602c280dc6f90c7d405e0488f7b1faa405c02b806f00fa04b4804cb7d173a019407081132012406631f86f90c55405e7ea8b7d202b2c240328bbb173a402409a80e1202718b4808cf390225403e11985db0bae17547cc500d816218ac300863f0235402e2b78b1ca00715bc5d34fff830a06245c64fd5811602345cd40078466176c2eb85d5000e3ffa5d9c7070c75001e003823301223dec30780b702f6066c0cb81931faa0234801806f16ea2e5c5d98bef07e23f7c096812f026a2d4457f805500f93f7e0328fde9f8302c47e08610a007183c11980911ef6001c7ea81ab032e05ec065806f1ff2400a804cb7d187a01941f880b0a00702442b78b7d187201948018fd118694016119806f1ff309b40f44fd5846601bc0f4826d1831001e2ed85d9046602447bd82230c1e007401780331f8e400405b80cb02f6066c05583b302e60ed400381971fa9001e0178fc703520074037808d1ff201948028006a00f1b9c324500583f2400c61a8fbb1631400e04683eb0a7e3ee61008fb90cc5001e5cb8bef000e2f9a800c5db0466175c2ea8fff85be0b8c13682f29ff3176c2ec82331ef6088c2ea8ff905c609b413e8b7c9ff300bc7e380330196066c0cb83b316de2e145c6853f091a24627eacfd516f53fae2ed85d70baa02dc7cc4fd59736)) (q (ReplayFast.packedGroup 6 0x41360659041819215a27ecc9a1173204d40bd80c9017a018c2ea8fd9054242c27ecc0e101162e827e6c9a1026a05ec031825b173e03844f14ba182ba3f643234b3189f215b24d0c17b0196032405e85d5032a07dc85289a1166230445da904d17ee085401983b3180e023c09a90af033e3d9432890410dce2d54310816b01362cda598c1951f86032c064903f21322d3c8548b30969f16242c9808d011e3f346104b31a14a3f0c0bd8063169e2e8409a8b31216b00e405886270e0e186c04d4b4f82f6018c05889a1214a05ec03190b50c552cc6598816b169d42d637c863f0231426681f90a5032a05ec0318bd1184e023485a80b10c4e1c1c3259098a16b065406580c9216631fc7a38c7107de15a464f50b3819603241f383eb18e2327c64ec51f0ad926864d0819504b207dc608903f184e055c0a580cb0192030c05e81e9193a00cc85183b3193e14fc63f49a183ee032405e85d513424134858cbf7215b08540d99056a09b07dc8268157029605ec06580c900c60234058862b0df21a648568c070a7e15a460b50af807200ec59b816b16a942b60fb904d019602f40318f470766301417a8301069e0dac60049a1819603244d090a987e215a47da49a1a1521a6437c862b02f6018c4d090ab811e02c25edd03f1f422f6a854d0a9134309640ca8fc30196032406180bd0b12164c0f481ef00660ecc4d08c80a15340fc12c8157029603240618063215214fc0f78c2909f214548108c1e9f4303240618fa0a153096406480c300c607bc27c9021215231e428a8ca2a153147c8518c74a14f0dac1a850a59f8606545c6819316fe07dc5bc8b910bd62e4c851c0cb01924286287856ca13f0fc47da509d978a3d1c5e1509b8dce1a1284cc17b20a1425e0588fe59fca069284ac3e90161199e3638666a12342445d7509387662f9a848c2a118551a3e37c868ea11f06cc113508d81c63e5a34ec6890d39420602b821720d306cc0e7504181ba036c5cc8fc316f140fe04a8840974304c45d04ffb836240127f1c063013601dc7ddc6150c3d2e7607081128cdb0a840ff465d811a07fa0ecc65d0e05052e5a6811100e607e40ec814b173a0a247bc86fd0e1619b42ea89f120ee25427d1c70b207d3dee7c380e502f12f3602d805702f12e7608881d9169a01cc0a5828d0512296a420c5d51799052e7e185950b12052c808828283b32d34420819303b22e7233fc70b0cfd3d96031817f033e044c7aad01b0c9d21065ce8b4d169621042ea88650bb6175c17781f9058a2dd278bc6e70cc92d2e7c380e51f8641a45a58ba182762dc25cecb4d10ea01cc7e1870c96df01cc3864b4d8222176c2eb8ba1172a2d3457b81f7173a2e64136827305de2dbc09a8874969b2e8478b8b4d00d6013c03e80b901aa41045d4cba70ade2eba5d0c1111e2e2d34096825902462dbc4938065023218ec38386111eca2bdc0fc81f7172e2eb45cc805b03622ea40ea8f5509d600fc5d04f6582922e7212acf6504a93dde35a86890c493d565d6807706f20dc41bb8ba717462e8428a8f1a9e2f03dc7bb4bcd837208b410a4b8b86d62e8250cc2c505dd281e253840108c527fe0ca8fc31f59278e0cf8fd90c9d1976378865c934314542334793809a05e2386c70d0f1f1e3c5b8814115e51e3e09c813715f51c365c58bcd026a2c8233ec23f04a219de339868b0e0a3de2232c0b701863fea088c11120f60b140ecc5db0bae0bba088c5d50cee04448438b9f021e11945ae81d9211a21920ecc5d50f26043c2328b5d03b205a400d878f0bb616042eb859318a2112c5038443188e19f45088179029a12fc0688f168cfb16042c485d70baa164c2358469143227fc2e5837f08c50766087859303b111962c980e51f0e07660ca846482233f8c2ea867713420b6c3c9878f03b23ddc7e1867d0222219233ec5d50b260a3c33e8a1883b3176c2ec9011173a1c345cb81f303b22e6411182331ef51c368088fab1f46016c5cc81f71f762bda33ecf790df61c3c3868f670936119233bc6770cfa07145ba89388cfb423c2ea86770cfa278c0c982e3045e176c2ec82231199278e4f182371eaa18024f1c5890baa164c83582e30336118233ec677127219dc11f82a50cfa1c3c37d8f792102278a847cc2d0cee24e48438677135e08fc152867d0e1e19ac37d82511ef2278c1478853211b04cc628508b897e129a7aac5db03ee2bdc7aa8083211305240b94677a112422c33b5089848216b4130810f21123d64388908b8e1619fc836508387061092088cfc30baa064c7e38fab05c6006c11b807d21060444041508396e2420c09d8af2a11316242c9849b08c11bfe38086fe8c5f18bc0585087973e3f0c5bf5043a0860942842cf8b02f1420e84181971f8609bc09580e31699420e5b79011169542062c085890bae173a83fc23f04a141f611f82a49eeb16b47ba507b8baa27c483cc2c7135d41de11f824ea0eb312c1f58c56a0e3024c2ea9070a0e7064c17150718426084401780c91f0d3f0e0c88fc2a0db090416382a4a0d304d40988b4e9f5f08dc7cdc3f90ad13dd611f8f7498732e6c29f8ba497b32f64003860f03b22fec0f981f717be2c246208c391f3302dc7cd4c39a01e30e25ecc1d90bb6175c2ea823717b23e6278ecf1d15ed3056202856897b308dc0ec85890b26032c0cb819b0ada) (ReplayFast.packedGroup 6 0x3092863d03f05fa4316031834f06e23092860d0bf0116061c03180b10c561be431f81592182430c2448c6908b22d045c250c380c6301422c8b7901c2045409c8c0ea183061c468808b00c602c431586f90d320bf483590c1069d42b604a85d5215943061b88c0ea0d70bf403180b10c561be434c906aa17f05648588c2b190602544208c17217e40c422c8b9301c2096c7b28bd4a17f30ac04a8841182e061c0458063016218ac37c8699217e31e422c8b41172542fe17e90bf06e2326285fc063069d42c620290b1216b08d42b450b1880a42dc64050a9a14e31a460f83df217231b2853c3e707c2308485c8c7aa12710140c3808b08b242dc5fb8b7b1683038412d900c82b3056424290a71682314c0fb90929683022c0c38c9f1e8e31c41f7809700c602c431387070c3615bc6438fd107e62f045a04a158a5213ec50a50a7890a122463f5093800e3042835c4fb06ad2f065e090628c0318045fd4faf85c609f42334c578c1e315a0acc1591f5e41ac8494faf82b241ac7cd81591f5e41ae11a902f83ee30427d7cfaf0ad13f361ef806305fa3f327f7c0631f9b0dbc1a84faf82b231fc643840318e23f346298faf20d63ffa7d7c36f02b231fc17e83df00c63ebc63f83df0116018c3034fcd82b2100c638836f05fa0f7c0458063030e02c431586f90d323ebe1a88c3589f2159a0accc3502b208d406680bf091a06240458c5f1e8e0ebc1e183b305ea159427c8bdb00c60fb481780630d320d441b581f7180132060fb8bf698bf08d44684c3582b208d406680bf091a23447a383b305ea30d461cc1f7181530d68538bdb83ee3012468c1f7180d05667cd815882b7089c468415982b2424c24681890116018c63d83e3016218ac37c869902b615b427c8bdb18d214346404bdb87c6018c1b7835482b7022c2468c7b0312018c1f180b10c561be434c86290e1219142018c6906de0574008834e82b3056c61a815917b608dc7d78c5297b72e342ae85d51f5e314c17182591eca2f420acc1590116018c5ed8c39080e42c411b8fcd18be42d261ccbdb01161764854809707fe0ebc1d982f506020f6c04c90b1046e3f347f78c38a163424c854cbdb091a30d40ad855d0baa4024625823705c609647b28bc4986b30d47d78c53046e41ae8358c3c9f5f17541508c27012a210411882152152304261acbdb186a30e411b90b0986b2f6c24681590116018c1f68c35080e0fe47d78fcd189600e404b83af076a40d261ac48d17b6176461a809707fe0ebc1d982f506020f6c04c90b1046e429c7e650b1891a30d4849c3ff0ad130d6625823720d630d25edc48d0baa0a848588bdb012a210411882150366424c85ec5d521770254118821500660ffc1d95093a126301a858c2a107da123404580632162101c1fc90b918422edc82f8097075e00e41da9036a1730fe485bc2310ad142c624685d90baa429404b83ff075e0ecc01982f506020f6c04c90a720be08c410a50a781163fbe1b78feea14b17546108095108208c410a8c070366424e0fa8be69f9b314c6278b3b091a3f3282fcc271672308c2468fd1184118c631880b0a0132e342468b849f6b2e4c1f58b849f43419c1f58c2a987331246298f47091a312a5edd067091a309a5e0c3b5075d2e76098811496df018c09a8114968f052c4d0cc39175d0e9e29f83a68e17176c0ba43a184b207a2009c2a10022004c0b183a10409157606580c90ad215745a38007177a2d1c81f80070aba26847ea817b00c6176c2eb85d517aa1c2c058862b172a2edc17786f9054227c434c853f16dd2e2e17a830117160d3a5b7c70b019602f4031855f178a3d1c1d98bc305ea0c041a8836b17811a0e82f8b7a8abb2d1c06580c90ad2001c2eb85db05de40fc4d085d90baa2e742ae8baf1856234411181b1168e40fc4d09091175e05ec06480c300c607a4622825904e60b245c98683026a038437c90088abb2d1c06580c9018602f40fc855d03d22f6c83d8033036214fc849455d93422d1c81f8fd502f6018c2ae80b10c5a1b9c34286270e0e192c12c82c90aaa2d341508c19033e09cc5b74b9d93422d1c81f8fd502f6018c5cf8c570aba02c40fc862b17c23ed437c8fa116fe18fc12c8135173940c68188c7907ce320a80bc62701613f367e88c4a91a30a844684fb597c230b41398fa0968f032c0648569168d3eb61f483ed202d317e1f483ed18963d1c6244b479f5a065c7e680c9017a175462f8c1717aa315c64f8b47185608540d981f517e92d1e4d08baf011605ec0318fb5016218a43848645019602f4150815d02c20044001848d19063d1c1d783b318f20ed4180903718ce2d1c1b58fd11fde323a62fcfad032e3f344d090a51822314c5d590b1184e0a8462f83eb07de2df65be8c7e98bf42c461381ad13422eac045817b019602f403180b10c5218ac38486f90cc61a64102853f18fe3d1c1d98c7105ea0c0427d90a718bd42c606480bd0baa0854854c1b303ea2fba852cfad032e07dc2f58bfca13b14fc84e4fad9f9a3eb284ec3a70022057a7e6cfcd033207dc5bc470b87d60fbc84e46f58e161bd42be4fcd83ee3f345da50998baa26a416389ea9ecb04d47b24fcd9f9a07dc08780cb01923f842b486009f9b3f344d080cb019242640a585690aaa2eba84cc13501c23d927ecc2a105913f367e68fd917f9))) (q (q (ReplayFast.packedGroup 6 0x180400385fe8c03058411b85fd0aba175417181f71f3609640458c0b04fa2e24070856d830a40320b0c1590116018c5d080b10c521c2432286a30ada0584300878f18ae31247a3909d18951e3e5d0878e8c0305842b685fd1742022c03180b10c521c2435186270e0e186c0ac8601189e315c8528c4b012e3f441f98bc1167518060b08ba117b505860b0903f1832058481f8c1b174205642ed85d70c021a0e17790988c0340fc045825904e61a0a2b6c5fd1742022c0318161016218a43848645046a18045988c4f07f215b42878c54966305643c7c08b0f1d180611a903f18460fe42b6850f1851058686481611742022c0318601016218ac37c863f03ee305c8618c3282c32e840458063016218a4384864518022cc40ac808b02c130063008ba10116018c058862b0df21a640fb8c1717ee30046074c338bd63042600c0cd21592f6e0458063016218a4384864502b21e3a300c6011743061c0be8bbc8c0318040ac808b00c602c431487090c8a07dc3c78bfc8c03180485c8c8096ff0ed42124601987217f60ac85950b1217542fe83dd07c20f941ef8ba11f663c948248b7f1e8e11646258c070c0242c25bfc3e117b518061438b850542096c4cd45ff83ee18022fec56f0bfa2dfc81f808b00c630040c380b10c521c24331864502ae17fa5bfc56f0bfa3e7a2ffcc2b21223ffa2fec5fd0aba17545bf823705c617fc85a826d186517fe2ff904896ff17f40ac808b00c62dfc81f90b5080a0ffc201903d18d2312460f80b10c521c2432286630d46004c1dc83a296ff17f47d78187030a40f4624845916fd3ebe864808b00c602c431487090cc619147d782a11ffd3ebe2fe85ff0aca15a41188bdb0a1a30a22ffc40317b517f62fe902f0bfa17fc81f8fee8bff17f47d7808b00c617fc81780b08bff18ac37c86990bfd17f67d790491f5e42d42fe8187219517f604580630bfa02c431487090c8a198c7ff8b31854243222fecfaf0116018c0588c81217a08c459885fc9f5f3ebc8178fcd207e3ebc7f7c08b00c602c431487090c8a198c7f78fff054230027ffc1590116058c00781fe9fdf15bc6154faf9f9a03342ae85d5080a3ebc81e90651ffd3ebe2028fcd019a0d2c2ae85890baa164c7d78feea05f061c6004fcd9f9a15bc7cf502ba05630aa7e6c4051f9a06248174fcd811603341ff8063016218ac37c86990ace13e40fb8fcd180d3fbe1ff80cd0116018c7f780b09867100c61950a585fa0e9a81ec1870312314a7f7cc350bfb18ac37c86990c521c243228fcd1fde17f46254fe182ae176c81890c118d931760a081a0980b1c2435143af812e0eba2ffc06306de17fa5d0c3e307be2df2493cc110bd6305a3c7c2a102c117fe1a5834f06aa0bd417e8c6f207a320a2fec18702b2022c00882fd02c60a84852415982b217f43c78233182a001a2fed0d102b2055c5d0878f0bfa11644938fe10aa201cc2ff45fd8b12164c6028bc308c605f42fe8c32974331745d08c5720921e3e0ac8ba118ba157425390d1095201cc6248c51177a11643c7817d16fe03845b78fed9fda18ea86acf23094d434662e8ba10116018c86890b518ae001c1f78c51177a0dc40be814121a702c4313862b0e0e1be4308869900ee00141a750d198ba2e84045806321a2315c1f78c0f0d321be431580b102fa07dc5da50d198ba434486983e71742055c2ed8569046e313c8608c4aa1a731745d090d306e2412462850d398ba022c03190d3016218ac37c8699069e0bd417e8c6f11a1434e5d0817d0ad208dc5de50d198ba2e8486890b51801434662e8ba11802432e2b48237219307dc5fe506584fa0b8a607c3ef0696018c60782f505fa31bc81e90cb06a931be04b83b2981f0fbc031834f06ae0dc427d8c0e98bb2e840ac840507ee317462780071871317e058862b0df21a641b782fd069d31760ac8405174230062b78c56942b31ec647853f069616442c485d5142a302a5d0c15918020a845d0839b07fa317462f8c6f216a43442b08fb29e4b0f9485a8fb298df3d1c5ed4c5f98ba05645d083fd07de0f8462f90b518723f442ed815702e9317e04b815907fa15741d7808b02ae176c792817498bb2e8404b815907fa0ecc1808f470aba129c1d783b505ea022c0c380630162189c38386ad0c561be434c8c5d0c3612a48328c6f06f2104a62ec063069e0dc41b58c5c97433004150818702b2022c03190c918be434c6348459170a31f407081391741327611a8c9ca1a7300486482a1073e434616285db0bae175417789f098bf0d2c1f383e1206231ec62f8f9aa19f41540d250c9830e05640458063016218ac37c863f219212246348459170a038408a813918f9433663c845917252d060c3808b16814326600808b030e018c058862b0df21a6431487090542122486590c9069d432e1b88c7ca1931914045801102b942fe20290b49803061c0ac808b217e025c7a38c01218a210485e8bdb07de3e7a862c39b02ae176c83383e1184643067e8817498030ff404b83b306020bd47a380632182210485e80b10c561be434c8f9f17b6018c1a7835706d613ec60050c187fa025c1d982f50736018c8338607218942fe0ac90b1217e43041f78fa1012a2104863c1f7209d43060c381590116018c058862b0df21a6431f90c1207e30848638c1f08b22dec07081150272) (ReplayFast.packedGroup 6 0x2d561fc84a70952175c2ed82ef029617545828bb7184a2cec5aa89f1073a0e7c4f39093079a106460f8c1d06d2279259dc04d00d62cea5aac187011616542c481a30ca21b9c31680b1073e42a483c868588b20a1a2b1c0670bae176c17781870116175459b806b0e1601345aa82a116da12344f8839f016218b437386851fb2158c5a58c3c96db013403585d70bb60bbc59dc5950b122cea5abc48d16752d56026809900d6175c2ed82ef080e16542c4905f1677426459d82871697051c7c54b37829617545828f1d054227aa31ccb3717ee0a842ed85d70baa0bbc4f5848d0c7230425a3c5270ac92cee2ed85950b12175c14082eb21312cde2ed85d705de18e44d0c067030e022c3c782a1035a234431487090cc607fa468c841212a321a420c3df01611e3e2eb84bd176e309c6118683891a12c4521415d81ba057231cc4052115157624685eb0ab918ce0a58b2b0bd62c8a2ffc3850bfb40cc0404563891a402412d8c108abb327c2eb84bd0aba323a2b0c9a1169915762ea82a10bd628242588bd48aaf050c03e43b3809a3e2a1d0c48d02c312c4250414b82c215840b0855d0baa052c04b8bc102d200c41d980cd07fa0b8c12c8556829705842ae85d51782024c0b4802f1fd62f047e181610bfa052c30741598dce18e20a5c3a102b2052c2b1853f1f9d17f60b0855d0baa08dc1718259182a155e2ea80930aba05a406c8fc30742155c7b2818d17a1155e5b8818317190e860b085570742180400343a18aae025c2ae85d5178205a401883b3019a0f741d0455782c2155c2b0c55d2001155e2b0816102b2052c2fe85570c1d17f62b083dd209205822b0c159029605845e083a1045e08dc3078c810a7e23421d0c5d5012615740b480d9005e3f0c0b0806305c6085412c8b4b1082023405886270c561c1c37c864b0c7e067c0898b7082c305642ae80630baa05845cf908701263f0c0b4803101b203941d08c4b076603341ee83ff07e60ff42fe8c5718a602340c6878f01610e860ac8161210e2e7c2ea80930aba05a40728b5d02620364011802f0296023c0fb8bfd207e306c29f8c57046a14941d0818d217e314a1d0c063074202c2292c3dd07ce327462443a180c618ac37c863f0742044a0b0c15902c23d1c2ff903f0c0214940c082dd1f862e52292cf47012e05642ae85890baa164c2928561174514967a380970aba16242ea85930d061494319478f80c618ac37c863f0ade1e3c5c4463382b2018c319468382b2018c7e186339faa2ebc1f780b10c561be434c8633171631ba319c159175e0fcc801460187fe42d22ffc1611e8e025c2ae85890baa164c5e085619f8614960b4803107660ff4233416182b2052c0b085ff207e2d1c7e18b3b02c217fc81f8b470baa024c2ae816901ca03647e181590296149403186011f662e145b08c21026202343198561016118ce0318fda8c0305842ff903f168e1754049855d02d2039406c8fc302b2052c03180730bb6175c0478b310c0202c41f5839f16da04c4177814d10dd18060ac814b207e2cc4031862b0df218fc300853f16ad180631586f90c7e018c5ce45ff97823f0c5aa88d102c214945e080931f8617542ae8169005e036407285ff0c6607f434183eb0c011a0e838808f00c602c431387070c3607dc857809b166e085c82b46338baa024c2ae816901ca036401880231f862e84319452582c205640a58525207e2d1c7e18b3b168e1754049855d02d2039406c8fc3069640c40ac814b00c61a0c04780b10c561be431f8b31172614fc5cecb9d16d92e4e0318b57973a2d5a598cb3117251a0e0318c21170a2d8404681311fb914960b086830b123f0c1a585248bff175406682150bfd1a0e1a5903102b22ebc5d28b990d0606045ca4683811e41aa0b0c161216a2f047e1868316ab062c0c08b708d0705845e080931f8615742ea816901ca15a411880d900c607dc5fb8b7916aa301c0468131022a1904373862d0d0602c25edc25b02351a0e2ca8589050e05640a585db0bae0e7c3414bc182b207dc5cc4161880a05847e185890b26100c233416182b210140b083f908060f740318ba5174e2e8c0478c5e96a30bf4353463380c62e4c5b68c2b182e31e40c5825b007604c40d68b51193218ec32087070dce18cc32c80fd03c2110c27c8c6706c60dfc6514ba18baa024c2ae816901ca03647e181590296018c04783eb0a7e2fdc5ab8b7b0262096c8094b7d8c5a02c25a3c159168d21065bd8f65176d17fe1ee81590296018c2ff808d016218ac37c863f16a214fc6038b8510822d825a8c06317262db44208c168bff0f7406680c100c601cc2ff8bf716f6023c12d80b12032417259dc18b17262e14598c53f16f5210612d905a8f1f2e745b146a38d2a18422fec1590aba17545cf8c1b012617f22ffc1590aba17545d28c210bfb40540b441618316063c5c68fc3175505660b081590bfa183c00390c68bfb05640b083dd209105660ac85db0bae17542ff86a302c21e3c2fe907518ae3d1c1f78fe08f1f05843c7823516a11e3e86485ff02b2176c2eb85d50d470a8417789ea8bff05842fe81590bb616542c485d70bfe427c30083ef07d63e8404a884116fa3f841778f4708b20a1c84c8c4a8c0330ac04a88411f3d17fe0b085ff0c02419c1f490b1184d180686290a68bff0f7485b416182c2)) (q (ReplayFast.packedGroup 6 0x1be4325863f0226096c0cf8bb48c533f0c5b881811fd117f61d0806b0bb642122b0c0e5029211947c3455da132055c088839f011e3f0c03e814b15e62bec0c580b10c4e1c1c3258ff50521149606d812f022512260a58b088743013c2ed879282c30e14231415b83923c1a03ec06500ce2de2009c161207e004c2b082350ace143c5d6401382c201bc0a58013161a01f406a85fd02962c341c78c5480fb004c6258161207e3f542ae82351f3614945de817d0766312403480b10c5a1b9c3628c4f216a10141d08c528027175c2ed82ef02c240fc2ea801318420a844f889ed217e155464140138bae176c177816100de195c03e80d520662d040b085d70bb60bbc32b801300fa12240ad8657206601bc2ed85890b263e2c0b9814308c517fe0d881d482b740fc0ad45638362074a244c0d5207e01bc61585ff207e2edc2f58c2707ee0fac0c38fd50b12164c60f80690162189c383864b1f7a249c253421187be0fac647407d82c2175c2ed82ef0cae40fc0099033042201bc2ca85890ac6020403e8489080212fc253845906ba03240f790890505158e2eb80b70176422a244d03f0bae176c177902b00de16242c9807d08c6051c2448c4484231e3c15082108027058411a8f9b02c20ecc11a85d70bb60bbc32b8187207e3f5485a80bb080a1c2c3c78563009a2344314862b0e121be432286630d32004c2b3903f0766158c03784f90a1e1e1c1b280808f0f1e1c1a88c748caf40fc59b90bf0cad249e0cc84628f170d74231478787ce0f7c636468582962c9a31cc0b10c5a1b9c36284a08ac7175c25e85d500d2307c6388c6d17860a84258878a8767100c64e416182c22e645d285db0bae0bbc5ca83b30c72158c5d44639973e2e645a685950b1218e41f3839f17461a1484c46398302019c04780b10c561be434c86388d0702547854639880a15945d684f90a1a40845d143b382c22e7c2eb85db05de2e645ca8ba5011e06040338bab1f5a02c431387070c960ecc2b1c14b15ee03540f98b97201e2eb21d9cbab172a052c57b806b174a2d342eb85d9174e12f42588a43034a0e740968a2d07660f5a0ffc0531e2905860ff8c4b01162ef40be816120ea31545fe8067016218a4384866318ae052c586806b0aba03541c786390102306c00c85628c7306b429f82008ac7035403585db0bb217541c7900f01020074026822b0425157662b856f189d05865fe814b161a05842ae80d50c72158a319c06b0c6518e62028b3a8c670144040456382962c3403581f3010201445f0455d880a410486a41618bae176c1778c53091a058485c814b161a03542ed85d911c2088c8078c5482c32ef40be808b00ce314c1f480b10c5a1b9c362848d02c2313a244c5d50ac507fe31c85db0b2a16242eb82ef03fe12246038c8300ce1a0c63f8199050e155483d448983fe175c2ed82ef0b2a16242ae8199050e122484c42118baa27ac4f8848d0a7e327a0ffc639030e022c0a581ff1632301c6418bc500ce18cc3418c7f0e16026410884a71f7a1944373862d167a02c2341cbc5030e022c84f80b10c4e1c1c32581a3095e31f2319cc830bae176c17785d518420a842aa89f083ff175c31c814b03fe1574385863315f62f54035804d01a22eec34184a7097e2d040a58afb009a01ac2c485931696118a341c3f7179118ce0c3808b0c66305c8278683094e3ef432886e70c5a02c4032902508b22de2341cc1707ee411a319c1870116019c31983eb0162189c383864b1f7e084604a85d5019a0fdc10882170ade07cc5f5463380ce061c0458633094e3ef432786510df21b9c31f862d01620f9c86680e117b518ce04a85d5019a084410b81f317e9157631c870b0c66249c068804d0bae176c1778683030e022c03383eb016218ac37c86990bd601ac3c38b410ab91e1e1f58067204631c2341c04d00d616542c48b57193d15762eb85db05de12f42ae8bc917a915762ae85eb0ade321a2aecc8f0d06327a11cc0950bb617642ea8ff3042107fe2eb85db05de18e40c3808b0472157432b806b0e16024406880cf07ee1004812902b05421e1c42086290e12191433181ff001e12240b14787942a31b232bc14b0baa2cac58285638a7e0a844f8455d8c72175c2ed82ef0f0e2cdc38585631342157460846398c7217541188095042a06cc32b8c0703e62f9a32bc6390462402c2ec85db012a08c42ea8211042a06cc11581a9005e009432b8405019e03445a346578bae176c1778b4701a2033c1fc8403097a409432b8c0b176a1a0c60846578bae176c17785950b12195c1439099091a07cc5f746578116061c468862b0df2195c61a81e104b207cc095814717bd2d1e0a59059160518e6826863896830e1404045638ac630442468b6c8f0f175c2ed82ef17ee158c3c746398c723084150814b163201ac2ed85d705de1e1c068804d13da101425384bf01022cee2c88589070a0e3c5a349ed8baa27ac2eb8c7f093a12ec4f647879842056e2ed85d90baa056a31cc63907f2061c04585db0bae17541778b3b17ee2ed4150878713e227ac1cf848d0162304431384a70e0e12a432581a29677175c2ed82ef0c720fe40338563094e1c2c0698b5505422d040268b3b00d617544f8839d13ce10640404b418296175459089f113d60e741cf89e716820f3420c8af31622279422c83691629) (q (ReplayFast.packedGroup 6 0x23c0468bb4976f1bfc3704bb5898a151a5d6c22f055a41ca5d5c01b039d2ea61d78c6f06020f6a5d3c05b03a92e8630e8696973f0104032809b0a4a2ecc30d4b9d8b4207525cbc03f06d60d44351c6a300ed2e562a683d88ad302ec05c85689683026c5a081a09727014c7934b8d828a04aa5c5c18b04b6044a5c4c44b068d2e160aa812a966f011459b451d815205d228bc5170a3a16725c1c4d30b390c2618583090b392de6575834096e30fd41b14b6f886211225b6c37f06c52d9e1f186a096cb13ac29e4b63833204aa0acc04f02b12d8616f82e1057a090c7a24b5d859e033a5abc19b16792d56218867a969f12cc2094b4d85ee0d3a0eec19700da07725a5c1a1013a2d0630e864c962b101458a4b3d846e3cb259dc6370c3d188e0208622966f0efc04e4b3181aa3ca2595c4b303412c9e1fa8422843b087c10e85e885cf0b9c2f44b2380660d0a590c005069d03ee5ba80fa963b12bc0d08b199eaa414a58ac2370ad52c4622180fc82b305247fe401582b20052586c2f706a12c260cb8b0581c604aa581c18501c2414a112c0410135088611285e704412bfe17f837f06892bee275834495ef11a40d04af381a60f340554aef85fe0d12333d01b20a5188e10086670c46026a575c3050606167250ac057043e0f4405549ff809e3ff24f6c2c30de1278e1c38632934314c47ce46598c3a026a08dc6591e72046a493c5bb050d234601c809a9083038408d46658cca426c16447b5811240d23c9c0711e6d19b6046866c8e1f126c5a743a7811e0e9a384c0891fc51c1e0388f808e0301c47bf46f98b3e3d0a292c17f0a491bde0bf8b6e8de7022483146f180b6073a373c3791e7d01de031807684030234100415f8116057a0b1c08b02c50d4e034835286a301a41a8409b8112026a1d2c08f07490d3e034834e86af01a41ab435580d20d520f0c06703c1046e032811a822f019408b411980ca0462089c06502250e8e04783a2813b022404e4205811a0812101c08d04051b8e2cf8f2e80fb01b403e46dd8e021bda36bc7010dad19e638086788d9b1c0436646bd8df21af231bc6f90c6d1a8638390168d171c1c35046818d161a02339c68b0ce5197e345865e8db31bc437146d38de21b6234fc6f10d3d1b3e37886ce8afb1c3c2be46c18e1e1b7235fc70f0da51a2634486c08d6b1a2435a46938d121a4a346c6e70d7d194637386508c071c24346457d8de615f200ac60300291e3e07080651fad05760be815c8f0f03440268ffc8e1716c47b746c78b663dca362c0951e9d174e2cf85d28d53017c79340ab812202aa278c5a109e107a603781e8875b025c1d643b1812e0ec20f8c06f03e107b603781ec83d701bc0f541ef80de07ba10ac0950429083604a820c841f02541074213812a084a159c5d50565172e2cf85ca8897168c225436380e20d8a095c06d025501fe035807e810b01ac04244ef8b4213ba27bc5a109ed13ce2d084f289eb168427a444f8b46113a224c5a3089111362d1844c810301ac04045cd8b3e17322e8c59f0ba1173e2cf85ce856b175415a42b18baa0ac234cc14b203d1a1e0a2908c8cc70354807465782962caa324c14b164119160a58b1c8c83052c58c463f82962c5231dc14b162118b60a58b048c57052c581462982962bfa313c14b15f518160a58af28bfb052c577458182962baa2b0c14b15ed15760a58b0c83bb08dc0ee45578a9217a20aec08b02b90ece1e6842485e317e415f8f0085d302e42b542119e2e19220b4c6c70d0d045617885e105d1044634486a880fb013c2ab4013802601f4244811113fe3e1a088cfc301ca053c2fe40b18112010c04d407d8026055c0a5807d0222421c5868c4b177a01940bf8561011e2d7406d812f18a202c40ca81691fb902c60098157210e2ef45ae812f1896023c0a58b0d074205fc032806f0126176c0bc839f01a2313c0408f19070a0d941088c47189202c417c86048223004c0a58111163215847e18b8516c2036c0a58b190bfa04b40328bc51f9e278a088c07d207e175c2ed82ef002604442b089ff022905a61f490b2822b004c2eb85db05de40fc08885fd025a0ecc0c58065074201bc04985d502d205e406c80d10102084408a86410dce18b4855421180de0f74067823504220e1481843b3811e175c2ed82ef00263f0c2ae862907ce3ed41d98b828abb40fc03487b517060ecc59841119f86052c5798afb0316044457780db025e052c7e18af300ca278a088c14b0bb617640b580e5044e3e1c470819509062c8a03ec0131f86055c0a58111210e2c3462583a10ac2164c6288bbd16ba04bc0a58b0d00d605fc03e85db0b1205e40688081073e0584627439f811e21042598fe48223004c7e1807d0b2a162414385d70bb60bbc0a585810b26044458c8c071f9e2f145c283a10ac2096c2fe8b610a4a04b431d844b18fa1c1c4d3864b0886069462c84b31e3231ea088c0131f8616542c482870bae176c177909902ae044403e808f073e15742b085fd025a18a40c58627016e18fc058462780263f0c2ca8589050e175c2ed82ef2132055c088839f0aba15842fe812d074201ac1ce858101020d94313838f0b960a4a313cfc300fa023c314818b2156189c38386ad0c7e065431580db16c62d945b384ad082518fe7e1807d012617540b480d90c57062c313862b0e0e) (ReplayFast.packedGroup 6 0x41ce26184d6a0e313ac5d3506b8b6e40ca5afc027002e168c2d0834516bd419e1b2902095f7009c00b8afaa04713ac81150658b4a17b2831c25b1831417e2a680a907b5181e30383569fbf06147ef505d8186008c7f48f849677027459d80fca0b7184434a834e97432e8404e5057804e005c27483448b9b16d414585cc9edb3db40ea4b9785ee2e5a71fc07100de01ac67f81f91c7d413e038806f00d60db41bc8cfea09b01c40368462a08f1e040ef8800a083202c81ecf4f049d40d62d990329b0701bc036806b206a333409f8d82a06b01bc0358139026632e2819c07100da1f7621884628eff1f740ef877ea063099406380c3094d333e6888137199d046e08d81e097a317545e8502f8ab217b20ebc017004a15242a681d697830b0c5e047c585720bba3a7c1c90e9d1df63be81df0f8940ae2a584f6a04b13242935023802e00940ea5021818e02d4214501f803a07a280ec6170d360dbc1a7800500ed40660c082c8a02f165c2cd81c2a02b03c40738172a01f0aec159500b85ee0da41a7500988920432801c04d01a201fa352c3df076e0e8c18e868f0d49400679a83629fff100c1b14ff58a2a323a174c0bb05d13fce1e48fef86020eb27f5cf7103d13fa615e85e882c712340b14841830a2102187c437061e16727f2c0d101013f8e19e805b09e93f6e7ed859c9fc312dc1328efc9fbb0b0c0ba817901ca3e127edc3ff061e0eb25f3c2b917cd3f66036806b02993d0603781eb0056033a35cc6fd0d96135a35bc5d5057217a2355c4310b7616722bdc5f91e8115de0278f9c89bb16d429b85ca888b0c6435584450aee15ec26e8f4f04a11aae35b86b90d9e19cc3554fd78af2094a7eac3191f9f131426b4fcd8b76118212acfcd0d9e13642b9857904aa17027e6c6710e06094c2ba85c09f97177c1774fbf8a823f2c2f64fbd8c1e08dc2b34f9b82ea05cc02a80aa982b13247cd46cd8b761172337c66f0d9a30541284c1f8aaa131460f85409f77154c26385409f6b0b0c2a680a9044d3ece192833500693ebe72d8e630a7e39b27d6c6cd0dd93e862fb86e29f3f13241ae85268b9b17dc2e64f9b8a5a13ba7c5c40d0ae13e0677b85ee9eff09442e1c6730e0a170a7b9c5a11edb152c2f44f158122025411382210a963c527a7c6cf0ce11e2e2db878a9e870b1c77c4f3f8dfa3d8c83b4f378dfe1702797c0bf017a025c17180129e5b131426c4f29812200a400c8093021a05da793c2c11e153c9600c8f1d8056073a282c5050b393c6630585709e2f13242ce4f15803200ac0ea47bb8f761702304c6090e253c0613087bb8c1a1c123cdc0390de701dc7dd86f28f131e2401480bd025602440498f150f763c5c780879a9e2f02f405f809101260b64744c2c102e91e6e3cd82c105d9383e04880930f5b179c0ba479d85863c2a3cdce0f1eae1e84235846f0f5a1e6c25f84190f4e124c3ce4e0f812a024c7078e8905423a6a3ddc029017a04ac78a8f0b0bc20b043dd4f158122024c0a281708f773a8c3dd4f0b8122024c0ba4f018bc205d23c4c091012605d416087889d4716cc2e74ca38b6617dc2e74c9f845a06e40f54c9d80b202aa0e0c1bf0382167264cc59d03823d12647c1b103d5321e1618c1c99070c0c21883470a5a0d025b6c2ff16d9320627d835498ff16ac2f74c7d9d460dd47584c7b87ea109263cc05100fd31d678285c098e30d6401a426580da0992636c4c509b931a61dd83b71a95319e5db854298bf182c38146a38d460d3a62ccd53027234ea629c5f50b660a442e7426580e2117a12ec25d0aea0992628c03907760272627c05b0219312e29f83a498930f7c6194b1180922c42623c095045e033a61ec23303d130e606d80e11a7930d60788f84986701947ee4c2b80be13ac0ea4c2980be00d2612c4cf0b7216720d5c1ab0401308e06680bb03d60074040475187f61d4260cc17f203a046260bc54317ef0b140fe82b097cf0b2c12182b097930b1c7b64bc1815205e2406c559082210aa405c4c309b1200e27f87f98d7e1b223f4c5f70bd11f7e2aa85ee86930d2440187e9011e02344058545098a1b8436684d709220c4c61247d78bea1b8a1a4cbe70ff22fdc40685f506921f1e29886e28f1b11242cb84ee8edf08bc17043c1883212fa1a4cbf7101a0d242fa83c08ea30c1c1b143c197ce1fe21a4c7510ede0f045fb880d0b3e0d24401854b0bd2305c2c984490fbd0d263e3876f17ee20342cf808f01121e342f4854d0fae202c18b83488f1b0f043e385931846112418c87de8edf306407b876f0f1a19ac8258bc10ea11e3683f8bc90f1930965b787de87830f0460b87df066e200c1898c23901613145da8c1f89ae1b3437046ab84a615e426e43c18fae124c3f44349881a2ed435583c0867f0cfc00f8348983b034c0554c1b80b20f2418083409833301c3ef8c1789221fa260ac57909ad2fde7bc86fd0dbe023c0468bf6982316ec1414c0f8662113a605c5f9096d301e218844a98030cdc27a4bfd8b76048c1414bf7901615162aa85448d571b043554bf58b76048c2304bef899a00d25f5c6fd0b85155e2d0855697cf123c3f44be1821611325edc4cd099600d25e0c08b011a0aec5e04bd5811e02342a24bd1857617a25e4c2bb0ea12f16083844a97870cc42244bc18f1a1dbc5dec23f054d2eee0d9820e976b))))) (q (q (q (ReplayFast.packedGroup 6 0x335e0288fd299ab0bdc1a94cbf8336129a65ecead1d7a14fc7454a85863631b2399c5590aaa2a12373c5b90992148a2fec5fd1a661b9c69a45fd8bfa1cca657c0f31f092cf603580d1167932ae026838f1fc9074e0d981d2983716745758b8d89a200d225ac5a509692e2e2868ffe8d8b06e43624b8187fa129a57bc0eb1f2d27b6071826b1719200e2db85228acf065c17045658aca03342b347318ab217bc38986790dae097c2bc84fe8e5f130c405855910051cb61b983bf008a0f8417b900b0d2e409c30186b1063a11b42094717a04e0d3a35cc053071a01fa0ebc5a709861ae42e04061a1161702002c06d00de001403081d70e2e0dc4678471780da01ac1b28cd906da0da466b8cd3197a40c4132806d00d63364578860501ee3c840a68cc9027a0b0c38d44b59ec217b21a6c0f7180d03160bf8c32800b075c002813101ee01b4035814d0e6100168188717000a075c09980c5069a0ece2fa84be869b01ac07b806d029a1cea062c71700d6075c09980f700da11bc5c5400583ae1c5c030813306d2036c07b836500e201b4035814d08be0b7481884b5018a33940bf90530c7a190c80d861d0d3a193c1a68004818b32fc1d98cbd20ba03dc0b8400586d20d9406380c500de01ac67e80050e7213ec2b58d22800b031c05a806b09f20d5c212800505fa0ed404e8d1b078a32aa1a6c34d0e7241ac57b872e8e2f075c06d806101ee01b403589ed19d205340bf871707c20d341f38d310e72414c696906b0c7a3c4c397861d1a3e0c54024872d013a0f14657471793da01ac0eb80f700da053438b8ce915f705fc06d8c3293db01ac0eb812f19d10ece06380b50765199e0bf864781b6414a154cc070681018603082a900e201bc0fb8e1c85530184038806d0552191c0bf8df306f237d2323c06100e201bc32381f71ce5191e03081d7027600ec1b2807100de01b41ba84110342193c31b89ed03ee37547378e7915f6036c21d80fc85530314061807100da191c0bf817d030237746e08de70cce0b9415482de8ccf191c0bf806d00e2060c6fb8b8103ae01ac31f80f706ca419c7908cf502f1191e1b280c7016a10a403081d70c8e193c09d807100de01b40fb8dd501b6199a323c4a900c2075c09d81a080c301c403581d71a1a34a466d843b00e201ac2218d1908d201b466a813301b6191c035807101ee339c03081788c8f0d940138017068201c4035806d19aa306c1e68d251a4e023c1ef86471865336e035807100da335409980f717170534603872e8c8f05fc67342d9808203f20aec6370c8d0186035807100da33540bf80db00de33fc06280c300c20684327864d20363fdc2928b8b04b2345417282d9053a0aa40ae8cda9677010459d4d018b2e113267ac0c7016a0f3c2124c5f98be15c2679c7030b89075e0eb849b04c91d162fc84ba8bfb0dc41b78ee683af075c3a2837106d601bc2fe81f71ce117f60eb874506e201bc2fe81f71d0533c60fb8dd68bfb17f40eb874506e201bc0128cf120e207e47204cf183ee075a677c2570ffb3d3c26f4745a062075c3fe84bf03ae01c43a2806f03ee39d2662c65103491d160eb8377206217f43fe814b06ca01c46628ecf18e632f42f4807100de39e40fa87451ca132f606380b5197933160eb8377198a01c403781f71cdd33162fe81d7004a41c44f6c1f71c7d1ff603787fd06de0dc40fb8e81096a39f23fec07100de07dc73b84b50ff9075e2fe807100d600940eb89ed1a521ff46938d2b06e6346483881f319e127b6035802513da34c469a83671a3e41c466249ed80d601bc012836d06d234046998d1d20e207cc67a47199ed23de20ebc365018e02d421290310bfa099438c81d713da01ac662ccf700de07cc68149ed83ae01c403589ed19e201bc0f98cfe93db01bc035836919fa07cc67741d785ba005c01281d70de22e741618f208e8b00944f64719a10e17f48188265076a0f0c1e683cb06ca32fc38c82dd0e891c6616e8cc50e310b76038806d05b93316012857b0de11c6638c8ca7857e08aa38cc06b00e201b40308719194e33146788ccb19ee3374679817f19820f9c7f34cc580de01b40358043013a188432881f31a06337c6668cc1826e32a60bf81a4994f01ac0378ca703e632a23a2cf2105861d1265fc027002e168c2d08344997b0f2c2124cbb808a1ed2659c023002e168c08645c38b8641fa5afc6fd1ec63d4a3fec07100de39d48278e728e673b5c1bc8ed88bfb17f4038806b197a1ccc6d583791b591cc6603872f09221cc2399c06b00e217f465e83651b5a0ddc6d18027002e301c1a087fd079a05c22fec73306e236e439983650bfa40841b5836f1b4a2d7c8118d9096bf01bc0fa8d968bfb0d94399836b06e20dbc2fe47fd818e030c05a80231f0a0af41d981788bfb36dc6038db316be01ac2fe8027002e12d46d3905706820f3482e81708e6701ac6628733206216cc2fa8cc30b960db41b48cc1196632ea399d08700d633147ec806b211a0db41b48cc1198e32ec659873308f61ff2659c06b15da17f41b28061004e005c60384b51e262bec82b8341196a32fc65b83b5079a417404783e7194a40dc659508d80d6330a845c57d0df5422634d90271e7240b40049052a10f12a48185085899213c281bc043206d41ee2cb858b08c541e60f98d04a0eb14f429d84c909e9) (ReplayFast.packedGroup 6 0xb8604980bd017e0b8415a4761812600ac874402796de0cdc198898508420cac1d8833d004e10c47ab90350b663c7c4df87690ee61d8c38f87610ece442423b839d1dbd1da63b58769137d26160138b6f066e0cc44c28f5719023cd423a8f4c990343dc6405109881e10444aa50f7907611ec4ad50ed956243b284cc5550b5a10aa640cc8113193d3624789589e6b2ac46404e75881e15c2640c9691316256c2aa8f191eb92b4e640859c9563125c2478966856b0acc15a8095049126fe15e8249006a092e0b390e8849309241258034913313340e14889892e123c4df47cfa1320f623a6d109122903f607e874d034112d62aa9064804f009c3e78e7516de3cd425a90fb21e60cc444444b58f9e2dbc79a83311eae126c87b8ab115a62264539855508f612d2558d0f7004e1f3c73a8b6f1e6a2ac48794f35867a0cac21885b32062112c0818f1f006a3cd405e84a69e3f16842ea8249099a167273acf4d16aa3c7a3e9cb5508511f3e5b787d3222a123c24b8337153e1f3c3e88e74a22b2dbc19883370fa643ec444c48f092e222452f85550822317e62f8f5ca227131c2af8c1718fd44467ab8878a13714ac2e8488988f23d5c4444d238b76348a3f2c10702f11f4e87b87d30fce1f942aa8b6f066e0cc454b8a73081a426c73a8ad29e331c0c2068f188fa72dbc87b8ab1066e124c87987d30faa39d619e8331065616842ea84311cea301c08191110b6600d4124859ca2231334264900095632ac419b91089563009c55891110b4a0af42499115138208f42e085550b4a1bf437d91131ec63bdc0fe82510bde03dc162844d0b360ac288ac5a517ce07f42e091138aaa1bf437d86df1dee15142419064a22316947a684070b821c0c3058cfe956316f42fd8ab1221143de5688b6f066e43da887c5590ae144367bc86fb1dee120c8634f518192066c7a84fe98a923fa284dcc5f1ef12ac62d08549175d2a3655884931519009e01390fd2135442e4e88493138144262498900a20f15542a085730bdd426e1d88033003e426a864d0c9156f12542478ab6a193432455f51058baa00d41248c1aa20717dc35b4fa38b4a3e8a880c337089143fe18083b09ceb10c473a50fd866e2dba12ac0f704a93e8e7bc8f070dfa15e47d150f9a1f243ee24b848f153943e656890f789262a92871c5d521c543d624b848f153143ce8798493091e2a9a879cad3092e2a7a878c5b909a21672877cad7091e2b82876c96921d7124c4bf50e58b2e163487250e99e8a0acc117820e93a7275c24789d2945b43a45168493148543a624784971455439e5508493159943960f38528a1c7090c35550e18892437e1898c74a1bb3c142df50db80ba0d0a79bcf371f75436607b8f52a1af0c4c07b90b918d943562db8c1aa1a70c4c07b844ca1a30b5415850cd80be016c2264ab5956a124c54842cf8572033c10782cf0561271e4e3848f1391432e484848f121531d663a8fcea193124424a8ad0a18f157c2d585ec97d708f437a8beaa18b124424c8495152d430e2388444a183090c5f382cb0b6a0a2c3628280a17b1afc37d4bef89ee13c419d8beea1733d3c12b4f178b763c5a85bcbf70bdd42d62d385c0a16708f412750b18572090c16582b2a15f0ffc29450ad8392202a855c5d504863092854c39100a60e62853c4c9214b16dc2ce430d861a03cc79a8c6ea13f0f0c1f98449086631ba811c0b90176408a84ed07f04a208f44cf509b812e3bc4224844b0602040c01a509998de0fcc1ed5093a126425653d847b1139424e23a847910fd424619c8be0a11b0afc3f447cb800a1f2a3ccc0050f311f2600287c8a11741d427b5087805e00c410a80cd18dd41c606480cb20452ef60ab8bbca0cf123c51c505d858a097a82bc23d04a5413e197905e818f03e41284027804e031a81fc59f0bea17a281bc12308bd26164c2898c818f031c637502f8b6e14a2030c4c70b4e0182811c215006631ba810cf7d1d013fa61978c149fcb15647c94fd3821e117a79bc5a51e6e1b824c2c48f13093da61878c6e9ec31b7c797c6eb0ae13b3e20885709d0316ac8174e79898a345273bc80b03e613fa73ac5b308b92b1e2ac8ac69ce700d41258e7188721672737c4c502b531f663e8d109ca3007c0ea4e3f8afe17a23f4c59f0fd138762aa84b49bef106425b4df58aaa3e4a6f9c67304a12d7e5af8ef29bbb15142aa86d90e2a17ba6ebc33b1bab073427a4cf58ab231fa60cc06518311d7e002875e992316947834c818b6e14ea5dbcbb70a891efe00287be979f06e4116821497970e0c294853497932f2425684b3179d2f265e584b119212ebe2ea8fe8974b16b45e44b8583322e1258ec18316391a9617c86a4967b024459e41638312058a355c5a30d552e8e1f78c808e1f043c38743a787d60e9a384c0390e112e6e0dd8cf4970306545c04b9980820272292c0650a490d26045808f174a3d1c5d1808d173640fc5cc90bd175e16442c48348995f06546574dc18bea3a8a6dbc04d1fc936b61478ca29b5717547974da7819a0eb26d2c08b011a2ef26d1c4050462033a1a4c4fb0a520d226cbc7530a9620126c8c52b0b9534960d881e89a47090c1404d158392136267fc5550ae133f6017801b03a91a8e8698001001a1a8a67ac26903d933c60d881ec86130c245b84ce7801a0d3a66dc59b0509)) (q (ReplayFast.packedGroup 6 0x3bcc16782e11496124c48342e19256168c15e85d505c21d841258c0708623d5c5aa810b08920a543e590d51edf159489d42e1857a166c224867b21220c9c3e582e104913bce01382bd0baa40fc2a785f5059e394e5b783cb097d226e44d8493111d151e1cd8546937f0af43b085d5137d391614d82848ecb3914729853f1cad10f62628540859f426421e80270bf20b3c15e87649573009c463c5f9057a0b2c1774765943237d221ec43d21311b762488910887b237c36e824304760b3c21e8491157110f624884c5118e16a43b2843d18e92ae626289330b523bcc63a86fd087a1bd236ec2cf057a1b722bec2bd0af91b7636e849111bd1b76524857d8aaa3e4c7ae82c50dfa3e041584445863615f2167c2cf088a1fd4121915d09023dbc8b0802689032b2c4be89cf157213142d685550dba121c2408fbe8dbb155436e86e10e2615042419128888b009c15e85d5207e153c22290999222124448c4445804e090c2fa82bd0baa40fc3fb84bf0976101c1e7849b02f203dc2229098a2c7251c2b9c1c920790b3e16787f5004e0af42ea854f207d0b3e16785731ede2b2a2b9d15d004e15cc8b0c49122c115ce15e8ab922c6101c2aa8572a2c7457c01351618aaa457c203841914f23f54797c6cb1e5d457e2fc84bea2bb3e345204f69897212fc25185df0bba3da41eb4f7f893612e2167c24b057a1d8401385d5207e17d47bf8dad097612fc251841d079e05e4086801d002e0b3c8adc2cd05dd3dfe7bf88dea21b124453b4f7f804e175415e85f5207e3dfc20c83cf02f203dc222c491116223c40e48444a12b12444704f7f897e009a2b9c5730ae13dbe2488ada97ef307425f4a9f8e2617c23b3c2bd02ca1d9a2b9c5550ae6120c5fb49738b6217d47b747f78bea0f023fac7f50922124c54a47f59572126454f457d8632299a20ac41d082a033a013c0270afa25cc8ad8ae10fea45748738f5716aa42523fac973004e456c3fa87f70afa2b848ae910d0b3608ec121898713ae16a47bf80f7089a439c8a8c59b22a144368ae85a312e6009c8ad8adf0afa2b843fa87f70baa092c5668493154210c4848910d229a2b728aec973004e456c48a8abaa2b725cc013848f122d456624b8aaaa2af0c9c224514f891e260a87dc46b115d25ce4b9891f21f607248a784c51921453e4b9857d1241434e23d8c7521a63dfa8a6c5b70b3a2e362678b8c82b713142d2815aa1f722cc4b9c48f12e5430e7ab88289f0307f436f90e892e73e044b98f57218611e441150c3923222c47c090c1898a072455bc7eb09b125ce7c089730b4a39bc55b49bf984a43c44df4f81891e15f448d46dd847a16b436e4f778aaa150a782c35d072133ce21b84cf21492fae7bb8412975f166440147eb8d9e33ca3b2c5a917d517ce2df8f051e5915f62be85f3004e1fac5d7876515752ebe2be85f3004e24562488acc8fd717cc013857d14991ba67c086e88afb17cc48f857d0be61d322bec4c50be61fac860876511662454464890b0b5a08f4217857d0d923452558c0f921851fae15e85b3098a17cc2cf80270fd63d5c2188b6f206a2d54785909108960c4c1938103229e05ac88281650aaa281c09584dd0bbe3f3c36486cb0d821bac2a085710736101c1eb47eb9486124451c424b857a00bc12540a5814a05e22f9c5f3004e453455987658bee167c01390350d6e2ebc2a745f3a29a17dc01387650be6123c55b90fb0fd62eba2f9c5f30392435a063c23d018d1d96013914d0bee123c55889730eca2eba707c15702e52ebe2cf8baf0b662d542188b6f2122172c60383270a6e040c7079104a2ab40ec796514d891e453424b88fea29b4554013914ca1af2dbc86b8c06a2ab123c45889190aaa455424a8908a2ab2d545b78c0711e20c4c07b8ecf0cde1bb28a7c5b30b3e0af42188b6f206a042c8a78c98a1d313142a14c998baa32648745153851a173a559c495091e2aca8a8d091229f0c9c124514d891e291281ed03d1e59452e26385af0aa645260ef84fea28f0c4c5b75145839208f48204a07940e11828a1c17302ea450602a810ca27f08d47f5513d89de017c0e7513b8aaa3ae289cc47714e144de238895a862310dc1ac8310a26b0ff41d75133886e1672898c3f3075d44368868f36a20f0e6c18983d2990332044b9c495091e25ca84cd0991189432e02c8176982f3ecc277476f9e8a1dbc15945f3892a432a2f6c33509e515ce37586e90dbe3bdc2f685f30ae6305a5fbc6eb0dd21b7c77b854517ee441a897c5df05e544b624a849712c944ae4ba849912d144a62aa85ad0bd9449e2aa8f7d9efa4192892c3fd07594476264911ca247200c890c23503d10e661ae8398a23f1324279511d86ba200a862c5a5093a15542f64c81990225d2493c123124d348e1658d22951b00740198340951743145468497091e2a2a78bc5a11e2d297652e849714d5445688a8768a23711ac237847310f9319e63385c093a3124424a89d0a2333d1c22e51178b5a17ba19dc549003e029419d87cea22b11b42388a7e804f009c87b4f519ea211ac23788f2a1ef432c24a849112293d46485847511dd1cc62d687309e6b155477c4edf847a16a412f4c81892225fa4c2c4950922290a3b4c8a1110a11a444b46a380ca05fc1b786a28ecf02f47a84729800a1ca2010c09300420ad23b1c2490561) (ReplayFast.packedGroup 6 0x73c2a584eea383132429584f0a37f06e411681e8a37b038c232812aa377349402880b91ff946e6027810c969f0db45a7510f8602449281dc06500ce098a7fbc12302a53eb608f84628d87166c2c78460894312840af8ff70d8533d62aa8f2f1e592f5620683170e2b15c47d684d68ccb283c16389d68cbb3bc4224454385a6045227ec6d30e29122e21c8462874733d481d880a853f0a2408a41af8aaa16942638f791df23df437e8703031e1b7c369860b17aa3eec2a184fd09fe443c1f4806905fa077c31881af0222018424583b9074506be14f81af0cca19728cdc4c50d9e1b648cd84d89f0715547c182ee9ec33d842a051199e6244628dbc05f1b1546d62fa85caa36713ec75346098b5a18247ac51b18a2a2db28d7c3ed201546b61f0900aa357025411680cea3530f9c17e834ea34f03740be815e98bb12bc0c18c5ca34b110c18e4dd1826a3742820c1c92081468e198854b1829468630b8076a33f0af4159519d85ba3c328cdd0e9038a07f4111519989861c4438986cb0dae39da8cbc54b1a0213d28cac51f1f011cbe2d5872ea03b0f8480e4667825e199a5cac0a91729375e2a68dd6980315246004b3d83362cf28c9c5f5097545be2a5916ea22b175488a51538b6a17d48a9506380ce418a809c0652025422603290889b2316c46c8432188860c828c8c375231f00fc03b46a3826a1a8a7efc08b1fbd275624889d4a31b3d244df518b809e01fa8c4c05d0681461e04f822aa30b014c7ce43d98122025c1ec5183824e118c8698460a303049c142517f9f1a42628bec59b182103d62c6858f01e9008615e8093012a02f405f8b61004145ee06880aaa2f3132c19584eea2d745ac5158499146d1f0e27b84f109960d0239ac73508ea11e439547358e6a11ec3e151778b32162c1415175858205e2530c55f12f1297652e8495093229828b9c4351f0945c61d88012a2df13340e584f0a2db05e40ba80e5189d0ad61238f8482cf00d40b382b4a26716ec8994ba9839e06c45d4516b8922124c5145169a2d228242498a04a2d3123c24b8a02a12310c48484e718b6e39c28b3c093012a3d126c5c0971b1545965ec801291c7237c24a88e2a2c70a04493829a9ef717a47bd8174a2c3017c277513d8b3206d489e515d832203ac095515b83263e125d5c02f1755372e16e817502f2024c88a80e5202201740098d8b860200d26c3c3b109960c0427a4cc399b2362c66181351b0d33668a88cd90276372a8a8c12f026233a28a3c22f042944ee29f8200a2731c1c2315115806600bc7c28fc7019644366378012a20b34440fb8e66a1c308cc0f550d58ea2449422e50d388020d8a7b5c5b91f1a1672676cf6b19da07dc71e50d18336117a16fc0b9016e0b7a861c26b08c542662dd8e709f1b09147c64af380b22bca7eec8fb124211a44894fbf9eae0a6a7c9c11d02993e36123803488470fdc2114f81846a07aa535cf8110f611e45354f8188e611ac43e49b193e60b1c4d84769a22a1da489c8ac09ed707e40f98cfa9ed3344c0fb8e6a9e7f3ecc729c5bb0872091c2ce4c999de200d4081844a975316ec7b54b5d81520f5a532c24d15d526fe02e810c919b27a416389a681cf039c074859c8f9708fc11e899c8e3b3cfc7bc440b88161c723e4c09f02e91d9e067809f1fb91d86208840f14bd1c7618a84691da10b3e1668b5c847708ec55c823b059e1b0601385f90976126c15e85cf85de0cb61628718859f08ec19680270bf212ec3b384bf08323c9c15e87c9059d12068868a6e865b009c11d832d0b9e458424045cf804e17e425d8767097e0cb479382bd0baa40fc6d683cf02ea05e40b3810d002e0b3e8ad841484770b3c11d85a3057a090c3b080270baa301c21885bb0d56042c2248c99206626fc19387ca8477426411d871d059e08ec01388df1f1a16ec12182bd0bea173c14684c51152206c2388d1511b61b243858ef70d82444c4734749880e12fa1d4c3d717520ea479842cf8476009c1678749119a1d7c47c847b21851d7e2d2874b886243823a4c2cf0476426438ec71d11bd1d0e38886cb1f9d1c762d2843f887e31d22a3c49110dd0b3e4758547059e009a2a3d099212a22bc462823d22c50b3e7ab8c528477009c15e85d5059e168c11d85f90bd2151c2a7457d8ffa093a2a3c2cf04760cb62ea80270b460af42fc8e530bd1092e1e58b6e84770b3c12585470b36112422581070ebe15f4121823b0b360cb438e874922a11c763a1871d0e961d542d490d29307118c5b1845c8ebf0b3c12585470b36112439f875f0626171437e86cb1f9e260a3afc32d0ebe45423f5ca65092629da2a3c24b059e151c2bec7eb120a124c48c454784960b3c2be8547089e0c4c2e286fd0d96072426f4547859e092c3f582cf0216009c4668547057a1d842d185d50f9210c42dd86ab089226fc64c83050f97134c0b2816b038243443e54547859e092c2be85c50fd61bf47b1834d0a8d3bce8a38fce9307260c249896e8fd71314218844906261fac26b457d92a215f41254a4b8a7a3ada466c32d083219ec21984bf0bbe0f4c79884b88e9300143a4454784a208f446642e183fa151a125c2cf0b46009c15e85d51de60b8412187610496301c21885bb0d56042c2248c9920662bac88284d302ca05ac0e082b105aa1f2c483849312351f2e20a8f6885c3))) (q (q (ReplayFast.packedGroup 6 0x350a90ad15d028e446e0fb8ca49c4f0214535c1471a8d142e27d82f707de0d5a282c50b0a0922461bf8b8a86df0b0c04f817886d70dac68f836f1da10dae1b3836b1a611da63b48a6b223611ec23a889093df26b416389ee9b87114422b8f7099c3389c67081391b8535fe09c813f028235fa909cf8d182148460948fcc9b6348446d883bd1aa148461df83b71a9d483e2d085fea41b007c1b1520b811a404a8ffc17f0231474e02f8346a39b01642d085a3239930163578c0507494736180920aa2cf058464950dd963e42960b08aeca13f30cc8448011069d41567248e6b03ea344a826c05301013f8621890a49f130df427743d98a920cdc1ec47d59f121f5424787d09f13124c24b87e69ecf0cc45b74f0f8bc23c2a6f9c091012a177c2f082288fe3124c3f84dd58a9a3c3a680c1c50441326e2d0854b0af50ade04a809304860ada60fc69d23a52fbe2a48bee97a715242774bcb866e340460045759f9e31d436885751be52f2686e8fce978f0f6c1eb83130736307a5dfc10717812ee62ea8a0c9763152c19e8dd4971f13340e58c0096870cdc82f909f17292bfe5928aff19112b06560897c95ff0dbc6394ac1863625c2530c38708c528661ad8462939f036c08b497b8b42167c29e8c3e927f0f841aa4609839224720b0c44102c1108e03b9055034d05867f080f702c2053421186090246168c2d089cb0392167c4e78f790dfa1b2c79689cc8c13168c09189308847108c2c1857f0b0e17942cf85a30b0a0964304897d08ba16a424d85c10df63bdc50c8f67058e3df449f8551056246fc8178a6112f528662d1859f065a25f2304cfe101ee05840a68155084616142bf845d0936167c11e82590526043c50c82c50c1128662ee85e505dd1eee2d0859f0a69108e2118fe101ee05840a6810f02aa17942ee859f0b462bfc091829316862b044ba89c90b5208f43dd8a1904c12d0e2d0859f178e2d0c5998bd296872f1c2d0859f095e326c599c3830a792bfe7f080f702c211640a644239fc203dc0b0814d0bba12ec25485a10b3e1164211853d02c23f840968b2518e600ec1b8863da39a01da211cfe101ee05840a6812322ce167c0aa82930bba12ec25f8199095201b4096836523fe413423f868d0c2e108c592803b00ed108e2f285dd05de16842c1857f0b3e2f241198bca82c33f8409681610886108c31e8c3f18c2051c7c78b8f1912199c0bf901b0c9e2caa31ecfe102c2110c2bf858505b20e1c1c68f89185d108e2d0857f0b4616145dc8bd3177e051c0298aff08c505867f085a10afe167c2c2816117722f4c0a38463070e14f20b0d20d02c2483c7f084b30846051c61f8c37071e0b62211d20f09663f84096857f0b0a118c230863d1b6e0b645a18c89171e035421180db076a2cea31ec387070a322216cc5a10b3e14f20b0cfe1025a2ec40b08bf117ba051c5b980db0cce18f432186350d1248446db82d9166548461b2838f08fe12cc5f441619fc204b42bf858524220d949098c3f028e2e3c33386430d1211fc25981611911484e90885a100a207540d981d10cc6484c90a52118b4201440ea81b303a217942f19210a42b3f840968365071a48540a38c2f186e30c425983e108fe402c90bc6950d7548562bf858508c52ec62d0857f0b0a2ee45e98bb1028e074402881d50366118c909c5e50bc60e1c908cdb7044d48362ee84a9097e48349088bd30cc62ec2908c0d51fc204b4908863301022f7401b814701fa2dca906c5dd097e12a47f085a10b3e011c90692110a7a04b461f814701fa2e3a908cfe1025a0d941c7847f187e1aec0a38bb30cce2e3a906c5a10b3e2f4c1c7853c9fc348347f0520f8b42168c55d81c912e9483609f813d01ee167c906829b177148368ba878715f13f867f0859f0b46110444b4fe18b463f8422088369fc347c42d085a30882224a642c3c501a60fcc2124bc98bba2d5c11b8fe0978f2f245e384af09663212905c3c9068d2e868d483bb17414826592837f161d191e0c58646a40f129425d52058b42168c577520389463f82826d04d0bba12ec25f84a51df9225655e84791129227e2358473113d459e2c385e522cd41362bf85852099459e8b38788a403229407c8994a3ff17748fec41f097d47ee2dc8286a2ab45543ef51f983921c728a4c5af2291319e263855318cd47de2d18f0e9fd708cc7f551f581ce00d213bc59d0a523dc413b51f384160ada591c01d164509de119827703d147c60e48fa2a2ff152c2785079a2fe00d267cce4320f233e2721c1f703f2390a8f7c5db0bb2088c8b251ed8962068a8f5c06316f947a6019802b004a007415e8762a3cf06c45d3517b886216ec0918462a0cb127483240fd81b605fc07e404d809a45ea482c3bd1209479602b8c1ca3c74434180801297eb10c45fa51e1980e017422451df858e090415151dd8b5217028edc405209147662a484f6a3af15642d5842a9c1702340458e0aa3ab06c413e8c3ca3a7060431842318462085273dce4903e639aa6f0ce7b1da613ec7724dd1807a01da667cccf028204d46f04ccb999605046e84ccb99ee04dc66551d19e662e9a8e7c17f163233028e6c6170d1a11fa8e5c2fd07ce0d428e4c03900ed471e05b80cb08490a9612082a494cb00cc0188a649fdb05fc7f68112a38b3e3c25f46938d2618928e1c05103aa) (ReplayFast.packedGroup 6 0xf746028d4300ce03ac69e808b16fa401c0b1820fa44a35620b1c0d9005e10141ff8d551a9e31a40b1420581d634f407680d9005e0b141028517200e3e9c20283ff1aaa353c0b182a1041d3e9e10280ef01da2cbc5968fa70a0a355a7d3c56b0409145e10280eb1a7a061c6028d4300ce022c07780ed00622df428b8d551f4e0f8422c8d4c9f4f03ac69e8187011630146a1806716fa00a4011811907ba033c6a880d52235145e5978b2d07c60fb46a6851724963ffa107c20f1a8908166ac80eb1a7a061c1628c051a86019c0768031005e083c6a281ad05423e9c102853f1a9e3cc42f58d549f4f022c81c92511f6d083e10a900f041d30169168c049b63146c290859c98d30a7410a4c39965a2cbc2db859d0a1314246ab4c05805e07a25d1c3ff18dd297e5978b2d1b8635546a984ad1ab206e46a28033003a2e8c1b191b106ca352c7a383e5080e353c6d88a5f0a7e0be46024ba39ab202ec1ad8ba3010232925d1c3790e652db612290e521e12c761f2902c94bf101c6a78db107be104a1cfcd3f026e019c0c1839e8f7b0bdc1f7836909f20d4434e8619007e34fc12dc14100ed065e27c8354824b354c6ab8f8f0cc603541fb800b1a9a01ac08c8d4b05ee0da40928d4f012e033c6a38d3f1a82495469d817f02f60fbc6ac823503e6350a0bdd089069d04960058d4d1a960da469f80d5011e0f9c6a392551a7605fc84f400b8016007c6ab8b31024334fc1838d4f011e0bfc6a58d5107aa36c41ef8d5309660dcc20987bd0d5a488c350400ba1a6002c91b8d428017100422c8d3b08a2434c27c806b02322cbc59681211aae141c3c98fdf001634f46a4924701260aac0408f6b1f4d04869248d5107ca35645c58d5682334934652811906ca46b46a880b71aa641341b98d4a8233354c08c8d43235a354409083e31aaa066c6a481991a76096c69f8195187212cc09b8fec824334fc0908d49032e064c0cd8d3b1872355479d8b1d1aa504868d68d510242049469f81191a86019c0bd8b7d0ca2297c69d81991aaa12c492b81a494bf04640058d42824b04646a1808b1a7a06440c98d3b00163522090c4f9024a35345b68ca5247234fc0928d4d235a354408c8d43019602dc1b18751003e0bfc6a783d500fe023c634812d024234ec8318d490326066c69e8d55091a297a5b6c4f9024a35340658ba31a962db46ab4ba3a43246b46a881191a86019c0bd91910c22077c5d986a10116002469e8113032234ea092cba302492d361b38b4c824b46b46a881251a7634fc0cc8d550962354c25c925706da048443e4ba3a35a35441f081251a76064469e808b02f604646a18067205a409c06580c906ca0d545d184f90ad63562092cd531a7e46b46a8836d07c212cc09b81250d13190c35a86890826126423f51ada48a355a092c1370232350c8ff8125235949760968084a48b04646a1924d194a198c9225255828e0212926c119247b07dc6a1523b878610928d6c25b1a9104960bd81970326049469d50a38a2a07aa336cd3b1e7634fa092cc3920a5046605b80c9024a34ec3368119214607a400e8a6b94d63ff2851c125247519b60928d3b016e03240969219194a3ff400e922d03d104963368125194a486408c466d816e03240f4801d0cda04b47fe9219194919b606481e90066046433692431aad19b606481ef249a353406481e9003a02dc08c8081237e3514046817b1ab20fbc1b2909e824b049469f8d570a1e14546ac8d4d0cda3cee09b8d528cdb096492a8d3e824b02dc06481eb03de007401982591ffa020409681251aad144e1f78d58824b34fc5c99243071e354c6a58d4d1aa247fc79d91ac823303246528119191e07bc6a0923d214634ea08ccd57194a018c0bd80c909f2143c28a85131ab235341f781191a76065c0c88d491a7a022c5cb8fb71a9640e409281e9237e06a43368d44824b030c05e8b2f165a079c91e827b024a30a46a041199aae143c6ac85151a9a0fbc08c8ca50192496e0f481b12439428e8518d3e8233353427c817b04b20464321869d06ae00340089012a1a3065c86852598c861a741aa52579aa634fc09b8d3b032205c290ccd53028234fa851cd57194a05ec06480632146096469291bf03de35046a285150a1e35346ac83ef247e185490c8dd0a147355c0648b2f165a428c6ac92551a9a14540f58c9f1a8a370c0468d5518330fc460c525582f60fbc929d089183202340068d4506ae13e464f5061831648fa805c2f9074907861f086b1204e402a08dc2fd06a1002e0c5806504b6002c816900d20c2003c0f0400b8012002c08d525187de0fac6a68f471a9d493e0c18d3ea49b143c6ab524b9aa20e0c6ab42a980a60aa2924d249071e355a924c0d50c664912923c051248b07cc6a05243870e14546118362a4830604350523f811a40b291ec1f51a8e09cc6a14c2995d630a291dcd4704e634ea91cc3871aad48de28a8d56a46b02ec04052338ade3542918c38f010948be1b68d52a45b09cc6a3501fa03e0202915c26d1a8d48a617e82f91a9a352c913c381209948960f981f71aae3504652856f0cc63542911c17f08b234ea910c17b02fe05f469d8d3d01d63e1490fc2bd02f148760fc8d40a437409c1aa521986e2354a7f5cfeb1a7d48562b78d589fd705f40c181811a7a35546a4845308b62cbc59692151fd6)) (q (ReplayFast.packedGroup 6 0x10c4603844900ba0d0c018830506020bfc22e8463033205147cb812b13da004c355452f8a5614bc47a48d9858e23620a8c1231f2a05447c68ba8915f125461188ef11be2424298852f1ebe243448788c5098616bc0ef8dad104222bc0e48d15047a1b2436886750ce6098c09982529213244c619890f0b4e170437d8ef70ab241944844c33984623bc2968c2b921a244c8f888ae984712a41b2846908ee11d47ee88211b5a237a349c045063a1a4c04e46a387c21a8a602c13d16552f0e09e8b108afb08fc2be4ba38bf217d414a4b9b865e47625becfcd0d9a049c638460787fa181a079c3eb01e52dc60178033151a2fbc1a24b5d92aa2d4618d8956965f17e435b4b2d8aaa43a2176c28905d92c3623f86bb0d7a1a54327834f015e0682535c3ed095e0d3c90b847e94bf05d402a8172913f128c25c83f508bd136e0e484db04ad225644a81f903e6337a44accdd03ee3852448c0511f391ef65ed84f28ea31b2c7b18fd709b107d67438e5903ea34e238ad0b117ce0b2c0758c9f050d1a9e2da85d083b317040ec81fa8bdb132429685ec8cdb0b0c0b944db9e9e136a0a8c05b00a20542318c26903ce3fec8f1909918510f5e2a6822104560aec85d83d68c0f0c04637456b857a0ac228bc4991535144e490840f120d142e44f88948a13177c2f382ea880b06547c242b584860ad21d3c36b06ea34a21cfc4c30e290d5e6678ce08423152c27a42018b1a2f0a0afd1df20da0804108815e86170c4c1cd8b9483cb168c2f4418d8a9a2d7207ac2c105dd03ce17c8c4a801703d465281f71a86002c07a8ca5243a06c407980b903d6355c7fa850f0a263532005c00b031a350c91580f5194a3e9490e400b801603d465281f903ee07946a081b11a85083e05c81e883cb03cc05c80f5194a07dc0f48d42801735240f2800904b2002c69d80f5194a3d9469f41e5801634ec0c580f5194a018c350864b001634ec0c580f5194a414469f4119836230a2005c1e500160464107922d0255083e09180f3017203d492d8ca4840b0fcc10740f381e607966a1818d81ea446a079c18d046a3564919818d046a356407a8ca503ca07e46a08d571a8e0e0c1c48d4d1aa6352c3de80f283cb355c5978b2d03ca353428a8b710616081467891331736351a102c0f5243a32920f2c0f5194a07940c682351ab207e46a080f31a8d07960c682351ab2079407a8ca503f235046158d4b0f7a354a0c6c06f01ea32940318119031a35447fc8d4f011e08146a683e705fa07e46a08d47191e3fec692827309f2352469d818b0c0d08160c68d5100de04641fa80cf005a355c28a838316e106366ab818d0a1e48520c6c18d1a9a04642b782051e81063628a818d0a2a04642018f4085e310941788428841f0e2491d41a39ee207aa0b1c0531ff903d607a8d5682430204611920c81eb03d46a881a31a76058c6ac820f1a9a0e1c2868b8b0ea200cc0908d4f232a35546a1839f1aa5083e07a8d511a7e068c69d8d53024b0f840bf813706da0494006909e82c703d49194125826e0db41d340f581ea0e3c06a8081003e490c0b140f581ea35641c781a31a7634fc06a925d024a35541f8817f1a9a2cc400e80532112352c28582f71a860d5c27c820f24a5068e0d18d51071e035471341a39a7e48840058119165e2cb40d18d4d1a8e0e1c0a3925502563e7405d845504d6007c3c941a38346352c029838d1a8e051c7ce41a385ee0d9c69f83e11aa612cc69f834f0d3619440d143a782fe05ea150c3e106ce2c32102cd5907fe353c2028d55245e0bf4047806907ba493c353418d94be428a079c3ef031a351404680f31aa60dc47fd8cf11a9209cc69d8c590316427a0c6cc9f01e5058e9248d4281eb355c07a80d5194a0fe491e80b9214103d66ab83f9023203d46a181f72492329207ac2350a1e3d02078c2ff1121002e08c8029004600c40b18d3b0016353407a8d3d01e20f741f783ed07ce0f846ac8d551a9e35441d68b811a7e105420c8d53046a04dc6a18125223503c669f80f11ab208140b18d3b01b205fc0c640f181e203ce9128d4281e30a8407a8d3d01e603c461c42a1874e058c69d82331a92062c1168d45011a0a821d3c0f51a7a03cc018801b004600a40178b2f165a07a40f585091ed50816018808f1746353a0c6cf3b186503d60b1815701ea122c005c18d1a86002c88d418da46e0632005c18d06ba08140b180310036002c04080bb1e7a10e4230420582c619b20c6c031031a0d8c92581631a760e9c0188163040a329462c8d3b01b2414c28b8f3907ca185c6ac91911a9622446ab4205806206341024517806206341b1836502c634ec06c851720a630cc79c80012341145e0b18c58831b058c69d80d907ba10041fd8d551a9e0634047866d18650e9e0bf8d3e85430364017900d041f09640f6416382c6083c6ac82351a86006c05c81f714d63292107d2251a86351c07680ef005e09cc61c81ec840b48e41b141dd806231ba0b1cc051a86083c0b18d5701de03b45978b2d0a0a15aa0b1c2051a9230146a1806701d634f4045802901760f740b18d4d244a35640ee840507fe0a846a84163980a350c0b18d4507ba02ec03380eb1a7a022c20083fb080635546a78d59031212343188111074e48a488d42a19aaa353c0c4922f16a1058e1028d4902c6351c1378fea82c7) (q (ReplayFast.packedGroup 6 0x36c09981168233044c1c08e328227021c1c0836502fe046411682590226327c27c81970a4a190c80d869d0c9e09fc6028ed884ff13e449f41979b7236bc1f092591ab1044e66b83651f1e0e0408c822d032e323c2dc84f904b205fc04380510bfe13b413f8ffd025a3fe406d85250c861a74089893f1d1e3b4c1ef920a84ff034403d82270bc20afc2e5829b1ae22e7c6cf42758b72021c1c080510dce3fd429185630a9a165c2678b88832f0d947c78381023208b412c817f010e014405c82351ffa3fe40968113032e036c7718ed91d2e0f9c905422d82fe01940d891bf03d233c411a84f9032e3b6474b8eed07c2023490d8b1c832f05fc03284b3024a3a3c76e808d07ca3f9c66041199f1e0d941c08ed7010e36d433386430d3a46a47708051022706c40ea832f21fd021e7c7856d1a9e04640438029006203a40cb8113045a052475a422d991603a412381b100a23ff405c822d191d065e028920f036201ac09681371ffa3adc64a80b9174e1bc464782750a963cba089c08701b215b408c817f1a9e09641c083650226406c327819716563b620cbc0d902fe096408986430d3a03940d883e1032e327c7058d1c810f01ac0d891b70232353c12c856d07023e3c1b2805104fe3ff40968fff012602fc64784f9010e3b5c77083e70f1d021e043809300a23ff409681590232353c12c856d07023154753478f86aa1a6c79c8d590f1e384a62ac17f07c2049480980e11c2509fe02881b100d602cc7ff422d9e2e075208ccd4f045a04646f68ffb1bc50466028920f00d609f403e80e304f609fc62a80b3023108b66a78051241e01ac162822d00fa038c13d827f016602ec8f18118845b15b40c08d4f07023e3c028920f036201ac5c88dfd1bf20f840348de3045a2e9c0ac8c8f04ea09a426480b301ce0462116c051017208b47fe807d1bb204b479d808d212d353e1c081b100d633c46a78ef50f1515b62b681491c5115b61c08e331f1e38d41f08051036201ac8dd8ffd0f0e09640598d6101123ffc06c80e301ca37342b68e049fff3ecc0ea4ff59fea17fa7fccdb91b6a04946d745ff80a217fa7fac6e7070230527f8c14704e646ea797d08509923cba633c5a718cd3fb602b81d487ff0ffc7f743878a5a1b9a090c387248614540198121017207aa6d1c0951b4510a605b80cb08513fae1db8540920b3ab46b88ea5197a241279dcdff096637f2795cf3b1e55083e10780809fc301ac02791f49faf36242218df09f8b3af48d98e6a921722bc4854fb98bf20bcc13880f483bb06541fe81dd1f0d3ede0e290769f6307242be4fa7a202165c60049759f623e9c89b89749f6320cc41d8469106d3e9e23b846d12ad2fd62188bf49f1316a48214bf5889245ec5fa82ff21a53d960e082209eb714b484244c7898e45227acc4a309753cf62529210996304dc6584ed59daa13ba1d3c5bb074d3cee869907a9e5f039c6934ed597b6073427b4c17a2de305a766c3831f110e9e231917d04660e9a765c0bf1f1a16ec7e292129d0f03549184e81847e15ca713c599048e305a70ac11f20f5383e78d907a9bef0b1c7ac41098202042401a4dcb82fa06824c9cbd31325157e2d5855e8e2b091c38a4d59826e47fa6abc5a31fc1355604691ea9aa70b048c34d418baa350211dc4d504751a9e14686a6969b0f845a64d519fe22f626a7c1432379353603791aa9a970a242a14021805a00826a4c5f51bed351e21891e09a8b06447d84d438b1216442b2852708063d1c824801282cf0af40b34d418bb6372a69fc13322a1008600c80209a7b09148784b2786fa2c9a693c05b1eb534760f682592025340625f85df07a5336e1f9923a98e3064c62343a78b1a336a1b5c3a706d60dc41b683691a390e9e1d38c7106ee0dcc6934c719d960de468c43a7874e3b3262cc10b02062e324cbc54908320cbc1e941ef846607ba4c9c4f309de087c8f2499183321b1a4c5c5c91dd925be5e8802692c3135429a45f18be2453c4c54951836608c249cc5590dd10bb616082ec8aa315447be48b9866611323b9c4c9204a42fc291419d833a1ed23b8c1e7038517c665289970bea31c469e899312e634fc1fb8d4112a2316445c819b0be20b8c05c822f1f6a10922f8cc710936350449c85ad194a265c2fa8d3d132625cc4b08d3f0b62172c295895118b20b142f887110d9622e4160899107ee167c3b88773165e0b3c2a6809f12de05d418b8bad1a02137a6a0cca5132e3d7c4a84d3f994a0ecc4cb4d3d994a265c69e8407076534f6638849b23ad34ee2ac842a9a5316ac670c55923323a0266ec5f905820bca667c0f71c1d3296638849b0e320b144a885f918b131c625d85f912a131a620384b888bb0d742db843108b9316617782bf11712f462a68bd09897130c8a443a7874e3b522e6c52b0b9927b621284b689b313647a789ec987315542ac8ae687f30fe4214455f898e157c27f4ba98aaa3cbc7e746e98dd215c2487c08d1f7123de23180e3130514be46d852f175219c4369890f118223e461c914b11ed30e62fb85b10b9514be5d486710d9e22ac61c852f03923cb447c4c39975219c4369890f118223dc619d14b11f1308e2cf9102975322ac48790d9118127b611f8252901742e4405490f9ebe236a484c1c9217234520d1c283050a08cc0d148f59c36374c09a8cfa8333) (ReplayFast.packedGroup 6 0x48404381010016147c6db91bf0442007404080d51e8e0f5448241d9800e443208ec0cd0176407a005c1491b6e047400e801b200a07642cd800b237e07a4064856b1f0a05c2005c1d9028e05240968259051a0a0c6db851f010e0404090911f044209d4227845100160e9c2218c2a85070a0c16186c48017002c04482b51b7e362460c8d8c874f35dc7188b9f1be10ad67008e391af62e7c6de41d9823a006c00e812103b20a0c29085e70bc2176c2e58db104d2093435b8292850736dc0f8c14902f107666db81b9829206e208ec149024201ac04080b3017604740178439041e40147c6910d1b6205ee8b38b68823b052404080d5016e02cc6db808700d600d40dd811d0a3e3d1c0bd8db1037317940bc417b800e004a08ec1b90442114425c811b82e2009c7c241018242021c029838105fe04040408f9d017605240ec836282030bfc1c0805300d6046c0bd810103ce02047ce80b3023a00d2080c381023605ec17f80530242021c03583610202076403f80b7160905ee1c0805305fe0484043806b06c6030406680bb00fe050c09181f1180e2dc208dc38100a60bfc090808700d6046c141817b06c6030406681f11eae2dc20bdc2830702014c090808700d648d4080c2ff02f6148428f92050862076408082b51ee200d46c580950122088465e8754856b001c8f14283870246120eccc0702f70d141a085492109046e029838101020bfc1c085bb00a6481403580b301763e341b1828303ce146c0ec408780d601440d8920f010e02041078891016602e405d8c8f0b7205ec090851b02360bfc7c68035023a18c41c38f99242509d66ff8e371af22e7c6dc417b83620144043820f010202cc907806b02f6065a0eccf99070d05ee02880870362083c09188908233152c113400da13e00340bd41178112023c6ae4113856a15ac7c24087810e01440d88f91036204640878113010e33c408b814902420e9c0f54087822e044c0a48119021e021c0d8827519e243841ff41a585760ac208bc1170a4a06c40ec8f81193e33c402881eb01723ff40ea812d017e09648708119021e021c90781c503b601cc03581cf0a96065c4f183850d4e3b5406c8f47099e3bac71d8ec909660692267c56f1dc23b0c74a83eb099d065e2dd8196822f06c40ec81eb017e33c408c810f00a2483c03585bb022e065e231907b0b26166c1c341178ac607646788051036207ac05c8ffd03aa073c2a58c9f025a02fc12c90e10232021c03589e3070a3b5406c811720363b9c1f281968ac707640d881eb01723e042b189e31dd9158e0d881d9193e01440f580b91ffa07540e7854b0586089c0968119021e021c2b1907b0cc6264a2b1cf8121c2327c7748ec71b763a6476d83e10316036c0468d1c8a4b06c40ec8cf100a207ac05c8ffd21c20464087808705120ffc09083a68a330234044808f1ad10d5617b8354870f44cc83c41d9836201447c882748233021c0d881130232076408d81b100a201ac67881eb023a075405f8bdb2385076608c8113010e06c41c38cf121c207640a483fe83b30464089838719e21a9c0d88f8121c2021c0e281db00e60ffc14491c30b2e11347018df11b12076451e84431bfd07660ec855314b507662d381d887ff45dc8e14387823209d21aac06907de40a2190d07b238509fe084844c823309fc25481b1023207ac06680c9094e0c84090845e864304646788123022509fe08c8cf10226048c089811919e201440d8827f03aa14c426a82591f024384090838f025a021c1b281c503b601cc1aa814f051206946f48387064106960c081a503f6194c32d865f02d23d8c382901920ee3de44a943878d2219440d2856f030237ba1aac11903623e041c78dc90ade373a190cd851bce37ac6f2804905ee0c8213fc1b1023207ac67881130242050c0a483a68233014408c4275810e06c408dc05103aa13248e1411983623e42089c0511ffa02e464780870362044c28785192385044e08c8121022504668dd80511ffa02e464781b1070e0752089c0511ffa02e464780870362146c8e140ef80822e82043c38d1f1e044c0438dfd1f1e3fc475a408780a206c40ea81b104ea3e0427c827f06ca0e04043811302320f84077809106aa36246fd8d5b0236010432c869686ab01440598ffd046a048c69240ef864a09d411a8d2503623e0428c827f02260144907806b1f660d548ea80ef00263daa1aacfb31f0214645c88e5284eb014490781b100d60d5413a81eb21c202fc06691e303aa139c79f4355836233c41c0805103aa139c401427f83620144300827f03d203340ea822d860208b213fc3010362014413a81eb019a0754116c32f075904666fc8ff11d4d044e04383811f1e0d940d88113023246fc0f491bb1f4a33c411a812d1c6613e4032827f07c208b41aa902707fe36748308da087ff191c716427f9b6a3b0c775864707de496208cc08707023e3c1b280510362096408c8db51dce3b5c09989cf03aa190c192832f0d3a46a477083ff0dce369c0f5411984b20e041b281b100a201ac08c8c9f03d643847c080bf017203347fe812d03aa0c941978fb3075a036413f8edd1d1e3afc1f284cf8316482a13fc11707c20194321901b0d3a46a474990611d81065e0328e9720c23b1208cc36509f204640cb822d8c861a7449f419784b2044c0438d8d1c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c28e415f88e60952036c06d02be2a0c4dd826112c629e450082c70b5a123c53f8c0716de03dc3a283130cde126c54f426180da3d5c0af82db140226ec16382951d3a30b4299806d086216dc0af87cd0b46301c6a38b6f02061d74304824d036a1d5c47d415f854609943dc87b3058e09042d48f790e321bf437d867f1dee19d48ef906d04c2097c0c4815e8f730b044db895d058e3dd4667867c890b123c53d426584ca27f2152c9fb092e27d2151c7831ef21bf437d867f1dee19d44f287b90b52090415282a304c2097c0c2815f81c206b438c82a50b521f7c242815e8f733de437e867f125e19f483e88c101ee055c33647af8bf203d2036c06d14f21244538478f8bf20bca036c78f00da29b44d98957058e3de47ba8fa30cfa3d0c38c86fd031212140e380dd0aaa19fc0af406d8f1e1ebc12085a500da1244220904312b11ebe3d7878f0f6747e449747af8f1e26dc4ae82c70cfa3dd451180f702ae0b040b9478f93ee266449e85ad047a410c469849901ee2f044fa478d8aaa466a036c78d00da0b1c2d485bf0dfa19fc152878f14d21e662428ba48f1f16a42df86fb1dee12443ef8a7684a7094c38c478d936612444da4783934a0b1c4f247819bd6345c09a8e2a8eff0704109477d8b463c321e8c3d116dd1dd63ba877d07760edc6b5477d9d3e0efc6b647759ade3aac1de8ea08edb3e14744476781ee2f023b1c49714c51d762d1844b0892042c53283428eaf070406146a592b6125c4aa40c38586030a241c4830d49047629e8c92800b001408e4755800a368a0cbc005032d0e1e002838684ff001413f4121800a04823a7c0051a4d042600281088e830014765473d800a305a39dc0051c4d054600281508e73001462c4737800a31c2398c0050f791ca60028b8c8e4300148a6471b800a2df2382c00518511bc600291b68dcf00147b5469d800a2f6a348c0051ce51976002865c8cb700143b14167800a059a329c0051b150b3e00282ce8c8f001464c4415800a1052321c0051f1918c6002876684930014124460d800a2fba304c005183518060028fb28bff001462345cf800a2d5a067c005019d170e0028efc806b001401a456d800a3bc225ec6df0da9111679683ff838a14821eac31b10f10e9e5e8823a85bb1a942b842b5a38e12f2132d1f11279030e2a680a9045101be2488a7480db27dc24889f880d7034c21240258a7613c2011ca71088a2a0a00bcf190b7d00160378005206a030c13283d5074e005c15a806f1b5a008c81a810d2062370414580250bee01b403589730f8e1dfc3b6880101f2072465b8d810272364a132c3d500de40c4132849b056a370414585f709f20b743e385ab19c2411a1eac3a7002e0ad40378dad004640d4086806d00d617fc6c18cd8874f01bc818826509360ad46e0828b1b5a17dc394872112e61f1c2d6873919c21cda16ec005056a01bc145877c804b0ad403785f700490a0e11e80f72085095607c85c284a7126c3a240c38ada1efa05ac1f3160101c60ef8730804b005c01283a7039d01be81882b504a6095414480710e36094c15a8255051201c403780f7004a005c0e783d480df009400b81cf056a008c1608fb92066043439e806f00d60ad444a85f9016a005c8ba828307fe02ac3a78549233901c612982b504aa0a242fc82dd00e201bc036806b074e030c2bd85870afe160c2d08cb3050e0b1444a8cf90a6a0ffc77d873a87ff01bc036806b07fe2ddc0fb8af087ff04d40978aec8187152c15a85f904a609541d382bf0512030c037806b004633e429a80f5059641ac7c2914287ab01bc035889500da332c66181f31b050e9e15a82bf05ba005c0128b9d1ed9095612982b50bf20b74037806b002e009412a83d5057e17a42a583a687ab01bc0358017004a073c676425580de01b42c3857f0509094e129806d00d609541ff83570e41095612983d50f021e0c14b875d1fb2072412a43d5856a0b042fc82dd0b4217a42a58740850701bc0358d8f03ee32da129c25309361d1415a425384a61bf438891dd22522042129c2b504b20a0c14b8fd9058203dc2fc82dd1ec60f543ba823d04a607243ab8f73100d0f5615a82c10bf2173a141c3ff0c020f54132849b20420a0c39c460187fe0f5439d45ff80de360c6cc456d89221f022b5c895028204dc66581f31999158e1f0834e8aa3152c8fb428380e201b4132907b09360a0a292c23d1f11148616180a90a9a08aa28dc2c30a9640fa267c18303410ffe036806b02a50f56036806b06ad0e9e0ea8cec84bb183412e42b5856a40c2171c1f91a050ad63cc807100da099483d849b056a1ee43eb85f50e1614c43d98d290f5d0ad614190210f650a0e038806f0aa240ba13ac05d219508ce2cc858f0b2a166c293913f175d083e29883310b96177c3c641d99fd615c2090c5a10baa3c7c739411d8b46039c2238d26820313340d884f08017182445940078a3e0764003810103ce002c28d85210242083c61f811c841f04040ec827d0016053a0ecc51f0a42146c005810103ce0d840918c1103b2161c0a7811d809e3f8405980808203002c08081150016047428f81d9010e36dc8df8221046607a400e8081016e03541078dc305c612e4013420f8bba179417941019b6e048404391bf0202002c1108275041e013c6cf8ea5089e3adc22188de84eb) (ReplayFast.packedGroup 6 0x76e2b6859b17b6082c0ed905d03490a5614a85c082670cc460784490216165c32e81cb042101860998831047a16a400b833310da3254437842f1ef2018437e88730dea131452e8870866704cc2d485c10e06182c1998b4310d615547c58f6710d10cce5b790df10e104ce2d4801708e60ccc1eb837b128e27a482185c1058e04cc780437b8666005c23d85a906f617042d486fb1dee3d9c3c187de86f70ccc1eb85a90b820dec37d8ef70eb90f5e11e893a8667005c23985a90666251c64a85c10e061b4c7378a3b14ba452c6084333802e11ec2d483330b821c0c36980211ece452c5d78a2486670b0c2d4815b066608f43a5894c866717041bd833316dd0dee2e086fd098a31d437a83130859005e00b89af002e21d400b88e9002e16a42df87030d3e1bf47b183d70be2031c7a990b3147e03dc0e2919717960c4c1988a3306f6289a1ebc5a90b7e1bf47b18a530be2057e0e490b2802f005c423815f002e22fa0afc01707ae26b42e286fb1dee1c0c30586fd1ec61dec3bc892d0b4a37d42aa84b5031e15c41f1862f02d20b2483f907702be03dc0e28a51134d0f5e860892c85c313246ab401787ae206c1eb85a90b7e1c0c369914b10e60b8430585bd053215542b884071d6e14b4434801710d61484275905e929f42cc0f98ede87af253c1eb88a90b5216fc37e8f63018e237a1ebc94f07ae16a42df86fd1ec6335c4a343d78b7a0b844a785a90b7e1c0c30586fd1ec60a6468b80c7143a01d42aa8eb71a223e2c75c889120063a1c1eb8a289a2f3dbc52ec52d14b92f2603a8d108d4b1034352494f8b7a0a641708b5f115216a42df87030da6452c4a791a3128601d46934295852a1bf2528cc0f0b7a0a64161854b232e461467691bf04450dee03a840d06f5292e29d8eb685c316a42df87030da60b848a58a51179216f414c89c914950b862d485bf0dfa1b2c7e783131e5a071426286df1a2e0b840e4894509322dbc4a34d59a006353e2bb817897932f2451d4d27980e15dc6884d259796300468ec10b02061a723d8d05f0ca60632199c7b10df63bdc37e86df17de0c8c1998a510492444a68bc8e51e5a33860e488a8919312544644abf9526125c55f49018822240266cc5651d71335e2488949018e21ba49dc24112752f262d485bf0dfa3d8c43880c7129917ce2f984c51792332e0e28cc186260b82216c42d08912f6e2b6820b202d273e26489ce8f930afc3e4460d96ae1832223c52d17b503a622380e896af132c5ab41178116045a4c8c5db0bb208aa348c5d50d2112862d98990831306242504b6783062d9a65bd17317892d3e1f08b4e9967060c8f64ca59ea23f72170c0c305c22e5264ccea51d4e0d9c75a4c95992a11cc2378868992b21b423d8a1c9917152427840a7803e029c02e87ce98e343e47e78c69a1ea439a3c6cf790f1a1c0a443c319062e221a62cc59d15d6111c8c44abb826237fa303c35f0a51119e0098f470c0e119a4eac9cb092a275a32dc03106be196a4e8c9d51399271e4e889c693df2acc55d475d93de1d7262ad17501ca3a22623c5d90b3a039c77f4c2b99ba3d5c14b4c29820e19b260dc2c70fbd30665ed91212239305e4b6849912f10f062fc83c0926324d4235893094bb0d748b784c922462f6a4edcddb0272342a2c3c5a90b4e276a119c587046525662cb8a5d0d391ef63de89591541304651e847310e52fbe7ab89c98b6e0d7421888f7180d2706896912a937b26f44e08499139126f624b84951379196e21b898285730ae432d4bdb8b6e3e7a3e1c2c30a96148411580a30f85056e2de815a91e303dc22548ed91da124c47841e58a9a07925d7c4c90b6e10c46a38b6f065604825afc34d16bd2e962648a90973f126c6344b91879a35045474b8d897e2bcc8ba489388f611bc4494b899296125c4a24b7d8656191a5b8c2c31ee52d5e1948bd2963b327c11149b5936a409255ec0350d3a44ca551c10302161cc254fc43913ed29de1958a7695230cdc5e94a8f8bf23c324d9c9b31546126455e4a7d8872049c23140e981d226fa3b9d0850bbe447c25f84bb06fa1dca39ec54b0e790b9e17282e694ef132419e82d694df10c479e4a639aa2004a52ec1030899296e093828681ff03fc7c949fb8702021c81249f78b76460a4fac6430d55278e19e869c8b33166489e84f0939f132c79549b5810e0e5a4d9c495092e2a424ccc3230c8d264e00d80aa8fcb0b043f2495989322aea49fca5f01563a220a9c14f02a604140404905816e02ec253489580b205e2408d1e100690b5e2d1856d0dcd0b5616a82d7019d201e3c38339858608a2084c4330ada042419c844e9003165c39c844a8f9b088c7f682268f83351c1a18b6e832f049c0cb47bf851233723dec497092a2a3a3aec7df14a51b0616980ce888b10dc390415b888a056c360806c89073d5c40e42538cde094a222cf790e06182c37e86df0d961d74036815b0f7a111421d848314fa123c53b44838b4a15548938c751e5a15c421e804b0905111652e844514fa125453747bd857217e47c191f119491ee614b8eb68f67155473a465b859e196a3aec15b1ef226dc37d8ef70e06182c2d28a810aaa1f7c8948571058a12ac3d78a7a8cdf0b143d7415b9446250c0ad8a2685471b2c73c40fd825e03f214acf6321b2301a132cf531285098614b8cdc84ab)) (q (ReplayFast.packedGroup 6 0x7cc74141139e9246348c2888902e609bc0948112929f00740178a8d0e611e3e16591468ed31ebc1628fe50a2d1d3662a876c8b7f0a243c745518ed20a247fb41db8aa200542de81db18560f5a241c54b05821754241455183b615444de45a983fa319a2a8c1db002a0b042fc8f831389120e8fb8df315a60cac19e86470416088a23ccbb116f90a0e2fc8f830be1076e2d485bd138e08f455b8015129e16fc141854b1aa6361c2e086fb0cea2b1c2a88df315a60cc40ed848308f211d424b9110890716a42e086fb1dee120c5028c1b1549120e2e087030c16124c87c81d714e50a0e2d484830506303a241c74d08f211d424145bf938e2adc00a894f11fe152c6c385a90b7e1bec33a8d53158e16f411e85511be62b4c0ed854b002a15446a98df315a60cc482682c104462f3c1714ad3842234748cb41db8aa237cc2d0833106560cf412481db168613845694b439be645bc32348ff8e9a125c24788fe958f1644009821122fe0b145c990591dbd2afe2a5869d0146329a55bca8b129f00544e385a90b821bf437d8f630cea1ebc162894e923f244424a891e938f16a400a85f1158e2d0c55f85c10e06182c55b8969138e15544b68ecf2346255255bc5a9158e00545a185c10e06182c55f85f1175e468c3d98ab6975f1704381860b0d4a33fa5a1cb4311592e3e1988ab496872b1c5a18b83892e22ca5a1c0150b7a30aa55dc2c115752b1e4e08015157f17e42f882c11f052aee2fc8f82956f271c4c44ab58a5a447a559ce4703f23442557c54b045512ae255857094bb06540674a518b6e1a4251cc5bb0b3a118c137801293eb14ec2bb868518b127be29d84f2817b0cf419586ab0d3e138405e80b3017e03047a08ffd19f1070e0e1859c934b013c4d249df812a024411049db934a15da4eac02b005a134a2b6c415097d070e0e1856c93a31e1c11349cd9e662e0a4e2c9cd0932271225ecfbb097a452a4e3d1dd217a452a4d2d1fd1ff921fe0bc887f02e521ce04389c700fd008e4d2802290e321c443949c785be0a02182c30509a5145e55a84910a2d26e626184fe86f7101c1bd487f80b202aa43dc87b028204dc668487b99c604e46e243d590f60f5443f49af871212fa445c88b097502ae0558178935b3adc71481371bc502ae05580b71f0926ae2aa8ac6934b26944d58ac4927724ec56549ab862a0c6455549a5862e0c6454a48759dde21d24cec8a50746228a4cdc9db1d3525668ae8b09056524ee18d8aae9273050471449338b5624e2498cc391f7924b65b782ff0f8121362ec801323c6213248ac53d0d09238e61c8ebc8197434c1b180cb08c108ce1af8232919316dc3948528917f05f40bf85611f861812445c3f7084922266dc8abb1a6921e67a3898300624462222ce71088a00d2065c0cb160904d67188d21026a37c243aca67081e29fa3aac1c30eaa14a2439c879081e21f2438c411081a222a436ce670272374a435ceb51d4a0efc6b84853987a0bba171c2e303e607dc67b42e385c63902427c05d068921361ed83ae846f08dc837484b9a1234dc29f8d2c85d7354417548478c8a18ec1b3863e8dd315543744823866e10823bdceed0ade3b9a3bcc0cd20891d7661c8cd88e971f5c378c431180e16cc5b7837f11ed1a7e34e89f48be70f6419b89588aeb42f42e044739046124c40f437b8d961b7c7e791070879063661287290dcd042640090e2802f14847da905f031a06cc04a805f06021bc40b39086802b042400b8f57002a2742084c1091ef21c0c37d860b1dee15541bd84b4866710648274109802a005c0848f5708e5042600a83330aea271c00a85c50dfa3d8c00b8109020e009c5e581c50be6123c49a9077133917ce4999077133515d62ba8015002e3d5c46488c48aeb0ccc00a80170aea3d5c4ea91f1126115d67ab85c50dfa1b7c36589d5098a2adc6658fce88e726ac23589a687af22248854061957e12641eb4015802a0184474443f812a10b6048822687af12545524061802a16a40308015002e3d5c51f8499146501860308bc0845302540488228808f36dc67d401587ae005c7ab88e307ae10b400a90fd130a16a44a3823d0ece410a00ac3d7002e3d5c21685a9025a170437e86df002a11cc21f85f2802b251c11e85a90b821bec33a903b0dfa3d8c4a38a3b1472410c8598015008d151e2628c7519963cb2239c495149910be2968c18885b0ccc1ebc5a90b821bec77b87030c161554894837b973e15c2199c0171eae2a2a17dc9ef1566245214acdb70455099629d916e82130f645c781092201075e2aa8f8a81bf152483a91d8808f16a42df86fd0dbe17cc24a88de802f005c02380df10a611ec23989b9139a2dbc4e48f670626277c0eb89dc81bf011c06f8874838f060c84b40df802e11cc0238a3f008e16a4218844b00c30a0c2f84047808e018406f884d0922213a06fc04700c2037c87e884b0926213a06fc04700c221442188c070892037c4164061802e11cc23d804700c1037e07b83130ae901864d289a716de1694189833118ea26b2023c061008e151c4364061802e11cc023806111bd011e02385a9052a20c2023c047002e11ec2d48c071ece03dc2e086fd1ec60992023c5a90b821bf47b186cb16de301c18980f71f9e3d4c4a64015808e170437e86df098a2ed463a81c70dea037c17d80151621) (ReplayFast.packedGroup 6 0x2406206890087db39841f68e6893273ff40438f990501170e10585c2930b0b140094741866a0c943a086008563327c87082b0834716842cb85910996068a444d16f006a073430641a38b76190c0d180348e83049c444874103d5253e19e908a8857126c21548898b7622221fcc3f91dcd24fe89a871a923f111c0f3852d06ba168478290a9032e1802067d203019d1c065b784310d9a1c04138491d80be00d2481c9e304ed23fe88a914291db127453a48b98a923dea455c1c911551a0e5458c812192153405481c90d062f1a456c4c50aaa2f52185cba906163d8244ac1c9102922261239180910f177c2f382f2868b21c41a24275821609d42264871821622e2427cae3092e2ab23f2c31912c91d0e2aa87430bdd1f5621990910c8d1f0e2088cf48837261420d43db81aa0f6a32ec20b23d10d164cc865c814b0d1442780a48f7b1c447b1867f0ea11dfe08980148837419c51b40a1883602821bdc5550fbe1ba41bd87108ee70f2c5c843f985d20fe2089c1131ef20c4c37e86cb1f9e137e26f866d839217c2089cb6f0cda044c26a8bc11f6a14840d98ba687a72eb47da411384a6247c08982c51e69044e129891f0cda0b041e981130dfa3de2089c4d50d96044c79643d38b8a155437e86cb1f9e0c4c381860b0dbe10f42b8839b080e3f2c1e947718b1238fa336c7710cda035a3b8c0d7038a169478384c50be11db60198e508ea341fc667907c8e7708748b647358d0e2bdc0b94213832a0ad20e1c1c304263e12362c1d101ad1a0e2038cf48cdb07147d143d5910e0f522f6c031153d170e2688682886710cc8ab42018402083a2a8c52d1369150e1c689fa8a5317e45c644ab848a1cea241c1fd1e110bb60bc80e522b509fe2aa84ab0969035e129827f00c2035c2418f790df63bdc1768aa1155215548328a9885db3de437d8ef70e06182c17687b3096a075c24d8a7b035e117456e42ed892e2b7a0ecc4c503b231d216ecbad0f5909fe1768f790dfa1c0c36586df0c1609fc2f88fcf1e5a012c4e0843b0a5225a48938555093a3b3c16e843c8a533de437e86cb1f9e1b7c26287030c160762141cef30be109fe141827e83b315540ec42ed84fe01844b582ed05070afc14144739f062b0a13fc27f01ae11cc241cf790dfa07241a6875088e722b41298b8284ff018413f434192d60bb624b898684ff240c129827e852b15647c5427f892e24720edcc1f069d044e00581c921f5035e03082530f7a47c44e040bd883e01ec06b40618b7a076c03080bd04fe044c2648bb104220cac2a589df0c863d6c17082c3052a3efc244427f817a044c5c7827f05da23b423d847285db01842de811304fe0a6c5b79185156509fe7ab81128347049c0d140bd80c228b40898f670b7a076c0898f5700c216ec5b78a6f180e351c19590ff020609fc7c282ed0056025405980bf20022d8403f87dd002602f4135827b19d90bb619585bb0b42190c34e89f484ff1754010869e820b041444a411380c245aa055c43104fd01860ed8113058201842648ab50a5a17b47ad85b922fe0d0401380ab1f921a0c79383250b42190c623860081d30b0414482f28157177c2ec8325066216e426482c10b420bb479486e70c8603a462380ab02e50d062dc852d0ee501860898f6700c109de2cb8d1d089901860ed827705a60b44089806106073c9c2e1915e84ef1ebc030c061035e26ca138c431065627dc118c33d06561a7a089c1db06060b04089854b044608ac2418095179e028c569832b0c8e190c2668271200608c2138cd4b020e32dc33641138226076c2de834104e21cd45b78c07067a0cac081869f0bb21b12138c27704e10d0614481070fca01340aa43038226076c2de83030a960afc11582531aa6028c04085508607044c2de8253194909a6162826789361c62109c9930e99070e160893e8227076c2d0811309920b040e1854b044608ac1088f15014636dc109848306562f3c3218231968e1aaa109c5b9151a0d0418182ff21562f3c118852883870b042de81c3042644bc845421383b6044c1348277004e1f542a141c383b6044c1348277004e16f42d087d50a86422c2ec85df04260b042dc84c90b420bbc13382d304da070a2a1c4c90b4243fc8b28a7704261a0a13bc2c10b7213242d08cdd1e4e1ebc13382cb05a609b47e487710bb2070e0e18f1722e6297a134c2c10b7a09a484585df05e616f40ed82692116177c14482c105de09b4171804d1a9d09a608981db0b7213242d0877f004e09a416085b90a86045417985d70eda327402c856906820c0c17f82768edb3d243b642698b42076c0898f49058213241449185137e19240bc85b9193a01642b4834116f20bfc13485288eff3d241608cdd0f5e16fc8a18267137e3f1c0bc805916f11dc62fc85a10bd21b166c391648d0709143b842138b723f2436282130d061dfc0df8b6d08aa47ea089c1db0b7a044c16087c30a96088c11580a3012a2b4c195864309062f3c29d917f22de162c55f914714b51f0e2de81db022623fc138c2c10bf2337479387af04ce0b2c138826d1f9214ec3e1887113de165c551844c90e317642d0833d09ca070a3e1c5a109e216442f447699b0e004a089c5bd022614ec3e141138b7a292c3b480270582076c2de8289084214ec77388710a763954794894f0426044c4f789cf04e6))) (q (q (ReplayFast.packedGroup 6 0x96c309861d07e302c459b8e6483c303446b280b11cca0fc472f83bf03c239847338e1b09660c341828b370c42189432886b5082602bc5958137087b11646e943f183c2398418680bb17f22fec17f83810f2639aa0f0c0d11aca399c18680b11cca078472f83f108370ed41dd832887e302c473283e11c36399c1828b4f0d621abc813861d16420cce068809d1ac9078670d80d11aca02c473283bf03c22d3a194d10f1cc50c3e0688cfb1cc20c1401f80770c2202c4732869516990c360588e651cd20c342568e66861b39a41858e61061a359470d808900d202c473283e3060a02ec5b386ad08260ed41dd83af1cc50c361858e611cd20c347348e6305fa386c0c18069016239941f18305061e396c38b923e861f034405c8ced042e2eea186c0b11cca0f8c18280bb061a104c1da83ae861b386c03480b11cca0f8c18286b10d5a409c6738b66861702c4732856f1cda39ac28682e8860b02c47328e6706e60db472f8e611cd603c4157c56f1cd9071e058856f1cc902c606980d51aca33ec01c80b11cda071c1578077220a0bee1bb83711cbe0bae73580f11cc10abe309861d01aa33ec06982a791a235920e3c0d519f6386c062c1411ccd02c673380d501a6359470d80b11cbe33ec01c837704b6196430940b181aa33ec03180d31aca00e40448e1b17f22fec0628e6107de399c1b8825b0c22184c34a92410d42187472e818302fa05fc7348e071ba6071c0588e3c838f03ac06a80b3038e2e142dd827913821c120e3c0eb0166116c229834f05ea1d3a062c0d519f6034c6b280891c362fe45fd8e670282071c22c8dd3018a0fac7898e62818b0bfc05980c519da03644de891c838f035467d8e1b1cce050403180d31aca022473484af07e2071a09dce1b19f623d409d8b051b290a8e3258b2a85032dac5b485e883fb13140548bc7080e0c2a050d0f71516106c050868305f505de0bb81fd177909061ff8fa2842341fc335904b047e0b0c06181fd054e055c28e41658a4225447da40c98b420b0c054851d02ca2f446ea88b9222a032410a8fb482cb3ed40b285d717820b0c28e80e501261684290896106522e5418782af20e230d20b2c5d717820b0c28e80e5012616842c6858f0b16375c0b2860d0422171c19787210a7505967da8bc105861474072809312c20ca45ca816520e23e120b2cbc105861474072809312c22d5c2e38fb5014205943d885fa81430a0412084eb172a072c0e682c317821474072830d20120b0c054854b01420a3c84685f705d502861408f2717820b0c28e80e512c207340e5824109d62e5482f83f309c616842a582a3066602845c0830717820b0c28e8fb50e6e04540a2845e85472e54161851d1782039482f83f30a763ed414f82f120460abc222429f8baa41c47c34281858602a455742419e4e2d5c16188891782039428e41eb94b203a607487af089903a60748ae503d6190450b40e981d227842d682c5132a2b9c3ef82a30e2107ae07489e1058e24a40f5854b0b4230e42b28c570c7d07ae5728ae7098a03a44f08241187216b416385ef0e221b7c37a843d090e2b62074c0e90bf22b8c0f58a170502265414f82c512520c140ab8b75038a1484427430598520c12074c0e905010c1624a8ac885032b64316844d132a0a041828ae515ce131448443059252152c2d18a8f0aca30e430787ae850303dc9008c071591082629a8ebc83d716ec4ca8be71252082c104824305960c140f58280860b0c140e48ae50c8324a42a585a10baa18fe547844d95b2123c5714305889a1c545f3892904160a24452830504ad11365f3892904161c540fe8ae70486175440786710d9e1b6473c8f7715ca13045398dd715b2124c5564305901e03dc07c8ac90862438c2268903060918b62488ac88c57168427a85d90b39181e3368fd51155160667e8bcd0b0223fc0ea45818e7607422aec50f046a323a289c69d17a508de2898eb4835b24940e488ba80cf181c00f884d0baa00c4019855d00ce15946a182370a1a004c31f86530b01019e00f884d0aba18ac32b80670c0e17540198699002619048a383eb0c5a189c0d6853f117e243a34cc01f006200cc1cd86530d32160631d83690c911576303801f109a00c40198c3d03d2157400980c9019a08d41cd8f470ca63e1c1d786570d32211c31d8561076a01a41f78c85030e32ec2c04607803e21342ed85d70baa00cc3038c3d0aba214c3c146078bb6175c2ea8607046e157417787828c0f16442c486570c0e1cca426c5d51b6e020405d80d51f522132119c02d046611122d8c5b1213529ce2d08abc8f630824105833b082a1ec206fc1c501bd297e21885b301972dbc225832b019623da52dc52b0fad292e2ac8a86946f071406b49fb991601824b0c1cd039600d246cc8d9119d0c7e1b3861f0d1e409c17b82a1063e13e44b049f781c62bac3a749f582f205d407291b893df33844724905920a117a4f1c5f701e90e361c691848a87150c60a487f8a5645fa21ac44b089e10d443f479388a21e4a4e3c5f90aad27162188449062643f46038ae101ee26340e48cee8a03130c28049c188a6116c79949bd88ae1144799421f80ae321c8f2821f1e4121ee6618d7f10f634fc09e8cc890f735fc6588cb48f0321ec3c0456b8ad60b8a4dace87076526ce04280d5097d266603180691a19) (ReplayFast.packedGroup 6 0x2fec73080c508320f3c03f8f210286117a062c09d1cbe399c0228d651c3605ac703817d01da12a402c80010342193c81391af1cd20fdc0628424813b01146b28e1b02d6381c0be80ed000202741e681bf020e04367c78cfa820f398425480590342193c3288615020e38f46e883711ccd041e57983cd17f22fec10b821f1cb60fb46aa409d808a359470d816b1c0e05f404580ed09520164732809d1cc201a41f09096813b000404e922719f502760228d651c3605ac703817d01da12a402c81a10c9e18540b7800117f601cc04e8dd11c7a285481f8f6906fe2d9204ec10d1cc9011607684a9008a397c0838cfb1c360274732810d027701648e4813b0c2e39a432884ce813b054c703816d1c36041c67d80451cbe03b47338059000202740df8e6106e21c220dfc37d18f5027601c8bf917f60ed41e5809d1e421884734865118b9054e70d810719f600e404c80ed0952016400081571b9605d4327864d0bc2185430e91c9013a0d941da888b097d04be7328cfb021b0de473341079c3604bc73280ed008a397c0008e67013212a402c84b9097e17840ba81071cc20db41f0810d00fa374a086c17f1952054c325410780ba0e0422c810d020e01fa097c0ed008a397c00084a900b20e2c0df81ff1ba6041c70d8ca90c9e406c086812e808b011473340af87ea420a022c00103b6374c02281c71c0e03b4254805906ee472430b86511b96386a022c1db1ba602bc7308369008a0ed41df83bd1cca44c47314045808a016400086f3038f01f467d40af9c36076c6e9804501da12a402c80af076a027431086510342060c0e340af9c36024c02280ed095201640008279013a186c310868b0ca206840578183030239a472e840107561cdc2e78e631f5e402a0edc0ed008a078434d862103b6027473083b504f30ef4106c3ab1cc5078607684a900b219446548e1a83b70bdc1b48045095201641a780af1682386a0e3c4591cd1054e34a8bb3069e0044829413b80b200e48e486130c3a027462883b5065103b607680a0821b01740728153021903b602c80ed1cca399c09d81db038e041c43e41c781da39940e38e6683b700041b983791cbe33ec02e8080827739ac1b28e6701da399421d8059000210c409d8e61178a2dbc35c8cfb203a1a3423f81c78966386a09dc37f16dd03b65b780ed000204ec1f98426827704ec1b280ed00022c9c7308e670876398c0e38e6907ee109a0e3c2fd00b229ac70d413b884203b600080ed1cc20fd43e940ed96de399c02c83cd07863594731813b01da06fe0a181fe82770f0c7318e1b1cce10ec0008dd3027639ac08383710d7233ea09dc2fd00b229ac8d48e690d360fdc2538f39032a04be5818e0681db33ec1b882fd07ce416c8e4405980b2386a062c38f1cd502f65a68e6080b304b400080c519f601646e9812f13fe3652058c3bf0d25016602c8d95027a399a02cc0c519f601f4000c0bd1aca034467d80011cd2386c0c180b11cca0f8c18280ed0c9e194430a8d551cb639ac02c918f1ba201dc72f8e3d006e13ac10b81d280b3016405e8d6501a233ec0588e65000239a41f18e1b030603b43288d551cb606fc05b80b9025a04ec121809f041903b60008e691c3602c46598e64817b00047348e1b0162399425883e3060a02f420986b30ca232ca05ec0b11cca0efc72f80b11cca02ec1da83bb1fde398a029c3bf17d62cda000c0b11cca014c72f8001017a33ec8c886110d2a2ecc5a68e6108b2399c0e38dd2817b00040298e5f0162399406880bd1aca386c73084591cce374c25983f10c42194465440018002386c05e8e6108b2399c09b8dd2817b014c72f80d11aca01140588e65077e2d3434b861d0665000609680531cbe01640588e6519f602f473083e111ea03b45b18e6704f21cb472e80011ac902f622c886c80a702c4732805307ca0f841758e6c80a7399c05e805319f6076c0a08e1a80a701642c7859b0166014c0f0846305fe09243218fa883c303446b2805300b2163c2cd830501623994059827901da11644c18e61028636540208ba11cc60c041248fa883b702f402c80b11cca33ec70d81db1ba609e422c8e61203a1944595817d1c0e0aac7d441db8162399470d84b3060a1a240e3ce1b02fe0c140588e650dee000c0e340bd9c3639740f08cfb00a604547338181000235940448059060a02c473280b7016612cc05e812d027a04dc6ca8dd308b22c14730864300d20bd40ed40bd8112425c3d48797017a1c9a0f0c1810002359418280b11cca00e40e38e6680030c140588e6501a233ec70d81811cce071c00082a2838f12cc078c141219e096a02cc305016239941868e6703c233ec20d8d651c3612cc0a0830b1cbe071c078805904b6397430b81811989071e5fc8bfb07ca0f841ef8e6d1cc2398c228845707923f6a02cc41b1aca0c2c72f80591cce078467d8e1b01623994259830d060a2fe45fd80f104b618642b786b51cda39ac2098b15076a320c28240f18616397c70d81e119f60c340588e6501662fe45fd803b007a365471e81c71cda03c473086a31ba6116c22989f681e30c2c72f81e101e23da2151c14100c6060492082a28617399c0f08cfb0836359470d814106160c3a20dce1b03c233ec01c8e67061a0c140588e6504b6184c30e844d1cbe106c04e444d83c233ec7338039060a)) (q (ReplayFast.packedGroup 6 0x21c22382e9045a367c6b88cbd0c463a2a023c5a10082021c223804700c601941c08051013215941498fc480cb01441c08099002a07aa031c5a100a2011c1c0809909da0cc41c58087088e01040318ffd05d201940f58297022a3ea4597850b0ef5019627384ed0b42019204cc029005e065a02cc0591dba36fc0778d7c80cb01447fe82e9010e02e43c38bab0586274411c8e53052e3f12031c381023e122c2c48bab0af6028202cce7f1dd613ec76b4055a3663af2024c9b11c45011e024811f006200bc01480ab010e011c22391c320f60e142b2812d1d7a3adc75a8de31d4a26ac1f284431b3e03947ef8e1080931e1c5d582c31ece45b2023c43901b200c4014802f010e111c0288041008e0e1402485bb024e190c38d8287058a01640968f3104ce015202cc787053600bc3c782e502322eaa024c0410092047c14b404988720124230849b008e0e1406c8031005200bc04384470082159414b812d0156052479880550ef601644d58f7c80b311ac02c91cf1fad016671884431b19015661c85651dca380c71d8eeb011e05fc6244049805e162c8e14047805e01441c880d51ffa047c190404589ee13c419a816301661a72020c5b3041e1f5c05040018002386a01dc2ad228d000601d80b11aca01140008063008d0006000803b1cca12c40208e6307d2060c0478059212d0116000803b1cca12c40208e6307d201146ca836500aa397c02482f9076e104c358868f234a399a02ac0551cc20d9401d80011cca12c40c180451b2a0e04733800f19f501561b2803b000239940c180411cc6016417e8e670ac61a6c3288b2a8077399c01d8e5f0082398c0228d9500020194703809d011e0fa40c1805519f602646a28e6b057a32ac0bc409d8082398c047803b1cbe00041f4818300aa33ec0228d9508860be402c8365070a29ac730406581ba12345e1815d234d00ee7c78cfb1cce018c0208e6300020fa40c1808f00b212bc84b400f807603c2000c0411cc601146ca8e691cce003c1f383eb1cc239b4000806519f600ec12d86111766116407040659cd20104731800f07ce39841ef8e65008a0e140328e5f08b202660228d951cce110c0208e6300b2374c0a780db200602646b240019cce0114000836505f633ec7358b8b08b2007c0a7807e80cb054c0ff400f801e39a40348e6100ca10f2007c00f1cba06040208e63011e1a843258181017902661de8b3a80ab018c1bb8fc100a9003e7338e690082398c0228d950002066c04c83f70bfe396c0078e5f0092110c17c809d19f60554031837700aa184c30a8603063a0ef46b28091247e05f40bf8e071ba6351407582d516c502760228d951cce003c72f84431cd201047318059000202747368b3d0b9e359404983bd16760374703409d801e39a40cd800101320fdc2ff80411cc6396c29f8e5f000239ac1c786631c7a06ac334811116fe03ca007c099021a39a473380411cc6023c0228d9500b2003c1b88e6108b22bec6e9400f808a365401d8e690132399c12d86130c3a0a9c30986350c22198430a80451b2a00ec031819b00020fdc2ff8e5b058a010473180590122173c7368faf227648fc10181ab001e05f407d4099816235947328e69000202442e782ae808301046b2809d1cd2386c1fe8ff31cbe02647328e67018a0ed47988373008a3654221804905ea0c1c18e8e610d1e1ac45a740c58082359473380991cca02747348e1b09660ff47f98e5f06e601146ca844300b244941d582f5161a398204ec0991cca399c02c84ad1c36060c0d0864f0d7a027472f81070275027625680590306068432786bd06e604ea04cc0411fa23592020ce67008a365404c80411c3604bc0588e69013a381c7898e5f088603b46e980fd09522e0204ece1b0162031431b809c818b193c062412f873604bc0228d950082399c02c8001030612bc5a580b103420ed4789864f1cbe409c8d78e61070a0fec212412f9cce398c0228d9519f600ec02c812f1cca0de403b86170d1a04ee25680451b2a0164220847e825f399c67d800107e604bc21380451b2a00ec02c83b5078a0f0c6b28e5f06ee1bca097ccfb000204bc1028f68825f12a473380451b2a00ec02c8e5f06ee110c31e40b1831204bc0c48cfb016201146ca8e650082016437983b50776398c18091251cd204ec70d41898162062400086a91cd506267358ced016200045c940b19cca397c05883731ccd02c67328e5f00b201146ca8e6700232cdc30f863708862c4400880b082a711640a7413b896204ea083c36506020004083815319b639920a9c40706ca0114154812e820f0d9400083c3209a04ba076d21f1a8903863338dd2813b01146ca80dd00b2399c588809c818b05f405ec059033d02767898e5e80ab00fc12d40459cce03b40228d65018a016404e8e5f00aa399470d816b1c0e05f425481a10c9e195435a902706e602f407083ab08260edc73140e187be0832062c059013a015473280451aca386c0b58e0702fa03b425481a10caa1ad41da8e671a022d3c7a38e6080ab027472f80451aca386c0b58e0702fa03b4254805900aa33ec01f81a10c9e185403b83771ccd01560228d6502d6381c0b7805501da000406283f5070a01fc0a18dd3084a03842548bf917f60f141e78e631e4239a424683e9031103160228d6502de0154076800117f2) (q (ReplayFast.packedGroup 6 0x5761478cdc82ab0b042fc812d0b46351c5b79207097e33744ed8b050ee60a5c38685b30fae1d2c81f87dd09d224b2062c5d5099216842a5916f018a2944222824304650546295911e829f0af42ea83a70aae01ba090c06722e1043683f81c501ee0162037ca75021a126c03789b714463d7c5418f7d0aaa2a02086ca230e8a1212037ca2304b2056c54185f700de126c47684bb14f501be12c815b1506288c4ae82c1021a29ec037812113fa0b1c3de8df68243457c2fb859f165e092c250406f80de29b2086c25912ba12a409089fd1bee1c447b1810d213904862548a2304b2056c54185f70b3e25bc3b1411f83de337c681813d026e32e43438ccc823717c44a5814f02363d7c4c6411b823e046c4c3411f829e252c08f85cd131a0484459411f9166152c0a7894b1312154c08f898d05161594622908c829f22cc0a7898721d603244b4414f9296044c4c684d5126a36b40a7895b02a225a43528421062e055419f89751da105564a585f7094105464a585f70b3e22cc2a680a10d6e2dbc0838313058e16b43a1414f9296044c4c685f7126a1c2c4c484bd029e04ec4b4414f873a25fa09dcb55014104be1928c1482433de4381860b0b7213242a585a10ed603244b480610be2075c4ad852d0a861cf43428e52823f26240d785f082373de437e86cb0506028202bc1f300ad046621883448223400c042918507b504361a680a0820f041c5048493140a032446a4107941e25040e489410142435c5084101862e07243fe815e81f7300403040f38df63bdc381860b04fd03c653290da81df227424b888c81cb0b0422784350a52009a070c0ef1086039407080ef81f6040441d85f501de20f43a480f081df040441d80fb040203cc87e80ef106504062d980fb08621c7c0808835081e03c441e8107107e16ac69d849d1071041e2d1852b0b6213242e58f4b0bae17dc19e832b0dce0a42080c0fb16aa43f4419883d082203c2077c40d10690396077883d01ca03ea07ed15f0e8a101c21540418a62010207dc837092220e2070c84301de038441e40f384021c7c2d9843116de1f5c6a3832b09c214ac090883f105e24cc2d58d3b058e126c380882c81e32dbc1898ba90be103be2f88831098a205464880ed857e07143c6854d01ad03ae62587f920e503960728f67106503967bc87030c1620d40eb85f081c3032440a40dda37e3e9411140db88be1b0c286830881b309ac14b40c5a2c213c205ec5a1214d02ce86384fd0abd02ae44a8826813b06b472440998866204204bc5550a9a07f204acbad044d021e548833707b209da03dd00313e901962aa8c5e80b30b0c05481770185015e2d3857509fd0156475804d91ca27bc7d188a8808f01147b48047008a0d940d8804d09f20d742178259133201540498095012e3a2c7568ea71c22472c1f3869b204e3ce44208de304fa3a740c3923e80ab168402684c9008e06c421780450912394c2db835d0c021542026c04719e2323c05f81b10e82013427785e70a963d9c0e7805702a245b2026c04719e2011464780bf03620d940d1805700b635c46898d9f0e1204fc75b4047808e01045cd8061171e1fd2023cb9b00c201140208c390aca34e40fc8e58808b01040238b9b00c2011404a80910eb6152c19c4045808e01540268381066201140a3907b09e2177c8e280a0808b015402683350702011c02085a102c60a5c14d8099008a177c2f391c505de3e5c482404d80aa010402c829b008e2e6c81584f7009a179c0f8805480b3011c7b384f300aa01640a3907b070a02c202cc04709ee3d9c5cd902b0bce01344fa4055808e016403c805509ee13c41c08e150d39015602c8079008e2e6c03080410a96013402a84f30e62165c2c584cb023e286424583ad070a1dd448340558082011c5cd806100ca111c0f580010702159402a4065808e2e6c2a5805900f601e4030804100ca0e2c1c084e5010e200c48f8235013a173c22f88870acd021e023805900f201941c0838b0a962e6c2ef807b00c2010404381bb01562ff40f190d1019e08da055c54b00c207bc04e40878e8207b2032c4f3156a13340324059808e2e6c030804100b2021c27984f7156a40ac26690e1013b1424475408780b21e1c0238b9b00c2010419a8063010e221c475408789e242140808065834607b2031c2c3155d016673d804780a201942768047012a3c74161842c808f01941928331065e018c0238087088e0104300896101560d9403d838b070206d402c80870a2e02740438fc5029214a4050409d813a249c134903680b3327461c808700b2052475e4059987207ac02c8de1221e12e405040ab81560194198838b0163457c05040ab810e01940318325008e258430081b50702111c020809d124e2c5481b409d802a23aa032c087088e02742b28064813b014404a8f1d0586152c216406580c6011c043844700a2010434e85130e7a13bc7b380650bce02847ca805120d20e14026807b010e105c04e81f102a1027604e801505263f140f5409d8e8a0ae425281c280cb168402880470d3a13bc7b3839106b2177c2ec8051006a26f425b80a080c7011c0288ffd01661a7403184ef1ece177c06a84bf0141018e02380511ffa02cc34e873d016e1e1c19889bf00c614a408d4063808201447fe80b3008e0a6c19889bf0c0206cc0d480bb0f0e) (ReplayFast.packedGroup 6 0x167c3a2915f094616048a18405084a2eb461180d30442153a059c5f70582328c147873501e902c608080ef07aa3ec2028c00d01623d7c651828f0bee16cc2e5853714be014428b40b180a23d7c651828f0bee16cc2e586f10a2d014605885f70b66172c160853700a2164c2ab40b18bee16cc2e58ca3051e3d7c37887f70141019e2fb85b319460a3c7af859f00ce02c445b8dd51e2202a443c8a628163328c0338f5f051e17dc2d985cb058202c437889790f8e263c070896d063602cc236811b0e8a07f44d789a5094a2c140ed81c681670c6c7af8ca3051e17dc2d985cb0de21f1c03381f101c202cc10284950f5e046a059cca3051e0e341c7915f1da2103c08d40b181c216cc2e5895f0a6e297c4bc84710406155c60b40678bee16cc2e5852b0e16328c14780e100ce01bc03a80b10166328c14780e11ebe11c423b89770236055460340b399460b0414785f70b3e080c6ea88b4816316cc2e5852b0e1601bc07084a112d60cfc4bb840d08e20c5468f8e871da1019e2fb85b30b9614ac3858ca3051e0b047af859f0166128405880670e8a457c2518581094a109406989e31ef603f42a740678b66172c295870b09420cfc21089750d4a019c5a88ed0816317dc2d985cb0a561c2c05984a1067e328c14780e105822554058807508e20c646ac8d1e816717dc3858ca3051e03842d985cb05823d7c2cf83a71ab202cc3a2915f03fa1294582874d0e1a0f3c3f440b38236028465185f1098a3d7c2fb859f074e3c9c2d985cb0e160a3c0708b6f0862301c400831311ee135c28686c91dee02cc23b892f127a15540d440b38866328c2fb859f1e4e1f54160828f1ab2080c6ea87e9000a07041e38765109601d445540b189422592033c5b30b9614ac38583b5062e1284210833f1da1014616085f700ce155a006c051001a02c427c85f70b66172c29b8b710b26019a058cf5f09f2328c14785f70b66172c29b8a5f058202c40638821102e077c0598825082222bc1018557103e108473e840b151a07b2059cca3051e1d1424d80b31051031e0588f5f09f2328c14785f70b66172c29b8a5f00ea031c46281df023e242c3a2849b0166244208fcf5f19460a3c2fb85b30b9614dc52f82c10406155c47e840d023e108473e813183de03d208fc5f70b66172c651828f1ebe26d408f87ae818f01d47af8ca3051e17dc2d985cb0a6e297c160847101f2080c2ab80c70e8a457c25189b50f5e1cd421280d322da07bc2b540c7884224040df40b19ebe13e4651828f0bee16cc2e5853714be23bc46080b10ce21b4c61940b199460a3c06280f920fe234c29781fd004d00360288fa10a62328c0588f5f06ca0a3c37885f70b3e04c400688cb018e19c4369914b1245031e7af853119460a3c37888cb018e2432006c4c30392345400686d1118a19cc83b8499117a0e9c4614131902e003441340fd84560b7411040b199463d7c14780fd0bee1b8c378838f016103f67af8ca3051e3e84378853100a204c42ac85af01fa0282098cf5f0262272c2ac8f5f0bee167c24c89c31baa2f440b286568263130c68a86cb0dd607242fb8f5f0b56156469480fd0e5e15c40dd84ad096207dc674400d83be08f42d784c30392345436486d10cea1afc32f867304be098c27f850103f6415c0c5855b02620032033cca31ebe019c2c482c1051e21e4009873522710816651828f05c633f46278f9710f5080e6ac864880a301442f841fd8582328c1478f5f22be05cc743915d10f5014627c81f10bee16cc2e58ca3051e03847af85650aa6278c162805103fa077c2638e1f0db604dc12e41fd99460a3c0708f5f0b5617bc07e9199023624dc23b8531125d014674281df03e607dc1d18e571a6e24dc02889a083e33d7c0f789e283c733f462741e1886223da0edc141026e334a0e3ce2f19ca04e46e341c38aee113a0dfcd310aee36ca0ddc3d70b3e25bc3e5903d13b106ae83b810682df3cb42f8415f8b562032080c101020e123c42f4101822204044b9886310ae3d7c42281df02be14c443081bb0e5d057e3eb81108203057c070885f022217d4248885d02de0404430416f8866152419b9101089e1f3c2c9816f0aad0406080811082bf216c249885e8223057c42d81ab02220314381860b03ae2192088c15f10b604444308f67093221720d5cf7910cd057e088886110ce2194079810702be3fa44cb886307363cda0afc86510ce03cc0af885d0e4a1c8c062846f00ca38746fa8409031e124431c415f822243f4430411190ce47c407040f381e63de2080c1010b3e17d45e8854d0b663704161903f1e06153426a8111039218a43b68cfd2232004c7cb915b08c218142b091db030a020a080c5f5018a225408081ab06260c640af41ab8b3e15f41d388188203031440f881b1ebe040440b415f96de2082062c883103a06ac43485f7057e057c2aa80c5051617342b28c451ee503162aa81bf109221a40af80e103561cac38887131ec61b5c8a58881018a065c7db8858837f2124434815f0a9606ac0d48c2310b1031629580c482bf03840d5806f1cf21b443398f5f02be21220ddc1c901c106ae4428f790aaa1c0c37d8ef90c163bdc162827f10fa1ebc43441a9858e445a0d1c20116de05f452f419f9f4e01820cbc4c910fd06260288872830f13443aa417d866209c20bbc14905e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb407e8227038a221c00a899c82433d5c033829681d317f4037815b149621d41cf80e882330b0c0f280911ee61282063cddf1a1e04e475840bf852e3ad2048c0671eae27240488067018e02fc0898b6f06623d5c61c8565052e082205fc119017d047e847822a8233031c04880671855031e06380911eae019c14c8b6f16aa10ec2548365002a1d7461c856508fa1aec34a90ff1d5e46a4754837f1d79012616d8048818f019c00a809116aa43ca05fc09116de0cc45aa80670862053c1a080bf092e161c4eb823d11e2410a05fc9c311e21492048cb6f1eae019c218800d0b66301c47b837f05221742014c02b0052040203ec035049247ca033c4310242055403e8f5700ce2d545b7832301220ec400980c70b761bbc05f8461050a118c200819b1e36129c8af829a817f017c2dd80be818f017c2dd878b017f049c0c9826f1325019e7ab85a3086216ec09080bd00fa019c0aa80c7017d033e2ea81890911031e29c80c191221a1205fc76d1399019e03380918b4616ec03e84311e6602f486681d480cf01f47ab80670242055405e809100662e9c6034091886243342c885a316de02448868c6f14720592048c5910b7602ec63c8489012209b41398466812314f4293406788620d7c1b084490bb20b0c21f843100fa433405e8343221a024465f84310baa3d5c2dd82c30896118409380670325024621885d71e7a15b41178fb480fb3d5c05e81210b7610c42d180c700fa02444ea89910b3901f6063811f16de0c8c2188871180e040c05f81550b76168c01a807d193e3dc414d85d9100e122203ec431023e2dbc05f815500fa1b341bf83810536415203ec0bf02aa04842dd8e45023e2d545b7910f086221c41918c07020600d405f8155024216ec2d1807d038216ec161829b22c6033c0608f44819f0b7c0b18cec80fb17540c9801305be01f2063c11f16de0c8c2188871180e040c090878b08ba04a44ef803503ce031a05fc0bf180d03060b58220817f10c42dd80c1017e02f409086ab13aa047c08c81bd16de033c14384631f9a383c169835b22be129a067c5a3018216ec08f8121086202fc05e86ab13aa04640e08be7037a05546a287c900fa14d45aa80d70351030608f8b550b760b0c21885d90bae08a4225844921fe004c0818d5305a60b440678a0700fa064a05fc11f16aa048421885a30f160d7422e8127017e164422591351472004c0c38f9900f902fe08f84310f16049c09085a3017e47840c640bf823e10c43c5812908ba02fc0608303094d047e60380bd024216ec21885a3023e176435581b71ee206ec2698aeb16dd06de0db81bb823e153405e8431024217642d18c250f8106de05e81550a6615dc67c41a98aca30e40fa411f9a8e047c5b782c3045202f409085bb0862118c7e682ff0802434c1a181a90bae4434111822f197e066c2b641a98e721aaa08fc2c3045202f409085bb0862168c0938b6f00ba047c0c98aeb06861d5c01a4193830e0c0488c418789123e5c009415783820ce205ec0bd1ece16445d880c90baa152c09082c30862168c224832b21fe004c0ab8165147209bc13683611f9a066c21f863108f2081c0e5889882cb12247cc808082af004c21885a317ea055c2448f9900fd055e009859102c9055609084310b462dbc0aa833706560cc40ab85d70b221b1c6c890ff0026059651c826f0e0d055e0aa80bd8a962dbc09082c308621aac05e84e7045205f20aacb6f024216ec0aa85d70b221b1c2e58157015235020abc5bb0862168c0cc90ff06fe28e20aacc0716de10c48f081210b76168c57591d113be191c0e080c321b605542ef85cb07120ecc09084310b4616ec5b791e1180e2bac0ab91d113be191c0e080c321b605542ef85cb06fe118c34381a501ee0c4c8b490ed20fe19c43678c7082ab0b0c2d184310b76301c8e88b6f23c2048457589df02aa191a0abc1210b76168c5b78aeb0d56301c21891e10586040c36381010bbe06dc0aac1c1044504860908b6e829f456457041218b7610c46a38245048e1e7401a82ff08c609ac13d832322f604843b68f9d19d9048612385950586152c21f8230823f400c11541019e1600d2077c65d004d031e2db835d003a061c2b488c881672d645ad85e8816316dc32d40ab83623fb2052c2cf0565019e2bb807100ce19ea038c78713e9019e3c3846522e605d2028cf4f20e500c61638070805f46140e1400d801a3d7c0338051005e278c01883d304a900c62cf8ca3058216cc2fb85cb0a561c2c1478d590e6a02c47858f5f0cb62f643f48031032602ac4c1845f086232bc052814f12de0b3420a836a8157328c14782c10b3e16cc2fb85cb0a561c2c6ac8735016207445ec87e90062055c78582c506c214542b580ab16ea04044b782cf083a457a058c43919fa4054245852117b21442018d14307a21eb2017c5f70b66172c38582c11ebe167c78580b3016200bc00d848b0a0e00c409080c68063006c018802f05823c2c2d9859f0bee172c24585070d2210e488c852b19fa451c8f780c7a02a1112058c5f70b66172c295870b09420b04651828f13c6031c058802722b6450a058c5f70e1616cc2e5852b13c6031c21080b319460a3c1608f0b09420cfc7af8d5901de450404f887b018a0dac1b082cf016103be1609175189e03f2063cca30bee1284160828f1ebe) (ReplayFast.packedGroup 6 0xc44f44057934e251c11e80c5019e28f42de8056819f033c00a8a40819f02842cf80cf147617d451f89a70b5a031450e84c50aaa2f5451488df0a9a2f44466837a819f296c05040c5802a29040208a3b018a1dfc52040c5818a28f4066c9730141031651d89a7228a251a05dd077128d015e8208a3b09f2290429d90b50dfa3d8c12781c513f6130451f855300ad02e60e585c2815b3d8c83f80f70cfe0b044e39175079226143a840a59122461427a4095884a3c8a047c1cd1bae0182046c3c10d8902162ca80cf17bd0026004835481030024816407d801218ba029ccf314a1004e2c891e3215e004a027c00d0a69007e2a580c90ed100765ae83170fc900667d889ea80230af481f4007867617cc07d40039b6e001c06a8eb5003204b400881431c52378c75b84b31ae205fc5a08ca900062c62008c007002238a406a8db71ae2367c112861f203600743338de2803b35c46cf82250c42194475a8eb7180a060c22c8eba803300440038e29017602e46db8d71188230fc7ce88910aee007400f8e491b3e0d8c112861f03e6406c000866703d2378c13d84551b6100460038e2901aa3ad46db8d711d4e01a41f080111f3a461401b8ea510d63264062819d00a5004600380d51d6a38a46db812d1d6e00440a181251bc5004671484b31ae2367c11286210ca2069a003c085010241340278ea51b3e006475d80071d4e3adc17b812d08860da45358e28800f0204319801f010a00441b180071cf50066040804f010a00640a98ea6803318cc8268081009e367c7528e491d6e110c1b4844f12ae0724477902b00dd0046040804f1b6e05c40668081009e367c8268ea5003200746db8d71011a3a9c0088eb500fa0fcc75d8ead077a023c30f8b98811f409c8d78eb6802341347528081009e367c042812d1b6e35c41b380111d6d02361ee80cd1d4a35c41fd840308020fd47568ebd1d763ad443582f9166e186c34583a5197a085415685eb1d39022e6828d2b09f634e2044c21903a501fe51d8d29147901f61fb8a5c805b003c450802d00fa228c4538097105501f6064882a80db17e474482130e99003e44d800f0a4220aa007c87700da003c07b889b00d702a48ba400f838a038400790b900f9003e03581110baa21dc03682bf0bf2003a035c0e1038a229c03588a3098a136203ec06b1146229c0e28c6d0626223c5428b6f112d01b60e8806b9056032444d400f83ca02a48b640098012003c2e085a5001100ee03380a0801f1bf436f800f00762ed43a987ed092200843f0403b807601ac01d85f080d71bf403585a100da17546cb807d151e1fea03ec48f0fd901b633f8da50f2101ae402803b8012023c0468bb71ef1003e047808d00761bf436f800e80773de4004c0090eb200243f78009092200843f1400980da00243d5848f0f49003e2a287b68013167c00480ad0116023c04684a90bea01fc161803b1baa40fc03e821b012a38240b58d9b1c4201ac74884bf06ca04f400781a11a0e193c1c5863717863a3203ec59f0bea00ec6ea80890a3217d403e40898bea12ec044808f012a0b0c01d903f0432358c2fa8117032a022404781f31ace3d6425f8d4d03f2035465640958076167c2fa8dd500fb44d489884b68077023c044808d0baa0d2401d8b3900fa2cfa01dc349222a175405480950076085400980cd075d02561a48fc3011e02345bd8c210e1e0774613407f80da1d1a035c5f507663d64035407da10e0a7a036c00d10261ddc03682c5011e023403e8809176a1b943408da50f2a0b2c3c285ad1bb901f63ac80c90fde124c3ec406d8f5e01b4006848f0fdd01b600687fe80c70084050404985a21b0201aca67092629e2016c497111d0086218844b00420b0c0488f5700c610c413a807f0126019c0168299002a0b6c4d88d0b1d3600d406288a710aa0de4061403585b626c474d8d0b02820122016c0210862112416180911eae018c13a807f012a040c04980670b461f24016843314ca0cac17f85b700da14cc2fe91c705e21084095889e805b019c0108f270862112404a8103012602442d1802d0e9e14840788c9b00c243ca016c5b708620b0c031827502063c9c01a84490122024c12a82651645008621884490206024c161806304ea3d5c048806700421f240168f2700f900b6218844906263d5c13a807f020600b4219832b05fe260c2c785b712b20294299845f09460fdc07440218586008403e82ff1306163c8cf90d10edd030e2d686e880ff01fc0688174812b018c7ab809100ce10c46d585890baa21e40098fab16120b6c3bc918b08c218142b085cf197e06140418cdc81273d5c03384310b66301c00688f70126175416d8f470025024e5b78f57180e019c21885b311ee0bfc08182c300c609d404885a302323c3c080807d0e9e070406180f1032e068a031cf5700ce10c42d1809322ba301c085810302d6018c2d98b6f08c6350417f8119006a1d3c2ef815680c70b0c0338c0702d60484049810b0206018c3948095002a03f408a85d5136230b208ac093180e042c08187290b6e05ac03384310b46355c08a824d036a3d9208ac093021616dc7ab865b049103f680882db0556355a04ac115110e0252031cb6f180e04840b58f5700ce45740498091058603f44e78063039611e207ec56522ba14cc4d680fd022a005447140fd858a)) (q (ReplayFast.packedGroup 6 0xfe0fc80b4807700042cf85a10a6a32242b78565194100262d0859f001214d464f8b25007e16842f285e303620372004c0090002145428f8c890ade3282004c00100122c942878b290ade2c6a004c001001231ac639850f0ade31da004c0010012143c57f8011072a00ec01f400989f200042d085830afe167c291853d06ca010c004856f18ca0a8434b861d166e07e45a280ab17e500262cf8c8d18b60fbc5cb8009025a30dc14b826d04e631340c58b86808700ec02181f917d1010e2b781f917e500ee02f920e8003000401d80b317d900ee000804b008601a4031803f071200ec1b2806f0c2207e403b406f87121a540fc836517ca33545f140698086000401f84f90f75010e021859f0b422c9429a804b0b0a43743c58687160d012e00085a10b3e14f401f8b248087012c27c800100c6010c1b2806915fa2fc45f28bed071200ec5f1806f00ef167c0fb807717ae04b409c8bdd052e09cc5b9406980860d94031804b09f207e45928b0b16260e240348b0f05ee07cc580850f16520fbc1a8902701a20202059c1f9163d010e03180010b42167c00880b3023a00442d085a303f22c2c589806906d22c3c19f83c3079a0ed458b8ae907ce010c3da80d183022be2059cafd17ca0dc45f640638096018c2d0859f1665018e5928c9306ba17942ee85e30022018c059805d02c20a02025c7bb164a000401fc1f917e100ee01f8b0f00962bf2000c03b01a216842f285dd0bc600041c18b2501aa0a048f381f71825035606880010706459a000c0d101aa00041cb40dd8f9a0742000c0d10b42167c2c285350002043c3c540018b42000406e91e701d207dc5bb40dd8b3e168400081d10bca17742f180f1169203f414982ef03ee03745a940fd84e607dc5a940f18b3e1684000853519fa03442f285dd01e20a6c07e8f9705dd03f62c2878a81e3167c2d080010a6a03442c2878b0b42074407e827301e207dc5ff40fd8bca17742cf85e305260bbc06e816101f903c613980f101fb07dc60640f18886168c144803081ab03441b280010b42167c5898b0f164a0bdc29a8b1f09f2035457890a501d316842d1814503c503562d081d10bca168c2f1816106a62bb434d81e3174e3ce4096811f160605ac57a40d185b20044592806319250006000803b185d02ce2d085a306fa2bba01dc05f0b4217942d185e303a21db45ce8347079a047a000c5a10b3e2c1c61f853d0a6a0e0c27c8c31187600ec0fb800080df184434a8cd4807717942ee85e30aba00ec62180b307de04fc5cb406386ee318201fc03f007a2f8a01dc05b241d00762d180a080230074006803b01a20074031801113c9018e00e803b0fae018c06a801d0a5601bc7408a2680c7018c512403b807628842478a1e802317540084063803a018c00688da80c7156427c80d1003a167c03182c30bd2159432b8c45074221341468d5880c700742fa806281ab00ec4a140d18076179c2ef85d901a201bc7b988da81a3034401d88da81a3153401d8a1b01a212642498a6881a3007426a854d0bbe128201dc00d003900d6884811a803b00d401d806f1ef21bf436586df01a205bc2f885a51f9e1d7c4ab801d0a8e181a068c03501a200ee01a803b01aa3de437e8f6301d201840e2824f0af203c42fc82c11f061faa078cf790e06182c37e86df0fd6155467f85410772286a074c0350076032487e88db0bf20b047c1848081ab17c455d89428077018c01d806f006a3de437e8f6301aa028401380f107b20cdc0748277091e30047db810681e301847db82a481d30f6419b82771802071483b89f881ab3d3408d403b806a00ec7bc86fb1dee1c0c30588f904fe23ca01dc03b0efd03468f8806e806b00d453c8491004229c201ac03511d5033e3708713216e2cb201ac03514fe123c53c403592c6033c5008a8911f60344064803481a308fc2b9806e819f231c4dd87af0b5a0b142ea85f912c623ec5b8806f0392455454440cda12a00c204ec1d10139031616082ed1d11002e00580b98356046a047cc071125015e2de87b880a702e42648243056e17542d0808f070d00c63d0803100ae28f446f807f14823de437e8f63019a03142d084c900c2023c4a381c5039641dc4f485d50486014a062c0c51475033646f80c5019228ea062c94700fe47c4520407f80ae28f4066807f014102ee2e48d3480ff01fc51d85f5017628742cf88df17a228fc4568a288177251c4f4823f014201fc51d81c9207a28fa03fc057147a14ac06740578ab2015c51d807f1482237c27c85650176031405080cf806216d48da40c580620a3405089b50cae146a05dc4f90aca015c51d807f1482237c622851b014101f61f1807c80ff00c477c82c500fe090c46f81a50b5228fa03fc8df13d23de437e867f00ae28ec4a3871d0cfa071407b805900c1015e26a84f90176015c03f40bb8b5615648cc8c7e80af156402b8571018a1baa02bc3e3031e00c42d5855904b21e7c03e81690592015c33880bb13721b54062c6cb215a251a05dc1f30175015e2d5855909861b3c3698e768063031450e80cf147a015c520859f01a228ec26180a10bea00c42ac8bd514522f4446f40d1819e28f44d381df01a228a40678a3d018a287414a86ed0dae19e44d385af081a34ec24d855909fe140c2bc834b1fa6098a068c0c911bd00c60678a3d134e) (ReplayFast.packedGroup 6 0x38423d85c50e06182c67f8df50cde00d2003c03f000e00540e2805901ee039202cc67704ad00fe87e8002800f000c030800700060284000801500c2152454785930b1216442ca862b0ee6457a001c015000600fa026c491003100fe00c84910142044c16085f908e5000e001803f02260044026847b011e214407b8524809b013401f8b5f0bf2044c1608f8313b9013608989d30226000c00c90931eba1bf4026848f0cfe041c3cc906c809b013401340039eae013402c803f0b7a14f400189150226232c00082c10a4a03dc0bc80a1151e0f3c8af4059809a1b1202bc48f0031013602681130b7a015c06b8059052e424c448802100220cfc2108c7c80b33d5c02680a080af013402b8bbf0141015e02681130b7a424c29e8056809b01042fc82bf007e3de437e8f6300b2016c7c180f7022601344ee405b8002175402085f9057e05e410e80d680b301042fc805901ee0dbc3d782c50ef21c6424d89ec80b33de437e8f63008200fc089867d133e013651b9056808300042fc82bf0a9a01ac6ea80a904aa029c88a81d5045500fe7bc86fb1dee00fc08d8745093612d42f8403f802211d420880650be1000e6db85bd002a000c14b814922e9006602c805b00320a440208ea3007d0106020801100b200fc0268a4700b621bc0318a4308ee10442f0855900d235645e440698b920fe44c5404d8082004402c805b10de018c5218477007e01346c885b10bbe470444880750175018e01f805b00b20064629405b80b200fc02680191352016c52185f523260ecc6c8849b080e16b469d8a4680b7016401f8f57092a01fa026c0010082004402c8a45007e013403f831900b600644d485ad081a10445158a430bea0e9c4f582c70e86292202dc059148a00fc0208011009a01fc18c8068809b013402cc00d007d006601f800d0032013405040198032013601088e0803300fc2fa80410022013443780750032291c03f84710ab226cc2b28d36809b000401f915314860a3400c8a470b6a01040088411009a3a8c7ab81230bae01fc234815f0ab23ac424d80db1d71013637c803e803300fc00c8a450a561a9c000803f00b201fc00c8a4500820044264852b129216d4437807501f201343428cc701ce313c4df8150809b01340524059807e0064522852b0b6a2e948da8a2c803301044a487a7002200fc02c8a4322a621bc0e48ab100fe2dbc0848313003101660208949002207243e18a48808300fc006804111c20554031404180b6016401f800d0082291404b8a4880b300fc0068041148a01645218a2b081e016c049807f063601a65d48a4880b300fc006805b012601fc4d48041148a25cc02c8a471456156418d80ea80c745ac02c80a080b700fc00688e080b302a42a68d4908320ea2026c5e700f50106020803e8087009c8b4403f808629240268059007e032403081c5008600547bc86fb1dee1c0c30586fd1ec609642d284b50fbe33fc02d9077031e1e8c02fc2c902d201f202dc043129101660218a45007e169402c8f790e06182c37e86df00b6017c0ec896680bf01642f8405b807e169402c804d1ef21bf436f86cb0a8e17c202cc043007e00547bc86ff009a0b0c2d28059148a29244f585550486033a02cc03f0b4a010c0268f790e06182c37e86df0cfe3d8c83b907f038a03dc5228a4900b20764515404d80862382025cf790dfa1b2c0768f2c808700fc089804b008600fc02682c100b600fc02f871d038a067c050405f809a22c2021c04b007e3de437d8ef70e06182c02682c10086016e2fc8f831231010e0138042809b00fc0648061038a016c38e804c80b700fc7bc86fb1dee1c0c30585a50be2259c3d987df0cde046a026c03f0a96013400082c10bf22a3c7c18bb8809b00fc7bc86fb1dee1c0c30580c900c207340e5854b0b4a016c54b8a030fa22a740d787df19fe2a6c162804d0ec1016e01f8f790df63bdc381860b019201840e681cb0a96169424b87e715a2041c0d787df03ae2b3c1628011009b04bc0b3404b807e0b0402585f91f062b52025c04b1416009c566803f0b4a170438186fb0c163bdc01f85a515aa1ecc3ef8cff15320b1420380168097260448b803f1ef219f438e86fd01ee071433f805918d1010e083827f141900fe48d803f00421fd201fc03f15ae032448d403f9236025c56d403b8ece084200ec4d50099002604b823a800300042f285a300e2007401d80010afe16145308001001205240bd401d807600042ee803f071e12fc00e403f800217942d180710002051c61f403b800236dc0008009037200042f285a300f5002600e80090bba12fa004c00112f60e3c61f4001808600ec27c8009000216842f2859f0bc600fc0e8822700962c6c592853d00b6017c1ae8b1280bf0c4c1a5839280b70d942d0876d0b462c3c90491cd23a62c4c58f8b17076a472c81386b1169e2be2025c5e30bca16840e882270eda167c2d181f71812304c29e804b025a078c5a9813f1819012e27c804b17fe4644308869505420d74601404b8b42168c05491d28087010c0d98b9d00b6017c01b908100760024000859f009607dc6048b3517fe2d4c6098b37077e0dd418f879b180604fc2b7850d192d012e0008043210206cc5ce805f006e00ec2cf8b1b15d22c3c2b78b37077e2c94594831f0a1a2c4a021c009007f00fc57e81f717ad))) (q (q (ReplayFast.packedGroup 6 0x1162478493008900461b6801080eb01d4008404b88220042020c5890109004e2c48012807b002c01e80030042010424c8097009500f6064804b004212640204017847e08f400b400b80160064248803c8007000c049408180060272016c003005901fe00188d880f3000c0f54077800606b2039c003138901be001887480db000c4d8406380061fc2030c0030fb5017e00189f280b7000c527405380062a52027c003120d012e0018970808f000c51a404580062a9a021c00312a50106001897c807b000c56540398006244a01bc003124100ce00188ea803b000c3ad40178006268a00ac003119d003e00188ba80170084001892a800f123c08d4003800e0054001800b099203ec0e2801d002e3de437e8f6300ae02e2005c019000600540cf81c5000e002c7bc86fd1ec6003a005c015003a001c2de80270242002a00ec003003a005200bc053004d005600380a08017002c16080070006009c121808f0562348a005c007002a000c00580bd0141003e24780b88017001c0058b890006001c0058061038a1c74021400b800e028487e8002800f000c0058007001e00440008015002e01840e28f790e06182c0d781d714622514029871d13cd005e00a8061038a3de4381860b0be21c74519829514ae014c4f8400f800e000c0008015001601842de8017083e152c1618001087e07340e585bb001e44c427580af09c60c4453e8960802f001c0018001002a002c03085bd0a960b0c000843f039a072c00784eb09c6005c4b08311086e24fa00bcf2300dd003e02384ab008a0a6c34280ff14e5001e003825311d1001e00380031ef21bec77b87030c1616940d787df19fe0b1420387af11ce14b40228398800f002c7bc86fb1dee1c0c30585a50022001c3ef81d70cde2372003c00300c207142f8871d11d2235c55c8019000e1b72005c00b0006032487e85491ef21bf42de80cd0bf20b0403b8f8311ae17c438e80ad01bd002e001801921fa3fa420c8f7f1efa12444d54003801e00cc2d28f790e061bec3058ef70006096401c800b002e0a7400c8037091e1fcc25a8cff0fbe127c02f4037801e124401b4017801600cc007803d0be2005c509403d801600cc01c803d002e03cc083403d81e6046a00bcf790dfa19fc7b1871d00fe28da005c03300723de437d8ef70e06182c37e8f63004e002c13f801680730b0400085f91f06005e0078922800700cc00180170002023200bc0030066005c09d86c4802f003c00b805715bd00de0108ac2802f00647bc86fb1dee1c0c30586fd0dbe169401982c1001e00dc67f85550fbe101c162866501ea005c07785df1542120c3e640379ef21bec77b90c4806716f402a8033001e2532019c0331ef21bf47b18037178200ca01bc0f707fe095a019cf790df63bdc381860b001e294c51787b319fe12d45cf8a4c803f019c02a401d9ece001a007c01d0042003a00ec04d003a003c00f8a93009600c2011c0010141007e2498018803b003c1208f790dfa1b2c0b781c50dbe17c400784c519823f3a007c1130039000601980010a96326c0648077003e01b43d790030c4e22fc0078cdc803f00040648c9b0a9600340118f5b00c224c400f402380023c9c0998c9b006602043c3802280031ebc01c8001001a00cc66e8f2722be0fdc20f80368073000400680330f5e33747938c0b083e105c01bc049052d008e66e87af0066189c45f800f8106476c3a24001804200340208033058217e400080d7067e3564007853d004604d475287350f5d00ce160815d1eae00cc01b80410072008c2df8002807300dc0198f5700820cfc2fc815d025a12a4160853d1c62069c326861d007a45d46bb809b007205dc690403d98c636dc02d8d2103f2393a01bc0330a96326c064807700da1ebc04f80a3006e1de404a403785120592019d15f07823c9c2fc82c100660c4c01b854b19361dc42c985910b2a44c43158ecd06223eb44b0403780661d1424d915f080e0f0420b841f1eae057401e803701ae1db4027832d2219013e1608bcd1e4e17e4031805b01120ae406287ae807b071406b809303922b0201bc09319ea24ea019c5f907821efc8af83651eae04b425482c10152069c327902700f201cc0a587090846326c01b803d009e26bc1a380330eda214c721404f86ca04b4053804f070613e40458e4b00b635ca045d1cb2262393402d8d7480f304b425480a9034e193c813874519ba1efc8af841f07820d942fc808b014a01e40538c9b009e0e0c27c8d19239644d468d408b86ca17e47c78f13135e0df46958d2f239613e40988565011502a666e915f083e17e425480a901563e3c4d78cea815701e467240a98bf20f041b28f57025a0b040a58709193602a46af805b03f2385a054c105135e0d1c3b681f91c31029e7188d210e12108c6bb803d00b6393a03cc12d02b201e40a38b311b5237c471886671eaa069a052c63b18c601e459840938032295487785f909222b145b784bf00fa124c555408f8a960aec12181cb04162c7444c4081858645b203fc10d20ed0006000858080fb00043b9407b80020b9a03bc001165d01c600091d080df0004729406b80023dea034c0011a790196000860880c700042bd405b8002087202cc0010b76430c2ce403f80022a3a01ac0011e4a073c29d81b50e41001e0108f57007e004400a80070be2) (ReplayFast.packedGroup 5 0x10847ab800f0031006e6ef8eb1026e389200cc02d005e0a5c06340159eae00140038261000a004c0078f57002a00b400382db053201b42bb899a802b0014004400f800a002400387891a4a00542ed8005003a006c170800f028a0362007c015000e038c00e801b0b6e178400980051eae05b45828b6303c20ad400c83ab001d007600a85e7002600144a7401b800a001c00a85e70f12038c009869d004900565b78337000e00547ab8b04802b02dc0c880211f35004e0038bef000a02447b38535000a001c7ab8014800b301c00385b31eae07840098005001a10c48f082911f3a122437c80710a6e145467640139eae16cc006800703c22dbc1bf82910df100160028f57040216cc0038431019500167ab85b3000e364429584c90162177c2eb85e1180e3f8c27784f100520012003cb6f0026006c00382010a5617b403390fd0b7610c419e832b09c243548b2869f0056400402c8ea30bc200a200dc007002616ec03384310b96177c2eb85e10b3245e45b791e100523c5c0be40139eae001c0338431005a006c5b78331230a00740038b6f066e006c0098067180e17e45fb81031e4e3504118401d866e0cac198808300de191400f84c900d2007416b401f80de14ec03a8d328037001c218833d17c1004e009810b000e004c19e844e8027301c0818f570026001c033843100360f646928087038a0a6c02080348037019c003801b16de29bc1958027003e1a7a013c5d90bae176c5fb806a803f018c030401b80ce013c24b805a80273d9c003c0670036001c00688e4800f001c26285f1000e15e460380f704a219c436784c516de0c4c26f40078026301c5b7831301ee006426d80068027006c5b785bb0bea46d46e08013135e0662009c067003617d4603810316de16ec02e831301ee10c45aa84dd0026136c39f4013864e0264321806503ce45945ec8f470025006e00f8009180e040c00d8027008a0062013cc070206002400d805700e5006e160806716de29bc8af8af31f0a05d200ac2970101002600480330036457c0058009157200542038027058a030a013c01b0bf21f1200dc0270013008400c84930922002c00d80030012014a00dc0190192124c248802100a5003e210806f01123aaa000c0010036000c03c80771016003a00bc01704a1006e3a280f7058217e4177917522be034c2fc8f59058205cc0ca80011e4e0124167803f0832307400d8f84807f45d48af80d30bf23d6466e800d058205cc6db8297084a05341e78fc3007d0226759848d1c1902163be829881070cc441140118ba600b400881ff1a2624e475b40119d6a174c0168eb7097226b400884591d4d)) (q (ReplayFast.packedGroup 3 0x4c0008407001e457c02580368003000400880050026001c0108f57001e092c5b7807d079a07fc21482c1005a00240bc8d41160a0d5c03d807f0f01003e002800f00420152000c0050002010c002800f16de0c4c60380f700261f0400180071eae0024058801700a201e2000c0111eae003c0098005000e10843e080b1000100467ab8005000e0a5c75a8005001e004c29e400f980e43f45b780051eae003c009800709d613b400a80bf010600445d180c1010900560028013000e101c037915f05320042007cfa7000a3d5c0168013001e001c00a8019053210847d3806f003500660028013002a001c7938d2500de) (q (ReplayFast.packedGroup 1 0x134018800d000200140118002800b013401c400380620014003800b006600f4064823f000640f40e2803a800f002402f40058932011a000c021000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31517 : (runProg 6 (evenMask 217) (s31517,get4 s31517 0) p31517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31517 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4674,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1046 u22 22) u23 23),Z5530,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u71 Z2021 71),Z6420,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7290 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R Z190 u84 84),Z4844,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1389,(R Z5694 u117 117),Z1389,Z1389⟩,⟨(R u46 Z2296 46),(R Z6668 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3596,(R Z7627 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z470,(R Z5261 u22 22),Z470,Z470⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z6813,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨(R u7 Z713 7),(R (R Z5391 u90 90) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1848,Z6206,Z1848,Z1848⟩,⟨(R u121 Z2950 121),Z7039,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4774 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u88 88),(R Z5591 u32 32),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2077 u120 120),Z6472,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,(R Z7428 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z288 78),Z4887,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1461,Z5732,Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6710 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u107 Z526 107),(R Z5296 u22 22),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1736,(R Z6016 u108 108),Z1736,Z1736⟩,⟨Z2659,(R Z6861 u52 52),Z2659,Z2659⟩,Z3990⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5427 u117 117),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1888,Z6264,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7143 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4432 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4795 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R Z5615 u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),(R (R Z6564 u28 28) u52 52),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3427,(R Z7497 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z326 71),(R Z5210 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5772,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,⟨Z3732,(R Z7785 u52 52),Z3732,Z3732⟩⟩,⟨⟨Z564,(R Z5333 u90 90),Z564,Z564⟩,⟨Z1760,Z6092,Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),Z6887,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4194 u22 22)⟩,⟨⟨(R u65 Z856 65),Z5457,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1947 u54 54),(R Z6320 u80 80),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7181,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4482 u109 109)⟩⟩,⟨⟨⟨Z88,Z4820,Z88,Z88⟩,⟨(R Z1364 u28 28),Z5656,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6622 u52 52),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u127 127),Z5841,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2589,(R (R Z6783 u28 28) u80 80),Z2589,Z2589⟩,⟨Z3805,(R Z7835 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5359 u90 90) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u107 Z1808 107),Z6148,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u63 Z2839 63),(R (R Z6944 u52 52) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4268 u90 90)⟩,⟨⟨(R Z943 u23 23),Z5501,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1984 7),Z6368,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4687,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,(R Z5559 u109 109),Z1051,Z1051⟩,⟨(R u56 Z2036 56),Z6430,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3333,Z7337,Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4851 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1426,(R Z5703 u117 117),Z1426,Z1426⟩,⟨(R u46 Z2304 46),(R Z6682 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3613,(R (R Z7648 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z481,(R (R Z5269 u22 22) u109 109),Z481,Z481⟩,⟨(R u65 Z1700 65),(R Z5992 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R Z6825 u108 108),Z2643,Z2643⟩,Z3868⟩,⟨⟨(R u7 Z720 7),(R Z5398 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1856,Z6216,Z1856,Z1856⟩,⟨(R u121 Z2954 121),(R Z7051 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4372 u32 32)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4780 u22 22) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z5598 u32 32),Z1127,Z1127⟩,⟨(R Z2081 u120 120),(R Z6488 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5195 u22 22) u32 32) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1476,(R Z5739 u117 117),Z1476,Z1476⟩,⟨Z2454,Z6718,Z2454,Z2454⟩,⟨Z3670,(R Z7753 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u107 Z538 107),(R Z5305 u22 22),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1744,Z6026,Z1744,Z1744⟩,⟨Z2665,(R Z6865 u108 108),Z2665,Z2665⟩,Z4002⟩,⟨⟨Z811,(R (R Z5435 u32 32) u109 109),Z811,Z811⟩,⟨Z1898,(R Z6280 u108 108),Z1898,Z1898⟩,⟨(R u57 Z3022 57),(R Z7150 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4441 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6576,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3446,(R (R Z7529 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z330 71),(R Z5215 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5781,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u121 Z2535 121),(R Z6749 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7796 u52 52),Z3775,Z3775⟩⟩,⟨⟨Z586,(R (R (R Z5344 u32 32) u90 90) u109 109),Z586,Z586⟩,⟨Z1764,Z6102,Z1764,Z1764⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4206 u22 22)⟩,⟨⟨(R u20 Z879 20),Z5466,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1957,(R Z6332 u80 80),Z1957,Z1957⟩,⟨Z3115,(R Z7197 u80 80),Z3115,Z3115⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4826 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1369,(R Z5664 u109 109),Z1369,Z1369⟩,⟨Z2253,Z6632,Z2253,Z2253⟩,⟨Z3525,(R Z7594 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5954,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2598,(R (R Z6789 u80 80) u108 108),Z2598,Z2598⟩,⟨Z3826,(R Z7845 u108 108),Z3826,Z3826⟩⟩,⟨⟨(R Z651 u109 109),(R Z5366 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1820,(R Z6162 u52 52),Z1820,Z1820⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6976,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4286 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5511 u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6382,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7260,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4714 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1073 u117 117),(R Z5568 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2047 56),Z6440,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3351,(R (R Z7360 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5712,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6690 u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3637,(R Z7674 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z499,(R (R Z5273 u22 22) u117 117),Z499,Z499⟩,⟨Z1706,Z6000,Z1706,Z1706⟩,⟨Z2647,(R (R Z6844 u28 28) u108 108),Z2647,Z2647⟩,Z3882⟩,⟨⟨(R u71 Z742 71),(R (R Z5404 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u108 108),(R Z6228 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2958 121),Z7090,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4786 u32 32) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),(R Z5603 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6542 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3390,(R (R Z7466 u52 52) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R Z5200 u22 22) u90 90) u109 109),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1495,(R Z5761 u109 109),Z1495,Z1495⟩,⟨Z2463,Z6731,Z2463,Z2463⟩,⟨Z3691,(R (R Z7759 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z548,(R Z5317 u90 90),Z548,Z548⟩,⟨Z1752,(R Z6044 u80 80),Z1752,Z1752⟩,⟨Z2706,(R Z6874 u108 108),Z2706,Z2706⟩,(R Z4018 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5441 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6294 u80 80),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z7158,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4448 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4807,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5638 u32 32),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6588 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3472,(R Z7550 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5222 u22 22) u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1584,(R (R Z5819 u109 109) u117 117),Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6755,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3783,(R Z7808 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5348 u32 32) u90 90) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1788,Z6116,Z1788,Z1788⟩,⟨Z2825,Z6896,Z2825,Z2825⟩,(R Z4235 u22 22)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5481 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,(R Z6340 u80 80),Z1969,Z1969⟩,⟨(R Z3121 u108 108),(R Z7211 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4832 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1374,Z5670,Z1374,Z1374⟩,⟨Z2257,Z6644,Z2257,Z2257⟩,⟨Z3568,(R Z7608 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5250 u22 22) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5962,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2608,Z6799,Z2608,Z2608⟩,Z3830⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5371 u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1827,(R Z6176 u80 80),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6999 u28 28) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z969,(R (R Z5517 u32 32) u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z6394 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7270 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4770 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,(R Z5582 u117 117),Z1109,Z1109⟩,⟨Z2067,(R Z6456 u28 28),Z2067,Z2067⟩,⟨Z3359,(R (R Z7409 u52 52) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z247,(R Z4876 u109 109),Z247,Z247⟩,⟨(R Z1445 u84 84),(R Z5726 u109 109),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6700 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3645,(R Z7684 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5288 u22 22) u109 109) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1726,Z6008,Z1726,Z1726⟩,⟨Z2652,Z6856,Z2652,Z2652⟩,(R Z3907 u22 22)⟩,⟨⟨(R u71 Z749 71),Z5419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u108 108),Z6244,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2962 121),(R Z7103 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4422 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4791 u90 90) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1177 u88 88),(R Z5610 u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6552 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3417,(R (R Z7486 u52 52) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1530 126),(R Z5766 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6735,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3715,(R (R Z7765 u28 28) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z555,(R (R Z5323 u90 90) u117 117),Z555,Z555⟩,⟨Z1756,Z6056,Z1756,Z1756⟩,⟨(R Z2716 u84 84),(R Z6883 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4030⟩,⟨⟨(R u65 Z849 65),(R Z5450 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1926 46),(R (R Z6310 u28 28) u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3059 121),(R (R Z7168 u52 52) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4462 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5645 u32 32),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6608,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3503,(R Z7566 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z387,(R Z5233 u22 22),Z387,Z387⟩,⟨Z1600,(R Z5830 u109 109),Z1600,Z1600⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6760 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R (R Z7828 u52 52) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z615,(R (R Z5355 u90 90) u109 109),Z615,Z615⟩,⟨(R u107 Z1793 107),(R Z6130 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6900,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4247 u22 22)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5490 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),Z6352,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7236 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4547⟩⟩,⟨⟨⟨Z182,Z4838,Z182,Z182⟩,⟨Z1379,(R Z5685 u109 109),Z1379,Z1379⟩,⟨Z2261,Z6652,Z2261,Z2261⟩,⟨Z3575,(R Z7616 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z456,(R (R Z5254 u22 22) u117 117),Z456,Z456⟩,⟨(R u1 Z1666 1),(R Z5970 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6804 u52 52),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5377 u90 90),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1836,Z6184,Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R (R Z7032 u52 52) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4317 u32 32)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),(R Z5524 u109 109),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z7276 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z5534 u109 109),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u71 Z2022 71),Z6422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7292 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z191 u84 84),(R Z4845 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1390,Z5696,Z1390,Z1390⟩,⟨(R u46 Z2297 46),Z6672,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3609,(R (R Z7628 u52 52) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z473 78),(R Z5262 u22 22),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),(R Z6814 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3862⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1850,Z6208,Z1850,Z1850⟩,⟨(R u121 Z2951 121),Z7040,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4776 u22 22) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u88 88),(R Z5592 u32 32),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2078,Z6476,Z2078,Z2078⟩,⟨Z3378,(R (R Z7444 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z290 78),Z4892,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5733,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),(R Z6712 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3663,(R (R Z7744 u28 28) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5299 u22 22) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1740,Z6020,Z1740,Z1740⟩,⟨Z2660,Z6862,Z2660,Z2660⟩,Z3993⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u32 32),Z5429,(R (R (R Z782 u8 8) u14 14) u32 32),(R (R (R Z782 u8 8) u14 14) u32 32)⟩,⟨Z1893,Z6268,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7145,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4437 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),(R (R Z5625 u32 32) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z6566 u28 28),Z2151,Z2151⟩,⟨Z3430,(R Z7499 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z327 71),(R Z5211 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5775 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2509 57),(R Z6744 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3752,(R Z7789 u52 52),Z3752,Z3752⟩⟩,⟨⟨Z574,(R (R Z5340 u32 32) u90 90),Z574,Z574⟩,⟨Z1761,(R Z6094 u52 52),Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),Z6888,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4196 u22 22)⟩,⟨⟨Z859,Z5458,Z859,Z859⟩,⟨Z1951,(R Z6324 u80 80),Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7192 u28 28) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1365 u28 28),Z5657,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6624 u52 52),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5240 u22 22) u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1605 u127 127),Z5845,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2590,(R Z6784 u80 80),Z2590,Z2590⟩,⟨Z3806,(R (R Z7838 u52 52) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z625,(R Z5361 u90 90),Z625,Z625⟩,⟨Z1814,Z6152,Z1814,Z1814⟩,⟨(R u63 Z2842 63),Z6953,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4272 u90 90)⟩,⟨⟨Z954,(R Z5504 u117 117),Z954,Z954⟩,⟨(R u7 Z1986 7),Z6370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R (R Z7255 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4695 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,(R Z5560 u109 109),Z1054,Z1054⟩,⟨Z2041,Z6432,Z2041,Z2041⟩,⟨Z3335,(R Z7341 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4852,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,(R Z5709 u109 109),Z1427,Z1427⟩,⟨Z2306,(R Z6684 u52 52),Z2306,Z2306⟩,⟨Z3620,(R (R Z7650 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z484 78),(R Z5270 u22 22),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1701 65),Z5994,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R Z6839 u28 28),Z2644,Z2644⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R (R Z5399 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1857,(R Z6220 u108 108),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4782 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u88 88),(R (R Z5600 u32 32) u109 109),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2082 u120 120),Z6492,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,(R (R Z7457 u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z296,(R (R Z5196 u22 22) u90 90),Z296,Z296⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨(R u46 Z2456 46),Z6723,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z540,(R (R Z5308 u22 22) u117 117),Z540,Z540⟩,⟨Z1746,Z6028,Z1746,Z1746⟩,⟨Z2694,(R Z6867 u52 52),Z2694,Z2694⟩,Z4004⟩,⟨⟨(R u1 Z817 1),(R Z5436 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u109 109),Z6284,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7153,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4443 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4802,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1280 121),(R (R Z5630 u32 32) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6580,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3469,Z7539,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z331 71),(R Z5216 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1580,(R Z5784 u117 117),Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7798,Z3776,Z3776⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5345 u32 32) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4208 u22 22)⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨Z1962,(R (R Z6334 u80 80) u108 108),Z1962,Z1962⟩,⟨(R Z3118 u108 108),(R (R Z7198 u80 80) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4827 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1370,Z5665,Z1370,Z1370⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,⟨Z3563,(R (R Z7595 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5245 u22 22) u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1654 u88 88),Z5956,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2602,(R (R Z6791 u52 52) u80 80),Z2602,Z2602⟩,⟨Z3827,(R Z7848 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u78 Z683 78),(R Z5367 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1822,(R Z6164 u52 52),Z1822,Z1822⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6993 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4288 u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5513 u32 32) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6384,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),(R Z7261 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4715 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u117 117),(R Z5573 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2052 u8 8),(R Z6442 u52 52),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3352,(R (R Z7393 u52 52) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5713 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6694 u52 52) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3641,(R Z7676 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z514,(R Z5275 u22 22),Z514,Z514⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2648,(R (R Z6846 u28 28) u52 52),Z2648,Z2648⟩,Z3883⟩,⟨⟨(R u71 Z745 71),(R (R Z5408 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u108 108),Z6232,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2959 121),(R Z7091 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4787 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R (R Z5604 u32 32) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6544 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R (R Z7472 u52 52) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5201 u22 22) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1496,(R Z5762 u109 109),Z1496,Z1496⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,⟨Z3692,(R Z7760 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z550,(R (R Z5319 u90 90) u109 109),Z550,Z550⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨(R Z2713 u120 120),(R Z6876 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4022⟩,⟨⟨(R u65 Z843 65),Z5444,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6296 u80 80),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7163 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4809 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5639 u32 32) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2228 107),Z6592,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3473,(R Z7553 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z364 71),(R Z5223 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R Z5821 u109 109),Z1585,Z1585⟩,⟨(R Z2556 u117 117),Z6756,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3784,(R Z7821 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5350 u32 32) u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1789 u43 43),Z6118,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2826 56),(R Z6897 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4239 u22 22) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5482 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1971 u110 110),(R (R Z6342 u52 52) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3123 u108 108),(R Z7217 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4526⟩⟩,⟨⟨⟨Z141,(R Z4833 u32 32),Z141,Z141⟩,⟨Z1375,(R Z5680 u109 109),Z1375,Z1375⟩,⟨Z2258,(R Z6646 u52 52),Z2258,Z2258⟩,⟨Z3570,Z7613,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z431 65),(R Z5251 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5964,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2610,Z6800,Z2610,Z2610⟩,Z3833⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5374 u90 90) u109 109),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1829,Z6178,Z1829,Z1829⟩,⟨(R u57 Z2939 57),Z7009,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R Z5519 u32 32),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u71 Z2007 71),Z6398,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7273,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4771 u22 22) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R Z5587 u32 32),Z1112,Z1112⟩,⟨Z2069,Z6460,Z2069,Z2069⟩,⟨Z3372,(R (R Z7413 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4881 u109 109),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5727 u109 109),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,(R Z6702 u52 52),Z2401,Z2401⟩,⟨Z3647,(R (R Z7737 u28 28) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5290 u22 22) u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1729,Z6010,Z1729,Z1729⟩,⟨Z2655,Z6857,Z2655,Z2655⟩,(R Z3982 u22 22)⟩,⟨⟨(R u71 Z751 71),(R Z5423 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4424 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4792 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R Z5611 u32 32),Z1235,Z1235⟩,⟨Z2136,(R (R Z6554 u28 28) u108 108),Z2136,Z2136⟩,⟨Z3422,(R (R Z7488 u52 52) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5206 u22 22) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1535 126),Z5768,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6740,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3725,(R (R Z7766 u28 28) u52 52),Z3725,Z3725⟩⟩,⟨⟨Z557,(R (R Z5327 u32 32) u90 90),Z557,Z557⟩,⟨Z1757,Z6068,Z1757,Z1757⟩,⟨(R (R Z2717 u84 84) u120 120),Z6884,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4042⟩,⟨⟨(R u65 Z851 65),Z5452,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z6312 u28 28) u80 80),Z1928,Z1928⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7169 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4464 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4815,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R (R Z5648 u32 32) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6610,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3509,(R Z7568 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5235 u22 22) u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1601 u127 127),(R (R Z5833 u109 109) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6772,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3792,(R Z7829 u108 108),Z3792,Z3792⟩⟩,⟨⟨Z618,(R Z5356 u90 90),Z618,Z618⟩,⟨(R u107 Z1796 107),(R Z6132 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2831 56),(R Z6915 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4248 u22 22)⟩,⟨⟨Z917,Z5494,Z917,Z917⟩,⟨(R Z1976 u110 110),Z6356,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3199 126),(R Z7248 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4548⟩⟩,⟨⟨⟨Z185,Z4839,Z185,Z185⟩,⟨Z1381,Z5687,Z1381,Z1381⟩,⟨Z2262,Z6656,Z2262,Z2262⟩,⟨Z3579,(R Z7621 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R Z461 u14 14),(R Z5256 u22 22),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u1 Z1668 1),(R Z5972 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,Z3858⟩,⟨⟨Z705,(R (R Z5378 u90 90) u117 117),Z705,Z705⟩,⟨(R Z1844 u52 52),Z6188,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2947 57),(R Z7034 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4319 u32 32)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5525,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z6412 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7281 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4679 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u23 23),Z5535,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2023 71),Z6424,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,(R (R Z7305 u52 52) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z192 u84 84),Z4847,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1391,(R Z5698 u117 117),Z1391,Z1391⟩,⟨(R u46 Z2299 46),Z6678,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3610,(R Z7629 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5264 u22 22) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u65 Z1695 65),Z5984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z6816 u52 52),Z2640,Z2640⟩,Z3864⟩,⟨⟨(R u7 Z716 7),(R (R Z5395 u90 90) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1851,Z6212,Z1851,Z1851⟩,⟨(R u121 Z2952 121),Z7044,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4777 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1125 u88 88),(R Z5593 u32 32),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2079 u120 120),(R Z6480 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,(R (R Z7448 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z291 78),Z4896,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5734 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6713,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3665,(R (R Z7746 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨Z531,(R Z5301 u22 22),Z531,Z531⟩,⟨Z1741,(R Z6022 u52 52),Z1741,Z1741⟩,⟨Z2661,Z6863,Z2661,Z2661⟩,Z3995⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R Z5431 u32 32),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1894,Z6272,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7147,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4439 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),(R (R Z5626 u32 32) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),(R Z6568 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3443,(R Z7508 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z328 71),(R Z5212 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R (R Z7792 u52 52) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z575,(R (R Z5341 u32 32) u90 90),Z575,Z575⟩,⟨Z1762,Z6098,Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),Z6889,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4202 u22 22) u32 32)⟩,⟨⟨Z864,(R Z5460 u117 117),Z864,Z864⟩,⟨Z1954,(R Z6328 u80 80),Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7193 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5659 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6626,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3522,(R Z7592 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5241 u22 22) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,Z5855,Z1633,Z1633⟩,⟨Z2592,(R Z6785 u80 80),Z2592,Z2592⟩,⟨Z3809,(R Z7842 u52 52),Z3809,Z3809⟩⟩,⟨⟨(R u78 Z628 78),(R Z5363 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1818,(R Z6156 u108 108),Z1818,Z1818⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z956,(R Z5509 u32 32),Z956,Z956⟩,⟨(R u7 Z1987 7),Z6374,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),Z7257,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4703,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,(R (R Z5562 u109 109) u117 117),Z1070,Z1070⟩,⟨(R u56 Z2042 56),(R Z6434 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3339,(R Z7357 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4853,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1430,Z5710,Z1430,Z1430⟩,⟨Z2310,Z6686,Z2310,Z2310⟩,⟨Z3633,Z7661,Z3633,Z3633⟩⟩,⟨⟨(R Z490 u90 90),(R Z5271 u22 22),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1703 65),Z5996,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z6841 u28 28),Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u7 Z723 7),(R Z5401 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1860,Z6224,Z1860,Z1860⟩,⟨(R u121 Z2956 121),(R (R Z7080 u52 52) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4784 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R Z5601 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6536 u28 28),Z2083,Z2083⟩,⟨Z3386,(R (R Z7459 u52 52) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5197 u22 22) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1487,Z5745,Z1487,Z1487⟩,⟨Z2459,Z6725,Z2459,Z2459⟩,⟨Z3689,(R (R Z7757 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z546,(R (R Z5314 u32 32) u90 90),Z546,Z546⟩,⟨Z1749,Z6030,Z1749,Z1749⟩,⟨Z2695,(R Z6870 u108 108),Z2695,Z2695⟩,Z4006⟩,⟨⟨(R u1 Z823 1),(R Z5437 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),(R Z6288 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7154 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4444 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1282 u90 90),(R Z5632 u32 32),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),Z6582,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3470,Z7540,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5218 u22 22) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1581,(R Z5817 u109 109),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R Z7799 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5346 u32 32) u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1771,Z6108,Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4221 u22 22) u109 109)⟩,⟨⟨Z909,(R Z5469 u117 117),Z909,Z909⟩,⟨Z1963,(R (R Z6336 u80 80) u108 108),Z1963,Z1963⟩,⟨Z3119,(R (R Z7200 u52 52) u80 80),Z3119,Z3119⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4828 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1372,Z5666,Z1372,Z1372⟩,⟨Z2255,Z6636,Z2255,Z2255⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z427 65),(R Z5247 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1655 u80 80),Z5958,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2605,(R Z6796 u28 28),Z2605,Z2605⟩,⟨Z3828,(R (R Z7851 u52 52) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u78 Z684 78),(R Z5368 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1823,Z6168,Z1823,Z1823⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6995 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4294 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5514 u32 32),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6386 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7263 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4768 u22 22) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R Z5577 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2058,(R Z6444 u52 52),Z2058,Z2058⟩,⟨Z3353,(R Z7398 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1443 u90 90),Z5715,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6696 u52 52) u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3642,(R Z7680 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5285 u22 22) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1723,Z6004,Z1723,Z1723⟩,⟨Z2649,Z6849,Z2649,Z2649⟩,Z3884⟩,⟨⟨(R u71 Z746 71),(R Z5410 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1867,(R Z6236 u80 80),Z1867,Z1867⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4788 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),(R Z5606 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6548 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,(R (R Z7481 u52 52) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5202 u22 22) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1497,(R Z5763 u109 109),Z1497,Z1497⟩,⟨Z2488,(R Z6733 u80 80),Z2488,Z2488⟩,⟨Z3696,(R (R Z7761 u28 28) u52 52),Z3696,Z3696⟩⟩,⟨⟨Z551,(R Z5320 u90 90),Z551,Z551⟩,⟨Z1754,Z6050,Z1754,Z1754⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6879 u52 52) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4024⟩,⟨⟨(R u65 Z845 65),(R Z5446 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z6300 u80 80),Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R Z7165 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4453 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5641 u32 32),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u107 Z2230 107),(R Z6596 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3475,(R (R Z7562 u52 52) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z367 71),(R Z5228 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1590,(R (R Z5824 u109 109) u117 117),Z1590,Z1590⟩,⟨Z2560,Z6757,Z2560,Z2560⟩,⟨Z3786,(R Z7823 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5352 u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1790 u43 43),Z6120,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6898,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5484 u109 109) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1972 u110 110),(R Z6348 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7220,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4834 u32 32) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1376,(R Z5681 u109 109),Z1376,Z1376⟩,⟨Z2259,(R Z6648 u52 52),Z2259,Z2259⟩,⟨Z3572,(R Z7614 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z436,(R Z5252 u22 22),Z436,Z436⟩,⟨Z1659,Z5966,Z1659,Z1659⟩,⟨Z2611,Z6801,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5375 u90 90),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1831,Z6180,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z7010,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u20 Z973 20),Z5521,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2010 71),Z6400,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3302 126),(R Z7274 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4772 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R Z5588 u32 32),Z1119,Z1119⟩,⟨Z2071,Z6464,Z2071,Z2071⟩,⟨Z3373,(R Z7416 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4883,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1447,(R (R Z5728 u109 109) u117 117),Z1447,Z1447⟩,⟨(R u63 Z2404 63),(R Z6704 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,(R (R Z7739 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z522,(R Z5292 u22 22),Z522,Z522⟩,⟨Z1734,Z6012,Z1734,Z1734⟩,⟨Z2656,Z6858,Z2656,Z2656⟩,(R Z3984 u22 22)⟩,⟨⟨Z765,Z5424,Z765,Z765⟩,⟨Z1879,(R Z6256 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R Z7116 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4428 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4793 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),(R Z5612 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2141 46),(R Z6560 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z324 71),(R Z5208 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5769,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6741,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3727,(R (R Z7768 u28 28) u52 52),Z3727,Z3727⟩⟩,⟨⟨Z559,(R Z5328 u90 90),Z559,Z559⟩,⟨Z1758,Z6076,Z1758,Z1758⟩,⟨(R (R Z2718 u84 84) u120 120),Z6885,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4190 u22 22) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z6316 u80 80),Z1931,Z1931⟩,⟨Z3071,(R Z7170 u52 52),Z3071,Z3071⟩,Z4469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1362 u28 28),Z5653,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6616 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5236 u22 22) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1602 u127 127),Z5838,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6779 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,(R Z7832 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R Z620 u14 14),(R Z5357 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u107 Z1799 107),Z6136,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6926,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u20 Z919 20),(R Z5495 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1977,(R Z6362 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R Z7250 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4570⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4842,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1384,(R Z5689 u117 117),Z1384,Z1384⟩,⟨(R Z2263 u43 43),(R Z6660 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3589,(R Z7623 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z462 u14 14),(R Z5258 u22 22),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1672 1),Z5974,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z6810,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R u7 Z707 7),(R Z5380 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1845,(R Z6196 u28 28),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7036 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4322⟩,⟨⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6416,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7285 u52 52),Z3318,Z3318⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1050,(R Z5547 u117 117),Z1050,Z1050⟩,⟨Z2030,Z6428,Z2030,Z2030⟩,⟨Z3328,(R Z7322 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z194,Z4849,Z194,Z194⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨(R u46 Z2300 46),Z6680,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3611,(R Z7632 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u78 Z479 78),(R Z5266 u22 22),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1698 65),(R Z5990 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6823,Z2642,Z2642⟩,Z3866⟩,⟨⟨(R u7 Z719 7),(R Z5397 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,Z6214,Z1854,Z1854⟩,⟨(R u121 Z2953 121),(R Z7049 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4369 u32 32)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4778 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1126 u88 88),(R (R Z5594 u32 32) u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2080 u120 120),Z6484,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z292,(R Z4899 u117 117),Z292,Z292⟩,⟨(R (R Z1472 u30 30) u61 61),Z5736,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6717,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3666,(R (R Z7752 u28 28) u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5303 u22 22) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1743,(R Z6024 u52 52),Z1743,Z1743⟩,⟨Z2663,Z6864,Z2663,Z2663⟩,(R Z3997 u32 32)⟩,⟨⟨(R (R (R Z784 u8 8) u14 14) u32 32),(R Z5433 u32 32),(R (R (R Z784 u8 8) u14 14) u32 32),(R (R (R Z784 u8 8) u14 14) u32 32)⟩,⟨Z1897,Z6276,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z7148 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4440 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4800 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1277 121),(R (R Z5627 u32 32) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨Z3445,(R (R Z7527 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5214 u22 22) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u63 Z1566 63),(R Z5779 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),(R Z6746 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7793 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z580,(R (R Z5342 u32 32) u90 90),Z580,Z580⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨Z873,(R Z5465 u109 109),Z873,Z873⟩,⟨Z1956,(R Z6330 u80 80),Z1956,Z1956⟩,⟨Z3102,(R Z7194 u80 80),Z3102,Z3102⟩,Z4495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6628,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3524,(R (R Z7593 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5242 u22 22) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1639,(R Z5864 u117 117),Z1639,Z1639⟩,⟨Z2596,(R Z6786 u80 80),Z2596,Z2596⟩,⟨Z3823,(R (R Z7844 u52 52) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5365 u90 90) u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1819,Z6160,Z1819,Z1819⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6965,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z958,(R Z5510 u32 32),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6380,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z7258,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4704,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),Z5566,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2044 56),(R Z6436 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3341,(R (R Z7358 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4857,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1439,Z5711,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6688,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3635,(R Z7671 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z493,(R Z5272 u22 22),Z493,Z493⟩,⟨(R u65 Z1704 65),Z5998,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6843 u28 28),Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u7 Z725 7),(R Z5403 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1863,(R Z6226 u52 52),Z1863,Z1863⟩,⟨(R u121 Z2957 121),Z7082,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4785 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5602 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z6538 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R (R Z7464 u80 80) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5198 u22 22) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1490,(R Z5748 u117 117),Z1490,Z1490⟩,⟨Z2461,(R Z6727 u108 108),Z2461,Z2461⟩,⟨Z3690,(R Z7758 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z547,(R Z5315 u90 90),Z547,Z547⟩,⟨Z1750,Z6032,Z1750,Z1750⟩,⟨Z2700,(R Z6872 u52 52),Z2700,Z2700⟩,Z4010⟩,⟨⟨(R u1 Z828 1),(R (R Z5439 u32 32) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6292,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R Z7156 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4446 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4805 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5636 u32 32),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6584,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3471,(R Z7544 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z333 71),(R Z5220 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1582,(R Z5818 u109 109),Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z7801 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5347 u32 32) u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1787 u43 43),(R Z6112 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6895,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4230 u22 22)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5471,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R Z6338 u80 80),Z1966,Z1966⟩,⟨(R Z3120 u108 108),(R Z7201 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4830 u32 32) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1373,(R Z5668 u117 117),Z1373,Z1373⟩,⟨Z2256,(R Z6640 u108 108),Z2256,Z2256⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z428 65),(R Z5248 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5960,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2607,Z6798,Z2607,Z2607⟩,Z3829⟩,⟨⟨(R u78 Z695 78),(R (R Z5369 u90 90) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1825,Z6172,Z1825,Z1825⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6996 u28 28),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R Z4295 u90 90)⟩,⟨⟨(R Z968 u84 84),(R Z5515 u32 32),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6392,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7264,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4769 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5579,Z1108,Z1108⟩,⟨Z2061,Z6448,Z2061,Z2061⟩,⟨Z3355,(R Z7403 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5725 u109 109),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6698 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3644,(R (R Z7683 u52 52) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5286 u22 22) u109 109),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1724,Z6006,Z1724,Z1724⟩,⟨Z2651,(R Z6852 u108 108),Z2651,Z2651⟩,Z3895⟩,⟨⟨(R u71 Z748 71),(R (R Z5413 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u108 108),Z6240,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4421 u32 32)⟩⟩,⟨⟨⟨Z35,(R Z4789 u90 90),Z35,Z35⟩,⟨(R u71 Z1175 71),(R (R Z5609 u32 32) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3415,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5203 u22 22) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1498,(R (R Z5764 u109 109) u117 117),Z1498,Z1498⟩,⟨(R (R Z2501 u108 108) u110 110),Z6734,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3712,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z553,(R Z5321 u90 90),Z553,Z553⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6880 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4026⟩,⟨⟨(R u65 Z847 65),Z5448,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z6304 u80 80),Z1925,Z1925⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7167 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4455 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4813 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5643 u32 32) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z6600,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3501,(R Z7563 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z5231 u22 22) u117 117),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1591,(R Z5826 u109 109),Z1591,Z1591⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3787,(R Z7825 u52 52),Z3787,Z3787⟩⟩,⟨⟨Z599,(R Z5353 u90 90),Z599,Z599⟩,⟨(R Z1791 u43 43),Z6124,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2828 56),(R Z6899 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4246 u22 22)⟩,⟨⟨(R Z915 u90 90),Z5488,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u110 110),Z6350,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3195 126),(R Z7223 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4535⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4836 u32 32),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1378,(R (R Z5683 u109 109) u117 117),Z1378,Z1378⟩,⟨Z2260,Z6650,Z2260,Z2260⟩,⟨Z3574,Z7615,Z3574,Z3574⟩⟩,⟨⟨Z440,(R Z5253 u22 22),Z440,Z440⟩,⟨(R u1 Z1663 1),Z5968,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,(R Z6802 u108 108),Z2612,Z2612⟩,Z3837⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5376 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1833,Z6182,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7014 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z5522,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u71 Z2012 71),Z6404,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),Z7275,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4773 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R (R Z5590 u32 32) u109 109),Z1121,Z1121⟩,⟨Z2074,Z6468,Z2074,Z2074⟩,⟨Z3375,(R Z7422 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z287 78),Z4884,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1458,(R Z5730 u109 109),Z1458,Z1458⟩,⟨(R u63 Z2417 63),Z6708,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3656,(R Z7742 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5294 u22 22) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1735,(R Z6014 u108 108),Z1735,Z1735⟩,⟨Z2658,(R Z6859 u108 108),Z2658,Z2658⟩,(R Z3988 u90 90)⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),Z5425,(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨Z1885,Z6260,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7135 u28 28) u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4429 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4794 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),(R (R Z5613 u32 32) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2147 46),(R (R Z6562 u28 28) u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5209 u22 22) u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1541 126),(R Z5770 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6742,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3729,(R Z7780 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z561,(R Z5330 u90 90),Z561,Z561⟩,⟨Z1759,Z6080,Z1759,Z1759⟩,⟨Z2735,(R Z6886 u80 80),Z2735,Z2735⟩,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5456 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R Z6318 u80 80),Z1937,Z1937⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7172 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4818 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),(R Z5655 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6620,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3515,(R Z7589 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5237 u22 22) u32 32),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1603 u127 127),(R Z5839 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6780 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7833 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R Z621 u14 14),(R Z5358 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u107 Z1805 107),Z6138,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 Z2836 63),(R Z6938 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z5499 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1981 7),(R Z6364 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z7252 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4571⟩⟩,⟨⟨⟨Z189,Z4843,Z189,Z189⟩,⟨Z1387,Z5691,Z1387,Z1387⟩,⟨(R Z2264 u43 43),Z6664,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3591,(R Z7625 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5260 u22 22) u109 109),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6811,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨(R u7 Z710 7),(R (R Z5390 u90 90) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1847,Z6200,Z1847,Z1847⟩,⟨(R u121 Z2949 121),(R Z7038 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4330⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R Z5528 u117 117),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u71 Z2019 71),Z6418,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,(R (R Z7288 u52 52) u108 108),Z3320,Z3320⟩,Z4667⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31517 ok31517)
