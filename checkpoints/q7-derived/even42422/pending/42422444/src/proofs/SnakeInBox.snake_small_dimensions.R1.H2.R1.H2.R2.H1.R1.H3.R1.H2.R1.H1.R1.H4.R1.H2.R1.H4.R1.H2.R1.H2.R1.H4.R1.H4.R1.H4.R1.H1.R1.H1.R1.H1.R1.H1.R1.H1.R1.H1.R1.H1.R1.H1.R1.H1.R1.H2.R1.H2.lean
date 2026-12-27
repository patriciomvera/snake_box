import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34368 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 8781415867995595816972) (lf 155653)) (node (lf 88859811120685952352403462) (lf 136347495350312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 918836587021303866) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 138002265882656) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 11543863340) (lf 972859988789952534) (lf 1663115)) (node (lf 7449468971) (lf 837764094462738476) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 15033172040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 76974941011980) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 136348502523990) (lf 1044936279626416164) (lf 14161207443)) (node (lf 105015911211163) (lf 918839882200645684) (lf 105015911211163) (lf 105015911211163)) (node (lf 761885) (lf 1117015860944044118) (lf 761885) (lf 761885)) (node (lf 3260687) (lf 111059801817120) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 8412553052910864777244) (lf 7969930296323065118788) (lf 1302559)) (node (lf 117111747289283) (lf 105560230330422) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 138001863737412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 909835985507401798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3441021) (lf 675621310113693716) (lf 1597575)) (node (lf 58827831877675) (lf 112157300195368) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 136351925076026) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 1130514568285077542) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7527046280383705464964) (lf 9060401206) (lf 1044936278686892054) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 7822338316140471222316) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 954875278302806092) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956054201) (lf 747678911131074580) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 116558232961156) (lf 1117019160754192486) (lf 972878685722574886) (lf 116558232961156)) (node (lf 69823216672799) (lf 112157300195380) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658228184424395685918) (lf 126458870415456) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 1071946880395362340) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 13690830902) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 1130494775330652172) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293521) (lf 5534689831825006821388) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 85771235688476) (lf 828752501322055700) (lf 10000343173)) (node (lf 26941055131685) (lf 1117018059967332392) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 105561572687936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 1130512369932877872) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 102261695397895) (lf 972867685371379744) (lf 1433735)) (node (lf 3959873587) (lf 94565114232876) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 9150611993433217990732) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975096895) (lf 747680010642702358) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1261056276323024916) (lf 954848888546983964) (lf 909828291610361904) (lf 1261056276323024916)) (node (lf 141300197744825) (lf 8456421428) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 126452293779558) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 972870987127914538) (lf 3457325) (lf 3457325))) (node (node (lf 6644129827) (lf 10469851164) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 1035951066443415606) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 137998775877654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 8781316788803793485836) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 123151745089547) (lf 7305793440084505690132) (lf 1368199)) (node (lf 97318390243469) (lf 94565113954348) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 1026932871938015304) (lf 696403) (lf 696403)) (node (lf 991349) (lf 1130534361105285182) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 126452897726536) (lf 972888576092618784) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 94566456573996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376104019) (lf 9150593983432754987092) (lf 6376104019) (lf 6376104019)) (node (lf 3318163) (lf 792718205939744794) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 1026906483658752028) (lf 999907981276201030) (lf 1286173)) (node (lf 13624713411) (lf 136347898544180) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 137998105640972) (lf 15369789603) (lf 15369789603)) (node (lf 3506487) (lf 118759604944984) (lf 3506487) (lf 3506487))) (node (node (lf 29139809902597) (lf 1116987273641295912) (lf 29139809902597) (lf 29139809902597)) (node (lf 927853687049044106) (lf 1032246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835916005) (lf 1130496975293464602) (lf 136904835916005) (lf 136904835916005)) (node (lf 3228009) (lf 909804095509102604) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 855785093665898508) (lf 286739)) (node (lf 126455515504774) (lf 1008911876090232872) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306155323533) (lf 1026922976333447226) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 1130494776941264932) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 102263909990452) (lf 828753600967917590) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 102266124582956) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1117018059967332424) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 792710509358350348) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 15033171979) (lf 7969885242734605287460) (lf 1220629)) (node (lf 1126004372998013082) (lf 112155286896692) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 125352782102614) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 127552476479520) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 105563585773596) (lf 8191264204709729747014) (lf 6375612447)) (node (lf 117111747289221) (lf 112155286896694) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 138003205914712) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227975) (lf 1044943974328762438) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3359103) (lf 828744804740546580) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 116555346772008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 105561572573248) (lf 7449731143) (lf 7449731143)) (node (lf 16040706222) (lf 1130534359494672422) (lf 16040706222) (lf 16040706222))) (node (node (lf 385035) (lf 126453166161974) (lf 8191327228716233981974) (lf 385035)) (node (lf 11215908654132681310224) (lf 918828889097732140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215052822) (lf 1008918473160179788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 855765302188163092) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691241495) (lf 9060728938) (lf 7969876236634862157862) (lf 3691241495)) (node (lf 106115691405471) (lf 116554004594740) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 136354475212896) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 891803994811842598) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 10469687324) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1008922871206674486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 6124985642184786214924) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 1035913685531148316) (lf 7969732111551181389844) (lf 11074117765)) (node (lf 59926403964941) (lf 868392) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553310987325458780586000) (lf 125357211287616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 12483387450) (lf 1044926379994693664) (lf 1695919)) (node (lf 29140480991253) (lf 8412724198492798189612) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 1117004865827848268) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884563509310) (lf 855766401699790870) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 774704901304713244) (lf 8781623053369664536624) (lf 1269787)) (node (lf 1153027620231119024) (lf 1117015860944044084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958062288) (lf 1032298) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260721) (lf 855780695350951984) (lf 3260721) (lf 3260721))) (node (node (lf 15235063971) (lf 94561490010152) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 123153758814262) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 1130500273559961622) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 6051225687487578062860) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79174032212100) (lf 1138728) (lf 7969885233938512265236) (lf 79174032212100)) (node (lf 792728653582860428) (lf 837764092583657516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1008922871206674504) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 1130531063107223622) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 13691314252) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 2031801) (lf 4832280628) (lf 2031801) (lf 2031801)) (node (lf 6376022091) (lf 1026937271729553492) (lf 6376022091) (lf 6376022091)) (node (lf 3514795) (lf 891797397742075930) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069845) (lf 837755296490635292) (lf 972888582535184458) (lf 51129237069845)) (node (lf 14161600707) (lf 102260353220662) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 134700241846294) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 882809989696618558) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565667) (lf 112155286732840) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 864793388808405050) (lf 113263322349706) (lf 113263322349706)) (node (lf 16644907238) (lf 1130512368456482842) (lf 16644907238) (lf 16644907238)) (node (lf 3441003) (lf 8560027917512914272268) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1044936278015803404) (lf 1106053)) (node (lf 57727649128487) (lf 5771952168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963875027697804) (lf 1008908579568877626) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 1130517866685792292) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 9328836660) (lf 7305703369191469744150) (lf 112710479126669)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 136347495776328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988130267224) (lf 909804099670196236) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704491029) (lf 15301640199) (lf 8191327236412815376420) (lf 5704491029)) (node (lf 69823350956091) (lf 125351037042740) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338135) (lf 868438) (lf 6510338135) (lf 6510338135)) (node (lf 3195163) (lf 101166076723236) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1008892084880998428) (lf 8560262136579375169606) (lf 4228112407)) (node (lf 954875284410613892) (lf 7114129462) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 138004682309742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 1044946173352017994) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 3473791) (lf 6051225691885624573972) (lf 1089541)) (node (lf 102815948431523) (lf 136347495612456) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 8486421113790339317824) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 1130512369530224682) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 9329000502) (lf 972862187813208090) (lf 1187975)) (node (lf 105564995961004) (lf 954857684774584364) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882133) (lf 112158642454604) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 936830095480979476) (lf 893021) (lf 893021))) (node (node (lf 86871553228934) (lf 16643981323) (lf 828759099868315690) (lf 86871553228934)) (node (lf 105565935485086) (lf 116555346772020) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 1035953267077333092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 1044926382142717990) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 116556688949302) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143526567) (lf 137998641659924) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7010429357724455305228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 85770362912779) (lf 7969741118750436147220) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 837764092583641132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 12885770304) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 138003608961118) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 972874282441244704) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1008900882987483180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967257) (lf 1117004866230616140) (lf 8120967257) (lf 8120967257)) (node (lf 141303889002688) (lf 936831194992607254) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 1071961177267748926) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1117018059967332404) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 137999045009434) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 972874285662797872) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 918828887084204072) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 125352782102582) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1130514567211335702) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 918828891043889196) (lf 7969930269934786052116) (lf 1138699)) (node (lf 1062946280693858444) (lf 94563771793452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995625029) (lf 1117009263874179144) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 14228185172) (lf 7305703376888051138596) (lf 3422740499)) (node (lf 34638576115755) (lf 123151745204276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154291384394) (lf 116556689129556) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195149) (lf 999883788799164442) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 85767678771228) (lf 1044949475108126800) (lf 10478164982626875817996)) (node (lf 8338874188302428700867) (lf 102261695397942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678058756990325784612) (lf 137999716253732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 972881982244192318) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 125351036878888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 105565599039546) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 1130531060154433562) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162479) (lf 7010528436916257636364) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8191264172823892541452) (lf 1597573)) (node (lf 1333122667527872548) (lf 8456306728) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5436465227) (lf 126456320278586) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 1130500274633703462) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 9060286518) (lf 909828289865531414) (lf 112711552835717)) (node (lf 16040452263) (lf 1008900880974020652) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 136347898544200) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 675621317093015572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 126453166194790) (lf 882806693175001126) (lf 117108525670547)) (node (lf 34638576148527) (lf 8456306740) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1032278) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 936838891574001700) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 112160655638556) (lf 8191327257303536304202) (lf 12819095707)) (node (lf 1630279) (lf 1008918473160097846) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1130485979237498892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 999917873659625560) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 8559982885914686996500) (lf 2483200005)) (node (lf 837765199746654346) (lf 15033172008) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 918839885556187200) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 136348770959414) (lf 8781650062872800903194) (lf 1302667)) (node (lf 105564995944592) (lf 116559775957036) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288983) (lf 9150593979034708475980) (lf 6510288983) (lf 6510288983)) (node (lf 2105589) (lf 1071938084302340116) (lf 2105589) (lf 2105589))) (node (node (lf 2214780949) (lf 774704900767809564) (lf 1044936280029069354) (lf 2214780949)) (node (lf 175926223028272) (lf 125351037157428) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 136354743648356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 855777396816068650) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 1026906485403975708) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 704566) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 1130507970007253012) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7674512144379207122956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 9060139048) (lf 891813891221798932) (lf 319495)) (node (lf 130304007577771) (lf 954857684640104492) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751184) (lf 1116998269160849472) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 9060401224) (lf 114361557975072) (lf 5436219409)) (node (lf 65425170161687) (lf 1026915281496997932) (lf 65425170161687) (lf 65425170161687)) (node (lf 15034163412) (lf 1117009263874195540) (lf 15034163412) (lf 15034163412)) (node (lf 3227907) (lf 1071939183813967894) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 85765531271196) (lf 999906881764573252) (lf 711654513434574986)) (node (lf 5570617411) (lf 136347495776308) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 138000118751274) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 107764488667204) (lf 3522869) (lf 3522869))) (node (node (lf 29139809902627) (lf 1026915279751708712) (lf 29139809902627) (lf 29139809902627)) (node (lf 7181295691) (lf 868406) (lf 7181295691) (lf 7181295691)) (node (lf 57731139051561) (lf 1130534358420930582) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457381) (lf 738667307118886924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 614411) (lf 1008900880973791243) (lf 8560289130689348747284) (lf 614411)) (node (lf 4228259887) (lf 11543167020) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 704584) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 1130534363252768862) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 126453166162006) (lf 891813892295540772) (lf 12013707411)) (node (lf 1414164371814629402) (lf 136347495350324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297153620230170) (lf 1026943867054456918) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326221) (lf 96766150443040) (lf 3326221) (lf 3326221))) (node (node (lf 10537353364) (lf 10469425180) (lf 1071984267011932264) (lf 10537353364)) (node (lf 55531042054213) (lf 105557948629046) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 138000521560112) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 936856483760046148) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 102258474139688) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 12482838586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475786) (lf 138000118136864) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3309935) (lf 7674611223571009454092) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 828759097855049740) (lf 286725)) (node (lf 95668720124038) (lf 8456159272) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713566560397) (lf 954865381355978810) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 138002668584992) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 94566456066059) (lf 828752501456273430) (lf 1155085)) (node (lf 4228243495) (lf 8264979109117012951084) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 1117015860944044104) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 738667313829806092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 9060728918) (lf 1071957877390688292) (lf 12013756563)) (node (lf 102816351084699) (lf 105558888153140) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 123153758814294) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 114358336749600) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 837755299711893532) (lf 8560226106682844512324) (lf 2214846491)) (node (lf 125907840311491) (lf 12885426230) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 138001997955142) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 936857583271673926) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3473789) (lf 6051207677487115059220) (lf 1204363)) (node (lf 58827831894059) (lf 13690830888) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 12483280954) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 1130517866820010022) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046286980976582794) (lf 9328836662) (lf 7969885235038023893014) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 918828887755554860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 116561923440716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 765693309640589332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 868363) (lf 999900283486847014) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 13690830900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212558) (lf 1035951068054077536) (lf 15034212558) (lf 15034212558)) (node (lf 3277089) (lf 792724803009511462) (lf 3277089) (lf 3277089))) (node (node (lf 999903581552459926) (lf 9150539909450900865052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 1117004865827602486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 1130496974353940492) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 5682263784414951669772) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 7231862348601457147924) (lf 11074084997)) (node (lf 26941055131661) (lf 125352782102568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8486511185782886891584) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 1130514568956166192) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 102263641948218) (lf 1044925280483049504) (lf 1695879)) (node (lf 12550824099) (lf 11543429164) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1026932873683042380) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 765694409152217110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 153937533648916) (lf 1008892084880736284) (lf 972878686393663536) (lf 153937533648916)) (node (lf 141300197744817) (lf 1026943867054456884) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 136354877866086) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 999892584892186666) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 85770363551772) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 123152416636982) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 1130493676490096662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 6272568601973985820684) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 7674728321559367811092) (lf 1630343)) (node (lf 130304007577765) (lf 11543150636) (lf 130304007577765) (lf 130304007577765)) (node (lf 712787) (lf 13690830920) (lf 712787) (lf 712787)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565))) (node (node (lf 14026940553) (lf 1105992) (lf 999910174259494944) (lf 14026940553)) (node (lf 1573049) (lf 136350985551916) (lf 1573049) (lf 1573049)) (node (lf 6376104011) (lf 1008922873220038740) (lf 6376104011) (lf 6376104011)) (node (lf 3350935) (lf 101165405634586) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1035913683047710748) (lf 1044943977549987910) (lf 18143888236565)) (node (lf 14161584323) (lf 864793387331960886) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 81372988219412) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 122058139828318) (lf 3522871) (lf 3522871))) (node (node (lf 55528894308389) (lf 94566456066088) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 136347898544182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093924) (lf 1130500273828397082) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309929) (lf 972854491231813644) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 882806691430170636) (lf 548883)) (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 102261695627322) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 1130496975964553252) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 9060286516) (lf 7305658333195195957270) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 15435874376) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 101164466110476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3556941843) (lf 1117015860944044039) (lf 8560181053094384680996) (lf 3556941843)) (node (lf 1126002723126591642) (lf 116553870278708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 126450951569494) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 747687707224096804) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 864776898818342940) (lf 7969930297422576746566) (lf 2080595991)) (node (lf 125907840311429) (lf 116553870278710) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 134705073684574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 1071965572093034566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7674521155976508391444) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 14227767336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 7822338327135587500096) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 1130500274902138922) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 7113981959) (lf 8560289131788860375062) (lf 385055)) (node (lf 106114751783085) (lf 112161729380396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1026932871938097228) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 882786899952435220) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838921751) (lf 8456585227) (lf 7969885243834116915238) (lf 5838921751)) (node (lf 105565935583406) (lf 1008922871206674484) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269275294) (lf 15033417824) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 936839991085629478) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 1116978477548617756) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173379) (lf 116555346772022) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 1130534357749841932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 6272559594774731063308) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 85769020735495) (lf 8560027921910960783380) (lf 13221601413)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1026926276613275712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 1116994971498381370) (lf 882802288551657504) (lf 7600842271574581133446)) (node (lf 1387172460461703204) (lf 1008900881645305900) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120901717) (lf 112158642618444) (lf 8120901717) (lf 8120901717)) (node (lf 17249018081) (lf 882787999464062998) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 7084324429206577840156) (lf 909831590682116158) (lf 3959660571)) (node (lf 140750441922744) (lf 123153758814260) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668568) (lf 136347898544234) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309873) (lf 882802293115224112) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 94561624227880) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 1035953265466703926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498697) (lf 138001058545686) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 6272586616372495335436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9195012228) (lf 136348502523944) (lf 8560181044298291658772) (lf 9195012228)) (node (lf 1062946280693907620) (lf 864785690750533676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1035944469373550664) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 13690830859) (lf 828755800930730020) (lf 1812111379)) (node (lf 16644571321) (lf 112155286749236) (lf 16644571321) (lf 16644571321)) (node (lf 6376022043) (lf 126458065109076) (lf 6376022043) (lf 6376022043)) (node (lf 3547567) (lf 909811796251590682) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 864776894657511452) (lf 1044946176573243466) (lf 18143888187405)) (node (lf 15235342531) (lf 1008908577555300406) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 137998776729622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 891817188951375934) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565637) (lf 116553870114856) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8265006138411358617658) (lf 1679437) (lf 1679437)) (node (lf 16644907236) (lf 1130514567479771162) (lf 16644907236) (lf 16644907236)) (node (lf 3457387) (lf 828753600296828940) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7453340366678639755276) (lf 1138821)) (node (lf 57727649128485) (lf 125351037042728) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062962225558880396) (lf 125356808634426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 425995) (lf 7674638250666331865110) (lf 112711552868493)) (node (lf 12819226795) (lf 864785694911365164) (lf 12819226795) (lf 12819226795)) (node (lf 1098995421161226388) (lf 8456585288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956300009) (lf 972854494453497868) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704687637) (lf 15301640203) (lf 8781695104366632828964) (lf 5704687637)) (node (lf 35738356211743) (lf 7114129460) (lf 35738356211743) (lf 35738356211743)) (node (lf 8523620447) (lf 136347495776342) (lf 8523620447) (lf 8523620447)) (node (lf 3277083) (lf 882795696045457444) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 10469572636) (lf 8781650087062056714310) (lf 6375596055)) (node (lf 1026932878448541828) (lf 589878) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 666609718516678668) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 972891877848842320) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 6125012668180596998164) (lf 1409392645)) (node (lf 102816082649251) (lf 8456421416) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 918839884214009920) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 1130514568553513002) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1105974) (lf 828752501724708890) (lf 1302673)) (node (lf 97318457409680) (lf 8412670155297269645356) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401685) (lf 8486511192379956658252) (lf 5973401685) (lf 5973401685)) (node (lf 208914994790492) (lf 972858892500008980) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 86871553228934) (lf 16644137080) (lf 8560081977201117233194) (lf 86871553228934)) (node (lf 105015844126878) (lf 14227767348) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 15301689444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 1071947979906990118) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 1008892086894460956) (lf 2617548835) (lf 2617548835)) (node (lf 126457663250566) (lf 123151745466422) (lf 126457663250566) (lf 126457663250566)) (node (lf 127008828350631) (lf 1130493676355878932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 7231790286609372577804) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 94560953106439) (lf 7969786154746709934100) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 864785690750517292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 105561572851776) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 134705745166440) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 105561572507659) (lf 1044931877552914464) (lf 5435957261)) (node (lf 34638307680279) (lf 1026915280154820652) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 1008922871206690900) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 972859992011636758) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 8412490002516081475612) (lf 891820490707484740) (lf 102815008792731)) (node (lf 4765294659) (lf 125352782102580) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 16845283360) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 999895883427070000) (lf 3424565) (lf 3424565))) (node (node (lf 15235113123) (lf 954857684640038952) (lf 15235113123) (lf 15235113123)) (node (lf 5302231115) (lf 126450951569462) (lf 5302231115) (lf 5302231115)) (node (lf 57731273269289) (lf 1130517865746268182) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375461) (lf 7969687071156861091852) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 918828887084204043) (lf 8560226080294565445652) (lf 106507)) (node (lf 1433647) (lf 1008900880973873196) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 116556688949320) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 1130525566220091472) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 14227767307) (lf 8560081973902582349860) (lf 5570224147)) (node (lf 34638576115739) (lf 125351036895284) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154291384346) (lf 136353669906516) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3244301) (lf 1044919785072951322) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 1026906483658768412) (lf 999917876880851032) (lf 10478164980977407000588)) (node (lf 1613893) (lf 12482723894) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 134701315588134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 1044939576282251326) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 426024) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9150449853951027707962) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801067) (lf 1130534358689366042) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211631) (lf 7231889365801174908940) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8560199054298754662412) (lf 1138823)) (node (lf 1400875) (lf 954875276826345512) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1035930177333149754) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 138001058676774) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552966797) (lf 112155286749195) (lf 936849887629803542) (lf 112711552966797)) (node (lf 16040583343) (lf 94565114118188) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 954875276960628812) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 693635715602530324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 15436144742) (lf 891813892429758502) (lf 117108525670533)) (node (lf 69823216705591) (lf 954875276826345524) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 136347898544214) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 972867688593031204) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 954848888681562140) (lf 8560262142076933308496) (lf 14966579355)) (node (lf 47833655337027) (lf 1026932871938015286) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 1130488178260787212) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 1044953869933412440) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 738671705165398036) (lf 4630683653)) (node (lf 837764100167843978) (lf 1117015860944044072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 116561118134336) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 138001058758704) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 918836587893719098) (lf 747687700647411744) (lf 1433739)) (node (lf 1466419) (lf 954857687458938924) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1008918475173527628) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105581) (lf 693636815114158102) (lf 2105581) (lf 2105581))) (node (node (lf 5972877333) (lf 85765396955164) (lf 855785096081817648) (lf 5972877333)) (node (lf 175926223028256) (lf 7114244148) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 15301853284) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 891806193835098154) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 1035913683316555804) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 136347495612470) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 1130525562193559572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 7969660049559096819724) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 9060286504) (lf 936849887495585812) (lf 581639)) (node (lf 95119232770189) (lf 94563771777068) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734800) (lf 954875276826345544) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 1130517868430622782) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 123154362794056) (lf 118759604551712) (lf 9731940489)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776148) (lf 116556688965716) (lf 16644776148) (lf 16644776148)) (node (lf 3260675) (lf 84671522406426) (lf 3260675) (lf 3260675))) (node (node (lf 837756402579759242) (lf 85766739230748) (lf 1044942878038360132) (lf 837756402579759242)) (node (lf 6644359235) (lf 8456585268) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 138000521404464) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 108864000294982) (lf 3359031) (lf 3359031))) (node (node (lf 29140078338083) (lf 1035922479140667432) (lf 29140078338083) (lf 29140078338083)) (node (lf 7181262915) (lf 136347495776310) (lf 7181262915) (lf 7181262915)) (node (lf 66527500509225) (lf 137999044313114) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506533) (lf 765688905285763084) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155211) (lf 1026915279751708683) (lf 828747003898052630) (lf 1155211)) (node (lf 7449485359) (lf 1116987273641377836) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 136347495612488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 1130534363923857512) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 7114244107) (lf 909828290805055524) (lf 14161191059)) (node (lf 1414164371814563866) (lf 8456159284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794717) (lf 1035951066443415638) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 12349145120) (lf 3162383) (lf 3162383))) (node (node (lf 10537353356) (lf 85770363125788) (lf 7674737355146901635140) (lf 10537353356)) (node (lf 55531042086981) (lf 918839882200645686) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681093) (lf 16443179144) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440961) (lf 972885280779075652) (lf 3440961) (lf 3440961))) (node (node (lf 56628540153895) (lf 125351036895272) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 102263037689914) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535475754) (lf 138000520839200) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3342703) (lf 7969759128750899150860) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286731) (lf 3539315) (lf 7453277316283856453644) (lf 286731)) (node (lf 1035923583015338118) (lf 102261695397928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 954865382698156090) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 138003608223776) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 3624304651) (lf 7969732112650693017622) (lf 42334217805837)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 123153758814280) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 747674513084563468) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 8456421387) (lf 7969876235535350530084) (lf 14161240211)) (node (lf 1126004372998078634) (lf 105560230330420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 125351439925334) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 118756383326240) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 8486367050803601473564) (lf 8560262135479863541828) (lf 2214846487)) (node (lf 125908377182403) (lf 1116998268757737526) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 138002266390602) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 972886380290703430) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3506557) (lf 6272568606372032331796) (lf 1335435)) (node (lf 58827831861283) (lf 1117004865827602472) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 1116994970625966138) (lf 7449731147) (lf 7449731147)) (node (lf 16040902830) (lf 1130525563401519142) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980775231620) (lf 123151745204235) (lf 8560181045397803286550) (lf 7527046286980775231620)) (node (lf 11215841098488869093392) (lf 8265060173910305767468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 9150539935839179931724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 792714907404861460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116558702747780) (lf 1138794) (lf 1044936279760633894) (lf 116558702747780)) (node (lf 96114251527134608588390430) (lf 1117004865827602484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160269275294) (lf 15033253984) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326241) (lf 101166210940966) (lf 3326241) (lf 3326241))) (node (node (lf 4362346525) (lf 1008892084881113116) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 112158642372662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 1130507969470382092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 666609712812425228) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 85771235803164) (lf 7305649324896429572116) (lf 13221568645)) (node (lf 24741897609229) (lf 15435874344) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 123158187999296) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 1130517867491098672) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 102263910383674) (lf 792724797103849504) (lf 1433759)) (node (lf 12550824083) (lf 1116987273641639980) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 126457528238156) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640414) (lf 792716006916489238) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 153937533730838) (lf 1026906483658653724) (lf 1044936280431722544) (lf 153937533730838)) (node (lf 141300197695665) (lf 123152416636980) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 15436071014) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211569) (lf 1044928581165973546) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 136349911810076) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 15033172022) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 6493929530858903093260) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79174032212100) (lf 327687) (lf 8560172037099036901396) (lf 79174032212100)) (node (lf 130304007577741) (lf 1116987273641361452) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 112158642372680) (lf 5839151171) (lf 5839151171)) (node (lf 958549) (lf 1130517868967493702) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 1138760) (lf 999917870841004064) (lf 14027202705)) (node (lf 16644571321) (lf 11543756844) (lf 16644571321) (lf 16644571321)) (node (lf 6376103963) (lf 125358553464916) (lf 6376103963) (lf 6376103963)) (node (lf 3416479) (lf 855768600723046426) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 10469408796) (lf 1071965575314260038) (lf 18143888236557)) (node (lf 15235326147) (lf 102259413696566) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134700107628564) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 127555697967208) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 3624304680) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263389532298) (lf 864793387868880954) (lf 113263389532298) (lf 113263389532298)) (node (lf 136355080093924) (lf 138001058578458) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 828752500785184780) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 909828289194442764) (lf 548899)) (node (lf 26940786663461) (lf 112155286896680) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 12482953274) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315497005) (lf 1130507971080994852) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 116557561364532) (lf 7969741119849947774998) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 837764097147093036) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109380) (lf 126452293746760) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988264583272) (lf 855760904141651980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 1117015860944044043) (lf 7969930278730879074340) (lf 46732801122323)) (node (lf 1564735) (lf 5771952180) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 15435874390) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 765702105733611556) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 918820090991411228) (lf 8191291226307494019142) (lf 4228112411)) (node (lf 125908377182341) (lf 5771952182) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 138003608567902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 936859782294929482) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 3408255) (lf 7969669061156398088212) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 123151745466408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 918839882871832640) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 138001058709546) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 9060565046) (lf 738675003700281370) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 13690912844) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854496202495295672) (lf 891794099207192596) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447049751) (lf 9329164394) (lf 7969930279830390702118) (lf 47832447049751)) (node (lf 105565935583390) (lf 1026937269984591924) (lf 105565935583390) (lf 105565935583390)) (node (lf 14966964382) (lf 1117015861346893920) (lf 14966964382) (lf 14966964382)) (node (lf 3227943) (lf 972868788104658982) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 85770363387932) (lf 6510092321) (lf 6510092321)) (node (lf 113263053914246) (lf 14227767350) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805324288167) (lf 1130485979774369812) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 6493920523659648335884) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 7231871355800711905300) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 1032232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502292496) (lf 126456722931776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 138002669437008) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 105558888153099) (lf 891809487940616224) (lf 1187857)) (node (lf 1387172460461703188) (lf 123156845821996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 136353133035596) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 891795198718820374) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959676955) (lf 7822194192156302082076) (lf 972881985465417790) (lf 3959676955)) (node (lf 140750441922736) (lf 125351439925300) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668560) (lf 16644030584) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326257) (lf 891809492369981488) (lf 3326257) (lf 3326257))) (node (node (lf 12013854883) (lf 837764092583575592) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593321030) (lf 125351439925302) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731273498665) (lf 1130507970141470742) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 828747003226963980) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9664798854) (lf 837764092583575563) (lf 7674755343157132083220) (lf 9664798854)) (node (lf 1062946280693907596) (lf 94562832269356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 116562394103954) (lf 116555346772040) (lf 116562394103954) (lf 116562394103954)) (node (lf 2007253) (lf 1130517869235929162) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 116554004594699) (lf 8560054952304818077732) (lf 5570207763)) (node (lf 16644571321) (lf 116553870131252) (lf 16644571321) (lf 16644571321)) (node (lf 6375956507) (lf 14227947604) (lf 6375956507) (lf 6375956507)) (node (lf 3383707) (lf 936833394015862810) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521677) (lf 918820090991263772) (lf 972891881070067792) (lf 51129505521677)) (node (lf 14161633475) (lf 1026922976333217846) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 137999045165082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 909831587460890686) (lf 3522875) (lf 3522875))) (node (node (lf 94569074278532) (lf 5771788328) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 8486367067296275890234) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084363) (lf 1130517866014703642) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506539) (lf 7453232280287582666764) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7453367388276404027404) (lf 1204357)) (node (lf 1333122667058085924) (lf 7114129448) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1062963875027648652) (lf 1026922978078392378) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130307430383788) (lf 1130534359360454692) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95118293049477) (lf 102258474139659) (lf 7969786155846221561878) (lf 95118293049477)) (node (lf 16040452267) (lf 918828887084433452) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070629994644) (lf 16643981384) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141303956299993) (lf 999876092217769996) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 46732801187861) (lf 15301959780) (lf 828755801064947750) (lf 46732801187861)) (node (lf 69823350956087) (lf 589876) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 8456585302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 891802895300214820) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 8412634117704157593628) (lf 8781695123058330501190) (lf 6375858207)) (node (lf 1026937276495052932) (lf 8456306742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 1103463281961631756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 999913475613114448) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 828747003763834900) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1026943867054456872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 112163071557696) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1130517867088445482) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 442379) (lf 828753601236353050) (lf 1433745)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 1008918473831350348) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105595) (lf 999880490264281108) (lf 2105595) (lf 2105595))) (node (node (lf 10134634630) (lf 1106046) (lf 909828291207708714) (lf 10134634630)) (node (lf 1581121) (lf 1117009263874179124) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 1117018059967381604) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522857) (lf 792727002032767018) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 1026906484061798428) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 125351037157430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 1130494775867523092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 7305577262904345001996) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 94560953106443) (lf 855785094202769428) (lf 1105927)) (node (lf 97318390292645) (lf 94562832252972) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751244) (lf 136352327729216) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056403) (lf 138004682702958) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 112155286896651) (lf 107764488110112) (lf 3288604689)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930389) (lf 116555346788436) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 999881589775908886) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 774704904928591900) (lf 909834889216999492) (lf 102814874558611)) (node (lf 5033730115) (lf 15435874356) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 137999716098084) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 1044931879700856880) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 94563771711528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996995) (lf 15435874358) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738633) (lf 1130525562327777302) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 8191048000041778364428) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 94563771711499) (lf 8191327227616722354196) (lf 221195)) (node (lf 3288719403) (lf 1026915279751790636) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 123151745466440) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1130534362313244752) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 123154362794070) (lf 855785095276511268) (lf 10134659219)) (node (lf 34638576050203) (lf 7113982004) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154291318810) (lf 14228111444) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3260685) (lf 90169080578080) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 1035913683047727132) (lf 1044953873154637912) (lf 86322065875085)) (node (lf 46734412161093) (lf 1116994970222805046) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 137999850471462) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 891820487486259268) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 136347495333928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 864793391492759610) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076604459) (lf 137999715434528) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 7305676342096147333132) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 8781559983183671934988) (lf 1204359)) (node (lf 25841543503907) (lf 1008918473160097832) (lf 25841543503907) (lf 25841543503907)) (node (lf 6376005711) (lf 12483117114) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 1130507971215212582) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 112159514787894) (lf 972878684648833046) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 11543314476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 8265096220299510841420) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185305) (lf 81372987523092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85771907383428) (lf 15435874315) (lf 909828290939273254) (lf 85771907383428)) (node (lf 69823216705583) (lf 1008918473160097844) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 8486529217773582450784) (lf 8523604055) (lf 8523604055)) (node (lf 3178785) (lf 999889286357303332) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 1035940071326974006) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 137998104789004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 1044957168468295774) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 85771235541020) (lf 101165002129428) (lf 4630814725)) (node (lf 837765199679471754) (lf 125351439925288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 105560230510656) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 102260353220619) (lf 792723697592205344) (lf 1695883)) (node (lf 3691421747) (lf 1008900880974135340) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 1026932872340865100) (lf 5973401673) (lf 5973401673)) (node (lf 140754267570412) (lf 82472499150870) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 5972959255) (lf 864776894657396764) (lf 882806693846089776) (lf 5972959255)) (node (lf 175926222913568) (lf 704564) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 15435907174) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 909820592344612906) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 126454307012636) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 8456421430) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394278) (lf 1130534358286712852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 8191020978444014092300) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 4832165899) (lf 972878684514615316) (lf 1122439)) (node (lf 130303739125925) (lf 1008900880973856812) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 112155958018120) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130522266477199422) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 125353386082376) (lf 122058139484192) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 11543593004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833497) (lf 1008922871877861460) (lf 16644833497) (lf 16644833497)) (node (lf 3285391) (lf 738675010411200538) (lf 3285391) (lf 3285391))) (node (node (lf 837755303000948874) (lf 918820090991247388) (lf 1071964475802632260) (lf 837755303000948874)) (node (lf 6644392003) (lf 16643981364) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 138001460928574) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 111063023550538) (lf 3408183) (lf 3408183))) (node (node (lf 29140078370853) (lf 94565113888808) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 8456585270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282128667113555558440) (lf 1130493676758532122) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539301) (lf 792710503452639244) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1269899) (lf 11543085063) (lf 8559982887014198624278) (lf 1269899)) (node (lf 3154468903) (lf 94566456148012) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 8456421448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 666609719791747084) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1106006) (lf 972878685588357156) (lf 10403111059)) (node (lf 1414162721943142426) (lf 102261695397940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 761941) (lf 123152416637014) (lf 761941) (lf 761941)) (node (lf 3211535) (lf 107761266884640) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 7084387479601361141788) (lf 7969885260326791331908) (lf 86321998758028)) (node (lf 97926090784102505085681668) (lf 1008911876090232886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 16845832328) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473729) (lf 999906878543347780) (lf 3473729) (lf 3473729))) (node (node (lf 88858040197222780681601030) (lf 126450682740776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323595) (lf 918836585679126586) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355929156955920744490) (lf 138001460477984) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548875) (lf 3252619) (lf 8560081960708442816524) (lf 548875)) (node (lf 126455045701766) (lf 12482723880) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 138004682096672) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 9328574516) (lf 8191093041535610290198) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 837764095804915756) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 15301640264) (lf 119311307530389) (lf 119311307530389)) (node (lf 16645021926) (lf 765688911594078220) (lf 16645021926) (lf 16645021926))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 8560172045895129923620) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 12885426228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321693) (lf 15301640278) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 122054918258720) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 864776897476165660) (lf 7674755370644922777670) (lf 4228128799)) (node (lf 125908377247941) (lf 105561572507702) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 138002669043792) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 999907978054975558) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3539325) (lf 6493929535256949604372) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1026937269984591912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 12885491776) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 1130531060959739942) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 123154631229494) (lf 8560199059796312801302) (lf 253963)) (node (lf 11215908654132681342992) (lf 8412634126500250615852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 954875279644983372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812360888) (lf 101165002981396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 136348770959466) (lf 1071957877524906022) (lf 1237015)) (node (lf 106115691405487) (lf 112158642372660) (lf 106115691405487) (lf 106115691405487)) (node (lf 15034212510) (lf 1117015860944126048) (lf 15034212510) (lf 15034212510)) (node (lf 3309861) (lf 882796795557085222) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 1026906483659030556) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 116554004594742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 1130514566540247052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 6051198665889813790732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 7674584206371291693076) (lf 10000375941)) (node (lf 59926403964965) (lf 126452293746728) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 1008911878103760960) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 1130525564072607792) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 12482723851) (lf 101166210138144) (lf 1695903)) (node (lf 102266595197074) (lf 94566456410156) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426865737) (lf 13691076684) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640382) (lf 101165137199126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 153937533730836) (lf 10469310492) (lf 8191327243009885143088) (lf 153937533730836)) (node (lf 106115624272048) (lf 15033172020) (lf 106115624272048) (lf 106115624272048)) (node (lf 1153045214564909264) (lf 16643981418) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244337) (lf 101166882029616) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 10470015004) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 1117015860944044086) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130496975025029142) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 327691) (lf 7674737328758622568468) (lf 79174032212100)) (node (lf 130303739076749) (lf 94566456131628) (lf 130303739076749) (lf 130303739076749)) (node (lf 680003) (lf 116554004594760) (lf 680003) (lf 680003)) (node (lf 958517) (lf 1130525565549002822) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 136348502523976) (lf 828753601907441700) (lf 1204243)) (node (lf 16644571321) (lf 1116987274044571692) (lf 16644571321) (lf 16644571321)) (node (lf 6241738779) (lf 9150611997831264501844) (lf 6241738779) (lf 6241738779)) (node (lf 3449251) (lf 882790198487318554) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 936859785516154954) (lf 15944730714125)) (node (lf 13624729795) (lf 918836583665713206) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 137998642511892) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 130854232850542) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 105557411659816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163810721930) (lf 7527136375461634375738) (lf 112163810721930) (lf 112163810721930)) (node (lf 15638249700) (lf 1130507970409906202) (lf 15638249700) (lf 15638249700)) (node (lf 3391851) (lf 7453223273088327909388) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 936849886958714892) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 116553870278696) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 123157785346106) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 1130514568150859812) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 5771788299) (lf 7231916392896497319958) (lf 95118293082253)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109332) (lf 868424) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264583256) (lf 891789701160681484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3557007381) (lf 123153758814219) (lf 8560226089090658467876) (lf 3557007381)) (node (lf 35738356244535) (lf 123151745351732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 126452293746774) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 792723703497883684) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 954848888547246108) (lf 8560226107782356140102) (lf 6375596059)) (node (lf 1026937276964839618) (lf 123151745351734) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 138004279656552) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 999910177078231114) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 8191029990041315360788) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 704552) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 8265060184905422045248) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 1130507971483648042) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 7113981963) (lf 101165404782618) (lf 1187979)) (node (lf 864788446912544912) (lf 918828890439909420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 1117004865827684428) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056379) (lf 909808497716707348) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 8191327237512327004198) (lf 84023517546408279781031942)) (node (lf 864796144299262110) (lf 1035944469373550644) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 126459138850916) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 999890385868931110) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1117009263874179126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 1130488178797658132) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 828743704692031500) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 7674593213570546450452) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 94561624293420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 1035933475868033088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 138003206307928) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 12885426187) (lf 936845484885409824) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 9150593961442522431532) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288969) (lf 13691240524) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 909809597228335126) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959644179) (lf 774704903586414620) (lf 1044939579503476798) (lf 3959644179)) (node (lf 140750441873584) (lf 15301640244) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589619408) (lf 137998105485324) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375413) (lf 936845488643768368) (lf 3375413) (lf 3375413))) (node (node (lf 15235080355) (lf 864785690750451752) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593321028) (lf 15301640246) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500755017) (lf 1130512368188047382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 7010456379322219577356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9664798852) (lf 94567060275244) (lf 8560199058696801173524) (lf 9664798852)) (node (lf 1062944631225090188) (lf 918828887084285996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 14227767368) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 14227767303) (lf 828759099465662500) (lf 1812127763)) (node (lf 1531963) (lf 5771804724) (lf 1531963) (lf 1531963)) (node (lf 5570650139) (lf 1117009263874359380) (lf 5570650139) (lf 5570650139)) (node (lf 3178765) (lf 972862191034892314) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 954848888547098652) (lf 999913478834339920) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 1035930175722176566) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 16845439008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 936853185225162814) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642914) (lf 123151745187880) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 864793390150582330) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 1130525562596212762) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539307) (lf 828755799320117260) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7453376395475658784780) (lf 1335429)) (node (lf 1333122667527872550) (lf 589864) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1695823) (lf 1035930175990972474) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 102263909990454) (lf 891813891356016662) (lf 112710479093893)) (node (lf 12819226791) (lf 94563771940908) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 1032264) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456473) (lf 1044912088491556876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840616371454885892) (lf 1117018060974129252) (lf 828759099599880230) (lf 83418980840616371454885892)) (node (lf 69823350956063) (lf 136347495497780) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 16643981398) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 909817293809729572) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 918820093004709916) (lf 8191291228506517274698) (lf 10671579287)) (node (lf 1026937276964839556) (lf 954875276826345526) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 1130484879725854732) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 1044949471886901328) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 9060024331) (lf 7969687075554907602964) (lf 4630618117)) (node (lf 783720904639398026) (lf 123152416636968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 9150503900445091135552) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 1130525563669954602) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1138742) (lf 828755800259641370) (lf 1695889)) (node (lf 105564995960976) (lf 954857686116761644) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 123158993305676) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 1044916486538067988) (lf 2056429) (lf 2056429))) (node (node (lf 10604437638) (lf 1032203) (lf 972878685991010346) (lf 10604437638)) (node (lf 35738356162593) (lf 123151745466420) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 125352782151780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 101166479376426) (lf 3195179) (lf 3195179))) (node (node (lf 6644080675) (lf 125354795368476) (lf 6644080675) (lf 6644080675)) (node (lf 44535120453701) (lf 7114244150) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 134702523645972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7453151215494289850380) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 882806691967041556) (lf 188423)) (node (lf 97318390292621) (lf 918828887084269612) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199888) (lf 12885934144) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056371) (lf 1130512370872401982) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 116553870278667) (lf 108863999754272) (lf 5436088337)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 14227783764) (lf 136354476007636) (lf 136354476007636)) (node (lf 3219847) (lf 1044917586049695766) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 94568469331996) (lf 936856486981271620) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 868404) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 137999850315814) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 104465953783870) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 1008900880973791272) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 126452293746742) (lf 7181279307) (lf 7181279307)) (node (lf 66527500738601) (lf 1130531059885998102) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424613) (lf 8781343810401557757964) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 1008900883591462956) (lf 8560262109091584475156) (lf 352267)) (node (lf 3288719399) (lf 94565113970732) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 7114244168) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1130525566756962392) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 123151745466379) (lf 882806693040783396) (lf 10403094675)) (node (lf 1414164371814629418) (lf 442420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558296054108602394) (lf 1117009264277127252) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293453) (lf 91268592222240) (lf 3293453) (lf 3293453))) (node (node (lf 86321998758028) (lf 85769020948508) (lf 1071975470918910040) (lf 86321998758028)) (node (lf 55530505183301) (lf 102263037575222) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 138000118906922) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 909834885995774020) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642884) (lf 8456142888) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 102261695512634) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 58830516477995) (lf 137999849668640) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 5682272796012252938260) (lf 1335431)) (node (lf 32438747504683) (lf 1026932871938015272) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 102263037968442) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 1130512369261789222) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7526974222789667537028) (lf 116557561364534) (lf 999900282413105174) (lf 7526974222789667537028)) (node (lf 1450033) (lf 94566456295468) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8412670172889455689804) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185273) (lf 738671711876317204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558702747794) (lf 15436177510) (lf 936849888703545382) (lf 116558702747794)) (node (lf 69823216672815) (lf 1026932871938015284) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523603999) (lf 125359358771296) (lf 8523603999) (lf 8523603999)) (node (lf 3211553) (lf 1044925282631090212) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 112157300195382) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 1130493675819008012) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 1071984263790706792) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 837755301926486044) (lf 972858889278324756) (lf 9463472261)) (node (lf 1417261) (lf 15301640232) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 12885606464) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 1130511270421233712) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302663) (lf 102263910219834) (lf 101166075904032) (lf 1302663)) (node (lf 3959857203) (lf 1026915279752052780) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 125358016593996) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227967) (lf 738672811387944982) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5972959253) (lf 918820090991149084) (lf 891813893100847152) (lf 5972959253)) (node (lf 106115691389105) (lf 136347495612468) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1117019159479009382) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440941) (lf 936842190108885034) (lf 3440941) (lf 3440941))) (node (node (lf 3422904355) (lf 1035913684658733084) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 1026943867054456886) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 1130488178931875862) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 8559955859918876213260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 9060401192) (lf 1044936278552674324) (lf 1237127)) (node (lf 130303739125901) (lf 1035922479140732972) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1008918473160097864) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1130525565012131902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 125351037042699) (lf 127555697704992) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007636) (lf 123159530176596) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293443) (lf 765696608175472666) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 954848888547082268) (lf 972886383511928902) (lf 837756402512576650)) (node (lf 13356277955) (lf 1032244) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 138003608412254) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 114361558433872) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 16643981366) (lf 113813212455107) (lf 113813212455107)) (node (lf 13282196222757367775272) (lf 1130494776270176282) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 101164465258508) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1400971) (lf 11543085067) (lf 747680004065984534) (lf 1400971)) (node (lf 4228243499) (lf 7084387488397454164012) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 1035951066443415624) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 693631317556019212) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 704523) (lf 999900283352629284) (lf 12013723795)) (node (lf 105015911276699) (lf 12482723892) (lf 105015911276699) (lf 105015911276699)) (node (lf 761933) (lf 15033172054) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 108860778528800) (lf 3244303) (lf 3244303))) (node (node (lf 10537304204) (lf 7527109337371195686940) (lf 8560181070686570725444) (lf 10537304204)) (node (lf 97926681079912863791333380) (lf 1035933474257109046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 138001461084222) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 1044942874817134660) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 442408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 112162668904506) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 138001997414432) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 8560054939110678544396) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p34368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa40169289252a02cc063818103420fa49568029251206c400b80612566015c95a92bb257b378c72384ed1c851c4e3fb8712a577090495c80651b094ae61408077084a17d411487370dae1bf405680d51bb64ade2768e04a56b377470984ed1c1d4a5614b9294a5670a5c3578333255f00a4944802d018e06840ce83e9255d4ac66e884ed1ba9276e4ee89e30c32276a957cdd51b7e13b46e852ad9bc24aae71b84ed1c654aa635781cb04794a9e0f18cf8a54b1abc19f832a83ef07dc9378d91007e478a951c27700b21abc941929f866a0caa945d26f23c536f6937806483ef07dc05c928a83ef07dc94d8e070d6e4a7c137928b033a376409c8dbca51707dc94d828d0d5e4a2a6decdbd1b2201348f3528ba5160cba950c8190e214a7e0fb929b051a1abc11e8029005a4a246f9929f065e031c0d083e91cf213b4738529f83ee4a2c94dc6b70d5e09b4138807f05264a6a94ec2712537071411e5299886e14b272ac8190df907de0fb8e54a4cb1ad43579264a4ff02b493f871ca52f1abc949c07d02b5215e35a86af06560abe199828d069d07de0fb805d1b2107de357885703ee392419f832f01660aba0fbd27b1c7207dc1208e15048636ac9498d90a52b1abc199529380924a4606d8064a513066492b485783ee49ec71c80b5051a392412082431c2a36ac0248856a4e703d4098485780ca36420fbc8570d5e07dc199485790ae4a220fbc1f724e60a5c1468e291c9208340f78e14a51306840ce81991cf237646f984ed1ce248349448e6aa5170cfc72a5289893e2b1a93dc6af23eb01fc94443ff87fe0f924eac08123e91cbe370872e90af1ad405980b9018e06840cc8e791be6381c28e851309da49ec73883e5129e2af40bd83ff0a9907de4f181f70342275473c41f78d5e07dc1954853807e01923f3c82d0dbb207c3f341f79caa0cd44ee86af139a215c9458e390446214c42a81f7067e381c724927d01aa39d4941841724f20f6436e8e791ce214a422983e4a51f0a3406e82b2a51b1cbc05686e10e054a163579284a5171abc944c293047107de9448e0683df07bc00b81f6a51306043578183030a37cc6ec928780fa4a12939d27524e54a1607e815ea5070a8c940c0ad0e8649fe40b86faa4fb036415187430da61bec0568419083649da36ec6af01aa0a8c3a187490da61b7437d8723015a49e473c85290a5e06bc0b0927b02b637ca93dc16102c605946de8dab008e027293cc427084649de735920d1ce149d635780bf01820cca939d26f24e236424eac51d13a949c69318064a4df1abc936c0b3016a0cca935c061052e49a60e18202a4cf122c0905265816a03841a7832ea4c71adc3298643008601142c5526180c60d7c1d8525f803200b40f6525d808a474292dc6790d8e1bb641486ed1037206c359525981c20aca92bc6af24ab01f40af51b5887614b2196c67123690cae19680c506551d8e063832e8dd71bac3b146e585f21d943b386ed0dca1d3c404875d05961a3410782dca47348e43b241cf839a073c32f468f88fa1eb434786e98dd2204a929c66d0d7949460488414a49f052c0b7524d8ce21b22925c80b0ea3207c3a846e7901a1b9c3bd8338a4930a7c19c52478da61e6c2255245839200ba921c6ed0eed490602481f0a47f19f4364523d835a0cea3adc82b0eb51d4e3a9833b0dce1dea91dc829247320ac3a75237859a47e635991f90ea548d6330868ea46704ac16f4803900618fa3d4c80f0f511ee63dc882b0e2d1c36374870ca46312f4769522f90561ee2916c6e70ebe0b7a915c63f0f7a203c40152298f4a1ec641587b0a44f1abc1838309058608da912c80f0ea5488e34184b9244304ac252521f852608d290ec291046d486e307838708191f36345845b8a72203440787cc88ab115405b845aa43319f418a82dca42f1994257845f08f5485600a802b0721071e0e381c50615484e183830b00fe07141498236a4230174035520f81f204721f0c36707c14836040843506ce0fa2905c0f5023948269048f93077e3e12356c6cb0d5948269018f9707823e0a903c11d005207ca394c2a50e52205c3a1430b8d5e0c2a902c0b3016e1492901c3c9077a3e22900c063075947fe2d085ab0cbd47f605e80c3005d47ee35987d723f3203c41041c9838e072432f51f7810236348fac43707d147ce35184dea3e3184c56a51ef887e032a8f6c6850d551f1640b87c4a3d719a435651e98d5e307a8f3c05d23cb038403451e380ba01a28f0c8170f35477e147862a87c3020421a83e08a87150c35e51dd8862476e22c80b30a5147666c291d789da36328e7c6cf0d79149e0408361239d148e29380c70a4547562178458a3a710c429443af80ba10bc1d751d180ba038c03351cf87f610b41f051cd885e0eb2323c6550c8e1af28e5c4ff07ae18148e4c4f1238f1acc3dc91c59056206a8e1c6610d1a15bc8e0c80b0fab207c3ea51bf8caa191c8dec6130d7946ee27f83d709ed46e627d84f2a36f03ec0828178a36b1a3436391b3901246c64158828a35f198433a84bf0d1d46b60828158a357196432785c10b760a6410151a7a34e337c8d4c4b119fd469e25b84c319ad469633086770d1d468e234846b005d46863038a488417072c148820aa33f13ec288846309e146768ce8b8d099a2eca8cec4b709762e3a345c6610d15) (ReplayFast.packedGroup 6 0x1adc32a8b5b05960b340eb81e30212044c69b8cf10b0e1a8c24752438d5e0cd41958bd91a920b0417c8769101e1d7c3b2882b0e9e35745249243243208341658b56a673352c28e8d12a66f19dc34682dd04220ce299ac1391bf94cce28e8bb6901b203c40647038e0602b2998cde7250a37326e5cdcb250a37923d3c81f0f4d4cbe333813905994cb633382bf05994c9e11e8e2ea64b0cd43579327264a47a2995c6af264e2fba994c6af150e2b8418d8a76a64f4c9c187831b18a54c9e5ee83111701490e98c833924861d92992c31516e14c8e33d85150d914c8615f82caa63f39642128e60a63b01f4357823b047200a40629256a50b065c942531b80fa1abc07b817502b94c66160831b05f14c5e14d9315886618a2414c82b10524932985cde10bea37aa932c0b324c94a8e02192a2a5ff47646b652dd887e18a296cc43301954b2e13a82771c2d4ab621f85289b6327741994d9d8a3a3752038c199066500ee01d829f00e2367414d86af2605367601d829f00e2276e14d862890ab03dc944451f8a3e21546cb81631b3521560b581651b5d147e6d88ddb02ce3672053c667014d00ee42a851f00760a6c93d829f25460054020804325b24a246de80d5255a4b1c10689daa55b36cc09c8dc2a5470174032928b816e18a242ac51f007649ec9808855002a4a249638dbd13b64c3c6b78d6b009a04e46b34dbd80be0674098485590aa4a2401d829b1ada18a421c843f23b1276e14d89db2545215601d829b10aa2776063862890ab00a401d829b2602147c13b80590d5e0cbc19a81ed261e215494189db882e18a228fc03b05361abc0c0833280774a7c01d873903024a1428f81f703f249ec329864b255a17d4572861913b648342e28ada93b738040c28dd08e7301740c0928b002a04c496e451f8076017494f81810d5e2774543820d029a147c6ee80431b79147e3578a87061a495c014801503da355453080a7857e4c1a01dd29f014e060413b805924f61abc4ed89dd150e2b84108930f029a147c6bb8d8f1ada06e492b82290052005401580e701ee1ce40f891f71ace201c2c08d850db236041aa803b001d276e94f818103ee07e493d86530c964ab42fa92cb25ba495c014801503da4c3c4ed52dda5fe36fc0c18dc0a5974a7c0c086af250a0ccc0648d6d031e060c2968e04a55b06046fc8183030a37849428dc693b7276c2e2920d1b094a7e14f86d29c1708a40568e550e6d1b4e94f86d29b3f382c6cf8da2a53f0174937806c8dc3010c90846d780ba483473680e300d91b4e0fb86d3084a10a438446d383ee01c498580d500b209ec94a93151aee01dc05686d30dfa1c0c36b86e10e6e1fe494f827b255a4b2c6c285f50c3a07ec5ec52cb8ca6192c1e8920d0e1217142cc92dca55b06e403b86530c9608a42fa8d85241a1714956529f837201dc02c827b0d5e08fc94d82290bea36141ff929f25954c56357807f052608e411e823f2536096c014930f25124a8c03a8d6ca61b38cc9068e308da7016413d80ad0df61b4c3a1930ca61701c40fb930b1add4c36357930ca62706e42cc8200a623201c396530f841a35c2705c24b0486382a985c05d00b209ec35792d900ca02cc05a80db01c60cbc94d8d9d1c060cd493d807325a2090c6fc52d9802a00fc021804125124a6c6ce817b1bea36c46ed81670496083449c4db5833a212e02f81368e1336149068d8280e307dc13d92950d5e4c2c038930f00be06741958333066a02ec06482931c2e04c49428ddf1bee060c384802b01ea0fa46da81791c42058c2fa884b015a13b437d8e250da614a438e852f035d01c6357807100ea01dc6ef8e1703324b62985c0cd1aea0174985530fa52a37146fb81391aea36d4035c05d008201aa986c32b066a0aa2384c425085238849068e1e825f015c0568709025d4c2e0688d7510a63682984c0d901594c1e165923905f14c1641587649cd3164c2cc8e68a58b034496283ff1ac14c0e0638332a60303546b747458cce0b2c925868c8de31d1437852ff830a062c6ed47458e8a0a926cfc2411b3d4bf671085991cc54bee40c86f0a5034a0415251c58c7e1acc8e287fea5f31bb436452f78cc21bb492652f580920272979c8190e6d4b7e02c92dea5bb1abc96e8d3ca5e3060c0b280ad01121bbe37d88170ddd4bbe03d803f01394bb602f806780ce4bae01f804102f90ffe21683fea5d310942148e628dc702b43718704a5cf1bfc05652e5815a0e9437f92e3900e1e22970c05900b6387a96fc1b903fd0ffe03d83fea5bb088460c52db86ae127c1d452d9a4ae0a4c96bc02904794b5621284291c864834720528580fa4a12956cadb15ba1864572529583ee4a5495652d38086478a968c0d9083e4b22965d2cb083e361a95ec0650082010c6d952bb810e0a8c378874590321d1295cc04100c94abe040842d01954ab694d927b052e0184357926f0666080c05c80c7030206840cc8017005a06c40e183e9255e4af402b92ad25764ae412082431b3d4aee02b92bb1c1d4b3e2768e36a55f02e49575295852e01849349294a59b315c628861918991c2638488070dfd4b2e13d92c5259302b438182a70e971b843a552c780ea01dc6f052c581b2361a52fc61914bd4b0e0f18a62a58300fc95fc06100c94a5694a92b5852e4ace0308202a52b0a5c03d92a903ee)) (q (ReplayFast.packedGroup 6 0xa141438e1ca67b38a41418e60a67713b472c528da51a07fa99ccdd90ca6192c357822d182e1cdc2e28819241a1bf46e88425015937fe21284291bfd4cd611f8238a66706846fe4801903e200431f4a038d5e280c18889f897d314745f4533185ea0c8a994c0c7264f03143145307818a02e435781b103724c9a47bc6b500ee01cc03c8df91b4638cc98683ff093e153471a853311ed4bd613f82751c794af62db862ca5730cdc1545279885649e26ffce01241a37fa954c423015949fe71e82d71b9149a6357828d00e1498e9928bee9cab003c0568e550da91cee3e3873aa48703d48f04e5d9cba37ca6aec1c51ab947a60648458a3c3017c0cf81329cbb0bd471c4e4b838a09b209ac05f02691e363ba878c9c770cfc15b4e1b80f61abc12b82389bcb0a3c31446ef8dde02b26e5c1c503d936ee40c8db98dfa02b26d9c0ad089e478437d4daf9c560bd471e4d9d8d5e0caa0adc07f02b53576357807f04aa08ea605c9291b112e0634482e8969b03d46de4afd85ea089a4e1c4fb08c6144427946e3818a1b8a496c077044d230e57e80ac8e73198439c48afa4ae03dc0bf433d85420cf2455c07d0d5e005402680491b391fce1508c508f770c4419c4767851208f20adc6af02b51bde40f87668dc702cc15b46d38d460bb21eac7a30eea1be21d6c063085e0d7c1d6431d8e761f1c37b431980f6037413092f483c320343bd41d98dc61e8a0adc1cb052208f209bc6d3026e230c0ad8daf02f2076418d89c3021e2d6a0ecc6b50da64c94995830d069a056c461817912ee147c06e8137149236cc6b6415b8d6a1b4c992932b061a0d34461813714921abc03e87f303c2066c0ad817f01ba07646d98d6683b32924369813711860c6409c81d883c32924369813711860c640ec87f303c204e46dd41e197ba14746ae41d98fe62f7418e9285264a4cac18681d903c2066c6ea86c30a26302c6ec41e18d6a4c94995830d0f760d320ecc8af17ba22ac942807d0d6a4c94995830d069a1abc6e18af503b207840ee8a77055624b40ad925702fe026c01580e704ae2e7c1f38dc71ba208a41ea86df8e76003c3e386de925b4a145c042038516080a458c68d115b1acc405881f10391fce18d8d488e671ff4399431991861b4c09b88ad264a4cac1868a490d6a1abc4588319063624b4495834d1bb64a146e082d71bee0a2c10492a9169a080c2c78df91bea00a401681b116b607740ae815f15c208a40bf80c701361cdc1f48629199620647008e0707a61fcc3104db3915a190c32a8065008601149318493179a2bd45d581e3022636ca458c8b111861b4c09b88ad264a4cac18686b50d5e0d346ed8d6f01c201946d6c015007e36760bf815c91871b4c09b88ad118601f4942931b01ee495c062819b0eca35ac35a932526560c341a686b71ac2367416b8d75169a4aa46b88d7704de09149944d9d9b1a4c94995830d17ba1b0c2898d911817302c5e14d5d976e0c6c68a4d0ba4fe06ba57ec7f70e0124a66b5813d1add22b6494831b1159230e369932526560c3435a8d6d00ba010403280e106991d9605980bf25711b9602f80f5026904de3b28afd1b7e1b946f7819f0d5e230c09b46e58d5e1b948f44c0b8d6a0d342a68c05851e4c5257ed2850eca47a43698afd01ee495c0628b81818e066c6ea86c30c52376257ec765250a190c32a8afd091e2e041748dca97031abc8f484d51816148c6ce4afd8d5e301494287651b5a044c57e468f8cc2118426584fd0d1d1ba637487ac969b0a2c93447658d5e2dc40958c0a8da71b4c3b293311bce2d3499a8db8969b1abc8f480f724ae066c3728e5e90af0834706476590ae1abc3698b7115fa0cac52488c511861d9471d86af1b5e05e408789828ecb1adc42a8de5254a378c3b28ddd03ba083401d8ddf04d60a5c954476590aa49bc02680651ad91b9628e8c0a8da71b9436981d7014e2bd2369c7650d5e490c3728b4d0da60664199829317020cfc52486b704d62bd453b8667057e077498346d397020cfc685829b0da5342e5ee86af066606849998dee969b215c3b2ce4b0dca2bd46ae93310dca2f7452486430ca61adc15f82f90eca20ac3a7880905960b340eb81e3179a161c2e3873917b61a8c09d8e5c8e7319c434646e5a4861abc16086e503ae1ce41958d5d260e2c1239cc7391c96215e42b81991bc91ce63578b4d24ea0cfc6858333053638ec369cde31ada1ce43694d0b969a49d493786e503ae06640ce8ddb1b7e04e495e8d6c969b1b949988de7169a38f468587bb80fa1abc0af87bb02b5342e0eb80bf01664cd495e8d7e8f7700a400a80f70f7607b25a6c6b5106b0a7c1a647bb84c205fa3b4c82d0ebf207c3dd46e59c3619f41608a490dca2d3433382f90eca1da43b6882b101e1e043a7875f106a0b2c16e81e303f6342c99c86c89a1748fc32186530d6e4cf499d851d1a154cf628e8d04a67717842c34b4d9c362d3491f933b10592d3628e8b3a8dcb19f452486610dca2d34346880b2677207c3b39318969b190c32986b70b8e175c2c38b4c8dcb198416086e49c370b045248e1b1a96198433b86e516b538ee94286af067e0664944926f0666005414d80651ad604a43698d789c370b045ad866714921abc17c876510561d3c99d8e4b1bca06641998297051a2d6c70d8e3b041a0b2a99dc6430ca6) (q (ReplayFast.packedGroup 6 0x360c6b08d6f0b3205944ba45f78c96194c2e286af05e217dc938889d1c3e385c71382f50bea4dca6e9c64b0ca617143578d911c523764735927105ae39ec2ca8b6f1cba052c70d817b12e923166e882d717a9227616b88c505ea371a2fbc6af0bee1b0617a937485e335dc17a889c832b019c0638de5018a02e4357819f25fe399c6df92aa80cf019c6e98d6c80cf019c6e98d7e80cf01d40ca86af00ce01fc144823d003e08e411f8e1b1aba06343608def1ba60bc46c24def81ca10bc0654dd380ce01fc35782891b7f2dc411e42f19b2210946ba805905e1354623191ca8d831abc033807f051208f400f8d5d1c3608e411f819500ea06346a880e10d8136ee17986bf2389354697492e11b0a0bc45e992fe92d71abc4bd8969062225aa5e9c0e50862032a5b8c0e116d10656357806700fe0a2411e8b71016e06545b48d6c832b019c5b8843d016e1abc03f8289047a06545b48d7e96e30a24314419580ea0654602806700fe0a243578239047e386c6ae821b25c24d5c5b88de5016e1abc03f828916d208f25bbd3530de52dc61788d8496d3007c360c01700c90bc66ba8d871ae23584141803507de034c115c6ef0115019e329864b0d5e019c0ca930b031a4e4472c8e1d1c5e39848da85f50b8a395c2cc814d182d06561158de727020652115d3812721019e963884b05e24c2c360806704562da4296933a84571abc17a822b1c42374473882d716ee1b0c8da8e6e84572da41cc822b0a5a22ea5b4c43b274922ee27692b105ae3892115c2f50d5e2dc427685f5045639e2033c6c105e24c2c32586530d5e171445d8d7f1cb2387472b8e6100ba03842cc85f500cd22ee32582f10ca61714360930b10961abc17a88bb1c42374473892fd05ae2dba45dc6c105e24c2c4259347258e399c29684311175231635782d71b9e3764923936e91770bd444e92e925c222ec4628e291c4636ec6fb48c5a5c206e416b8dcf1b82374c6ec92470b32035c99c48bb816e030c35b86af16e20f5c5b38853082122763578d751ad64e1c6c846c185e24c2c4258e2f1c66385c6e382d70bee0e648da930c8bef38e46ac86530c961abc71885c527322dbc5eb8bd30bdf0bcc27784e70d7e17c42f691c485e3212c35b828f180a22ec09b8de71bd635b46ef8de11b7e017407082d705e210f4065807b11390bc66ef8dbf05ae04dc2fb85ef1aa21abc9c08de91bde127c5de8b690d820bc499f48bb90964ea47318063073210f48da8c05051e1adc97f80e1019601ec20893510d5e0bd444b88c511764ac41eb82d71c41398e9a392c72702398c736ce591cbf13b472f4e63a702379460282f5082e4b8435a854d25624e4c0778e211cc639bc73692d6a727105c35784ed25623894702939301de0b5c06b8b6b015a1bf440c8711034e05429d4d3a91c65227620883d711394ea69c092ce80cf305c0a580671375399e17a86af274e17d460f86c31ccd4e9e2768e78a74b4e9421793a71cb239bc73882f50d864d929d3c417268e13b472f8e251cf2381473980591b77035c6dd81bea74b4e9472c8e6f1ce20bd43619366a74b13b472f8e7905ea17d47335271a4e2179a736ce6d01ae38029d1cd6f01ae361a037c04500dd4e8601f9290a68f4d1c13f827d1c394d1e9a38e2e9ca313b4728539f851a0cca9cec4392705491e9238dd8a737390c71585f51c914cfe27484e323894bd697a933f1c55491e2fa8dc68df702b492386faa73338e42cc8e16a68f0a0c70b52d785ae4d1a6eac07d25ae057a0cac191032a37549428deea5ab4b547245397882e4d529cac18d030637f29c4d33d271207da3c9c0ad0f261bf29c9c43f086639ca9c8c18d031e397a3c9c8190f254e3e03f828901950f9604083e4a71b385c70d8da0a717369470d8e2e87d302041f44c198d5e30629c4c27b050a38629c3c2d726eb17d45b852bd80c20a2c0654e759cda39d42fa92bca6e30bd42fa8c1c837f1c4439b8793037d4af61cc86530c961abc9b88e229aab0a6495e4d4f866e2fba115c22b0a590b660c6807526e908ae21d843f1cd5070605b80c9056506fe17a827f031a01d435784ef09ce0b642fa83dd045a23141158c1f07d6183400481b5038206fc11f86bf02a2058404291c51a9e355402480a4a70b10fc9c1c2990c514e0621f8de4a6ff10c421f8e74a6fb0324296537b886214b29abd37b1cc638c420c93571cc94dee210841b1c664d5c736537984f20a0c70c5377887e14b29bac0ef05ae04ba611c6af1846186460e53738b22305a733ce251cf2194c32586af1cce4dc62e2936f8b32305a70dc2891c354db62f891c4a6d71a0c8e25361a6c20fa2730c1f71cc14da605b82b6a6cf39c4329864b0d5e171497e8c1aa6cb39b435a86af0a9a38042998c108f1302b437f88070f120e949b1c58f0c494d061219340a6c30084065535f848200ea9aec4390c514d6e357935980fe0a5411e802d08720fa29abc43326ab0a5431447058e0a02b293bce7909da49da9a9c8070db14d4672b933b9cbe483499d530da59e4c329a7c48b09bd4d3605980c505654c2e09b930b1be54d2e17991c4a69314cc6d943dba666381216cc27f05ea00341ed822c85a70b6416991c4a68f127c09752e9a5d239ac2108e70a68b397c0cf8dcca6871bec0565341866e0bd453f533fa5ea09e4717533da67a) (ReplayFast.packedGroup 6 0xb6627384ef031a01d4357833701aa4cac1ec924700ae02b438087f70ee20bcc2fa85f10bda356470b82d705b22d8c5c3867b26950bce0c68e291c720b5c99842f18d5e4e6c6d79262845b019c11682f0844f1abc5f784ed0bea39e2098c6b500ce0d340779379031a01d40988e211c8639c47008059066e0354113829d1cde1afc296841705e51afe7218e0101aa01d46d3817b03460594064898b130e14a430d852f1a150a766c2805d1ce21abc3618bf50296262c975929102f5089e7218e01066e1ad41a686af1c6606fe17a8bf082631ad4033834d01de4de40c680750262089c11681bf053a37dc703852d00b237fc03f86af019210c411c8e03047e096c06c8df5041a4a021edc5f10bda2d8c6dd8b86853b4de419b829d0a5a38a4329864b08761714966429d81aa0cdc0c68075053a109429682f380b201fc35780c9086208e411f825b25a24a0c1068e10853b0cdc0c680750a5a016403f86af01924dfc11c823f04b649f41068e14845b019c077822d032a4bfa116c6b5069a05ec95b86af066e4e9c2768d5f1b5205944be898b0bde261a113cd7909da391c0df803f01b6478c6bc41bfa6fa068e03f86b70d5e4a7411c41318d6a019c1a680ef26f2063403a86530c960a7409887110bee0174113807b01b6032c20b843108764b842e282f305ea1afc0d186fd10321cdc11681b9037e38a2116c6af045a17d4703833717e10bce71c8df9066e4b32113c06701de1ad41a681310d6e1abc136817b05e625d4388937b00ce03bc35a834d026205ec17987110a5a06e402c82f526f2063403a84170876089c40c86fd07b61afe73a8e64844f0bd403a8737037e089c1218daa85e71adc13693790d5e38e46ac8e171bf2368c02c833702ca230c4a5897d1316261c27d84ef0c0e0bcc35f936c8bef1abc6c88d771ade17d417a8d4e82634de4357939b1c3238ac6d792d51c92230460f8bef0d860c540df8e4710321cac8da93131c8103be07786af052a01fc11e81c5047208fc0339379031a01d40988e211c86383c7008059041a0cdc06a9397250504c603380ef052a277435b807f052a1abc11c823d038a09c40d88029003e08fc9bc818d00ea4e5c098843f0196036c4bb8d7882634de40c6807505e225dc06d80cb086610f4970813109da3892098c075031a4de42fb86ff100e1cb409884ed1176384c10681fc92ef35d46b79301261e016419b928281df4ca407749759bee4d046d040ef80ce03bc71982f51c861ad41a68e01066e4ddc3578bf517d239ba077c0ef086614b438848c3831a01d47158da31bf205940688337035e261c39183d9118525a638080ac8e231ad4033834d25fe065436bc6b70d5e09b496782f109da38149a08da885e313b472340ef81de13b49bb8e24834710649844195807e017494840ef80ce06549bc81a326ee036c02c818d00ea4b3c17a81b90bee1bf440c87110e6e089c11f92ef05e205840a880ef256117de1ed8e451c0639cc06a92a887b7106405680d901ae37ea178c0db00ba4bbc939817883471ad4033834d0d6e10440bd937703460bd427683da83471ad42a68e2b1b4637e471b8e3507de0cdc2998c2e832b4ddc97f40678d5e019c05c80c5030206546f38deb1bbe01e402c828326524c2c6f98d5d1c3608e411e84251bba366c11f8017006a068c11580cf1bb5068e6b683ef23a237b20cac067018a02e435782f11afe06546df8e2e832b0bc42fb931f1cc24cf40338e1d260e39646bf8195030202cc05f85f50dae068c999885300b235fc03a8da5019e02b437e88190e6e01a41148043048a3832462ce5b1cb21adc6d2841102f60fbc0b289968daf067c99d42f180ce031405c86af05e2361471086d71ba20b5c46286af05ea2dca36bc5f705e239c46c2819500ce031405c86af033e39bc36186d705ea23166df8e328daf39bc6c2936508861b5a178c5f7267a019c06280b90d5e23141788d5d1c3608f40bd8b7100ea35d46b58d911ade35c46b0805905ae109401a8165019e25dc1eb92f085e3019c46285f7016602fc178885305e21abc0bd897505ea25a42fa89830eca147a4b4c6af1c52381c6d58dd905ae05944b449758d5e38e46ac8e171b46371c6fc82d702ca25a44bb85ef12f523162fb81950732019c05980c501721abc0cf92ff25da25d400b803f047a23124bac0b3017e01a2462d2cf05ea1abc27692771c0a36a42fa81651305227605980bf00d917de994806687b71abc6d48e051ce605941f7897e832b01d40338181018e4b846f292e9267a065472c8e1d1cc2395c98383570b3217dc6e680ef113a17d4717938b1aba383401a800f0daa206437e8787015a4b6c06783da913b192c70e80c71bca398472b85991afe194c2e286af182e052c4dd876502f117de09384ed268906563258067018e379432985c5032a388473892fd118a031c6f28e7125fa192c32985c5033e39bc361936705ea052c71989bf1c3605ea0cac067018e379499e864b0ca6171497492e100ea060405980c5017e02e435781951ba617dc10d8d5d1c3608e411e817b047e06c444e89751c3e37146fb938d1c120d5c0778165006a033c0078b77010d25d616b8d6b1b9e37046e18d9924e216640678dd7041e4a3244ec975113a387c6ba859124e2389a44ec975113a49c473449758d5e2dbc0a58974913b)))) (q (q (ReplayFast.packedGroup 6 0xb4223fc66508fd120e332848289031994240447d8cca11f2165c66705951a36330868c8d231984348447b8cca11ea2bac6630ae915b6331856c8adf198c2b747e3901e200a3dac80f0f691f5e40787d68edf207c3b7473d903e1cf238cc81f0e311b6640386d88fc3201c3f04707900e1c1a3e8c81726851e0640b87f08eff1e043bf476d8f021db23acc7810eb11cd63c087348e1f1e0438747cf8fa21f3a3e0c7d10f811ede3e887b68f5b1f443d647998fa21e6238dc7d10e351f7e3fe87ea8fb31ff43ef47978ffa1e5a3c8c7fd0f211f263fe87d88db720ac36d47c790561f923bac7750ff51e8e3ba87c88f2b1dd43d147858eea1e123c4c7c70ff11e0e3e387e28e4f1f1c39347238fee1c8a36ac8190da91dce40c87828d67209c3594771904a1aca3b7c81d0d651d9e41186b28ecb2084359463f900a18fa36dc7ff0c7d003e36d800e8db31b6400746d58daa003a2fbc1830bed080e03082028e83199c990473780fe4872396c07f243d1ab633486ac8e23183c8f847018cd247b237fc04d241d1bf603191cc8daf038c8ea40a580f60292050c07b0141161e335858687c702041f143e781020f9a103c061040d0816030820484130184104423d80fe08f211ac07f046908de03f8236847301fc11c423b80fe08ea183c6af060d1a9633486a4891f19b4247406d80ba01b204fc07b013d027603d809c814701ec051413380be04ca2c2c66b0b091636335858c8b1319ac2c4458b8cd6162a24ac66d092912463368490891b19b424644938cda124a353c6690d4d1aae33486aa8d5319a435443098d5e0c22182c6af06091b0603e91ac82b301f40ac415780fa055a0aec07d02b90ec603183b08767018c1d940ad87a202b235fc0e325a5082e030820a8c37183c35e45f780ea03ac0b181508bdf094428fc75509df1ff43a043db8c2609aa151c27901aa0cdc15143b58d9e46f2179c06307690b6635184dc853b1f1c3b941bf8e5a201c3b74137a23a0b5c84c40ad80ca49a4032926f24ea0a343578333015a02e42778017034201a497f40ad815a04dc032828d254a0194357833303423942056c065254a0a343578333018e38b42fa862903ed019e3ba879480cb019c05680651af9057e03980d1049600d404340ad8d6a02b41a682e280cb057c1ed805d00ca4a4405982f282bf03dc3b29256815b02b4033815f1afe0f6c03091e482bf019c0568061040600a492b8149026e057c00b80b300c9057e056815b00ce36146bb815f0bea36420afcd6f030e01e4145815b00c201f4357829d180a06fc16c858f0c5a0814063802902bd13be3578766815b019c05684ef1afd02b603380ad09df479c1edc04100fa1abc6d642f382fe4a5a178c1e3238504c602b80591b8902b60a48137250a01f46ba8d851ade35ac02c828300f2061c16b80ad1b2210942fa8d77263a357470d823f1ae23584067803507ae08aa056c07900b21abc1478c051b0e4e8c20c80ad0dfe201c3968131040206c40dc823d1aed04c6147936280cf019c0ad813126160bc46f38ddb1bc60cdc35a834d053235b49518de30532056c6f086b71bba09ac12089cf0c4a084c2d48df085e304c46f5806702b64c2c14e8de906ae108414c8de71bc209fc9638c05037e37b46f883bf1bb6016c0c380d70f110b4e0e1822785324aca0dfc28b0b521892098c06702b6018435b8131037e35fc72c8e3d1c5e089c73085f505a6038c0348041008600fc975826b1b3e147c4aa42d3837e3964033815b1c5e089c73085f51bfa35fc03093a11189089e9c1843f1cbd06fe35a8131069a019c0ad86af044e390c7008e33066e06fa114c1c303e1089e03381310d6a0d34114815b05a60bcc17a82f1044e4afc1ecc0b3016e14b2179c6af1c5638e46ac8df9066e315c62885ef17e1089e96784ed05ea391c7028337044d0bc635b86af008200fc97580450a3e104c4c183d712fd0b4e03381310d6a0d34114815b270602dc21f92c10dad08a60ad8d7925fe4e142fb41318262019c1148d7e826304c46c2822900cd04c61698067045236440ad813085a70b4c033828b25b90b666bb93a31b0e360c6c7827f0832016c1ab83bf25c90b4e033822925fd0a7621e8d54845303bc070828b02b6018435b82b310a609ba077c04323cd019e07780671bce378c35a834d1bb60cdc14e8de681df03bc0338e5900ea37f40c182d3263e39b471e8dfd01aa387402c82771cc21ad41a686af045201fc16c8239047a08fc0e2885725010b66062937c8453035402c8277015a1bf440c87371c5e06e42fa82290fe62922169ce5f087e4c9c296429d8d5e2fc462b831b170508b627784e7238904c635793711aed03be077806726f2063403a86b50d5e0d3409880b9018a08b47108e431ce2380402c833701aa0a74737819f1ba24cac16b8b63170e0bd430d8e33266a4b22116c131018a02e435a8067069a03bc357822d0a1e067c16c82390346096c1698df71aa637ec7038dc11bea0b5c1068a0305e10b4e11f84e709de4de40c6807505e60cdc06a932b07b20f6c2f885ed0d7e355c6e282d305e11afe02c92c887b738a470a8059041a4a0a179c4ef0d5e38646ad8e4924fe0bc499291cb16e6052c188896b01362e92178c4e709de1abc1ed932a85b31ad41a693790d5e0bc416c8df71bf2381c6e082d70d81) (ReplayFast.packedGroup 6 0x5f241dd247108620ec41e883f021e221a41fc013015e478c0878889029620fc0958890907f01f475d483d802602bc8f1883d108e21140959231108120ee0118013023a491c03f807d111a20f441f883b05820b343a7875b108a0b048124847817a02e426a88450a4a211c09585111da92236446802300260474923807b00fa22fc810888d9086008c009811d015e478c923807b00fa225c443901f057e0b343ab870d0e3614044468147034e229c26a8eb2911b04f49274843908640cc44b883d110e227c15f82cd0eae1eb4285927f1145210e4218111021e2232421c83b0226210a812c6830256409416f50338046004c08e80af23c6491c8198e9902562112819c02300260474923902100f601f445fd01f025622fa810c02300260474819501fa03e3e840b29020a067491c05d802525660b0403f807d25220b343a7928d204a0b5c0a59032a04b409417a901ea52301f4448814b0256407a946c2c1260a052c17c52338d0648ca93fc45f096611f293ec50b0d0604ac2598111094a48a423e52778a0a1d9293ac3d70bf949ce23e9271859a49a63ac87aea4c701ec03e817aa4b7004c01281eca48f02e401181328b3f167c32f522d84da487e05d80af056d487649286071101484e33b9212a43348b441751e58eb24792909c2df241f48d43758814a413204c8d2520788b210428f8c2bf246d47be28984f2903b207416f4def9bde1d928f6ce1308f5479640a868c9fc7059c7f14a1b80960282507ca2714360ddc50751d58c0e186492d41d183a2074c32f46b98d721ad416191cd8cbe074c18550e380ee09d438150e180f2108c3e84537808e4732298c531233214cc87045318a6214dc87151cd81ba095c05051ad83320c040ab51898cf21b1a200c4010d79461e21e83b2a2970a2412a81c5046920a64148808a13347043464e798aaa15ca73ac3ef07da3eca739c4ff1ce31984737c8ad234939b63b484f29cd71b2c734c2e30d510c76121831c9ccf0134090431d810e0c744964e658bea0f72731c7cf0ee1397e03f8293019539760819254864b014401741bf84fe06e416b8201037e0c9272dc58b0c1e18440524e59885216441d24e57819202dc5b482049ca3065c07e8132872f10d41cb4e4983320c046f3472d86021cb2723c5fb061a390e10d83049c73099415cc0dd01410ac615c80b505611dee912877a9c6b0c6c8d291b30d9138c604d817e9c5f2d74716c9f30bae2d3a4dfc34f137e153a715c5530add38a622f84ad08f9389622f8e249c4f1f3c4194e25895a4c8c23e87a9105d388e36686bc824b03dc0ab411f824a005408f4e21891a387e32c85849c3b0a4c198439786ce0bca1c7c38f00320e5a70dc0df0141385e025840306c20e4270ac2bd0eb20b2a709c7ad0ee1384615e83150672486410682ca9c1f144c27d853a9c1b180c6e04e098f4e1f542b6863908f513e628e84f885f70c4417d4e07857a0c5416f4e058ece1f7c2fe4e03870e162a700c30d060d37fe38d87709bfb1f2c29c4df986e612326fbc561005d13d628984f49beb1eb440992349be301d403c8dab08c21ef46f7c7a908f937b633892349bcf0a4c197479d8ee61e726f2c80b2469186e335861a9bbb046c2494ddb8ac2157c0174dbb8a0e36ea6ecc10902fd36ae27e8daa83c3078419d4dd7888615326e9c11502e537462588dbe9b9f1f7c3b34dcd915a1a2a6e2c2bf05f9370e0e282369b8301e403b8dac9b7f22b491a4dbb80ea01cc0d481709b5f1ef440692349b5b15542fe4dab88c213da038c293060201c26d4c0590f164b8c39792e7000a07fa6d2c079084a1f426d0c01503d9367e025809e9b370f941f483610829366602681f29abf184c2094d5d8b2218726adc28d05653566070806e9aaf197c0e4802f0abe07d26aac2b30192115a6a9c0150269353e05982b29a1703941594c2f985e10742139186985f465c20d9188983f01ec0be4c17818a04ca5fac36b06d2197a09bc13722952fc61b1839097df10bc1794be98fc61ef427841fda62207f228fc51f049d2f4e070806c970f039415b4b7780be06740654b71805204725b1c795089d2bf600a91e29407039422b49dd8652032a4dfc28d03422f4a4c5c1a1131526ee099802b2401265e0ff800d0749262e14d91ee930f10ec1d9498386be25fe21d920092fb0afc17b497b87e602224bbc58112eb0e4c4b5c02d03e5255616587510ef20ce24a5c6a30bd5099e13386bc91ef0d7c90048c583ea230e016839291831a8c26d472984ee164c39481fe91770a6c3154857838e07b2429c1c903e920ae36d874e904f0d4c1d24825a3f615ca411c34110450d9606f840701410d8e1b283630cbd208e34f82e490430a6c198481f85ba20763ad874e903301048f148178ee21f3c29c480f84ee0834402c0d1006a092c40246f18de2021a403c6a30bd1201603992ba845701cc115480380b24a323ffc07715f91ff628788f68ff709e495c47f988464b6a3fbc5c724111fce02692068fe31abc909406980c601a23f5c0631bdd1f9602681ec8ae3198c2b845738cc615ca0a8c07502a107f602c81fc811701cc04543a580b60e92043c073010d0f7603c83dc8747016c1d143a980b60ea21d3c05b074d080602c820083ff01640ff408980e60222046c07301190b3e33382ce859b199c16642d18cce)) (q (ReplayFast.packedGroup 6 0xe521add34711f90b56202845680170b54005806300ba165c29f85451ec63e1c783835b1f3a0eec45f435b80ba36346c586a306b63d4c9be86bc86b7017c02e8ed5030a36346c580c30162035422b832d1efa1af41f5805d00c23cbc13b80631f0e030402a801f06b6184c2048f8f046e3a542108f4311b300dc121822a8b2f002c02e859709423e541db88bf865a3df241fd35f1aed1c5630885ea8b3702b46c2459780ba018c7c384a1818602fc296449d89fa20fa1adc0c301620ff422b4359917e4cb2196c48b26650b6e22b860f0bd50b569ab8906837b202c3a888968017002c079c06300ba3ab2078c54501e2101435e40f1818602c422b400b80ba3ad4005885911b21374759400b80ba0184750805f1d323a9c06180551d3a061409e8eb30a7e3ac498f934308360efc1db80d70d46002c1d0849d094203c40dd80f300e601e473e87151d5d06ee02e80611d420304058828304ee3aa471d8ea481e70614381872f01e503c602e8eb31d4e1a8c0308ea11ac606cc0de80f11d3e1f4c40485810ae21a2c48b40f382560802078c1bd03761b6a005c05d00c23a8402f8e991ac6015441c890105aa0b6c14182d725ce04bc971800b01e203cc1d4859b0b2e4e4216dc05d1ac60cb216ac599050a4b9c97183a900160d6c1ac812f05b60b549c8c68b0db62022196c32d12054e1e22c8eb0a6af14bc42c9357270d4e363aa873304294e2e1dd8f78a70f216447880c30162017422c84dd1f254e162aa86030add4e062ae8586a64b4c94798537f8bd617a42ae858aa6fb030405885eb0c220aca9bcc5530ad94dde2c08d988b871d4416845bf8b8619342df5375830a3e82985c58126154dce17f82c6a6e319c436248f190b223c49abc4cd096a2402478c06311e201749ab8f84a69f184c04d841491e321641de83bf076e24bc348880b0f4e4d3c4788503242e23f29a7d34f10b20ef422288e9076e01749ab8f7b070e17aa9a7c859077e0ef41db805d1f364cfc7bf934f1d6e04e4998536f90164d9e3a882caa6cb078c3a04e7f9cfe3a7473e81651d3539fe73f8e8102ce3b6a73fc16b02c639fa9abc85909b94d0e031805d1d6e0efc756533f80c6017c02e8ed7077e3b32998c06300ba3c241df8efea64f0e8482c531f80c60174470cead076e3aaa459c05d267d228627d92f890b3216447e88b302564d5c351805f00ba3b1a42dc12b1d8d21669ab933100be017442d88e1263e0efc76b885900be4c7c02e83bf1dae0edc7bf869b004200444509313072a122c75b891b82723c22450c05d263e0efc0308f31123607ec1d088a0a63f1a6c031806100ba004400f8f291f124c7c2e9820f1e2a07cc989891aa63f0174031805f10b23b32470d33100ba4d0c99383bf1f39216e44c805f00ba4c7c030885b1d81237630886bc90b7222c02f805d0022007c42d81fb11c21a1498988dd03e6078c75f53638226120a9abc8d9268601747cc535388be11ea4aac2bd12a94d4641582caa69708347a848f591460b2a46dcec502763a9246cc8db11ea133c46c48db897212f446d534780c6017c02e8f991daa126c7c35345893623f29a1c0c3017e14aa9a0cf61027a3b1a998c0c3017e14ac998533fa6723a9c02f805d267704e4763533980ba3bea99aced102723ac2999c01d00220482998c05d26123e52983c503260d4cae31485c2a64f018c8b05325841a3d52990c75105994c7e09588d88f6f030405882b68ec31edc3b0485990be04ac42c531380c60184986c55d0b814c2e008801f03e54c2606180b108b14c1e22f93072452488a983c1131c514bf68f192f1802e4aca977c27710054bb632c865d03a90e8e1a983b907454bae0d9828503fd4ba62468120a5bb011490852db80320084013802d2346124296bc43d05e51c56201800986c20f8a001c1cf2565000617a82430006054400080090639000e38a87130e761bd43ff8003010d0c7613a831ca5a3015c0c98702a59f0dbc32f52cd81f2005c08e52c984fa0802963c38d009a162a960c17b02fe03dc92a50458cea19dc5dc50238fbe1efa4ced023021e044c4ce502392c2044459647b9a08a412424d902282e31ee40b852bf8d5e1af295bc609256d4aee31d82cea57315542b652738c6a18dc93952b786ee17542b652b18ce21a2a712c5031c494aae0bd8179008e02821fcc7670f2e0fe2954c6bb082a151424652a3823205fa88ac4fb0a2613c2492c613013609b2129c60b03be0a8412948b780960292443c667110d189e05d8025256620ec05e808100fe189c45b8869123e24940fd9115223a17d489348e590d2176c472529d8d0a4a5e36686a691931d9491282ca8493092446452918a22427a946c50b022249fa85bc6810aae471285ac24b1fdd092612489330d9a20ec05d80b9015e0ccc1598348a13f04ac84f507b8176220601292b2909f398c29d4249916e491c41d888124c6213c33080bb00f601fc012807d0a02052c16090b71f9a41ec12486b30eda0be416b92b3216940ce3d6847aa04b0f5c8cf5021a07a40d40b28faea03f0b3445fc759102a48d2453c56f11471f243aa489f857a043c1664897857a0b32448d2250e81223681d81651f4d2226330831b0659221e8fc8740908f202c3a88740908b15542b7483b85d2498c41d484387ae13c2420c4c5107f118423e483d8212) (q (ReplayFast.packedGroup 6 0xe8e31180c90c490e7e13c80d91b650d6e025809c865b0f0c1f9803701a6106c1a9832d07461e1c97187730f3e0df42628448865b0f0c1f9803701a612cc25c837d0f3a112216ac4b3097206ee25f8ce081e301b490880b70032480202ac6090ad9004615e91c48017002c008890100be01746b580611da63b041de83b907823b447658ed705aa35ec762930900aa3b5424b930b1d7e083442f405580be01746b48d6b0a85002e02f805d00223af402e801100be002c98480f11da1002e005805f00ba00446b588b3120235a402a939281db13b4767405585aa0cb2005c01100be0174768933f1202499c005930b1d7d002e02f801100ba3b444598d6b1202499c2cb933f0d46002c8f98ec501b20efc20d80611d8212ac02a803903660834435883710be09dc1d0839b0cea4bbc0ff868b0e56202440986d50f621c34076814503121292008c0111d72002c459890102721c9c37984db0cda23a4379839f00ba151429f8f071dfa0eec0dd835a8e4f1374379c05d0d460d6c1dd8efc85b313f4230847a8023004475c82d900ba1bcc39382d51e051bce06180b100ba1bcc7314727873e165c35e46f38a8a3c0a1cfc05d1add0d6e02e8f0885b304e400541e78d8a46cc91a4011801604e4008412983660d6a008ceb91166004416c9330802304a44808eb91166004400540218afa17aa008c41b0b2e02c4030805d0042004477b8d6f26623a0435191f31df2036413b839f072602842b3857d0b0208fc77a86bd007206cc106854103ce3c1c393849f10724b421cfc05d1d02100c99886a3088617ac90d84da825324042218eb9001622cc02e803301a623040fe839f09aa4cc478083ef0252486c2f5412980ba35bc0308ef70b2e01540108011072615f42c08ef502521edc77c439f80ba00840088d6f26621a8c37983930afa0e7a379c443243617ac998439f802200841c980830b2e0174998858123e63bd41388ef9049621dc222887083fb008406183e8825306cc13b820d01160e7c379812903f9230646093309cc71164781453d9cc614f2871c1ed0b151cee496873b21c53f4e0b581631fa53ae675c934512013ae602e800b1d1f04e478248b3801604244594d7b85aa165c06180c101624ccc5c34d6582d6033c044490180ba018c02f8ecd001604e477f48f18b0a0ace32c849281e303c4299890681e323c4483400b818602c4005845901e2018c02e82b307533d6c7ac83b71ebd0ace07882b3075123a6031805d08473bf478183b71dfd0ea6031805d05b70b6c7ba8f83078a3e2216dceb91efe0edc7cb42b3a68e0b64005c0f1268e002c031805d05660b6c77f805d1dfa01741d483bb1e121a8c2a28d731aca06ee35e850f03750ea61db805d1e050b6e99c82b3920203c49a3800b00c601740c482b31afa35ec7ad8f59084e0edc1a98f5f05b60ea49be8e8a87531be406180b100ba015400e8073019e00dc382828304fa115c7ab8f3707d602240b08165235a3b8a16dc05d00c63d6c02f8ec7093e109c06180c10f1a0ea42c785990c563d9a159c90101e24d1c005806300ba359496f8f7508463e24031805d1eea0b6c7478037019e360c0c4850f11d2151415948e980ba018c7478f750a9a3e0c35d83f3082a23a216dc05d00c6360c287937d0a9a1aec16d537d8a8a4df2211c06300ba360c1e28f830a8a108c747937da6fa1af2211c05d00c60f147c185451b060624067803705671af406180c10162018c02e8055003e115c1f5861307fa08dc7c08f3b084609f4115824305663d3296fd34701e2002c96f832ca6fb030c05893438812115a933c05f00ba3b2c815c3b71da13ae61df938a9ae7143c06180bf00ba008400e83e924ae4bfa6b2c05d003a004433681211ac906ee35d81bb0a990cb602f805d1ad635a476583b707763b4476b85450d460cb2480c0f1268e018c030805d1e523c9479383b707763cac79885450d4601740308d731aea0cb60dd86bc85b71a8c17691cf09b906ee06180b105b5022e125808a832715742c240f390221a42078d34700220084078805d0722122c079800b00be4d0a078d347003a0044933800b01e64d1c0dd832d01e224040c9842701860304030805d00aa3ac4750939b1d6e0fec20385951d5e39f474e87f9019e4b8c97382850c523ae2480c00b01e64d1c9c881bb065a03c424f83730956171c35183cf0f222044348890081e301746b3859700be03c4815432d83760cb28f9d37d0f6f1edc1a2c3450d790cb602e80c301624e1a0ddc00b01e6109c9c8934700ba0efc75b832d070e06ec29791f2837701749cd81bb00be3a640c983eb00aa076406b8e9c83b30764226539b80e601e473e84031d5d0cb60799391077e017475b894b268d03ce079832d268d1ba63748690a7331d6416853938a8a1af29c8d34700ba4e442458ea6a723004402e801d02423a9a9afcf5b07723d629abc68d24960b329a3c00b00c6017c02e93471f0a4b7c76953478016018c02f805d268e3b3424c88fca68f125c47e5343a5be3a62999d1cf08b14c7e76384a11ec14b7e24f88fc9ea706e44014e3b914615d26c5c27d25bd0b5606180b105a9358e4148738922f3d6c7b083bd1ebd128609e8efa873f09dc0d9824b0456022c1cf86f3262207fa1adc20d25dd002e00584a106b522fe8f288968b2f0084008866d0cd6) (ReplayFast.packedGroup 6 0x15caa3fd1c10d1551f60278392a67f50743b28637267d51ee326866f1c0648d40eb93b4a8f3077451a5477a88a37aaa3ac3730212124a453c8a705a104a606a8128a8e714344a15471963e14344b0546f80a201342494e01a49a0524700546d8cce3852a35d22528694e6e9cd8236a8d3199c3b7541789f6505a373c6e70d19519e30287e692ab0c544aa50998c06426495c546588c633623f3c5f90fce515aa31c60b0edd51860f28a76a06740cc3ed49cf83ca078c4e75409a8121a2aa2fd2b30b895176089847ca73715849cd545b8c0e1dc2a2cc83328af186433c86c4a8ab11848f64de5857a20046f2545383be470aa28c11327a1513e00c91e2a89b29f40958ac6944f0774513428b81c20a2a241d2710905512e15e8597059551260948fa8a8631d949129430a88f0af434086da9bef16342c3838b1bed4926186924893a7078c4e9544591460b42a21c65b0fe151063bf833ca87f4e1c6f051ed8cca47b2a1ec1e5281f503c8d2536f857a4dbc91a543ba46a202c3ea87511bd611e416854398f5a254aa19d27112a5297e52f8a66956b2a8455a8605286550de0f29435857a0b2a967c36d259d4e669cc86b2a8671d9c3ef85f8a863079416854298c0650a22fcc5570c3217e2a17c6070c0a295a70ace150d6550b63ac82cea85750ac3058609155150ae569860d197950a63038605154d509e45182cea84b1f6c3ee87590f5a509416753d1a4e64f423a9c3150ea5509631e8480a497492c345542383ae0b2aa10c1e31c55507e21683e2a83b199c6df541b8c324622a0cd36f0e71505e15e84632389505633d92f8a8270c140cc8158a823155430191fba3f615baa07c2bd26dd50361b6810523fa0fa2933c89324ce244aa05c3fb085a123423483e8a813202c3af919ea80f10b422c54058cea3452a01c69d09b950069da9234a7ff02048d1848d091e0d849fec119005d4fee33b8bbca7f3147427853f78baa2c529fac67b0a3a4be29f9c3e9085a10529f8c0c7066137e6688929117b137761c48ddc926b12ac6fc490781ee0472473c00b11cd078618a81e091fb24d4483851511f94dfe9bf858ca7df19d471a53ed851208f29f5c029005608f406483e8a7af031406393d69b8b05246e253e98056006409053e782120b329f2c30d05b94f8e15e82cea7c346945ec53df82260b329eec6690d961af2347c1130d1d36b63018daca7b719f418a86c6a47304240a4817ca3e348e44be50238cce47c2731c7ad0fb518c6996924b0e7118be731862f0c6217f481184f69cc7206c702922f1cc54f660e981c50b0d4f5e11e802d07d136be33884c31b5e217a9a2d345105d4f5625884c718f14f4e2588b3ca7a348d48f9c80b0ea21e9c8f953cf8c7a11f29e6c1d706e6162a3a9c753112d4f2e8cf8d18a79317842ae93c0832717840c94e139c2612029e3d1c710bd4f163518efaa32714748c953c399e22f7468a8511260d4f0634285baa3270e848c953bfa44a0b429dec61919154eee30c8d20a46304ac91853b98c3233aa9dbc61916a94ed62e1880a90bf118488a47f78fee217a67dc51d19f54ece06c86faa7631554178c5d705e14ebe00c81f2a13f147484f46418c821af29d6c4c309054eae15682709c4719a471153a9857a42da9d3cdc524721d029d2c829246917fe2ab86190bfd4e861888c0ca73707142c55391a40217129c5c051082906f60de91a4a70f1ebc3ac8896a6fb2d6c9918b3a90631f7c41886c683c307848d2535b87164d1e0f5858aa68b203439c533fa44a0b3299cc6610cca2cd2999c1d705a14cc63b7880b0e714c2e18880a6a5fb1dbc40592b0a5df002c44552df90161a2a964c115090649f693482d0a2d7198c8b552678cce45aa927c1cb052208f263dc4c1098612b463d516b8c0645aa901cb550c322d7a8f9c47d236718f4166516b8aaa381289cc6711b7d42c645686909fc719c433b8afa9fa74ac48d28afa9cf313042618b169c6b12dc6df4e29969e180c5ab400184f200026f9c67d1c690c76068831c8553036415441bf832206fa6aec4291ab91ca61088728811700d4045428b85164bf2420c4fd108125ee069897a9be3117c93e44f988c613e227ac4fb09e91ffe13f87fe8ff703543fd47f980b61fe20e6c1cd040d18960cd86249acb00cc6b24deb8c0639e26f4c315247d37862818e289bbf13f46f8406981c201a26e0c07500f237ac9068de900ee37840ad8ddf26b637cc329864b1b810576357815d00564a4c06383e9033201926b9c0bf00ba030c6b9852d1b193ae60cd86c09d030d842494e638c7213da6e7c07500ee37126d9c9231b66224a6e0c5990b8a24726d9c6671b66180443f876700e601dc277825103ba219a6d9c6010c22244c6e78dc09af70c041a64d6983ca094246fc1c32565235e26a88df06f6235a4a9c11324fd25161458208920300a400a81f291d3070c10348c18cb61702459c1b9259121de8b591790bea44e2438c8711a66182466348718c0a180c65f486b9fa63f8c85844a189423b1a42fcf9724063e6a41cc37b06f2283241bc0d3083e08aa3dbc501249d1e7632f83630f0f1594017473786160cca393c5a725ad1bce0e5873686ff00f41e2856b06fd189621b85288c4703f46de45978b2e188c4a481e312a5188e0ee81df12c1165e49c894503ca24ea2a1c19d0661))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc209830d0f8234f441986050c0e4c8c55154cd9a8e181c57154cba99618143038aaca9972b7c3068cc8a887208c273836d0a2613ec33386b310361dc43ac91b1245e1f3ca6494cb2902515c1eb8ccd198a15742f08cad0b12270c0eb81492885532e27d86670eca1ed4a6546ab8bc21aaaa65c5131a22118c9118bd8a993183c90d8413088614e499fc4ab091a125432c865d02ea1fc4701482389ce4cfc35886011045531e3038a78a67f4cfc2735197888a465a99fc51309f6199c359881b25ee1d64917830d09f64cfca61865d265e46e2411c5130ce2388440588090ea21d7c8d886c9061a530c8dc8149060e197432d8822a987117431e94cc8fcf0f5c3f344e789ce34aaa21c7f127fb0aec165532f82920c1a78bc64f090a1a922fcc6590ac2157c9fe849289cf139c69285f906da3c5a85cc1dd05953c5e1c386af159a32dc9978d2907ae388c2c18a3925ba077478b44e79a4a17e41b684e7276a199c65b83d709fe206c67f922f27f1139e333860f08261ae49da84e69c3f1614a21858c89cf34a40c98cff07464eec690851d0fce515c416876f09ce42e40ba8625892a124c34e8e1e8bf34ed42fc8373070e4ed43338cb719020f5c312532f959a32dc27f932ea76b181c566533388ba12322fcd3330ce2183c71086671016202436e876f236217e42ae93b5178917e69dd8d2126e2138c2fc53338cce4ccc27f8cb6a6671acc89c9331267e1d6425585c70cb212542c481092665388691a868d0956171c71054678b8216f49ffc43d2401189627f876722724cc43cb852987920fd21b6c08106da10dc31285291d0303140d092268d7319ac30792be86df15742f094c686db1ae41e8920d1d020db41b794b907ca10e49e48ae50a262aaca338ada86df0db474081fd07a2530c5738a7d0cee0dbc1f3802d00324ffc25594c924690dbe1e8860f070e0dbc2c285c70d1a5326405875f233e2b1aa61c36d1d021ae45718a7907a2199ca4094c90c0a2aaaa5cc66b0d5e183c1c3836f0d7a161434e940b091a125420a817529710db635c8e810c0e199c1e894c309f61acc40d8759245e467c1b64e358cee38d21b6d4cb07ce0db41b084930212225c5de54cb8c1e0e1c1b7858b03ae50d45de54c38c0e199c1e8948189f6206c91787670fbe144c27a9115029218e431a85fd25f2086ca404e81959a1ae430394c30cce1acc3ac8bc5057a532c74054cda7ce124aa65c2bd0c1e0e1c1b794230b15530e35c94cb29851d160eb8744a6cf4d9c41654cb8d5e34ac27f8cb70c1e388c6948bc529934ed41b7c65906dd530e56694c3265d531e9e4939d0b813a0616683e702120db474053f988c64fe2997c6670c0e1acc37587590efe34ac6228bc5057a19f418a82df265e0ceaa61c60707a2530a9dfd3bf0e7d530e3358d2b09fe32dc3078387257e1b440c98d210fce4f1e28e8cfe8d734f1c35c8d25298633b241ec6670eca1d9c91284ef059e0944041883ca987140ca6154c5821205e2a61d47b0cce34cc56e81e50eca4894a1a8bd8a9830774a1a54bf8cee5072a5dc2bd17b14f1e35c8d25297652fc69e93c6a97f349433586af0c1e1af467694bf0d9a351aa5fcd4907a23144289885f0f8220cca5ecde917b14f1e33383d109f633b49e38d48a9771ae469283d119da36bc6a454b98cb219741b687f107ce183c2c554938d5e00bc161879c9a7b331c3068adc8d731ae469e8d2528f6524aa5bc5111a29524e33383d109f6524aa5ac2cb29671d443d954b18f7a1ed49114d3d9a7a0e1ca57c36107cd34f61e88d251a7a13ec3338cc715ba1834a49d49308c63442a55d43517b534f6692860f07a252ac24684ab1a8e35240c985131a7a323c68886790742118c8cf84a3295b1ed43de54ab8c1e07f433680810cb211a42c5858507d202dc2168415009202748d192bf038e05d424a869d1a8d385669985d5191d1ae669286b91c2950163389404a9271dc43e0919f222a345299fc493091a0424255933ea8f734cc3058adc9c2b13eca5286671c294f8633a941c9c2b34cc56e8df9a7c2182c456436f870e124c30781fd0cb615841b7949107d203dc063842d2926056235ccd250d720f9c27d836d06de0d84411c493091a042425588230c024cfa411c58b1046161235cc60f070e1ae41f4836d06de124c246858b0b0a0424255882383ae171c70a46b9870e183c216841507be02dc0fe866d0102208c249848d0212011c255947b257e027408c81750d7200ba411c3870c1e10b420a80c9273634940fe866d0102196432e858b0b0a012495f91a3038e0c1472888231bf152a639c94a7a386202c31d9366a83318dc47a53b5857a0e1c3078e030b0a075c2e394189c2b4ed43484d3f83ca385269acd3515be324469f8bdb03ca182c2e59435114638aaa52c4b7099a31da843cb9518fa14440959086a8eb0794a3a54a3862a4c8aa50c1e503c6275a3a9c10f034a1d4aa4fc51328ad52760f281e313c1526e28e85131a01526627f8b1ca92f13ec5a55495812e0e2420a5493810237740178361082a05d4249549186160c1ca47c293046d4cfe330933e997713ec65d548d857a407aa45c12b03ca420aa44c6611b7d32ee27f8cbaa90f19441835485888a14e26e6c6611b99520e0a49481861a0c228bdc3c9078e0f048bd54758eca48943eb82cf28ea) (ReplayFast.packedGroup 6 0x1e662308667057a48d440587510f4e200416582d90aa24f32343cb9f0c0e29ba1fbc6670ee21f3c26194bf28aa0fdc1ba8b951b5e2e421fbcba517124bf428983c50a7104361b6852902c232d408641519bea0b62086c4fd0cce0bbc3b887990f5a1f045d48bc71972320c696890d1216336469394e3057a0dd433e91cb238a0f5c1fb8687031e156c2ac8033021a003e0a88713001d2ea68d484fd0cce1dc43d694bf17322e3c1ba82d88a53534c2948ba91761116e22d92349763199c6538bb1099a316c6394ca799de32944118cf69763199c65394bf1756208c5d84ca78cce316c6534ba9975218343028ab6975332843038aa08a53534c3338c9d19c22ea46718c6919ba4f641eb86771b7e1dc49988799078e14a2a74d1c729c950be1eb885e964350bc5908a60a9cf0dd4a2a54e588c246e2a71ccb919b246ec69354e1a3de36ac66883d71a95537e23091baa9b3005c0168390a9a713ec27f8c9c98db438c3f8858698b744e42668c5b104631b26d7c3d71b5d52e63598759059618dc6df51ef88c247ba65accb50c0a181c5524cb5996a183456553d9993a181466e515d8ac2157ca6450d5a1aa455c88c915922a6457429985991a414eb6871860f0b0a161c1c181c7299117be2f782caa73733b43038ab8a523183c00c809707164872903cdcb03da4506161830485bb0af433b82dca26b45048069135006a0c72871c65b0ac25242740c30706120d0416190e287f3183c33586af0cbe0fe416291fd07d2104403d9443017e03041984e79824205e270bc2a1067133662308ce08d0f338427e84808943128458b8b4909822cd2250c4a11cf2133458544a1961e131c59541fd81723a02048c07b010202bc05e9206803b0db40fe809100390d0603e801b29a10b5628193ac81230e2c04882d52922055409042d5858a0482048c38b00c700a4090401d8c1e07f41c1838b183e007403184a10d720b541a083050cb60b0c0f6858680c74f64871401d983e128429181fd07160e0c35c836d0aee160416a834102f205fc63d81530122385c203801d0ca21a1c2d285ab060a11040dd90e2803b15dc1b685e919b2532400e846d00c53366014846d07f131ee03086f309af510c18242d586da030c26b817f032a3d820ddc01f03aa08cc06540638cd60fe4a4991fd00c2018c06086290b89030e0618c7b09a20b5466c40c3837646a406150e3a9be53220ddc1bb19a5340690085be8bf301f405c80bb06625342250c6d10d710dbe03e80252921030e64184af1a0102c605880c283fb183c1b786b90da20db426b860f243a01ec04b8091032a17e406194c9288600a48718305026a0d0425040c3818607f422c840ca1c71b44161830506823d822fcd39b018208cca64436f805a00642af90e286db17e41c3929108aa34f41b6852306de2d1a948c5f9070e536259dcb3b15ea465c2319222a32f144459d4c65967a4a4457b47e7899e12e458645f998ca0db42fc8b471a7a148c22a836fa3261f9c8cb8685241a0dba8cbcb2316ae2c541eb9196a327144c2888b408fcf2cf45918b5716be2d5428887e68c4b2cf45af8b1516aa4edc8c945f98c1e1ae4a5c86252436104c08d94d30122123422c869d018617e42c254df818208daa6ecb3d26462d7aa6dc4d1168d319663294d986da2d7469e8661168e13ec3b7880b235e2cf2a6bc9f30bb62c52a6ac661216131966328c9329a7183c32c865d08d2380c3f8817524392c863068b20a9a30c1c184807f2885533e03e807f06115326a21802f296f0554a4848e38016238aa21c2c3058a00ba60fc07d183d17e6307855f0bf201ec90e52378cce48da91ec2cd0ea248f29fdc81b245e270c27b8c2d07ae30f291ec77924794fce0a48178a67f14448e5521da7e6104a8d9c0df08b13886931819b1d01345633a8677176532ee40d922f2375324e26e848c98cb137424a436d8a460db2411c3d729010fe633586af0586158432f436d87f2139c1b6453d8a7a18143038aae8a7b2b843068cca89cf35243038ae486db0fe4273836d070e32ec333853d10460e1c1b987670f2e38842888463096a472c6324823992612d468a453d8cce0e1c1b987670ee21e5c3e788230a7a388671083871961208e1c38ccb299e208a1b6c36d1976199c6a489039a3214f640d922f0eca1ed4288919f08c60f5c9118ba486db240c1b6860f08264cfc27d860f2436110c33386af0ee214f43e794c90a2246cc7118d1aa36706b462049039a92240c1c38cbb0cce1d9c3cb838706e6333c710c3d707ea111464b4903920632ec26893e11a31240e307836d082613ec3338765101a240c33a8e209207240c04b807b0c1e13442fc85850b8e4fec6e64823a96e14e21fcc823070e0fe469ecd3d0c0a181c55543f99046139c90e83f90cce13ec3b2881b29021ed48d883d723660e1c63184b5070e32b28d9c51328ae0e1c6668cc5195a19ec23186c50946185c1cc93c887f3208c27384fb06e6199c28986b310361d649179443299e0fe4041817b02fe052408491b309e5533e2228c8ea8870e1c663521d90460e1c273921d09f6199ca4083d7227212dc2668c5ca43b19c433384fb0eca2034a5292349047139c1b6882328865334300866b0d5e1af4312811b243a1ac428988590bf216142c5869d03da123416181c7038a11740a48175060a)) (q (ReplayFast.packedGroup 6 0x44e2060c1ad28821aca058c43707c90076058801c817f10b41f240b1817e0db41fb80b10bc202fc1b680c10d721a745a38b3316be2d5c15883a3276e2c54260914914c62c1c15089f2816302fc5a380bf06da2ccc060860f012202c41b9850308c20fd4260847b0f4a48bc273851323de21640a4838a89cf139ca2a43f58a06199405f888b14aa2c64589838b0c0e144c0a494e88183030405f83f516390fe691784f287eb0db406080bf163619941b6810d01820fe405f8b21164e2c04289881b236237a457540c1817e0db45a383eb021a2ccc1f58b2107ea030458943f9817e0db41fbc6cd0d722d1c5918b21021a2c5459983f589821a1a060c3d70cca1184a4083f71631018e00b8062817f0db400e80bf0d9a1ae4086879901820fe469e866710361ec41fa86670eca1ea440d87b10d9a21f4352866f278652ec3e543f987f20db400e80bf0d9a1ae408680c10cce181440d86b3245e1d645ce83d7233e217c5638a3329822ef21fcc36d003a02fc36686b9021a1e6406086cd0d720fe46658ca1173e19f415e8d3d0f97144c2308667238a4be440d8551061a48bc8f78149290e215a1fcc6cd0d7234f4333881b23622ad433386cd0d7234f43b287a910361ec434286a509560fe44814799803a02fc060836d0d9a1ae408685e11a7a199c3b7882d15761e643338b9d0f96208c64b47cb89821f2a5cec82319e91f2e22286670ede1f2c29c94e70a2633d23cccced0f32323a55dccc7156b333ca4f8cc49543335c25a8c6e921b11146374903993603ac5cb487d89560fd41fcc46128b90fd65d58cd501d7118c2889222817f03ac060801d06da0fd405f83f9021a1574342887d0cce34f448148fd87ae4f2a43ec6671a7a1dc43e0876f105a21f4a40814907ae215c65140bf87ea03041b680bf021a23f467a8d3d08c23514333890d057a2f82486d0b717c123f63338d3d06da04343b7882d2902144c1eb9457186237a45ce40bf87ea03ac060836d252202fc0a48c9900fa02c41b9866709f61dbc3b8882d0f822a8467a846128aa13045ca93a9191902c6948860f016245742c2487da90247bc28983d7185637a45cb43f581d60fd406048578cce1d943d486b30eb2118442b86bb0d4a12aca62847c90af31b42c382bb28450fe600e86852626157430792910716161c2c2809102a60e0ca649207038620842de43f589f6199c1fa8d3d18b50fd61b69291017e05241fa84fb2736139c28991ef0ed22ec205fc60f017d0fd627d87710f8233b48f78d4881d700741fc8d3d121a1784060866706da0584177810d0d661d641fa82bb11fa01d40758ae521722932075c6671a7a1dbc41688570cce1acc3ac9237156a2aac53c887d0cfa11840754ab58596199c0ee84610a26472c51148fd8cce34f43b887c1156a23f467a4ab58cce1dc43e0876f105a1784550cca710af4ee461d93db17590fd61fa81490f2e02cc95543f59a7a1dc43e0885707ea23f6a6f8cce87eb0fd455d48578ee21f0465383f5156a0f5c55047978616387418343f9803a1ae434f869d0c1e024448685e101820db494883f902921e5c32d82c303da162c1c1944311fa21621fcd291003a1ae4349860f01220db487188570b160e0c7408c830cba510c98483f89907320ca4847978f2e3266358939b09ce181c8f7851315b61f04a2c47978cce326428187710f821e5c5728ca78a0647ba3cbc6670562329c62b8a4d0f2e325a653c5030ee21f048f74c998cce13ec55c83f599ea206c3e383f519d524364868d3d0182199c1b6810d18b71dbc62d4c83805239e262dcd49105a144c5d8cbd91bd23142486c0c106da007435c869f19da1a74486446d805200b4236490d85622b746288a49191e1e5e15084c12285054608994328183199c00e80c10d9a1ae465a81510d661d645668bc5057a1e5a0a8c01d01821b3435c8150818334ac0608d2506da337c3338cb708c24f1c8e5415186da2432060cd2b0c1e05449488bb1017f387c1c58383017e03041988e8097634a4400e81510cce2ec4692860f276a1dbc41690e30bc2215c9dd858b07063a0418691891a410e2e3078e1f071602449d64151976205446928667276a1dc43e081491a5611849e384f2976313f40a84ba995da38d45944b498ede20b43624b17a34e2c5a595c43707c52c5ea5f8bac921b337c2848cb6921739bc57b48ad9cde2bd2420c11310811e5e16581dd1471156e15e92368a7b132ca2845298aba1622250c6751ba10fd68ea86190aae391a075c6670eca4894a1a8039057a1dc43e080110ab6472c3f191bb031e1564007c0eb001d05461b68cde821b13f4a69401d803a0434590836d0942054427d8529164a2c5c59a8b5908c20f5c1fa4529821a00741b68151094214a427d8b21267214f43cb8e6f15d11e5e230837507ea0b641eb87ad24122bd2343c46106ea11141fa82d907ae1e9c8cb8dfc8a7b2c847378aea8a53043400e836d02a213ec59084a1267222b48d28aec82a3128458e8b0f15e22d240a88b2a821b007408643f789820fd61ba844508f60fd43cb87aa82a30dd433b8150821b0db429484fd021a0fdca658667103646c43b887c129c214f434387998982539a343cc99285e324229ec667199233445d194810cfa144c15e822d0be21b121fbc4c307ee180429e86710f321a1c306860514ed) (q (ReplayFast.packedGroup 6 0x2c0c2588b450c06198c57884fd1cdd2c0e0608d2888fb00743128b170a06198c23e84c3160652e40f284a115852c0e58b847d0986140c33180c1003a38bc85844ad8cc6242a23ecb170a06198c0608b030eca48943eb847d095a344c56281e508ef37ac23b82d088fb198c28180c116061d94912847d28aa15542b494aa88fb198c2818765244a1dc43d6846108fa04245829435109e07945624b05a7e6273a581c5030cc6299459f8b5928b614443d687c129ca3784529c1492989279e5298b051606279c717867503be2c6a58bc0c119e6007431284fb0cc62c5c5d44b1b8d16470442249cf97b629ec58d8bba87f30fe43a748fd91fa2b32060c0c1003a347c06089cf1a492f361868b5a97630af49a84b5b8cf6118c28e8e6d0d912cee1eb93f8939f03044e74ab5805252da4e7c9cf1599286627e8cde939f155447ec663178a2d1c67f81e5057a118c415c683105650d2450c4ff143917c634182bd105517be04b817e8a6b02049b044e7975650dc55b422d857a4f7a060c0c10d9a19a400e84e71142144c5a78667045a34145e684fb08c6273c29a422d803a030427388a1169e1b3433489cf09f6199c2f7851329021dbc41686c50be208b468348a19a1234dc56c8b5317a2118c28884fb0c0e199c29ac76f0f66488a273c0c109ce23f427d86630d9a19a495f86010eca489450c8535158250dc5db45358a26198c40d922f0ede20b43d984631386467c4508149045a086c31d8535244629da50cc6630cd21b3495f86010eca48942aa9481045a2b0ca1b8bb8939f180495f483d83ca0af441e48fd89ce03043668669257e180427d86630ede1d943d988fd08c614449118be091fb2b1c5de81e528d5213e15e86830fc5208e2888d1889cf007427384fb0cc618943b7881b0f6648bc59d86630aaa2cf4231822d2229139e3318b4116b6180ca4b84630ede1ecc27346ed9ca204d401482c52921030600e80c10dda13ec4458c49109e144c47e88230cce2d3a411c76f104620b46f48bcc91fb222c6558b1f0cf6199c97c83151735213e6618d371a122d4c23185110cce472a376c01d018213ec331888b109e1bb447e851310461dbc41694bc91fb13ec331881b245e23f45709025158d23f627d8663103648bc359875911fa2d6c0f2943517b91bb6445884f09f61bb4289866311161dbc4168de9174108b627d881b245e1dbc416867b2646270c4e7822c8ddb198c376484f8cc6213c50c8ab510462a3a55ac4fb0cc6208c3b786b310362c1461e882d0eb248bc0f2932313860c340a493fd060d286628984fb0cc630cc61685550cf6118c97c93fb238a273e186814905760c1a376c4fb1962144437648a19386520c991484f9872310455a8c52818300740608625a8f6181c3018ad4818303040a4801d0c4a213c2898c491a0e270c3e088331bd22f3a427cd09138613ec3e087710cce2d4a337c3730ae5189631286630182052433784fb0ede206c416922f0a2637a44e18bb88ddb06b425c884e8cdf144c61f846313861ef43da9223170518960608663029213ec40d922f138634622f7c67b0cfa2ed229ac1e5107909466f4923b2869074e0f285ee818300741288c2b003a09440e98b4f0cce498c0bc81090576148c312830d244e02d4064845905c60304289853484a300745d881d302f204241618523003a19bc37688a1061a0c2410d817b0106490417189cf04a20c5453c48a18dda19bc33181d302f2042415d923d114114d68b790dd0a6a48da450c513187e19ec45049cf8a26273c87f46ed8cde1bb4583831515ed1bb633186ed29b919be0e9817902120aec5af84fb246d074e00e81d31856074c0bc8109060e0c3400e8625969e199c641851309f632320e9c01d17620c1ca48830b03a61e5c0bd8083005a19a46188685018e0bcc0598029026a19bc331817902120c3410d80170fe2148c00e8c4b25d2102c20391e30c4a4afc34987f71432316c1288a9a98b74ef4418c8310bf5286650c8a9f03be421a625c30729220c2c35781d30f2e05ec041802d0cd230c434280c705e60e8c014813502f2042418686f30436148c34a869b0d7a10242058c65189643541288c5b105a1f543a88add05a215ac5ce41d3803a2ec400e8523060e0c340bc9491005a198c32781d3076218940848c6d0cc60c1c186830b043605ec04182510dda316a636c01d0a460c1c1868179292200b4331864f03a60ec431281090616086c0bd8083189709445724625874638a43128c6c83a7524418581d30de600b462580c70f2d17ee2aa85fa98974d549c840c198962b640608a42973b2e744224c8da82a341a641cc4b17a20af491e4c6da6fa1bb627d86ec98b74c8c561425183ca4efc1284b9183c62e42618c6af239a5242615d47b0c0e2b525d8c60328f52e7e6ee838128852e760f189de972350d44518844964f0794590c8f51089030627d80c08e171d443854b1da38e270a2cec1fb0b392c6e4e187c128b52c4e2408e6325712c060f288c895532aa4a1b8b9e95d72e4454d8d3f16252aee1bc9454956b118c99f4903857a118c9b5488ba85250aa43ec4630a2252c44e1485f97ea0bca42cc6632821215e73185748f97044c938479982f205ec343c0470241139e5a08afb2326488a260c29900050fde26484b318e90fd60808134871752b48cf436d8cc2) (ReplayFast.packedGroup 6 0x524c61885e3192117c622e864f0cb211a42f84c99890e122c0ba92a8978752443cb817902f6005c01680b3018e122c1f4840d01412c0624581750a9a4a64207431d89ce1abc00e866d0d7a18545e184d505de0b9c0fe815306020cc4064828d05360a5c2968d47063a124c202854c863b13540b0848b02ea15341fe8c9903de0c720fec01d0d5e1e5c0fe8b00993317ac648c877293a38ba5e1c01d09ce135422e864f0cb211a4243817902a60c042f8c2e70662032414d829707d248042e28bc30bc617c443b4c8d85ce42748bb9169226e17d45ed812b1a2531b624684050a9d319e3288e6886e3196c32e811b09160dc4a214c4b87ae28965128aac986343ac88185f521f530b688e81b322690c7687390ef1fca43ac87b81b9006e0c725accadf16b22f6ca458d1288e7197460f84728a6b10e429a45f18be238ba5e1cd3516b12eae2ea85d7142d2e7e5ab8add287a2f62582c51d16092e2e23a8a78906b0c3441a4b458cc637e2273c62509ce198c8228b4509fa36fa5a2d04515722ccc0f2936f17592cc627f8ca2961f0c5419c4b0588c64882580cabb02f529868229234909f2e8c66884e1186d139e273884f14c12b1e1bd8ccc95771af4204854c94c30aec2508a6111fa17c2530c663166a2d6459f8af911fa13f42aa936a93a707944e9484f909e007435793dd0c0233b427e846114c1213e563801d0d5e4f7430082bb1576298c23084fd0aaa198ca2a876506f22a5c4278a6c957713f4580846109fa15543318abb161a4dac5744af588c61b6a563cab90aaa2b1c5994aeb8aaa319c4158b8a958f335c5d6882b88c620aa512c1df144911361ea844c95332b8c0f28b5c89c30794331867d28da50dc12882bd0eb2138431f4a618cc647b41bc8aea818313fc060493589fa03023d9c67b0cfa2eea273c93514c22a6427e8cd5175619ec28e8463025612943d9875109ce2cc254cc4fd19e12986331855514c213f466b8bad0cf61474231812b094a1ecc40082bd1665298627e8cf4946f14b4228854e926b189449a8a370cc62aec0608c78946f2aec64b49358cc633d40608cd68d8b19ec28e84631cda1b12415c663105517c63318d4715c6345c5828bdf0aaa17c2481c61527b923f623094648f0f114c22880ca8183147451b401d8182007461844ad862a2d6a00ec01d0c4a12b406084fb0f0e341a3ebc2bd158e52fa3c3c66127dd12b600e80c1185911ce5cf8492818303043c382bb095a11cc5a28d2715962f0c0f282cb0eb2205433b87d70d1911ce256878705761974239890311fa12ac247848d02120dcc49a8c3309a62a6249ac8fd120612b42698b0e91fb298448184730aaa180c25687870cba198c49a8a7311fa2af249ac935178929863c384ad12060aec57886770aaa198c91a880b1002118c59b4903818234a4256c0c1095a240ca5284cf1921240e27d8787095a298448182bb003a189433186b30eb20b2c0f28c8c9207298425680c115be1e1c25084730cba13ec4814a61895a298430580c116b22bd433184fb1cdd30ce0f294271bd52b1e2558c99091d20f65638463189512b6239883d0aaa180c3c382bb0cba12b427d8c3309a231b2619c66328e912b641e84d109592c063318b00907b030461985550c06198c41e8a7b158a1a0ca0b483d98661e1c32e847301820aec0f282cb0eaa1f246f5837319251e1e41e87871a49326e27f8cba9933042491b4c53a83215ba47ec463097e11d23c3c555107a23f22b1c5630f0d1ed6301882d105e1f543da884518a637aa51bc4630ee24fd43e0830d265e13ca3ebc5d7146d11de3b292250fae11da632c51d18812c5e1b99332915b0e04249483d907a134463288ad107a007458b4c8da97e29da58bc4fb162e2b0431293e0962f198c3058b1698cb22b441e860309f631b43018c649907180c6328c6da7c252fc5384c658cc62c5a620c80b10121d7c8d88e0109e5270e9f989c2976315543018c40915b20f4268883d0cc62ec4530860b09f622b262dc67127492ec641e84ad8c0613ec25640f381e615ba58ec1e50c16198c5d8845d126b079433b82bd05961d543ac87c9102a15cc49a9234939f124c1b988f591ea37aa481c66303ca1d94337c7d7244a0b4416581090c7619bc249482b83ca0af4415483d818230cc48181491079240e27d84a10cc6240c0f28b1d1589240e27d84a10cc61d94a3589ce907b030461984fb0942198c185821b107a155462d81e514f6240c562483d89422b7c41e8bda98b730cc27d80c10942198c3b2922518b650d453d4c5b8cc61d949128b0498a70eec2514b1b8c062c6a625c66114ce11d453e4c418bae514a61ec2bd0cfa1f8a28fc21b06020d3414f851f059530ce0608b5c8943182c3018ade88e711cc2508c31803a347a250cc3108e600746728503186619842508abe986730c400e847319ca130c2818c32894318942504c339a6619843038e6f15e64f845da4c3188e60074616c0c11a7130ae1ea8448975303642254b1783ca52e2582cb5d286e2f7a079c7c901e52c0e0dc873b84ea1cea23ec0d904f64a0223ac6771bc911ce23e8cdf16062c1423a860308e62c5a23acacb19fa2f0c0f284b1281d11ce68a86630aaa11cc0f28abd14e612c422f8de488e750ec239847528ed2c5e33187650942489455e943717652c1623e8cdf166e)))) (q (q (ReplayFast.packedGroup 6 0x2bda0ddcb4115f6118c09584a50a1e2aec6ec814281831abc00e84e70cda002c36786bd0c4a030430a801d0376135447382b5057611cc08482c917b6352c689867d160a52cc16642c99a9a1ecc2aa8663059a1d3c57a8d16856b00740dd84d5056a2b7c5ed8d4b1a26079433e82bd296a2c1215ac4d515c6135436781e51a9a1ecc15a866f105e345c0f2851d0d922f7c18682bd060e147c18242b589aa32546a687b303ca155433686630d5e1174243817f01062aec410850f061a1b243da882f187a2eea060c6af003a139c336800b0d9e1af4060861484a31a0c23183d709fe147458294ad09e1030606081bb8d5e007433686cf0d7a152c71081748183007426a8b5c8017030431282b504a2030427381bb056a2984405875100160aec9f38472856b06ec06093f71fa6202c15d8b571fc6198c2aa880108c62cf2128c663056a1754348880b101a1f543a882c904a21d9215ac2b509fe320c5a28a9a8593198c2aa8845256e07945518a6f08c611d215aca95287a2e220e9c555256d06ee0e980c10466139c06081bb03a618945cf85550cc61a44079880b03ca1f5495c8373091a11745c542338baa0dc4a1e8b9283a706ec060868927ee0b9c2f591748377189406084e703a606ec0bf8195056a1a2433182e714c2202c3a882330ede094627f8aa88467298440587510faa202433185550466211495c81e506e60944a6186710db60b2475342b5818206ec18e425383ca52a20ddc0c1173e03040dd82330aaa030427381d30c4a198c53080f3101607940f187d525720dcc249845d08ea272a119c5550baa0dc463c882b172506ee5ab80c1003a139c9fb8fe30d16202c36e87d503a618941b788452572075c1b984930cb208cc35d8545081a52545e183d1281a054c6d681bb1c8508ce9fb8fe30d16202c3ea92b906e6124c2f7866d03fa054c23486590c9e00749fb8fe30d16202c3ea92b906e621140eb85550dba1cf4977836f0d5e468c0dd830518f6086c11985fd0bf61e1c1e88617081e020c55d91b50b8a2c1c9db8a5f04a627da0ddc5e306620a5c06481ba84a32abc95b8a9e83a7074c08480c1063a298440587d50ea20ad4312855504a2079454e92b715550dc62ea8a9c863b198c312890b09fe2c8a0e9c1090182074c5ab82b50eb2205453042b5859a0b4415e946083a7030408486250aaa074c530880b0faa1d4412881e517562e72128c0f3059e175415e8b9283a7139c12880c10d120b9c97781d284a319b400e81fd0d7615145e141d38182139c00e836f0cda1abc0a98c9916021af4229845107fa1e1c9fb86250d12074c182938f0bd6279c86f9145066e453a0e9c293053617ac43b400b80162264a1e886e833b086c12841758d7628dc2a540c189ce03043128371033a351c33181d30cba0aec247848d02ea04241b99477246e13fc51241d3803a139c060862506e206746a3866302ea0c7417386ed21fa1fc40a981d30a5a032421f84371b8632320e9c54922e6074c24a817f01be286a0e9d0fd0212046c16881f50eb200b435983e709c645a20cec01d09422ad41f5852f05ca0674710852d0266032405b841708a210fc21b8331056a45348a1909d21b645a48b69177050e064406a805700f207620cecd47003a12841728ab50aaa198c2a4940b08a22d740ce8e5122e645a427481d324020064234838125d2123a0e9d09d22e645a48af84e3093e1d945dd8c3d1a350676183830b0f2e05ec10d819d0106074c2f844a18cba12346ee838111ce17e4a214371818200743658c67003a139c36586af27ba030430a866d03fa152c0a98a3682eb2cfc5b0851d167e354459240c189ce007433686af02ea03041b886150d7a150400e817902aa054c099817f0106135425082e71a8e13942f881e51042197415d89ce90430c1410d81d286e30304273801d09aa0dc4473847286e3139c00e84d502ea2d74182821b018212840bf808315c6074e64881d28183139c00e84d50942042408d80c105760b0c0fa86ed05ce2d642aa837116ba48dc27f884f15590dc600e84e709aa046c06082c303ea1bb41738b590aaa0aec0848175094219b4357837102a6326435e8b010a7e0ff427292370be2079487f84e321f5139659f8af9213e2d821b8c01d09aa239c161865b0ca20aec0848309043601fc379823701920a545ae85eb059a16f43aa83b30fbe0dc4128c3d10bf90306273848702ea007426a84a10cc60c1410d84e501822d7418e85550cc619bc3f487650bfa13fc2718cd1186e09445d144e5803a139c26a8175060e24bc08c815302660c141b7811b19322c04229853f0f0e478c11981f505ce3c445ae81e50be105d6273801d09aa05d432e82ff11ce178c272847311ea05f22f1c0b501660cc2272c1750586139c08d81f50212007426a82e70dda0bfc15d84a10bc62d7491b85f103ca42cc27290fe8be32b14573909f14f5178e710852d01920cc2060cd4b1a260304664431d8cc628940f28ac501822b9a0bac4e7003a0c742a286bb09aa0bbc1738d471786054c1808331104202d4064828d052e17c42f183e502ea05fc47aca1b092505d60b0817503de30c46258c2c8bc7139c35d801d0a8a2f0c0a984d505ce24bc55a836f0cda525464c817f09260dcc1c084032992178c32681bb03ae2d7447a8c91857a2f7a2f1c6af1aae) (ReplayFast.packedGroup 6 0x101406480c72526056401480150056040c1c983050c2208da6d4c6cf069936860b2816b1d35366e367866d00424b740b08165140635ce21889070699355e1c9802b0239280e0ae8d6c920f1af42028a028adb15b4245804f25ba241a6a8c6cf171b152c2188a02920f0584483816502c2047407a86379dde04f475d456d82d64b743368d67239e15b424784ab0c6e18040b694890cee19d45c64d35909628ce05980c708ad15b696e816b02ca058436784850ada152a31bc16b02ca058496e86cf192a13542a5848f0adb3ae474d40218d9e153c26a856d192a4b74367854f0a9a260c245866d09aa18dc0b58ead1d620efc0108eb68c6f05ac6b391ce8adb4b740b586cf0a9e122c6b3866d239e34d40b5816d25ba1804367854f09160dcc6a886330c6e19d463e8b4114660b342ed87551d6e1f242be856d1a11354630086cf0a9e12aca444cef802a33ba69fc2c105f134d633092dd02d61b3c2a7848b1ace12ac0b6866d227218048e74d2794c64cb45444d1592f6394481a4d13833e212a52fca5f1d493416028802f070a07d2678c07700ea3f2a677c02b0725139e016802b09cd1e1609c8fae8df31e1437c4ce381c601b24d7c04303e607b43088584930b26bc0d6898499c3038c22c819508aa10b42094cdd8d96153a66cc55d0bc2161a148c1cb05224aca66ac8df008602d48f14c17984a08240808c16999701040904afd909604d40598afc999336a41d28007001a200a65dc28f26d2477a30ec6070c3914e6215841f0a7118862158620996b015c02c82e099630a641044ca782264c8264cc4cb0a165222629cc990c66314a64cd4a70d19324608a850b27a111d63338474991b12aca074c838832112a0fac05103e931ee35d819298ef04242474c73a3461232636c5010edd03f6028883e80bf017ca6880fd005d319e2cc859322c5312e5248c378c0a288a618c67d243248fa496c3070c920c2403f92bf0c26489a0c5c22f00390236210805b00f2062c6dc92f325f624b40a5808c985b184c1584c25839e081a1bfc3ed06fd2f7603f829101951e3e3d3878e97b74cb49348de0978719ec90c9322977714143b74b9f822a225a5cec2bf05f1128e22f84a297173c942cc8f5a96cb1844159858a855309ec1544b618136357a2fdc6030bf52d66367854c968b184c9ad4b278c064ae258ec60f1c05022e068808a93cf18444f347f18d5e1fc2008c66700212c663309336961b198ca314b018a72389c3644af9855a0aac0654af589fe1d923e5c953057e1f2a1c8c04f07212bae087901e95bf351c3028ccc905320a49584abb8a2648fa55ac08f27552aa6025804f02ed2a8e05a928a954301ec0408412868302e405d8331068129ee06d80a094d313eca4c4a618abe0e142c2400181a2000252fc1391d8928de2359254944b0f9c03249e78ac207a42c349dd82fe05ec07b8e668883148c220473d8e7a31624eac0c707ca01924e7c02f02aa5342127c221049d25ee77d933b1d4d00ee6bc803b1ac124d615f8898925f0e142348492921718dc36448f580fa01fc18548e7a26242d4875483f810220fa457c1a1060d229e18a831114d1226618882f8904335e403288211ae10a26144823890ef1af4457817a90df088417b403ba4f600ec1218d7690ab00dc4bd484f83324952423c0291b4121166b9817b02fe01f43f880f710aa013c032883f86c200ba41ec3e70abe0d842c5482f9d663a3c769482b852608f2410d1f5107d1fc6016802924aa4a2406387b587d20192275c6f7100213ac17c47b38cfa381a39ecc25061e2f8a376c311067515068a691730d8645da271c4e30a8119be1888b648a3f147c78845fd83ba1d022fcc1010cbd17c605a80b3065d0d9602583648a9302d405b862c8a3f147c7a341e78ce2079a2a0cbf306362e1228fc20d1e4913c68d1802f0232123a274c09b082113162628aa089cf0b1c1b144e5809e0482271c31506222dd2270c0f901f6197a252c2e30d4d128633887b287fb0ff47a34477908e1ce2239c0f702f5117627f93f487fb084479243df9646111458a436fa68a4dc2193c32713b90c761b784c906390dbe66d84bd18e50c762598c7c8183002c060801d09561b3c2a58e21146d0b2659e84bb16290b161788a2a83fb079445341758822366c1ef89d48183002c060817503fa08ce25f84d3152d07f625f81fd09a631da0fec4d30aaa2e345868677163905d69ea84bf19ad030631280c115c6351c5ae8d4d17be15542708c548183002c255801d0d5e4f7436580c102ea193c6364175803a12ac73540c18182002c1198ab88183007436586af27ba002c25580c102ea197416182c51bba12341c0840523fa151c710852c82eb007435793dd0d9619a40fe815302e90306312800b05920304164801d0d9612ac18e82bb0ca21a942e38b2709922c5218ec2c90cc60c740f284fd08ed0c762648b19126a2c32164cced16662bac25e8cd6856b054c2964233899212cc54b40c1899212cc63b400b803a1abc273866d00161b3c35e80c10c2906ee71d82ca8183139c005866d018218940dd8233280a385434588090f620ad41298a77160a2b0215acae1287a2f72119c555056a19c411991c303ca29e42aa866308ea118c56142b5907a50f45f041bb803a1abc9fb8fe30d16204c38688090f621b3c0dd8b3d160a)) (q (ReplayFast.packedGroup 6 0x88411280d107ae023248fc19f115235cc48f862d817602f43168025040a24cc6274d73817a02ec31493c897df01fc03e8f3b17de3ba2499c5951a29008603d807f299e0924308826c803702bc00d80b9017a02ec01086290b7d230632888c091f33e9c2b58fb2833f067c454c0af0026478a0cfc933033e02e40118013004a34542ca88a90266218c0f988f90256083c75f4d15817602f431580bb004a08147998591123d23e62ca88f8926734544994d65a5c60e9268ac5c70d0a02f405d907b265524567438f0d04963cd20cfc915033e24ca5f7c2f51ed5067e03e8ee9010202f405c85c70d0a2fbc35386cb0a56067a5f7c685017601fc012807d0b8e4acc2e0865b061620ea48acbef122a17344344c4f9f16164c7944bef90c602ec0098025040a3ca410781f31e29246603f8f3b01023e047c585f5124e4f2448c4bed8c1e37da5c8d38d059d2dfe1cb8bef08212d8e016802b058d2d46307858485670e1c1598b1c950b1814286876e94f7180c5c84a75a8fe2c9a52fc5d70ff129466bd826c949f18441c69346813f09bc06e809e945b15840f48b1c8a8b19ac30892bf070e026c9a78b612816151490e940314c127d6283876e93c319dc8f29434939b27bc5a181df14b925ae028896b072926aea5094791591268e9538a2c92cf18ec16548af8c1622ba4a5c4071b3d241e4d1811312cd23162eb8d0685fb0afc11082fc9187078c23b459d8d021672457c1e518a5220670492de908708c4185480f802e230a402c29700051fe60f18c528f9b18442c347c5870e12323d1c19b115d1d269928f1e8e4b1adc13588208e47015c02d8ecc84a719c430582528e43144c9b8471f8cea14443e6403f807e29ea38ec0491c351c565428a5103c62732383c7b506c20192382c04f09190bde18d82c105ed1b662318842843f10fc4ed415f8db2057c10f46f58c1e163236cc16b043d18de6278bed06362dfa290c18701ae1c12213c2950479100621783b287a70f4c8809145041a44921e9c3d30426083c88b43d3a1de0844873436d8cca142c3b7427f8d9613543524279987e4e8468c42359f7640dc0b2903e843f3f7c0b18fcc82bf059c85740e782be039c525421d948227d40f289e0835f07740ef8b5082bf057c0d78a3e83eb07d457981dd14e907d60f181df149d06be2e48a4482bf17442eb8d2e81cf34e42e68d428157176469c40219102032a004c6cf066a14bc33680cf25ba0084004848b0912039c60593410d7a07d4093821d067e05b40af880f01561bd41098723035e061476b8ec10afa179c14b80030d0a0ba210ed2dd0012122c0738c0b0cda1b3c2a58d730a9d07d6367858303ea0d3413181ee83eb160c9a086cf0a9e013c19f81f50b06101446241f5880a020c12e8dbe83b706bc391874882db05b476240ab819e057c40286f501561c8c0d7416d827a3d42093cf1b027a3afa08bc027072503b6270811c81cf1b3c004848b2486152a019c1d10469002696e86cf024e04fc004854f0e2a152a004c12725ba04e433680330a7e260c68980cf0d9e14bc7688d6b1d9a106c0048ecf07de11346b2400988020022019c127019e4b74010808302fe00cc2978335027201cc367866d0a9a0eb40738ed51ad63b344bd818900b6109c0d7871f0e3a4bec3e8808701da3aec08b8ec302da3b2414382791db2297c219890682db06641809292822f09fc1218ec9067e297a076ced50a4e03b2073c6cf0a9a0eb409380cf25ba0084019852f066a01cc29380e7030606bc38f871d25424bec2fb8089010e05b40cf805b022e1f420cfcf8709da3e020b6c3d31f1e109c7c04117847e0bbc139821f022e3d0c2768f3c822f08d4014813481cf033c96e8e51024e00cc01080730d9e0cd4297866d08de3bc47748eeb0312016c1ab81af0e421c7c38e870725f643840438273047e039c36c8117036208740ed8edf1dba08d40fa8583257d049e96e816d0d9e15346898e990cda4b74010816d0d9e153c0cf854d0a5e0cd40678185035e1c7c97d81271d62260c75683bf1d6e25ec4a58d670afa16041a28e9f02be3a920cfc6cf0a9a260c06783350a5e3ac4756841b033e3a640c281af16c61c920cfc9831d5a106c0678e511d36060c0d787250f2a11241f583ef1d5e002621b800882db0084041817f1326110c06792dd010605fc01086cf066a0dcc297819f1ca2366c25584d50a7e0db40b681af0e421c7474c8eb525c61f14213849f0a4226ac33892350a4e204475787910ff2173c1e7436d875a3ab20cfd2dd1d360db429f819f0c6d0db675a852706d91c560cf882e8c6f3acc2b6c13d1d31039e073813486db13b4757419f8a7e067c247846b026508de0e585a9040905b60c48185205d0086010856d0c6e0eb406792dd046e05840b28a0302d605b4367866d1d5a3a6c7288e99030a366c26a853f1d6a127c68a83ad1d5a14fc75a84270956016c03983350a5e0cfc9c98ea50c02101438a8dc30e0a4a0c3d180850a420db46574dc384e609d413b8ea31d420c040e5823c8e2b32b468b80850bb62b0c38a8eb68c6f08dc96e816102ca122c31b80f7009e04726dfc04f072618540168d9904d136b62c081f48c6f2d3431b4da18d1217aa11bc6cf046e0d2a6cdc54b1d72123a11bd2dd02c2059450180210d9e19b46cd854b091636846d48345120e) (q (ReplayFast.packedGroup 6 0x1dd47dc86210bea0c5a11cc42b04523efc00d8fa50fc208e47d6828d0f110aa602c82291f7e006c02e85b90e8e1d0c9888da503fe4bac7db81b11f4e0d9c021802e854f3e942dc87fb1b7a3ec211bc27708360efc2ca80d90f3e4b8c9888996845308a47e082371f6a1c9c00c9210846f08a47e08bd31f5a08dc6718fb910063e944a48fa1030a015c20d813d1f761e1496e86e11f663e9c1db82a725ce4b8c369839f11ea3ea2153c07710ba3eac1068fa90b52082a114cbd31f5a3e944a48fa104521fd47da8ce31f720a9c7d48517055108a64a1899f19c63ee4401841f12923e8402b8bd31f5a08dc7d281850a6607641148ce31f724b7473a499f8a363ef2413c439051e1e22224cfa50b7214cc8f08fbc873f106c1db8826854f3e942248fb708362f4c03692dd24221b4c7d680b71f66006497183b70f3e0a9c5d442a99f6a00347df899f1f520e7c2cc8fa725d64c443a382a8933f00347df82a90e8e4b8c369c41b00da4b7490880b51f66005c1db8353040a163c1d242a985520cd43698fae8df73e9420d843f1f7a1bec29980d884eb02dc13a472981ca1ca22dcc015242239f2082c103020a16e220ec0e30a363ee420e8fbc92c70324102494d8fc208447d687891cf916e62d985b90cbd25263f0884a8ee710a42cc83a480d310f43f0828f0f12004c034437f84ee03540d981ff0e561cbc3b9837f1f7a1074968894380f208a21bfc43d130e48344c192010b4e3edc7d9835106fe3efa47ac58f0b2a201c7df4729851e4b6228dc97f003223d47df91d1003201a47d683671f6e01e47dc84191f4a035428d87290dc23e9a47ac97f06ce0d7c7d98943081e23d47dc83c518c5250e4bf80e3289d24f63f0827304f61e247d6489d841e08447d380ef1f59200e06b8fa48fc3227473e436981aa3e9213ac06d1cf900961b48492803f072c7d5802d004a007c1408fc104ea262c7de849f1f6a16dc96b427584ea1f847d643afa89e0eba3fac13d1f7517e609980ff0bf11e2e3c582048fc3038473e478b805a02dc179478980ba0384065478397ea1bf2192c3630649112637d8bd31f5a106406b805b00f208dc2248fbd03124d22224c51b046e016c03c841901ae1f4420c80790dc23e9c3948fb5089214bc902806c8e53261c2c785af2891112620c879b25ba3ecc73a83b7089108de139827504ee09ec7d58fa9046e3f0237dc3b725ba3eca30ec4490bbf01bc73a444f96d202dc016920081b3036422745dd91be3e9a2d2c0771ea5146e0c281830b4a3e8228bc20d1f4e0e7e3708e7c847303540c48238862f3edc1b386fc8473164c108831700ee01d40028fab1f461ca41808293047e08e218bc27700b2200c94081b1037208fca478faa854f0fac1f14229a41a3eda006c27b01b2106c02d83bf12860034154821104263ea47d3926b1f4a3ec40c382291cb20d440038357073e1bec7db853307d624f2114c943001a0aa41098fa71f4a08447d4926b1f62061c06c827b054e08fc20d805b25c64b9c03b8948801b003410882131f523e9c9358fa5066e3ec2006c9430b220efc13d80d90836016c6c982a5001a0e943c592e30f061e243cf85dd0bbe357430f861d1752113c2828b0d103620b43e38e0d25ce0c5c28d924c801b09ec06c8943054a16441df841b00b6001c00683a70f164b8c3c187890f3e4b9c2ef861f0c3a2ea422783170a36141497b400d800e09ec06c8943054a16441df841b00b6364c006879f0fea4b9c5d4844f0c3e187428285170cf60c5c97c400d86a63ecc006827b01b2250c152823f0b220efc98887e103fe177473e8fa90ace01141148fa7048225263798faa928716441df827b01b2106c3a387430e9a4b8c3c087951cb20e9c30f8ba9089e0d441ab851507d63edc49ecb2b1f7916967288fa283b70a8c19b818703b5167e2d2859e811f023c0bf477b9c2e1dec85c49339ef60edc7c949278c161824557415f82be408231bc63718360c3c5eb48a78c6e0c541888b6e8e7b1cf45358a7f06362a4a39ec8a714fa0c3c54644e389c61cf2490d1a517a1247e5be831b17d52466751813b1d85245648a894d0226252248ac10f0222296247ac8f520da0fc47dc48f587e60fb47db48e580320bca225c3ed19050f561ea844a91a33d94792820f1e21232e4cf811312c5230674b8e8904223a1245dc3fd1ec922e667187369153083c790488d9dea083c77b486b86220c545b5486390c606b40d3893c90c728240d289428e933a943a48eb6903b040c0ab474984223a8239bc749103a1cdc40e8f0e9093038c40c466f862a19ba40ec7490426083c791473784223c2a316c3c52315189e3028c9a8493183c124423590d608d2124c3871541006e472801a844b23d4124422380f601fc35d826e803702f401392010035067e328865b0b75059e341812b103902ee4469030811b3f648568167207500862ca8f8a8037171c00d8021115201fc03e85c7011a189ca67830b067e18b432892971241023690f802191520234010819f017a01ec03e88bb0c5a246468a886324c608444248e891dc2059477c408d804202ec01285c7256602ec05c807f00fa230439b4081922a020474182411d11020612182451e1d00860cf808100f601fc03e80211152247c45c892711a2533c92388cb17de0c3c7728f391d1a3db47a48ec90446) (ReplayFast.packedGroup 6 0x220690683ad082121f602692448807012c1b08403072521760cc8e5e86870d0c35e46f181a21bc21bfc37f107324cc1de83b91ef10dfe1bf8f7507863e0a414c4d50d96151a28dc64d0cb6194c28d4827823604642b14803852e08223fdc50506f6130c44047f58a2a2c023f0c30f0f411f463c4801c8f6f206c9828d3e85a71a149e4930d05a64e023d0c2c12465040626a848e81eb03d4080848e8f3f1b3c4df839e8f37184c92947958aba2c723c5c66126611e2630992be8f0b19ac46e47819a8618646a347758312061c414476783ba077c5a745658aca08f2262c60d13e90a5614a862a87ef13141fb8c69097a334a121c48b04851d3603b8e0a8e972d8c5fa474383f604ac170414182560502398c04f09164854090472da88a38aa198c29703320cc2393c57d0bcd1c2e26a86ac8df719dc37cc66111610df601b837d0df202222b7c6670ece1acc3e487590add1b4e30581e50faa1d442b7c9670add1b162688dec8c3f044c559461d8a0a52120ddc2bf037516a62d48cb080bb109402e43958c3a187c50f4243809e4fa41ca40838106090c473462197ea480230fca0f0c3a0dd4509461d9072283a2efc8cb0222043c59745dd8a164b222dcc6cf257d16d6187831b185116c60bd804702f116966ff87b68a5703dc0ac4141821e050438588968a372fd41d8451794d2145c3628b3c8a2f2bec5a5887d168113a62e585d3147d10ae0f1842b05a111ee77a8ef9041a3bda0f8c029002a07c2227c7d50ea24aec2b7444b9f3e22a479944499e1214cc7ce443f86f6015221ac6350a1637ba215c8a30ae110763098270876b00ac00c811c875f0ebc088811312c90ebe4d0810f166501a603490071fd209047ff43a7938a043c5ae43a5833649521cfc6cf06950dfe4998f8486d7184c22b4369843e07da00fc061003d0d9e15e8aea86af18442c5432588c6319218bc30b060a05245e642a9a3f25302153c22105ed0a9622f837b0a1211ea13ac2bd194e202c8d742738c26007211cc0df013908de35792528453184c27441d9823e25ea06cc403295d01a60349133048a43ca034c24b048643b202ec3551cc901168d6808f0e59007e0e18324801b115c1da8458800f39f411c858f000e00341528fac801b076400382390b1e01a47da800d1f8208a47df801b00ba1f8420d83bf04ea0a6406584390df63edc3cf83571ac9001e1148fbf016a03847d682371f52001c10985dc800f08e40068fc1046e3ea42da85b10fc2365c6ca80070bf23e82003c2371f5208a47df80e11f5a038c7dc80691f6a0efc20d80cd0472163c02d8fa500ba16e40c2827301b21e7c3d0879b25c61d2c1d2839f074e1fec00383571f663ec43e88fb7008a007c41f427381c63ee405b8fa50fc214bc299852b1f7908de0348fb504523efc0718fb9077e106c0708fad019a02dc05a82390b1e006c7d2894d04ee0a9c11b423980d23ed41148fbf00363e9411c8fa90b2a09cc05a80b7019a0384071894d1f5a3ee411b827708360efc153c44926ea3322139c0691f6a08a47df82391f5216540068fc100363e9402e87e104ea09cc7d642759f5208a47df801b00ba1f84153827501950a9e1148fbf042201a47da8595001a3f047d2829505363eac7d882a91b150a960348fb5001a3f041148fbf00363e9402e87e104e71ca414788271f72032c7db880308360efc21f83571f7a0e9429992e30f3e187211cc00d19623f02034c069001a461c7e0406984523efc0068fc100d23eb411c80e31f720da400d805d0b72163c2db8fa904ee084413987470e9a4c443ca81ff036206cc7d38043005e0d7c1b38fb31f6e0f14225427384e63eac0068fc100d23eb41148fbf0b6e3ea410882770b1e08e40718fb906d23e9415382a51f4208fc18b837f1f4d0c5e0218dca84e700347e080691f5a08a47df85b71f52084413b858f04720da47d28d8b26221d1c1538fa1030a10742d24239801a3f040348fad087a08a47df801b1f4a01743f080cb04e60a6414a829b1f523eac7d88211037208e42c781ff05534c443a387fa84733e940068fc105363ec40c382951f5601dc0348fad04523efc14c8fa904220164139836904723ee43fd87430fa210647db836725ad00361148fbf001a16447da85931f52163c15480b50f150aa61148fbf001a163c2c88fb50b263ea48f18e5711c908e607183ae801b00340eccce31f7100360ec8fb504523efc0068bd31f5907661148fbf047202dc21784351f723edc0ec8fad055203bc0378fb3081e39d429488f9078a3182154c23904523efc0ec8fad0552227472b8fa88553291421a8fb7085e3ee405b82291f7e03bc03788f9081e39d42948a1e83b308e421a8fb700f23e9421d8fbd031210bc7dc85331006105c05b827b055221942ef81d8855302dc1148fbf04264b4c7d3423984523efc00d805d0b7208e41548fad0422084c7d48fa70086070c017835f06d626ba154c23904523efc00d87e101c24af444e8fa8847308a47df801b0fc208e47d482a91f5a038495e42a984723ea4227899f04523efc00d893d1f4a0aa495a8fb0855310ac36187fb0c3e1e043a1423984523efc00d893d1f4a146c7de818904723ec418b8fad06d20aa43fd43178a363ef411c8fb10d863e940c4842b04523efc00d893d00ba1f84070938f1f56362c2d287311006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c4ff948d08f20b6270ac407108a473a709cc8f0c0e2a723d9c677057a044c265901e83c3225c3d9813903c1382e0de8bd08b7b158c2de4b5187062d42704c9f516ad381e024804d02fd380e2ae930d06be519a700cc8f0c0a318a6ffc38716a121f62e3860f11e21bd408c887c9bfb2c8c1eb8b569bf3131c51545d1a342277a2e7c5cf142e174464545cf8bb6173c5224de99a9218146674587802a0e342c3887d8b8e2984335801b0b0a1964329864d10f928260d289848b1b066450445878036171c2c68587071a36f26bdc6e125ba1632698c31127e9291e28294888b93172452185d11a6117262e485d7148d00ee2cd803a98eb1964413848e8e0b1c142474c1d8ce213ec289845a90fb21f42494b298a5a153253ed3d3097e2ca221ac11108690fe6231850107f126362808c1c85f302ac17c47458a02263217ccb9314fa202c3a88c87162a0af416581e3142d05ce15e874482df0c6c55d851302960be4416400982de00240b94c318a26147463a4be5813605ea1acc4cb06b12f0e0958bc2972b04ac28e8c3096f338c46f4479fa4c61e7c1a04a7d8d1a1ce433b8b948cdf35ec64345b58cde2de433785b517c919be53e830f0cde2e52508c12b142108ee0e8823a9bef33bc47144f789fe317a0b8c17109ed05060d384b9028137d625f8c789bdf1804929498d89fe26326add365142d26464c8850d0a0e317a4c8c9910a0a2632025c04b1c712c460ee81df1621049e0938ef487e3356c1a543ef87e237bc1f783ed201537be8aa83f320190fc6807916707e2455a6f5c2e9073d37a6247849508d237961c9804b02fd3786174834e9bbb0ba468a4ddb912e04247184a1586e611d6a6184748e3f13ec38f4a0d942a28326eccb630c41374e8508dd18dca372e72881789b8706643fd854d081205ea5f5c19902f1028e06e80a291c7238c5f5487d91c621f2413c8e3104d2176471885c8f3f238c3cf456391c6158a6dfc8e3255d03f647180fc8e53238c3944dbd91c6376a682c8e31a0931ce4718c7289af238c26b4af991c62be24e7c8e3139d20fe471883e864f238c19344f191c613c23c3c8e30f0d369647194429b37238ca494bed91c62fb23cec8e30f39365e471938e9317238c4c540cb91c6032a017c8e3005d365647191a29b27238c8d54a1587ae28526c5c603191d35ee3058a9c9ae71e240604c8991c62d643948d148ff728cc2a643398672086c14f89248c6b184c71140558a120dec3fd86330c6a40cc02a44b1896231e2638c613013609ba0a7c14d029e3952563c0df08ad22de1c692c70925029605288b7008e124a21fcc71158e3222152c43f1cc60a926b4c3810919359607292bc9abb075ca074d3fa2be44842cc91769a2b1b3c1a7435982260d6223dc66b0c22473a0b6c47b02da04f4093820d1d8133c613f84d50c9e123a446c88d1e113386308925299a7127c8464cc982564202658c2bd02a129fe15e8a7e883b026c20e49cd8c224f723fdc6090ff526ce27f86f88cb7122c27244c18d0a1aa20cfc65b0ca2195c32e85c10982067a4d2cbf9088a2ffa478c60f070e23c2465c8cb059a18f470941658ac2070c2c340bb93562732046c08d0175058e4d2851d13650236046816b02c63f22000c16500012cae8c98b2a993702ac7294c83a02205ac86f4a97952e2a5428e86d898fb4a543da40ab815631a65d58c8718cf176c51f40ab992a02ac5254c65a52a0192630c2411fc918b61dd862c989f46148c883b7233530f61db8bdc985301cc03c8fd0983b052c5ad4c1b95ca0a8462b4bfb85422b8a5f7c07700e601e47fb4beba346124a5eec35300b610a49724bd7a0fa42ac27690a6979b270430289989783010c0f94ba9970e032457d436986d201925bec50528e52dbe68f8d0716d7145469d4b698cce142c08a9398933f267c4cc8507196d20760cc82ff10392cd65c78bc107422eca597c0b3018e11622b8c55303c615c2595cb4b0a3a2cda590c5130a2231f2589c1df03c6299a582d17918ce4492580c41f27652bee07284588f031e046a64aeb80ee01cc7fa4437833610dc92b802b07d12a4e328865b0b791e3e04d8613243912be305860915550f2e25792170f1e0f2a2b8c5cd0ae12a363e2865916390be637b875f05f218f48dc4a7f8cee4d5a53ec66f17f529ae92e8ce0822f004c08b4a6999da18146514a13a1fa450c1069120941f26240878b0694130a6c19749f58c0a2c8a011c023023926fe60e860517fd048e0158019024526be301878a92172ffc3048c1287f3052c1fc932c8377078c0dd4907920e04440878b3491330c444858898933f141428689b091cb0afc0f188e48457142c08a902281a303441154997832a4b744b3cce3082925365e7860317b1252e0eb930a8ddb058c376494986364c8a4a1c31b247d24f6250868317c5093e303824e8db313fc36c48c38bae230a392c6af0e49211635788448183159c060400b8ace002a322c50b1ba500060c680008a37191428d43418d9e152a01dd29b007501860308bdc804f009c1a0493380e633c20cbc197250d23e632586530746170421e920d13b6019247ac0df129520c6301883091cb180c59048dd8c062c4a23ec41f08f9232e33291f8916319ec58248a98cce30f2451c60b1ad1227609d8e8e90431abc410434180260d02012c35f0049) (ReplayFast.packedGroup 6 0x283c0ff88130e1a20243ad81e112ca06940a2812b1679078644f81e1062a271a13ac1a50ad107fe4a3889f13e5078633b94350dce083416e419d85422b0a085c19d021604dc33b868b10121ec43ad880b0ea207845af88b11679078611681e0833b09d4085c10b03fe1a24175819d026e19dc34588150efe20243d891b110161d444068661142a216c53182a1161e2d7a42dcb5f153e0c542ae8a4f24223d5c59e8db510b52856a1a889703ae04241598c35094f181457a410b8d120bac09b86770d161984405875113e6219c44b8109142e28bc095810b0742163c25346dda86a225c0eb810916ca372c23ad2dd12f507fe0ce81370cee1a2c4058751160e225ca1a810903ae0acc50d419d83fe067409b86770d16202c3a889b7113e2d3a0ffc475026e067433b868b10161d443ea9385193e180c59981ff12c911d609b86770d16202c3ea8b270c06067433b868b10161d4423a89650a0239c20cec137033a1a241758d07025617ac6e9419d942a04dc33b868b10161f549c281df0c06297c33b868b10161f5436e8a63033a2c8c0e98330942b04dc50a8a2b18ce27ca709c26f27da09c2706c19500d605fa50aca1513e538061038df9802e48426f1c13512f5372608d81191b7933ee1598b1d023604641248dbc996b4d3c41f8228993f078c633889f128132665b98bd517c20c44a0d4c8da08a1a3c5d64ab7845a2ada507cb07141e225a0f0cb3303c233d254fca9f27b62d7a633c603234a202433b82bd08e2507258dc8491ec90676301819c92b70444089895a94eb18145d0419d9636155453a81d706e6067262bc5050df509d613a8c3a9313365411892ec8217202c3a88809286a042c44b44a790121ec44058751094e530c9308dcb212d15a64c481ad136111d6a0783730ad211d2261c667150901562618054927b19d449e471f896e1c7a5f6cb5117d93146367854e96a3157c5a84c2980ea30a2456c469115930e60c18de3030a4a146e444a58d961292580c27b16010b4e2f082d286cf19dc1b34083853e020a0edc0d503b52a3e333944680bf533c02f47e1826e1a44404875b115e1f84547410b80721d6c15e8cb502150676638819d16c11f860058a7715821f845434a158d22202c3a887d50aaa28545934c01a2b6458c1db9170972f4834206409980320264027921c8187030c8ba4b7d8cbe0d8c24483908e570de45cb44718cc2155484c84710db51b5618d87a08ab304dc37d447388e605fa21ac2e90f3d07fe33084351931042e085875b025648cc17081b3050607fc39586d50ab2119436d4b198d7609aa13ac275160d2c260d0939e955f248c7068912953f480c5ab427584ea30fa15cc261057123164628a2e81eb03d409a4a9b9b6a0d2a265c4cb175912c628084b0952f2f142618bac952b2e6c2868972952714344db4a61979e175c4ff4a1d9472284625b8a2e8a07140c4d0850719bd140e281850b1361283615e82f8927f0af45b948a789fa328c28689a090fb19743288003152519262fa874c8c6f229c31b419f8c92067a3ebc4fd09fe327a379c51319f5173e557850515a1161e61c830f1801135e5be8a1d0a0e24fa241c30b0292189a09bc1370b9d11e60aa817887b30e1c43e42f98a1604542414137826e314423c86890036171c1ec82f90aba18444f385870f9a29840eb84f129ae32345c943d998a211e42e383d91bf21d1409b83d909ae31442e3855d0f9a075c23c89e70036293c6ca8df929ae2e4c61382bd286a1f5c3a787590ea237a43ad88150ef20c5458c8a1689af11e42e3813707b2157430887cd1bf23144379899108f2314409b83d90b8e15743e681d71bf21984a6b84d717251bce3368689239e13de17486e11af9135ea1a87591c021aca1eccc5106631a2417c413787b2314434482f90aba11e42e38a11026e193c32e846928ce1bcc1828331061504de62b8a9f152e2844a6b83d90d1211e462882f905ce2c242e38df9003606f4a0784f702120c34497849302f20e3472884d7152a0f9c37981dd141a04da508cb0908f231442e3868905f237e41ec8a97153616d462b84f7857a19dca078e1f2426083c50843d988f213dc628868905f22a7c2e38df90d9e2c2454b8c6729ae0f6425583410a9e38849bd4c678d9e1a2417c8df91536387425583410a9e10c422b8a3301ca02d470b44f7952e11e42e38c510d120be46fc84fb09ed315e6288df4953f31442e384790d120be46fc8745152f19846288e13103648bc23c8b090b8e1a2417c8df918ae2a5c54f4c5798a22c5462886611c261acc3ac94c1142d2c266288b92952b13fc54a4a9b89fe2c2254bca97153531462698c510bb6171c633855d0f9a27fc6ae94d698a3134c2ed84790b8e319c6fc89ff1a7a39cc5114c35995a22c46674a1b98a230d462b8251187d0f660de940f0212075c0bf852906ca286c1ec854c9c3f483c16e4e1d837a503c08481d702fe14a450d80b50166037470bc3331b5137e62ae8dfe95ff2d5c5318aff054e2d7a633c5d518cd265606f826c896313fc4ca447998d2157423c94d7096231bc634855d08f2171ca6b84b10aba1f340eb8b9327aa503a258c5c70f9a075c2ed8df9281e27fa23cc47918de11e42ed8a2a88f311e470b84b088f3535c70b8b93153a11e40ee940e9c2f535c26385db08f3514482292351016)) (q (ReplayFast.packedGroup 6 0x1a4440586b10dee1844344937f071a027c03f821b070a333c17b8bff1b4a0c9465644d7826e028c308868926fe0dcc04284d7178a22dc4a88e56916f29d45ec44d7898a135c45b8505297d254634888110f220f3e22283ce916f021426281370d22202c261c9b10986349226bc1370d22204c3e780850c0a349464788230c39131657b8965164619dc09b868d101619845428b56852719dc92594c08147028c04281371a7a0a4c26284d71c8e467226bc4d7099a264437d8a6c89af25445398aa50a1a1bea262c99f29a90a4ea6d8661026e1a444058b4712ca298c2628b22814704dc0428ddb09ae1e2c526408581e61b3c04286110f0a1954329883d116e0d5c032809f062649bc1498d9f0b36068a042c1370d1237840518bd3208a399417491e51c8602140ee94c105a2043c4bc408592ca2c8c0428e8a9ccb27cc4a3810f208a27fc45f89f29bc303cc36780f30d12378272fca1713fe27cc4a384d306cd396644b82cd279e2eb22dac2790b6a0e8431b4837850a20da72bc99129a9391e0ee89e09c87298c4ab889f14f138eea638bd894df131c16c49d98c12182c53744b18ce212c444586f8895f12bc4ec4b0d8ce21ce437c880b13b22c3430489d093b327643068a1e87a723448f383d29c6b3c741078f2e9baf143c6eb4bfb97f6292a6d8cdb1149107560ea865e812302446ca41d583aa365265eccbd1ee538a6794820d1e992fee5fd8c549c4f04ac5d64e21928a0d3215cc0490571228627d88a0952f34f409b810d0ab22a5c6e64df59bea28fa70fccc50c1234ba70ec7a50eb60b8270bc609174137d63048a229bb7277c3068a229a1f2f3c0958d0695a72b4c7a74ca59a8e180c69c4c0188c247222d2c5010b492c6e58d8c00887f329421f48258cc62092673cd0f19992f9e16c8ca29433347c3048cb6924f04e4765491f924e2f9a319c6331bb521ae28089788a3313ec50c41e78a7214640f3430f861e21ac48f4be79986183456c4ae58d1a202c5868ae496632cc4571491b92363ada5bdcf731ed20eec7b54b6796ce0c6c18a8be696cf2d9c1888b7a9983501c2094c9d81924fc2623ccf5277233b2608ccc11a710c3e6088c47061e2f22627c70d02851bce3798c9c8c5b18b48bd8ce723060ef48bf462d989e18b48c083bf22f9339e1e183b9231d33063048ccc813f027c1354ca5994a339c1ba8379198132961bb8379194917262e48d4c9bb7198c8fd4d238aea38ac1bd8cc49a1f0dec67946f38de614446874c9d8de6348a598c60b1a71030e2f580ab018528a61bb837919391fae3f58a288e0f1adc03287071661370e2f58dc289bf070457d40c389be030a199c0b30665374e6b78dcb0d5e36a46bc8b17253d372e0c181851ada4a146b54dc38156363a5c6cb8d0a9d353e218845691c313b47c843c99b86353c1e383c91ef1108e6548423027223847584dc39a9e3dfc1e18f969b63180c51f4d558342370a6a7cf7b1f260f147cd491b92363b5a695c50d161932f676b82d71e6132a6765902b1d99327e0288392993312341248d94941f283c64744c18d9a1302646cf7b1d260fcc7c94c85a6be3d822cacf2907723c9a2c8c5910b2616548b24591a23616448934c67a2e2456c1f990108043008479485911e65317e8959129076e44b262ec01907611cae3958b9a986b080c95a834c98633cb49a58f1a8043164c0104b31882a0f92590cbf523fa188258bc29b1b612c3e6188b2119092b4e7a583b71e992ade218854a953f03946aa4a3d8192237a516cd871b020edc6c14a299ebe3d941e28f5894430e1c22a4a1b8c1e494a4c4c45506fd208e4118988942b178494e4a0fa77a325a4e3c4451999262667f851d1a55208e289882292db0324981495f869e0d2c9cf828d1a9d25769e28f0487970dd41d083ca925f13f459848e3856609241c3860f125e487402488e3145a027405b80df07d2486a175c50105d524d628084fd12bd1bb649a86ed2659216e4f381e9046216b40ea47e18a0213fc4b6407b80fe01ec91646198c7212022cec5570c321672373c5050df112ee37384cd097632a2373cc5d096e317a36ec6890bd10c4e0ca8d5904e10bae27f895c843314044b2412d862604b416f41e1962e1b6a0a3cd950cba262411881f927ca0c12079c0f3028b134c6fa40f381e62f640a281e1026e19dc345880b0ea203cc5ab822d028e2adca608a28828f04dc33b868b10161d440798b57286a075c10c889702120acc0f0880d0cc234f40a394c115b908660f081370cee1a2c405875101e62d5c3f08a3d29822b4a0f0c0f316ae04dc33b868b10161d44079822d19da1a2409b86770d16202c3a881e105d61b720f0c1370cee1a2c40587511bb62034079866110e207840858af51979078609b86770d16202c3a88ddb01e621c44068661028f2bd4510410b83c650d2079c0f302162e0c57b813713fe29e434888110e660a840ee821881e704dc0f080f302162bdc34888130e1a25e40d2810f028d03ce08580f3191a2bda079c0f3026e078434888092362202c3a8810b15ee1b9c302885a8dcf03cc09b81e10d2220248d8880b0ea2042c373885b974215145b98c990e82075c3ca46e7826e1a440ffc80d0cc22bd2079c137021627fc57b80f3179d07860858b8281e7155430181e301e5042e0858145826e19dc345880b0ea2) (q (ReplayFast.packedGroup 6 0x7fc39c8809007e0c943c5412983fe00fc68f405583fe1ce440587d503a600fc43880550356154433881e70aaa0bc409441e78e72202c3ea86711a4a292428281e305e215d4227863906e6042424988230cba31020d5c335197e0bbc39c88130f9e20243d8875b0ce2347c489891116de14142688d6306de13140f3853b08b60a1c3ba81ab0a421c0c3c6829d06460af46838d0f24460b8425484650ee5015601f887103fe1ce440587d503a608cc2ac8739101619c425880550aaa0b12119c03f197e33946998daf1a3d07fe253873910161bdc3a887d503a608cc01f868903fe21c416e850d1826281c0f184c30faa4e142ba837717ed1436367932d021205fc0bc819502922e741868da904ca370c92942dda4c61b3c34482370bd60cc46ee82e90556099416e8bd3073e05fc24583290fd62c6a0ffc73910161f540e9803f10e214340ff85599446078c9c2844f022632820ffc03f10e207fc39c45519446078c9c28cc68a1b00fc43886710fae1be2258c5090961135e30484af1be9130e46181e3270a2ff2253c1d3007e21c425384c314be288a265c671128e4ec44e044c394be1e2c2868946894f32fc54984a689631824a3444af91862ffa253c67110e21be2038c07102f5074e0e98b5e866702d419940559a4a331c02a8cec86670ccc1a641d3807e1a2471784a70e72202c3ea8b2316ae074c58a4325a36228644858325179d129e01f8b4e86e318cc37c4233807e31a4119425186e22b52119c233007e198425884a7095e154439c880b04a2275c4e88c571395129e01f82330962129c48f8b13098622bc5af44c38b9e15bc53344a7807e08cc25884c304a62c8c33884b10e72202c3a884a704a620243d886e715e2536c4588b36898700fc11984b10e72202c3a884a709861fe452b44c3807e08cc258873910161d4425386710dce02ec6298a5c896312c426b85508963167439c880b0ea212c42658aa689631ce440587510ce212c430686e701762d0ca1a8bbe89632b242828558846708cc01f85510d120ba425884c2846708cc01f86890b3e2c4c17485eb2201167e119803f0b3b2d4c5e88e4715b108ce344823305d212c63cf839f1a2a12ac2ce4233846600fc34484b103be0ba46d0910084671a2411982e9073e34542cec30d18b6143c54f8b588ab3222c3c5425184a609444f7455193c6290c45789f689af28d450f85051619132e58f94c117351316266861c898712bc39c880b0ea2130c26286d313d234ac49d44c59272272444f89ca89871ce440587510f162a54a38889f2895129e30589d90c12042c52b447985360d32220c1dd21dd10d655b854e879f03243b142df8cb2372424942dd9aa2314216cc065067e35f2149c83d00c909465dd89e8828f0ba46be403f807e04dc45b8ba1208a26ca086c5050f1500fe086803f0cee04dc094c8a118961be2042c4f1005e122c23c403f810a00fc25580f317021e7a01fc0850cee04dc335868b10121d6c01f861101e620f48e78ab50b72194c03283570f9a0c3458b8e61098601bc16c82bd05ba35f46c28d711ade0b7c19f880700f210940c28d790b1e04a201fc1370cee1a2c4058085028e1d443448897021205fc0bc803f1ca2088e174897a828f2c8c5af8b5704a22cf2086c435021a04dc33b868d101a1344253410d886a0214079810d079e0af433b81370d121a2c404875b0526184455a883d099633841118327028e04dc33b868b101246c440684a7098a333c1928bfe864f0d5c6e48b64828f33841118611156a19ac1c2838d08aa36940a384d70aee17a432f91ff0b3e216c2208327139d135e11187cd1b7a046423c44a78cc234942538cb6898b19dc345880b0dee141426242938cee1a2c40682931a7a19845669277155510d604280f3021a0f3c15e8677026e1a2436782e9069634543cf830d17a612ac6be868b052633844048a9f0eb6153416f850f1ac65132086c10d095610d4308808501e62ad48d382d98682353c628410d810a03cc21a86110cd60f3c41e8ab5026e19dc34588090eb6132c8e781370cee1a2c40582bd0cc204341b983570aa20b64400410d826e19dc345880b0f4e04345f342d988c233d426b8ca2821b04dc33b868b10161e9c16c810d26c6135e66f890d1839132e329806506ae0c3403782dd1afa4c3c9528d7885b30b6467a44c58cee22fca5f810902f205244df93191bd112ee3028d48886b10d433b8a96886b021407983cf026e1a2425d8293095610d225dc137097612ac1a0850f1a7a198456e8aab157224bc1eb8c00897719dc345880b0f4e1d7c56e8aab09762ae21e7cb23010a03cc26584c316ae04dc33b868d10221f643c88b47098a15741ab94db162a0dcc1e744cb8996536c591867709962d5c4fa8a47168d132e07981370d120ba41cf8d15061a2a7c5ac850f1ac62d7a262cb5f0b3a2d52261c611156a19ac8e78653107a0d5c0378dfd1b0912eea6f8a5309390c9618d8aba8147045493991f30d1502160428137114e028c5d68af712f2045482284cb0d16202c3a887a71cb1028e04288a7026e028c53486fa814719dc09b80a30d1a202c3a88bcd173e3822051c085114e156204fc0e104e10216042809f233a027c04284bb026e19dc346880b013e131404284d10985027e26b8ba109ae028c04284c5013e267ca5f409f826e) (ReplayFast.packedGroup 6 0x1f3463c8e0303f22a746478c970cfa0af409582e10eba1d4437b8ca7113e0a9c637899317f209fc00e42d385a6184492f88df8aba1784342946711be032414c920127910b4e34285e10aba064c169835f1272519a4a4ca0f089524fe0eb80549273237c06488f68baf175c624492f9e363c641de8f14923f0ef4756813b1d99244625e8f1a803f11a432786590bc2519c235865d0caa19b435284950d76007c66c490d83d607a4017490ba25612648454233863608ca461c07705022f7245fc579120122de2c982111489229e0bf817b01ee332a2b4c6cd06990b764c282dd034e310a13ac569034e09d462248a18d760ac43718d9704dd1f362f087cc913b2acc5138b2c9117209c24948819eba3d8c2768ee28f1704dc3c548719dfa0eec77f44b7896e502204bc09703e521ae33381dd2731216e367861a90933764900483d8cce4e62408c5a7230d1b9e08f903c8c431b9c310820d1c52126c76046219e2a126c75f456d905e15b444e813f1d7915b62b68e9c865b188484890931f8a0cb48474801a222451c106912e8c4304f431046e78dce126c7624621a19e3f74865832d219905b60b68c308bab18843c185d48ff711ac59047f987ea123a0ceca2f033a30fa3fac06d242202d497846fb85622e1c07286fa8fd703249b447d98d5e0cac03283d11afe16d438447d7877e3daa3ccc7991ee11f5671a8f9c8f333aa409d8ec88eeb338c66e46fb81920daa274c6fb09d217646974763851a0c1237dc4e91489027e0ca809f00d91be603680e30a9d1b9e71490f08daf0ecc1d880b7289d1b4e47b915e8d172aac2228acc8c830e1c37a4639856600fa319c05904f91876243897a8bdf178435345d7947e0a8456a45d5887615322e7cb87124909f60dc827d0e991586a6c85608b93279c01781eb17d9170e30881eb071a4dfa2b0c6110ac207a42c5459f8cb2293c6ca459d876a4b6a193c387064d15d65cb8ad2872f0e5c200926108191276914849c8acf146c93085848ab315dc16f45518fe21e6229dc60f10ed14ae0f188588a1b148c6c645038542298a278c4f12586277a278c1df03ca27ca272ccc108a9135e1da802483ff17240ff44d18d760d3a265c11b1552124a257c2f109e20e2408d84948473012411c44a7a41a2204209436f99a20dec67b436d9a52271c64a4347832a4b4c0718414855f08c48a042198dae103a0e9d0c1221a441488885331451025e04b938a80172eac0054169855e0d2a005c1690d12159c0e9800b0cda086404d861306da473c1a3884506dd0db60e98169001608641b6880b0faa498c718834702120464253837307022c9c017875116ae170c0f1932d03ae31c41188a04894f05a400581d304321a249a78e3116c2502c2438c928903101470a436fa39e0dbc6e14471a4021bf421d8b5884331a2410c86cf001605a433681d31ae612021b7c17523c508660b481d3018208621a3c11b0bdd0866253800b02d21a241b6880b10121f548d8836f04322c9c1b9847105d24d341a3421996ae1b4c5658a87158229dc4a4821886df0db4822810906de202c3a884af1a4d129e0b481d301820c34822816906da202c3a886f706de358c59586d30962144c541436f86de13ec572447182f228dc249436d8e721a44346867706d9113e9f484e5243905d607192508187192c320400b8d12002c2b382e90185002e0b492630d9e074c34485670016026c309817b089e066c960817514a20aac3c3444f9c621b3c5ac88490bd6370c25391bc8017159c0058331098e29f44578ab8801705a42278691101620240058470894f0ba4729444f9fc61a2c40587a7089d120636782e912bd11c636985670c4a198c822848115722b74238876e889f159c227833083a701540eb84a700aa075c0e98fe3238615545ab44c3805a4eba258d32d14a62e721b7c36f169512a613389dc88b72d34311817886e3066c3fd436d979212dc5de416981e62eac0b442538a56124a0b4c16916be2f844f081e3149908664578ae082d312c412983710c2605a410c866d0b7212a44d742198e7212c440586030cc60864281876e843305a412983710c26116c2dc4169898619c4258909906e6094c39c83710c06202c37b87510f160db40b484a90d9e46fc24684930956042443581bd043105a66038b33175a4c640b4932c898712c430184cb12c912c65ab873910161d445ec810b1491094e129873910161d4472142538ce2094c5ab8bb113e512be39c880b0dee094c57f8af6895313ec28089b088b71a24174811f075e36da227c44f16650dc62b38370889f0de453741738cee05cc227437188b6175c1b88a2288b7116c22781d7094f278422781d71c2e314a22dcb2306e3113c0eb83710c12116c62943719c5a18241b84481857e24fa1b8c44f03ae0bac1b8446586f6120222dc5d50661113e02a80f286df22bc5684325891e1c146ab848c86470e1c64c42f188d235a20a7c075029d05c6280817085bb0cd450442c58d76355214ed263191108ce33d87f483ff2c9c9bc8d4083cf05ec0bf80f7109d074e3048b22835722bc4ef4129857a0afc4fc410d83ba2b5202ac137021a01540e9812914be2932094c609199d043602a803f1a75015602a81d3007e04a426b81ab021a12bc51141ab83a6015409481ff181e230c51c4129807e32fc094850500aa)))) (q (q (ReplayFast.packedGroup 6 0x32c6b28a031aee0a346ba85c51afe166417a8c1880bb024c3298b45036e003418c86110ca62d140088093047e017406b8581081a48341e880d503024b848f18d79140635dc6bf8d8727461c246ba82f508362c0a0c0d39d19aa364206ac31925ea1604206920d07a205746e0818101aa33546c08a031aee35fc51693a30e120bd461188c28303185c6bc8e411c8a37ec71f92d51c7a335402d8353076e148470c878d0ee5035e2c0840d241a0c640ae8dc1030207dc94a9389053639047228dfb187238fc70c859901ae30f214dc1f701aa06de8f181839b9635ba0c0c29b0a6903562c0840d241a4b840ae8dc107d6478c5168b011b0d017618c83ff0d7e01945018d771af235bc6c29317030603546c892950bea10943198d74802318442c08aa1001a05746e083eb018a02cc0638181002200ac90e87b507d20c640d08b77081a1afc98b8d811aee35e46b78d6b1b1a36146c88c7d2712017406a805724f21e4a008c6110b022a84000890c801b19ac04d800d1c622f9407b80110f1246f429d884f0fe203140638707047a173a008ce3117ca03dc006801118e2249437192550a8a399a008c0110d6a38c45f280f700fa19ac0db890d07062d84967830327ae39720dbce3117ca03dc03e800d083a4a446de8357070600bc118835c802300445f2807d1c6203dc3268b45036e0d5c1c1802f04621074006835d8dc649520dbc0111c622f9407b807d121a0e0c5b081b727ae49520dbce3117ca03dc03e890d16a21a4c008800d02a611dc36840118c9a2d143288e3117ca03dc0068c71124a07a43718cb5170e1d8c92a400d836e00442c0934f16c210b4931866b1c622f9407b890d1cce151492a80b300020032193c6af27ae495a0dbd263064e38c45f280f7013618442274011a4c62d442e48e3101ee2f92007c2bd0cce0044359881b246e47241ae8759245e0b2c27981b70072003a19cce3102124cb43a78751260a1de419c897c8f770c4404d87bb0ef21d4437b932d24722e723ddc7bb053e2f9420e814912951dde33288ca859f0b3ca1287570ae618663d686188e9b183433387648e8b13ec3b887c113851aae3ee82bd28591546335858b0d6e197a254c9011c0e12a42a881f2895312a40f746798d0219e45f146218c4230c231fc5eb19351696095863f0d4619bc2d28afd1f0919be36b83b1005604d4769463f8c7e1b5c1d8802b026a3b5a31fc5a515fa3e222d2d0a50d46428a2abc01716e1141e5ef821d80162f3a056c0ad043907b670381ec86b34fa40bf41af82363652056c0ad035e5274532433b86fe04520c6d34d069902b652081af15ad000600c833b1afa045400c833b0d5e00ac016818d015a0e8c47c8b17084e4ca455185a71afe01946bb92570a6a20fc6b6828f145a35e41ff8d61000235ba056c18d022a006419d86530c9600ac01685070b3602b4906883f0e1217146c083bb06b1141e00c833b031a35d46c8828500b20454357802d1af2141c0328d85105610946bb87251ade4c040dc85f524be372c11f874c8a0f36446ba86530c960064015802d07a2483441f87090b8a360445b83598772363c4038d88831b045400c833b005600b40ad8203256a4acc6bb8d7925ea35fc03280c501920a6496283d1241a20fc92b83e51b221c245168d811ada0fac02d842907fe063446c8d6086771abc0ca91e3016e038c936870685ab1a143554115822a325409b82d4866308c400e42d5992e045464a8331162a045464a873910161d4416a81d7286a2e4a16acb15022a3254338803f05aa2fe4318810905660d6463742d5822a325401f860f0cd60cec6138739101246c440587a70b72320416a855d141e1c8216ac66b022a325401f860f0b72320458a8b1d0b1631bc1b9811305a911de117823125221e1c65a433b822a325439c880b102a1dfc404875b0ea2285c58a8e1117250b868f8932c85832c746ff81d70b8e11da08ac2c11902045461381ad0675045631f8c970582320408a81f9190e19a43668507132635cc5fc855705c21d3a283cb150d9a18fc1608c8103f2321c3318669034e043c283878917f2362c2d24507821e0b04640850703f2321c3318a9d0cde50c22abcb1503f2356c643433b992e0b0464081150aae0cea160c2c113262c545c982bd022a227c3a7875b246631e2160c66903f2321c365863f1ae62fe463c8b9305822c5408a81f9190e285c0b3810a8c7f07e46438c630c1204543318c9708ba31e20f0cc51068228cc9bd411583f2321c64b866917260c5418d8c2717f21b34357863f022a00746b98902822b323c0fc8c87192e2e4c58a863f153a079415e867d13261d14640811518de1354087855503ca198c1678c3303c21d3a08ac5550cc60454167874f0db6117c63c474583f2321c5c98b150c7e2a740f2866f057a198c28388c88dd7118c28e8be88c7f18fc4c98c9717260c546138a1703f2321c58a810b0eb2078c18d8bf90d5e1b343318d8b16d21acc637879b0e8918fe64b8b93062a309c50b81f9190e2c5408592250d9a0c6c5fc86630cd235cc631860915e917be34285ee8aaf1ddc170d1b1264631e2153c31b178507e663c8b93025607e46458c970cfa2c5415e82a705c207ec50b42a783f2322c64b8b930cfa2c5415e86670dd6323c2ab84630c7d07e65c98b150d0a17842ae82d30a52) (ReplayFast.packedGroup 6 0x147c0074591951a179a2afc04f076a0474a3e857709c1143626a8655091a040438292dd2416302a1d2c2d30abd0bbe4388f08801f27fc00785c9128d02262e8800f801e0224625400f93fe27cc0078109112e48940448a230cce2bd2153c9ff149604a6004800f021227cc51c8a1103790226007810913e6022450389ff02521d3c3ad82a706362932153c7a1145d09b6411850c8113003c08489f3001228e40448a0b149a27fc44b874f2362528c5174089949a002413986af1c46292c51c86c510161d4400781090b2227ca007c009074a19b415385cf001e02243e886cd1496002c1368a3e811328bc00783a50b9e0224525800914720a9c35786cd1bde27cc33387448113003c4ff89f30b36357402a400f945e002451c82a70b9e282c27d89f313fe0af40b082ef0cce219c432868308c614442fa800f0ede1d7404445f58b9e1ac450589ff149a0c549f98b5a84db00241d28a3904da28ba2e4c9f30012172451c45cf93e600242e745d1941617d44f9459b80122872153ca0713fe28bc4f982bf001228e41538a4c8b23225c4ff414d8b52053229ac10326e511962848464883f19b48e743db81fe04d2137c55d0f99059e3578e2282a309bc5ae412d8c86057435b86b50fe207b41308877033222ac0f983db13a90246048848e81131a0c0964037806e0222004ca4d0012282c2c889fe8013059c174800902ce292c4f981511456383433686cf1a2a0e7c6be828d239e002c51f8785143600fc2bf8583026e342c51182b918cd059e0b384d5074b28ac0a889f282cf28bc004886913e6054451583a519e20424526853513e627fc15e8a0702520c6c0b343a5868231442188d1319c615b4605811927ba107c32e859b074a0b922cdc34118a210c43d1852c883f4f7408d81190f3e1a641a08c51086219a4367848d090215f43938b8d05ca107c3ce82ff0ad100264f989470a02166c00489ff021217442ad415189fa05421bac375022905464ff82bd02a228ba2e8cdb10c0219ac8e78a490ba2004461b45f5928e29343a989fe8b9f28e44a389ff0b930504517459b9cbe292a004c9ff128e27cc51782bd113e043c3a787570eb61c6c3d69233251a0c3451584d50202125432e8501001205240a58307140d16465178315172a0af44f9455f8bc214a22a2cbd3069914ee0008a248a6b13541a08c51086219a42dc82e502a64dea281c8031dee3cb409f813d1d422d3476044e78c0a49d225fc31b16b512de60d8a4c88ff416c351907088fb3d1c3518f5488ef35341888c5488a726f42e589b6889f49f423f444d85b60452220c3a902290e2e1c580ea885315544124427963a00fa212c1d7021218e220fc4e728f9024e2f08092881b3bfc09c8ecc87e70e842d243f183ba43e21f5c20f1d090f6e008878487ab157c2c543c786520d321deca8b15ce0c44548437d8b222c121aec1f513ca272c0f289fa8147142c05143538dca0fd42494319888a2e82176c111021e2bb2172c17b0b62063e06f818e8593068429642a9832a229a14dcf730fae3dba137c2c916be37b41378b3c84f7114c928426f90121ec44588af684db19d409b871f096e110c1e8921a84ab07ec02b40d581360354638425197163d9a04fc6e1013d093e33382a8835727b40ef8a5a815b07bc0568ad5169e0bb412a40ad84a202b427881ab14c6278453c41ab815a09440d584f103de0ac41368b070a06093a136c0ad04a222ba0d5c1ab13e5094605681ef04a238bc1728a6104aa50f425f88c484ab0ac42eb8441147d02b61588bfb03de02b4127c2ed21dd089e9da8d24825304a416641f78d760fc426841b78ce619e20d1c3011055063e204836b1c3506161e381148303092c109827b0de105f622281148113106c1f983b7011105961de811481f7047c08e80fb0919022606983d5011103361f9837c80af3c9402b806c81170fcc615885480af04540b2911f016e05f402b9125078a022a02bc17d102205f405b912700ae022e47b911880af015c8918165223e107c0668f2501c2036c88b8feb218e0fcc04585330899015e0b2911f083e05f406680b70166260c9069119223a480403c83ed00563c9407080db0266431c88b8feb2112022c13d8057030a1bba0bec165223e3c9488d83b725ba4462045c08b0dc2439a0b2c0e31e4905360b2822681af093c448873e81ab05f410d8dc481a31a1426d40938d0a1a9203fc95b131e043c585405d9282043c4f5403b93520e844de40118ca62d14006815d0c2200445a885850076036420381951b0e363c08a83bf1b06260c97f403b8076478c6ac80b5034609b201dc6530c96363c01d83d1241a0fec1f487091b0e10e41df85bb141e364201dc03b00c90046357800d07d6184411f8011249e01740f482550b02096c41584271abe105499e83d1241a1afc38492e11b02280c6bc8d611b2210a401b939501a101763578011249e00340ae8dc10cae194c325865507d6184411f855107060c4c5018d711aea016402e82711ac2166c01a83fb26b247dc6c38d91031e20da02ec6af249e35d402c807f047e0364049840704ae01946c28d871af2083402e8d911316475a02ec47d029a281a008c653168a0034308801104de396c1ed80d91ab2166a008c6530c96003430885811542004402e826d1abe1054602920d085a039435f8d911b06)) (q (ReplayFast.packedGroup 6 0x1114007828907e20c720d8c6cd0362123c24a817f0816191a1cec4bd022906c60d8809f1ba21114144d231022906c636681b1088a003c04f83f1051207bc18ec1f51e350bd60ee81e315a90bb60958ed285131e6c0358d88848314640a08cb119bd085e8fa82890ad108560f7902d209204ac1ae41cd8d9a07e430d41b18c3619543e2409f813e003a0d5c3af1d3d027e04f86cd0d0a1a942e38b3d03562ee453d8d108357027c36686850d4a1784683415783c61734396413f84160734401830482770bb44b7811312b1027e63c8d0d0356027c10a81fb02ae4b7403686d715fa338c05a820918be04fc09d907e82af042463c8503042e082c0e6820711d208244a2811d060a00a401681b1016a03140648157026a1ed43cc87231c460bd47c28ed31ea23d0478d8eef073a03a403b824100721b7c3ff42f5821231e409d891911b6247c75d8ebf04823b4417a836b1501085e796813f1ded0856577810f12e1027e63c8d0d0ba606ac080809f042a085c1da83b10aae081c18e81fb12e22ecc26781a71e090c762ab811f18f219a42858f311e5a35d434c9377099e157c7858b47151a268a10bc5d30cd23acc6b38eb7099e1a645d981fb1d42305c2b6421598f22f4c96e819500da01ac37086d715fa338c05a8209065a08540fd820d1766133c8244215a09e41441e1904c813f2cf463c8d0d0ba606ac10a897103f60af45c881e303ba269c4a78611013e085c08f850d083d085e7598d670992107c4cd42158eea31e468681ab042a047c75984c9174e1a040fd85030ba23a8410581cd063a0c1418d8c02842b31e468685d3042e151410a8a708a8b06ac5db856105a21d543e493850a8915860d581e30a8b2ed4286847a842f31e468685d303f60af444f850317221d540eb81e30e66085c14f85450ac2195435b86530a7601942468271163a100a2b0c6cd0f0a341a2a2c2bd18f2174c0fd8b9103ba2b0a222d2dd00d61252167c58303dd09b628481e30c120dec16741e197aa34bc6758e1f03c6044c3558d228357078436681ab0d4a1a1468641ab98f2171c2228e0d0a8a09b4309860f03de15842678f1b0ae206ac59c457183c619d22b0cb47176633f453d8cf884db38341368e228a8b040470686cd086a15149ee80011ba60cfc3da454598a21b3421a834105cb0b94260c19b0a5911163668445068210d45c682c90ad1111622a8c791c1a33fc2678f93088a32b20f0c58f18f215140f084c10bcd078636686690d4a192c8de856103c211522b0c3c925ba1b5c31643c98fee49841e444c18a8a31e42c786cd0cd2003430884c124a6027c8e783f70ac211541038f931e5a07ec18c8bb28a8b163c36685710c9e19541fa86a50bce186c2a2877527ba2e34328857f02d915162b886550d9a163c32786a50bce186c63c8b3d08aa19bc5388abd0d1607ec26785448cdf174c0ee8bb903f64e34a60457198f2040459e85d30cde1afc2b882148d7f123c63c85d30b1e19a45388ab103f6132408981f920ee414434c8c248cdf31e459e85d302122b0c10ac1dd05a21d54399821503f62ee2328c8031c4115168968f9310061512038c07104d114560f18bad194607ec28a45718212044c38f45158c1238ac3ee8735042913060fc8e0d1ba224a20fcce0d1b1104060fc81010d7e130428a8af7025604541d084bd0cde428c37290688a2b07e459e43499efa0f0c7ca41f983f2040435f86cd0d52193c0078571069207ec5f08bb920ba123408f879f178a14542cac52322e50d2626086cd069115c600781f902021afc36686a90c9e13042b8879f091a047c2ca8255177212cc5d64595840e082400b80b523c63a9a2b8c00f0dde2ee41f8c4b917890c964808e6683f315c408086bf0d9a1aa432584c123d616545e78bb907e215f40fc92610e360c943cf841f023e4c9a192c6cd09824984354864b06491656378810087e315c426086cd23d62f3c53c858103f24984007865107e115c61b981010d7e003c2b881e328890c9619289168b23101422a450b8b2a3cb208ec3b1076600b44b141018982040469084c10d7e040408e8d450a16343428a84b520ba45cc902898710323212285c6cd09821afc08e8d450d52193c63c850b061a0d2a285ce25091a31aa08ec1010982348436691eb0982179c2c0811d0d8a343456d8a45022a12d40ee90fc864b18d422a411d8d9a1aa432587850d9a47ac26085e682031b34354864b0c9e1e7c28581010f3611ec19241018d9a1aa4327850b091a47ac080879f009e04740148dad098201ac103800f0a3e153c2c88a9e8a171304675879f0d8a13046868bd5137a142c658474586f6215c23246c589822d5235fc4c10d8a2d5435f86c50982044c675471f891e335a38dcd59069d1b1636286f18d9a130400786ef83f60d2602b8803128a0d22362c6bf175a044c57b46bf8d9a1aa43278c768cf32d3c9838bce89af135c90045cb8b96045233ac1dd157d19ce4d6850b19b519465ea83a11771190e39b800e865b0cb486890950272414a31cc6390c86431410990c88c87083c10690d28c7342f485d8211218518ce99a83c5124e3aaa30cc12b1d9517d65a884c28ba30af440f88968b9f0e1c4718a8d009a03ea2e4c677101a04dc34640fb81f61252215c1e305a210ac30c875682230b4c137405d80ba0444089893a8b37) (q (ReplayFast.packedGroup 6 0x22c285807f0176171c2a982a51645033604f800f00fe0b2404580bb0b8e146407a80d30aa6045c22f8953019a1e945478e16822f022c007807f0176171c07a851501a7022c672809f001e01fc164808b0176171c0698b6b0cf103d6007807f011602ec2e381e081a72d1c66f8a1908be034c68e8cb303c6044c3a240d39432146433f80cd177e254c15e812b03f63872066c519284250e43ed40bb80fe0b24066408b8d9a03d405d848d08d2022c04f8dd1059201fc00780d3088a0f9c08b8523034e049a08bc523168e2cac3f38dfd2331034e04580f50176123424a811b24c631cc366865125da0b24198808b01ea02ec24684950236498c63986cd0ca24bb432a9253042e096412f8071069902ee07a809f1ba21b3406992dd0176024c2be92610362494a05dc0bb0d9a01fc4078c34817703d40b6807f0d9a024c08b8c7519de0b2422a810101a64b7434c808b0cd202ec35782030cba1c146cd835f0a06040404f807f059205b436680f5012602ec0698699022e31d467786690d5e080c32e87051b360d7c2e28617046e4b74045800f1ba2188471c817b0292054c28b92ad034f078c0d3420396fa0d8c6f240bb81ea05b403f86cd0126045c63a810101a64b7434c808b013e3744164800f0cd202ec9298523093102ee677880f058e1adc0938b7d16f202ea0b6c0d325ba03d404f8dd10d9a49840d8872724a502ee0fa80bb09720bb2069d2dd00fe0b2436686a50d0a033608a84550791022e366808b019a12342c1858101861a92066c08b0d9a193c32a86a50afe494a045c6cd0cd207bc261816d091a195413386e100fe0f9c1648455019a148c0699201082e022c1a48f9881a70dfc0458c2f083210848c640cd80fe0b2422a80f5013e374458784bd24623e4c18c8bc4811703d42378f7d1d2a3e540b080d3011603341aa853082db130c03f8c9e81eb03d437080f500fe05b4028897701ea05b436686a51e2e192c101848e85cb0f2408a42038fe6160c711416d8b3a03d4164807f0d9a045407d87f3092903ee04983b1131103d607a849501ea03ec172809f0dca05b41da80f5059201fc00786cd024e078c0d383b108aa0cea0d3c09316de045425e8f9882db0b2404f8b47165612e4854812b12b2069c87241638a22058a07ad2dd01ea1fe42b640f580fe04040b6833f0a7603d4366820325ba0b240078669076a51f41a2857d0b220e8c1e4894881eb1b34080807f02da0cfc96e86690d0a1a9407a853b0991080e4a282030126203a0b6d2dd02020b9403f809f0cd203d40b68499096a1a64264c55f0ad912d636686a51e2e1a141038557091d05b696e800f01ea05b224dc4b50229114605d81a70b2d03ee02080fa87d72004842849f22110b9629182c98d9a10d41a0807f171a0a26164834c849712f475942159d2e0fac74141df9d42083c74f400783ea04ac0ef8007042a409c259824b14b101fe36682e50df201fa0e6c60f132d01fe366809f05ca132403f80930c1e186c1cb81b080ff01fc366809f05ca132400781cd09361144144891115d111460fa923116222952172c52305c9077e48a81df13390b962288e0d05c9114604f807f168e073400784510dca047c2ab87e5151a01ac25c81270b2e07d40d38cc888a3027c03f8b4709720b9457e8b2b05e341d4854813921c90b9604f807f168e12e45958f98839b027c03f81cd168e12e431a8b2b0a4639da0e6c613013e1b349ee84c905c901fe04f86cd00fe13240e6863505cb143467181b1093200044bf41cd839a01fc24d86cd013e132400782f105ca02dc228806d0a060a240fa4503925e0452172c07f0d9a152c03f82f105ca073424d86cd013e1324007850f0a8a047c28183af0f7115162a2807f19c60bc4172849b0d9a027c264800f0ad212542ab852d018a4d3495986208ad3027c366810100fe13240d882e50936003c3348405068a188429680c52566155c2b6454580fe1436366854e8a07078c2cb81f51be22272178c07f0d9a153c07882e500fe1b3426486fd076a15b2172c07f0cd23144172847105e200049f491cf081205fa172c6cd013e01fc264834118a23834334843503620b948e741cd8d9a01fc0e684c99a26152a0e6c07f0c1e1b344cb809f01260e5c0e6449b813e1b340f788470126183c09a83970dc2073642d81b19b1235ac24d8d8280ff140c0e684c90362003c04f86cd07ee14342a281410ad2412409d85df00fe0e840fd9109023a43a22b4c1dd122a414c1068eb31c0241420a0c0930ac2165c0fa8141135515861d790488a8b13242818bd3269a212c2b6450d8dc2211c09a83f7105d142e25984b919bd140e30981cd099206c4007809f0c6a148c00885030a16359c6b881e31339142e30981950626259a281c4c3120204d424c819525ba487224ccd8d1b1212646b541cd899238c400781b1039a1b3404f84c90cd21f446e885030a1607bc0898cdf0972389c842450b83ba078c30f450383de140c1fb90488a0707740f189ab0e2a2f6c55944c98362047c0e686690d9a0c7404f86e5001e0fdc0358d890c6a3c6c03584c8839b0fdc0e6431d9cce211c4808011237906c60d8831d0aae140c191804d1519140e0d8831d013e1b94222800f0fe6302c31a8127099307740fa923115390fc605a91e8863b123c24a83870caa18d40f7809f07ea) (ReplayFast.packedGroup 6 0x4a2011c00500ea01cca1a889703ae042401f800d0566213432288f28013047c33680ec800b008c4678009000a21fa004c00900460222004c00903ba224a004c2a1017e01cc03b824d034a13bc3be833c800b002400288510046234c03a807900e6241423181a502e100260048909017e01e403b80930fda1f0407e80610a02499a030c61112621b2c04987ef0eda0182049c9310d9601d403c807701ca03f42ff8aaf123a024c26a8dab11e503f603a807909f223ea072caaf0f861db430889310d9601863348023257e0182004c0bf004601d403c80730012234c0d4817108c62412004c07500f200246dd8717245e13d205fc0051099018603a8077118e0bec46740098046233a002c93100460024467800500c2243c43c88a5168e0c5415e877b10c1018646788b5126e0c5403040a9857a2e52030c07500f213d43b48aba800b045c05f80fd185201cc03c80771fee018400290130be22172002c07901fa01cc05f8005203a018429180e52031001605f807300f203f40308c290b1a404c08b81971f8e148c80c823f02da127c80b88f7202a02a40028b6f0c22064a054c07300f201dc14a8ff6800b01cc03c80771fee0014054858f0b6e169c7f6901b05ae15ac1008fe72622452c3a3900504220a8c7f0411780c202fc07e8c2900f201cc03b8ff70192031c6ea40fd80c203f406480c708720cbc08b813c81fb148c03080bf01fa04f4499807300ee16347f88155124a1b8c0a0415580ee01cc49981971f863ff41f08aeb093e05b20a0d255005603dc71883e2827b01841958073017e01dc80085231ffa01840728ff081fb01849ac80fd1bce045e0d8852300c202fc03a80731faa3f5c0728fce81fb01849eb40e58d8605b4288890e80c302fc03080e5028209cc05980c707d20d8408b40e580c22f9403086690fa202fc039807701ca0c047f786230d423f6c7e1813d1ff503961578155017e01840a0827301ca02d40c58c7101fa045a072c155017e0184072934f196a013c0bf40e58d5e050433487d104e601cc1fd8dbf02ea039449283030f1e4b3c342869304162304007414184e601e4039807708223fdc6148231045e068c98a9013203a47740a0901882db233448283111179058e1db8114817f242404d88eb09f601d403c807712461814317406180ea01e403b890911d61414030892b097618ba030c505119e01d445a84ad11fd002633480230d9600240b691bd00c2069c0b686cb02c5018633486cb02da46f44e6806117de0f8457586cb00e601dc05894af017e3fcc7fc8547076e235c46a406182da1b2c030816389aa058a030c6cb0a9601cc03c81d3185205b49ee825d1fce0964802823f0d9639248098c29033601cc03c81db1fda10d42a7806101c63a420edc52f02c201e4039820d03b63f820e9c16d0cd21b2c8de80b1017e20a40b141b1a7ae4fac92a416d80f201cc03b86af1b8206c46d1816d1b4d06c66e087f10d5e026c0d881a3047a019406483e483633704942807900ee371c71987fd086e38da004c6cb00f201cc03b80091b824c746d18e3307fe10dc2a641a78d96337421a8ac682831b0c49b400991264f746d980090d9619a40a081a70c3613fc47541a792261b2c334807300ee228c6b9873f244a13fca1b889a8283069c43d8d730281069e30d814189fe21ca004c00900ea01e443a886d1b9e1dac3e084f911050026463807500ee4e9c0ee80088047008c0a0893082db4fac19341638cd24f748de8db311e614244754141800e13544798893000e12ac0898dde804724244988023112613ec6d9807900ea05048cf84f5120905063e1876d1b9e1b340a088ed046e22f20a0c0070d9a01e41c584d9046e2252011c02300f2223c1c58884804701e403a8dab0f7a1ea442040138026008a093c9170229045e04d84e5269d04068f180db02f5039607284550c26139207dd3351e0503d669081fb1789034e8d887c70d8e17ec6a540cd9c9609c205dc02f1b4a210a04fcaf909a1022ea3781f280ff13c456a40478a7a4e6a022cca515be0034a66403b894224f468d40078d9a00ec0498007120204d437080ba800f011c03f817f0d9a00ec0668bd3013e2bf403f80470592022c1fb8093001e01140a080070ac1011604f86cd011603340369211002a005c5e98afd00fe011c16483f704d20d340228235240a058c17840cd80fe011c04f82c901160fdc05d8e511a2605dc73f81631f3102ee023856c80ff022c00782c90076065403f86cd08aa024c1c783f70a463e645958b6f161e078c0e940478592022c366803b07ee024c03f800f023e01ac0fc832501761a1c0238e23005238e461a8c308177022c366803b012601ac04f86e500fe0b2422a838f07ee0bb46468f7b0e562e2201dc09f001e0b2401d808b0a162bf40ca92dd242201ac03686e117a6338c0788017240a0cb4178820707d60834669890a8077022c164807f001e027c08086cd0176171c06680d30076337c28c895302261e943ad80f5171e31fc34182bd0e8503d612593e9072203ea01dc101013e01fc164808b0176171c34c80d307ee362422a866901ea045412092310b4a39441ed883900762aa45f840f58176171c5ea807f0592022c28c809f022a2eb45d083190795034e1fb8b5515ee0fcc08a40cd811603345998b4f019a2d5404f80cd0592))))) (q (q (q (ReplayFast.packedGroup 6 0x51e14d91ce828b0a6c95f41378536073a001c29b0005043e14d81d081e70a6c5fa40eb85360d8a051c29b0391023e14d86bc807f0a6c32f4013907a156c1ae400b93a62272002c145001600140eb868902a24114a07940102262eb2005c0050dc2023c01f8005001634f409b81d7028a411411e8dcc80171a241748d7d01e6023c01f8005001604542e181e9055a115405185810bd20ea400980eb0cba137424840eb853616ac3fd91fe80270a6c0f480130dfe167c8ff40a3826e3d92047c03f000a002c34480f311c6173c2ab87e500221372023c4a7085e46ca01fc00500161a24079803f055a051470682e909ba3d8201fc03f1a7a04dc33090450d1a20340238af51741011e3448151026e097c005403f8536002c1c3860f000a075c344811501e600fc8e7827b25a6051a01fc249070e0b7c00683d9003a00fc5a38c0f13c20b045e4403f807e133427d94d4807f08442668226800b002c01f8005008e109c32082490ab1011e005803f000a003409b8115011e14640ed868929aa011c0a8408f853603cc01f860f026e16e48e786550c96194c32b855106e62114240808f01b22d64032836913062c5c5848c4718ca1712047c4c70dd229ba002c00b007e00143ca86dd0c81001608a8005098e023c3448151192225e2047c00b007e045400284c70d12183c9bf8373026e1a4440587a7011e14649a98115098e1a240a880a31351023e01f8137098e1a44405875101e61a24008800f02a253041204005801e2eb40a2800b026e0454344803f0cee1a3440987cf101246c4405875f0ea203cc0a88cf511de0af4a6082cd1572004466f800504b9019e14d946f10a5002e079831900ce002c0478bd10f6633a2047c6710d1e0c02033c11509a603ac005808f063204540338bd115b206c40de810f1c1652fc08484ff02f205fc6618e511a120654456840b081204ac2388ca8837b03ac04783190536002c2dc8c1515b207cc0878e0b1016042437b817902920bf469b41b18016181c69b4067853603ac005808f063237b440588090ea21bdc3d8821d286a019c30085b911622afc1238c0880cf002c6f6880b043a20243d8866118da019c45889a680cf0c64075800b1bda202c406821d037a042440487b10cc22bd403388ad0dee04540bf8dd102f206540a4931908e206c44588c0883630a6c0de810902fe1abc2dc82b902e610242114067916232aa002c5131be613ec2898abb0e42307470784c506420c7c29c8447000a06c403387130bee13d427985ed08ce0f720f9cded124105ce14d8023239d043e5e883671371023e075810f013204dc18c868902e61ce44058751011e08dc08481f30a0d08de14d86af01321b3c0bf826700a9023e087813702e6026436782f7021205fc04782371b520c344b68d630a1e115c2a642f7821e04dc0b9873910161d4404c8319001618c45b681f3927e4f8a04cc29b0d9e184c1578e31237a026c5f280990fe207cc7094173801634ea087c319001604dc0b98bd1021e26e20b9c137063205cc17b810f821e29fa17bc31902e614044a6878a82e704dc0058973136a0af439c880b101246c40b986f70ce21b3c33082af130222244a1831b05ee17cc275431980162d3a180c00b19c90bee17182f19c1a3b1a176c12b03ba3afa175c4cf02290b263bd800e83534bec0d44247848e0bda15cc6cf0682314403c937a85670de408a42af85361e22156c61109ee107a14dc29b0cd619a431f42a587860452151c15105ea003a14dc66905d10a5618a875d24650a4e35793dc851f0b8c385427387be2d1a12fc9e1084a29fa12ec6610a3217243b2417180221b3c3c28da9057205c2126d0f317a63c7a125c4d9000d076e26381da827b04f416d408391ce020c6309002848b07bc32142419572255c26380a2847b0baca0787e081d7051409b800b0d121a4440487b11a3e141c0758d06846f098402a4235851e11e210bd26315f108463448151281e38ea044cd7d254a14ea010c0210111083614d81148407196c6f1405f8a86017a0a0c51903ca0502100c5e10d0a1292008c01108f507e637092dd0b1507868e781790fe207b20edc4cd19bd0016002852083a7001472a41b1800a25a20d4c0051b71069e0028702825f001409741a3800a4a0a0cbc9a5181d064e1e78064831702dc932870682eb0dec0f1860904da18ec31e85731cc611920b8c61100220a4a0b6c61b0bcd0556289851d17650506305856e827b1a8c1d441299f0a1a8c7c4411789aa001a07ec79b08a903b623e8f508107239c041824521dd00de078806d01c645c40ca901122c601ac96e905f22b6320c01b40d587720452049c0cd17810106366929d01260d3c4a282ad00ae035457e80ef23c60104007820f217e420c09c904081cb13a408a40d5a53a024c366834f153603547638d0d02562f5206ac94500ae164c1d18f66817f234400740938d9a2a6c850834f21be0ab47b291e3008204e482f40899e623e242cc8f9e80f303141948153078e05e40bd892d0a6e0c2203bc1510682345c2558d4d1bd60c345ef82bd11621d8491940758a32221a039c6cf02f60dc4960406182120352011c40b02f605fc07b865a800b0014011833501e5008e0028023001e411434685db0229008e4678023000a002c489402390161d4438c8005112622d4011887f2982) (ReplayFast.packedGroup 6 0xdc0f185c701ca1a1492e801b1ade03dc048c091000e4a743668485033e06f46778901080a05140d89293051f003c0628003117103de92e85271e0e3b6c2768f008123171c01b80e50d0a09fc22a8591165e078c0ae8159005203dc048925d04ea494c3508efa83c7171c01b80e50d0a09fc1c48454806f078c2e382e9006d078e51080aa82ef00140f18150806f05dc01b40e5851e2884072438b86e234ba1bcc3790b960ddc4fd437993fa0dc45e542a983122f52147c5c70552045c14742a9867606261bb800e82ef122c92e897b1aa6171c385801b091649744bd818924ba25ec728817705b628cc0994189870e34d20bbc40702be05dc12d4037a4ba3d8492e803706f20eb47ad40d189b603443534037806e3d920c3c2a9030e14440c4426189f613fc1304115879a04521c1c39b02290dfe1df811486f7111c08a4379878204521bbc5d302290dc62ec811486df0f1408a436d877604520c5c3a10229060633d86ea806b00d40c040db81b6062a1b4c575022906360cc818c8483195c120436789e61f0c3e0876d106622621b1c4dd095d0d86280825a86bf04541c388f105d22c6a177c3770229083e177811483bf223448d81df02723afc1078ec086ab090c23a435183de22342288e9e8693028c045415b857e0af40ad43458b5e147a002c0051a7101de00280768077001401d40d3800a034a1a1c00508ed0cf600283bc867700146a14331800a0dba197c00515310cb6002836c865300146734327800a3042192c00516610c860028bfa863f0014483431d800a0e9a18dc0050f010c6600284e285b3001447e42ab800a5332154c00529350a860028ca4853b001468b4287800a2cfa142c00517e50a060028c5484fb00145d1427b800a2ab213bc005164909ce0028cae84d700146664261800a32e212dc0051389095e0028d46843f00145c24217800a2eba109c0051475079e0028ace83a3001454841b9800a34a20dac005178d06a60028c58834700146a64197800a33420c4c0051a35061e0028d2c8307001467b4171800a2a2a0b0c0051841056e0028b74829f00145624131800a28c2096c00514c9048e0028a00824300146794011800a03640088ca481b3001456f40cf8226408a060c00501821ae469c4045800a0112058c00517bd029e0028ae28127183c1c183d4811306540778092810f2b6c1508c4c810b0a845c14073911600fa038c3810109016e5b3858680b3001c08a86b7022e498c0b9839f1a2a0b141548123051a1e1a02ac05112e900f603886b7007a09c40ca80710d6e00f4135815b0d6a08fc19a8d791aea016413b930f03060d34980929f272e068a01ec07100e60aac03880310136065412b8d77032a01546b88d6f007a4c6c9428d67027235aa01ecd6f1b1a06d43578d6d25fe13b41f283ff01b24d741f38709082e361c9d18d811b220d4402d8533007a0a040a78c0e80e71adc3578e130fe205ea038c07101de1ad4357834d032a079a038cd7d00e201cc032920d022a021c1ff84031459021e04386b7019a36640bf408784c204b40bd407380e21abc018823f03ce0cfc935845b0306096c6bc8d75259635dc94f9301043e36340dc8131066a276c47c84170b8e068c13e873b16de2394595407183ae0034357803108aa361c13981970a761ad4186833f014e060c6bc929f046a087c9ae91d8806300c423d8611001a0844039819502e235f419f8dd280ab02c416c403181323834018807100aa09940448e2280ab1b3c038811704f602641c78e0d0062015400386a3010e35e46c78d811ae2084c1ca40879b5201c40038e0d022e1b3c13d803100aa1a6c3518643186a11b40f940719c1a00c417480559a2a35f41328146806338340188117015617ac1748f6480631b3c0bf84730242005c61a80991c1a05fc9f48055000e11c493186cf02f60dc423981330e4604541c78123283e14fc13d81d1047e00c468a8f111d16027c14e8efb1ec63d9c02b8259019e105c0c4828503663cdc3248f5c8063026403883951c1a05fc9f48055000e11c493186cf02f60dc423981330e4604541c78123024200c413d823f02c21a8c17788b9042a085c394833f019e105c2258b7b010e0a1c0c381a880e3498c04c86cf02f60dc42398055000e05fc9f484711c1a04541c781230242005c13d8f590d4630d418c80711b510c6639485bf09d23dfa02ac0990d9e09ec02a838f1c1a02ac2f5843f1efd0c068e4936d16910b6e0148df6856b199c40d40858712021214dc613028d04f62d185ad007d048e365854d09aa04f409182db12fe4fa4180413da3c200ac14d41238d46135415a813d12fe048c4bd42b58d2e1a8c26a86cb027a25fc21d8d7d04be2d8c9f482b502f10c0648d80fb0c660f1477e42fd887a097217bc749001d06ee56a8a6303762a2216fcee709da3dda166c45302290b063098996853725fc09e40618e824cb40eb806083c30a6c0f042b985360c72156c29b0e9509ee14d84a884cf0a6c3c1425f8536175212ec29b1091075614d81d484930a6c8ff424785362c82120c29b10f908ee14d823a847b0a6c2fc4237853635ca113c29b0fa1087614d834284230a6c2dc410585360412019c29b006507ce14d880483d30a6c8de41db853630920e8c29b10ed073e14d84e083930a6c42f41bd85361e720d8c29b0689)) (q (ReplayFast.packedGroup 6 0x3e406dcd7d19c6036c03640f98d5e1954351848d091e01ac07c920d032623da07cc6a31b12360c0b28d870a4e3674032407b87020e2431a86130bc21a1404793dd00f61a7c34e81f3091e07f401780f912021114124813d0b362ea409341fd8052043c05181bd18e24b320f9c613011e1a7434f846b03fa0c4c0f941fd8bc2184c044846b03e704d498f4047808e11520f0cf6506fe3d7a0e3cf59038b058c7ad41b781620c7c2ad402782a2009c0a941af8c0e0c02091c55b0245065e2148256830700a416181c7038a504a0c0cf8d09da3e520a9c2810346096c3a980b082031abc080815282ef02c4007824f02a1054e140815100e2068c0588315057a1dec1534101828e02a2069c4ff04d50336333815080fb02a403e80bb019a068a03ec6af028e01f2066c26b000a095c331807109fe0f5c066874d03ca45ac91282cb043618f415d8482819b0a1c12b83d709fe00142aa866303024fe415d87bf0fbe139c10d831681771aec01380c08127497c04940a9804e007203ec027015901c6053802784ae07cc0028603004e0c3403e80310cc60a740d1817708ba09aa013c0bb00fa00c406680a90292009c0f9800501a60c148a0865d057600ec03882570cc615543f187bd030501c604d82af00e24aa2069c07d006202a40a98149004e07cc002821b04ae155408080d30fda1f040c1d1bb04d50406118822f0c26026c3c38071082903360668305043608bc0f9800500fa00c405482a105b2095c0a98149004e198c313810109fa0482080c5550cc638141e8826b0f0e08a2066c2d903e6054405483030576052400280cd04ae1ef433186030aaa46ec1358c7103ae0b2c3b2874f09fa1b6c0c1867d042d03360f9815101520c0c15d8149000a198c91282570aaa0b2c31381d718e2065c454827c815307cc002866301520c24183821b0576095c2aa8be501a61fa401d87e30177118c14e40a984ae01f405d80cd0062132c5f2830d02020b9c64e80a907ca0f5c7ae40cd97ca05e408480cc81a7139c13540cd83e600141938151065209ac09084ff0eed02ee18686af00fa00c401381f30c9e196432e830b043608bc11880d326522fac0f085b1236e06bc05d80cd01e6517a069c65d00fa00c43cb40cd8542095c002833b063606dc06988310fa60cc40ff407d84ae0334130807d034606e4058826b07ae07cc00285550cc607f431e82bb222a0c1c3e0830d10662aea066cbe500fb06e40d181f3000a198c0a882570aaa083411386d103e6001433181a302a2095c2aa820d0136184c357807d0462450410e80cc80fb07cc0028663034605240a882570aaa083403e83630a2602c4090867d057a118491594e4841b095c27d80b1057a07f613583d703020a720f9c1510cce095c006804504d60f5c27f87710f82068c9fc829c83c3054c5f2417782ee068a0e5c1610686066e140833902a105de0068005001e05440bb87790ea2042c0584177801e00340bb81510136184c1408e310336072c14f8d990839072e4aa80b0833708c406692492281055e19d85e90312055a0c6d06f20f213b481c4157820e184418d83a31cf6051a083c1570bca039c083829b06360e8c73d410781ce0cec0028049064a041a0abc005064e003c19d804902ae0542083c553014e07f40a840ab85d202aa054c27704fa065c054827281430124300821100ef096c0b083f9053901260248107075d012608486cf02fe498c01881790092153406f818d00ee1adc98e83ff24ae019400a80a10f0e0a340ca81e10e4901de084804900621b3c0bf854d01be0d040a381cb08120654050871d002e01dc3518a9f186a190a03bc077009304240bf86cf009202dc06e8288809304240bc817f033601247288195044501260bf86cf1c1a01240f1cd7d039501260f18e0d24c6262c018817f0d9e0cfc351869b1ba6051c0248643100607cc14b82410cb2097c9e0404983de012430780a0833704240bc819b00621b3c1a681c10a59078e3cf800705d102ae15185eb03de02ac88041cb869e023c06e826503ed041e0e58109020e05fc68a839f00624a3a0e5c11705d105367ce88e11de505167818eff06fe3c22083c1170639040e1bf840c81d7426c09c90d8803749841c2838d006e006c2e392dd05ca121407b803f1b4a03aa07bcd8306fe361a075c0370b8e4b740c4926101d60cac31b820c81d700dc2e392dd05ca195c24586cd0f0a05e4081818d24a9007e00d801f070a171c03386850b8e380c0759201147a09ba075c5c7240248349ff8e03019207046328002803f1224242801e80cf1a1498693c90aba067c0a686b70d763c5c01f40378b8e039401b868504fe2884033409186e2003a033c0370122171c0728685075a019c0648433278216fc329800280cf019c0f180e5003603ac2b1882705b6101c0bf40eb806e02442e380e50d0a49742dd85c105324acc01681370396070c1f48c050e49024607280370d0a171c32c83ad0b761704219938280cf00dc03384310b8e0394342827f23b5019e1d6925d0122019c29392fe80cf00dc0f180e50d0a171c0338393033e03aa033c0f7012200dc0838067000d041e2e3803701ca1a1413f827480cf122c2428405006e078c2e380e50d0a006c94e86350362067c03381bd020e0a3c4254091806e078c2e380e50d0a006c0ae809081ef) (q (ReplayFast.packedGroup 6 0x8e0028007090a1adc038869b003601842458c1f11ee067c0de809502fd006e00281170b22008c00d4039800a001c245804a8047001400380710d36121435b806103b6383419f8023001e1cdc2c180548037001400380710d36121435b806103b649847068dd10916045c255801b00431c8c0ed8077013201f40878f311d6e3b5c65e8f971ee6022c0748b35083606441418f1f06f604bc01c81b30706074a00dc00524c238346e8857b0746006c0108cbd17a90266391807700fa3cc475b8ed7197a3e5c7b98f4501d22cd420d819105060dec0d3812f0e5e062c459407d86f20dfc7958f6f05ae3b4203bc00502523b347948f6b05ae0de2038c00500c24a749308e0d1eca3d6c01b81e080c300140128726809705fc011804a80a709d4373403b800a1a142f085ef1c0631ea013c1e122c500467ad88bb17520782002c01102a200ec0028027001a054a013c1510cce009a008c05305560042013c29d034609ac231802680230044069815100220a74030851d0345018615a922f04ae1b6413540278a3a472c12b4011804e02bc002860f053a096c008833b072e062c17481a521ad00460088005070e183c01d87950642024c1a382b106d208e404f8412804f068c0138161053a0334698402780760014008836109fe009c0a7827b02e20cf4096867b0a3a33ec36482bf03ae4d9a013c16109fe0d84002801102a201840eb8cfb04d5001601d80ad02a201c40d18161004e09ac013832702a20014331805309fe02ea038c027064e001433183610d661dfc3ac825b0346014c0138327056a4c143768160804f009c0a880ab00e201dc3dd81a280ef01f401d81cb00fa00ec14282bf035230fc00281d103ca0b2c3a7875b0daa087a038c07d02c101863a0874f23620afc188877b026219ec28e86c8804f02ac01380610346096c4c6829c80c3009c01d8342804f00ec013816080a70a0401dc03b00920a740298151006201840d1851d00ed018601d805304ae00c40a8829d0d9e1abc157847b000a15540d1836104d603643de80ce80a7029c01d86cf00e2014c06080a880a70044030809904ae054402981d70f2a0a8a029c03b0d9e0124168874f260a058415f805301ad01c60a88071053a00ec0d1851d014101c61b0803b009201c204cc09904d502a6008803b0d9e38341748d7d073e345492982c503822a7c594409982a200ec024860d09fe01c6435812280770a740d180a900e2054401d81b9016213ec0b784bf013205245f2825a807701c40548187007606d40f38943105a1d44a6082128077056c3338463030e00ec27d80a7035e095a054c07102c1026619681b902c2068c14e80b1093608ca038c06100e2054404c82570022199c054836101961e5400282a10aaa1d9406cc1a3053a02c423188a88197061c12b80a906c2075c0c180cb000a0a840cb8859030a06e41b78816819700440f584dd0645027e21683e88133036412b81510cce02a41b0881b245e068c14e8b3b04d501c60548361001e054405380b10556093a030c0610132055c308833b0bd206242b38071013d0266030833b0bd2062404c83a30636444c065851b24c21622065c33b031217a4007919503160a1c0ee814e81330cec0c485e900c2497c1d8807101960264024906b00d63e22065c33b031217a404fc455065a463c04cc18b053901c61af801080c301841b080e702a20014007852b04ad018608380e702a20014054800f02c2239412b4053906a21ba022c4b3093a22c2008c071002202bc065401182a20584090804504b60044115404582c2011428c80710242199400886b30eb21db4029806102a1014e0228053000a058428c801102a20cbc443405380220484332807102c2011428c800d02a21acc3ac8052808b01c4022809f02a20484307821102c213f43e5829c808b01c40a8809f0d9e012409086650022001404c8361008a05841579431014d011604c8361008a0a7204cc00502a21b3c02480990182029c197816104ae088406b883505c1033e59d825680e3036c11f812104d614240088151019601c406781608197032c0a840db824209ac284801102ee029a04fc151013e032e1b08011036d02b601380ac81770c4435987590eda12c2057c0bb0201027e00881510cce027c08080bb02420a0405881a304d60a7415e85090ede0a5204fc121063205440ad809f05020b24053409f863205840a880110cce02c40cd826b0a12408c08493f30f6d01163e581508023004414e8045024206e40588151063e50fa008c2570c0e0a7405380450022096c01381610502048422f86b10296068c28e836680a7029c2fe800e804b045c01280db000e115431a84df0d9a1a8c1a74025800e014c01285e101b6049c35186cd1c4607dc3cd8cef0405014e01280db024e001c35186cd088248341a7834b051a014c24381e30492027c1da881d12fe220204fd26302f60bfc0cc896d0195014e00386cd0d46049c02981e302fd014e36680070d461a1406d8127004a11042d785a1013e0d3c24984d71c46078c32e80bd04c6096402981d4813f07dc92940258bc2036c09380070d461b3405780b3016e00942458441241a494c04f81e3081e1852012c0070d461784093802506aa02cc4254025816e11040129200824f001c07cc6a30d9a2f4c1a740db81f2001c35180da81f3) (ReplayFast.packedGroup 6 0x1b3400f80c911ee08d405385be803f001400380250042007c08880170d9a1e6c67781350d3612141a486a325ba122c0018070806f001400b8007004a4b7435181170081007e0028117003e0fc40028025000e005c3518021003e0eb403381ef033e089496e80371b1e1a6c24280030b7e01f43948642803f00140108007004a1a8c34d8017003e04d44258029018a031c95988f72655007e0028021002e001c01286a30d36006c08b800f000a4b74245848500aa23dc4c180bd019201cc48d8371003e2dba039cd8d00e6000c3ea4055800a4b74033814503de114448d80fb02063a7a010c005002e001c01292dd0d46045c0108041806e363c2c88e22804300140208007002e498401292dd0d461a6c24286cd01021e6c0ed878500aa190c0028007004a010436686a3002e4b7493080810f361e1467781350d361214245811709560cfc010404180824d340028007002e1214012869b008202e435192dd24c20314104807d010201e203ec005022e2cba020c041000a001c00b802502ce0b3c09f884b25ba1a8c245807183be003a020c005004a001c00b926125ba1a8c34d848510760104050808103b601c403cc64300e7211c0518d0480e3001401280070d36005c24286a325ba49844258041014202040ed848b053e06c400780710b06077a038c005002e001c01292dd0d4649840a2869b010212140ed801b014a122c08b81ef08a20d440398214808300140128007002e4b74351869b090a0e1c0f78071006e10146c781b1008101c600280070036005c242848b004a1a6c3519261070e07bc03892dd022e02040ed8145001e114439b8351042a0a7c039c16b059a0932038d2dd11ea0d6c04080dd008301c40074025800a01cc00b80791c460094393804080f3005c96e8d7c80e701cc012c005004a4a72039c005002e01cc00d8117006e28842f381ef21be11448804073800a001c00b92dd00e6009434b8d7d0916121400781db0bce15dc2c0851f269a08f44bd4073800a005c94e806983c2008e9308f5a802f0014003801701f2001400b8025000e1a8c00d81170a46008c220920d07660ec4063802b02b22202011c005000e005c3518d7d004a045c36685e71436115200bc0050036045c3668023032a01ac9088ce300da2bf45e980f10dc2005c00a80b5016602dc29281592566124c32a86591b261624034879b07ca003c31c807303120e2a039cbd702720632034c00f0c721144046806906e226da034d107221e058c8854023800a001c00d80230c9e1a1434d80410926155c3f28207017d008e00d83530046113490684d70876031c03c825300f9008e002801b022e008c7118069013e135c36680a10c1e0abc22c8afb03de02d431480730c850286002811708a9027e00281170036008c064842f086601cc22a80050d9a183c15781c1048901a600281170036008c3668069013e25b41a680fd09bd027e00d8069018e0d4c03c8493024a1134906843b00f901e60028007022e006c06384870d82148c03e920d011603ea034c069014101ce0028209000619649e04069800a045c366845915f60cca011c15d00020254291809f25fd006e0028007022e1b3400d802300d21a6c7068073018e01e459780a1812a097422640999ef20db47c1408b81160dbc1bf8f7481173dfc0b18f8880e7001400380691c1a008c00d84ab011602847bf80731f2e058c09440738142022c70680231f2e001408b86cd000e006c01180690d363834931808b0132089c9068dd101423dfc04a8f9112360fb408c811b090e029c03982470a4601f42248535197a2e62050ce0d1ba2006c0508ecb031202a4154812b1a1902a6002801b000e008c6e880691c1a022c0508f791dfa3b2c366869b24c60dfc7ba809902723aac08c811b012a121c039802f014e0eac2de82350c5101ce01682c300e60ec2053c0050d9a04dc61a40a1800a001c00d802300d23834045809524c61a6c6e881170d9a0cd41b6836f1da23e0c90680990312028401680f3186a3cac2918f9500fa14d41818f6f1e7e0b5c0aa81be814302541d8920127fe032412080fb090e01ca04cd20d012a0bf4156825d12fe0ec4064807d048228dc03940959b1e36041b78d868117001470680230036045c3668095011600046c78d810dfa0db46c14095844e1152045c0050d9a494c08b8455081205ec9519254810303dc6c7407d829a01f404081811dd902061b782de80fb3e541b78f7c80e3076c39b4069800a045c3668071044e05a4002801b00463834034929d018e01de1d9844080e3001400d80230d9a1a9c32784930236030c038834b069e066471c817a80e3001401186cd022e05a4020801c80d30014366811708aa2cbc11381688047001400381170d9a1a8c0128039004605b422a4023800a001c70686cd0d4600e4012801b08820ecc1a781c119c2179a00dc005000e006c711802300c31a8c01cce0d1af9008e002801b1c46059c7068d8f006e03dc90688f712da019200dc005000e122c24281170d6e0184038869b0036008c308855d1c06019c0bc801d007e04dc08282c68047001401c800700e2383434d80610d6e18042428373022e1b341a48023044e07a4205823b001e01a404083710e2101a603481ba804700140038cef090a1adc038869b069200e470680610c2a008c06480030c85)))) (q (q (ReplayFast.packedGroup 6 0x30ec59987531759001e00083af00a5000600e80050016001c01b86a300021b343c280050042006c00384ab0062004c15e82f906ea0acc65f4013802e004c1d7800f0082006a018c005006e002c00386a3000218d2010c005002e004c01b83af0016003c00386a30002006c01089b702ea18d44cc4021800a003c01b8013002e0ebc005811f000e1a8c3088d7b1d6e0ddc08889bc80170014009800f0036001c2558017075e002c00e802112ae0774227845f13510086002800f0036001c25582f90bba0af40ee8a78803b001400b8013075e001c00d84ab13422eb444f87570e1a050c0958cd6801700140038017002600dc00583af0042047c3518061003a3adc92f82d306da0ec47564021800a0dcc005800f000e00dc351801b002e075c0ee86f515720dd4555400b801e006c17a800b03de005c009811f00420ebc1b78e9f19c6411a010c005006e07bc00b8013023e001c351801b209601244ce81411229002e0f7800b00424b7400e4021802e004c08f83af2085007600b8013023e06aa005c0050026006c00384ab06ba002c506859680270014009800f007a00dc70680070d463744018800100361b3400e861b03de00841598bcf15aa0bb46834021800a00dc0098031000e1a8c00086cd003a186c0f78173001e383400d8f7f1e260dc4086401d800a004c007803d006e383400386a3006200040a38049002e1b3402c801d06ea3aac7bf93e9004211c40f68c350116015404c401d800a004c0248007003612ac656801d174100f600280130092001c00d84ab002e2eb466b801d912e04ac62787568027001400380370d46000400d80170d9a146400e861b044e00f431280130016221c6034013800a001c01b86a300020074366803d0c36189400d80170a32044c009401d800a019c00b800f000e00dc351800100361b3403887af0eb201145d6811302ea4cb45e78b730f0a0072022c005001e006c03887af0eb2530400380370d46000400b86cd008a01cc3c28ab880e708b400d4045801e006c03882bd00ce01cc089826d008a341a039c00f003601c43d78759002e042c672407180ce005c28c807100e6339466f8005001e001c01b86a3002e1154177837102fa0e3c8c14073803601cc15e800f022649fc1368d0680e7006c00b8bad022649fc5dc4071800a001c01b86a300021b343c280170a32006c00e807300e22ae4089927f158501ce00d8017180e044c93f8c0c80e3003c00d81dd00ce183400b807480cf005c28c801b1946044c033927f1959019e00d8ba1002e328c08993868017006c00b800a808b00143d7870f000e12ac0958142806f00dc00b83af008a00dc00b811f1d4e019696e8ce300da484482b905b016e00640b182f320b1011601b8017023e0ebc75392dd19c603c482b804502c64162025c2b308550116002929d006e001c2558017023e11fa020cba102ea2f3a01bc005002e001c01b803109b100de00286cd06960d3c1469259000a005c01b8041071e1b341a78a9f03820d2c947844106b24802020c0050d9a0d2c1a78037251e001c020873102fd01060028a15000a1b341a781c1006e2a7c03b4037800a005c020824a8037001401b8017000e1364024801b023e011496e9215026a3a6459e812b15ed01160028017000e1364024804b13da27ac4fb804513c9012e002800700961a8c00b801b023e1364024806520ca3aac0788ce320c20dfc8314065800a001c02586a300021a6c00b801b023e136402480611d6e0db41b78ead1d62100413383db074a0192030c0050d4603c4671806120d60dbc833406186da058c839404b800a005c00d811f000e1364024804b20ae3a9c0788ce320b2058c82d404b800a005c00d811f000e1364024801fa5ba3a9a00dc005002e001c26c80370d9a00c4706801b1a2a0e7c01c93dd153e15340d0801f08821cc4025401f802e10ec4bf89bb27d225ea00dc01f000a00dc00b800709b20124351800127ba01646e88e0d001e006c03082d300cb00dc00b8371163e2ce45968af306ea1862030c00f00360dc42948b4e80b300147068017000e1b3439894d9009630d417b401f800a005c00384d91ba21a8c0008e0d006200dc366891b27d200841c887e508e230d47bf844d003e015654f88b88083001401c805927b900de0028055000e00dc0028055007a1b3430d8b4f0082298a01ec0050d9a00f40f4405580aa01845a78065000a183c66c809311bd0196088800480c3005c5998b3d00362d540028017000e1364024811f00aa062c030928d12c2073430783971d590186002818b0cfe001c25586cd0f561e943c887b1022a375c25140558122001400b800709b2012459e89351666117c15988dd16ad01060078005000e0dc43b381ef1c1a3c7c3518f10806f018400040258d6e35f45358e4c8043005c031401f800a005c4f586cd05660dd44f8861b13d1006e0c48b5480031abc00d8d8f003e00f400080811b060db46c083651089007e00b811f075e359a00dc0050d9a2f4c199806c8003001432986b70c964a5c00d85850732000401e8e0d03de0254384842f07a21ed4952882080370e6496e89830e1236341e884ed25fe019450187f1254a00f40f68820802f001400381170036005c01286a325ba00dc00f8a030102148c90691d8803f00140108007004a1a8c34d8017090a) (ReplayFast.packedGroup 6 0x14003800b015e007c05a80b704120ecc4bd848b005e110400e80ad0132147c45d804d0af201e4004401f8046002c003897b000a0ed4245801f0762110400e84590866011a011c0070016008c01d801912f61fcc01780bd0a3e026477d402f803200141da848b0fe64804220801d015a147c04c4019832a01ac03692dd2422338c05980b7002a0064010815902be039c1f4840e80471fd4005800712f6007e002855709164acc05a80c909ae116422040178aba019c6ff4007800e002e0028045002e047c0178031205201f406885c70156008c01b800b003e415c1598bce806f04ac01e8315001e34245a08cdb0ce6012a011c031000a011400b811f20aa008c048806c806300140228017075d00be0118005008a005c017813b0bbe00c402b81fb00b900c60ca820b19aa0a2c0418269122900be0028045002e047c0328023800a01140ec80179c1a0014022807d001e008c06c801700620344017813f017e22ea018c0d9000a011403e857d071e0abc11b809301823d1a00bc00f00620084220801700fa15340bc843b098100c601180d9001e0014022853f017e00dc0188f5701520104048836b00c61f9495a851e808302a406c817f01be4d0a01bc6fd085e00649f4818f02fd00c6002801d1d8e3d8c7a38f5b066e127c01e4023800a0114011853f006202944bd8f631d8e4fa424f86fd1eb500c60398f56804701cc0078005008a008400b8023005e010401880d31eae0e3c0528e3101ba3c4409581f4806301cc9308f5b01b63d5a017c005008a01f4068806880470084002804500fa071c01180d1130e1532011c0050042071c6be807d00f20ab44bf854c802f00146be804500fa4fa400b81c70762480403a80d10b5e032405b80710b4201ec28f4017800a0114031807d0e62090c018804f057202ac10383d280271d9c03f4005802e004c0024017802e0162009c0130162344c98f4013802e016401b8013004600bc0c58087001d00be00b80cc804701448a14013802e008c02c80370802004c066913e8027008c01b840122c214740094023802e008c03a805300b20252011c00f002e008c02c80048047008400b802301024b4c92d925f108e010c042802e8103005c02c80812286284c0668087023a03ca040c02102ca0a940409153130e03a2040c02125ba008a023c25101ad005e01b8047002e001403e808b00a6179c326861103f1005e00b80ef1ab2014c040864d06ae179a023c037008e35f403e80890116011a01bc07500a601f405c80bd015a005c01080ed01e223dc0514017817a030a009c0171c9e004c01b807d0116014c03a808900b1005e009801700fa014c32580cb004202fc04640cb8196004c1528165004603846ac91e318ba454a065c07500a601f400b4013802602e603a8053012b01f4002405182ca0354010913d24ba3d1a009cd450026022c002401381ee01440648207005a02541798013227d025602882970192081c01687b511d2082c0658b1901131e142f34051841203da002c00525ba001401b805108aa00840b282a5032a454c90683ef195a126c65b4051800a065401b92dd012a01440b2808923ba008204ad20d043102260ca816501aa00848ac913d01c6125c22c80cd085a357a028c00525ba00dc8a982a519c60082002c005008f011c0118020808f00dc200845507ee03ac1c380e50bce3d92002cd7d006e01d405c808900a61aec007809500422cbc22a804723a603ac0028050812b022405c8d7d01e2028c002834480a3101c1388f5b1ec63d1c24b80cc800b130c0288393000a07ba01bc09501f200da002c00512d500de03a80530d7602e47b09143032a00dc87e827109e2030207cc09500ea014c05e80ad004203b4061c0e101de065406140ed81da1b4c07840958b2a1bcc0c4917501f2003c2d48549012a3d849698a1281f3143c07c915f1a7e004c401854081f3143c08e83b30152150407bc00f04aa2f82079c18b22bd008e07880ed004503c67b082a51eb101be8a9806f1eb503b60b28f6081d73d6c06a8f58806b00d4041809f227500d6041809f21ea453c8a880352011016e0be805a81d301f42a340859bf20212073c9b102fa2662051c1651eb5021601480b30266021202dc05b01462e92042c01b263d01ee0e78e6680030004042401180020042002c07b0009021e000808680b7000402d40dd80020bea06dc0010b69017e000805e81b30a4c00240d780020b72069c00500020802067c0ed00090336000819c8197000425b40c380022282060c0010bad02fe00086fa817b00043f540bb80021b8a05cc2d5000902c63ba8004815f00043ec40ad80022ea2055c5ef000902a60008c9c814f000418740a5800209e2051c00116cd02860008636813f000439e40998002218a04ac0011975024e0008c2c812300042f1408da7ba0012045c6ad000902263808004810347ac002407d8d96001203cc697000901de34a800480eb1a14002407380020caa038c001056d019e2f0800480c300045c1405980020ac202ac6a70009014e354800480931a74002404589aa0012020c58112d5002e005896e807b000461f4037811207ba018c65b0486001434b8577039d00867af806b242201b482d8015016604cc075401d800a12ac4ae820e803700041714017873a0bac681401383163462005ccf50002)) (q (ReplayFast.packedGroup 4 0x242d98003000d003e0158015000200a4062805f018e1ed405983f5269a027401981f102be00d2005c001026a00ac00a802910960314002800d00be01dc6da80c70f6a03fc00482050c560724005400d800204d407f802b0052212c06380c51b6a3944004805500ea081431582f3060e002e1be80a11ead002657e8000800f078401081c500dd000e57d899508b100060038e0d001600047638bc5025633fa000c0070016000422a802102fa32b40048ba08003001c002800b0002003400784d9002e004c1608613013600e49298003094e0124008400380020034007800b000e001426c80170026184c148800318e2070c04b401383de004c0d690be80070014005800109b201d422183f119c6009430e8002801b0184003803d001304ac17840018012002c00084550042006402b8803027e3d5c02d80a68003003c0048007001600140008227027e01244688011117617d405e82f28003001c00580091afa001403980010416251410488e9040e249405a80c91eae00b422c82f30142027c22083770106102c0138049011d00066be8005000207a404d800d0c260124468801109862dfa000c05700e6001425580591eae0ff4050809f03f6000406740198032003c66281fb174100660be80f5001d0026035819502fe001e00580190046) (q (ReplayFast.packedGroup 2 0xac07f87b50006001409e8204800b000442581351b6a000c002800107ea031c07f802b0f6a01e401f8009017622fc2cd4003800204d4015884b018e031400586291a02000409a802b002a00a442580c5000a003402f80ff1b6a031c3da83f500ee00fc00585651ca21b946e8855d0c52003c03e86bb0166) (ReplayFast.packedGroup 0 0x3600041fa8db5109604d406280c70052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34368 : (runProg 6 (evenMask 217) (s34368,get4 s34368 0) p34368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h45 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s34368 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z6981,(R u1 Z5 1)⟩,⟨Z943,(R (R Z5100 u84 84) u91 91),Z943,Z943⟩,⟨Z1956,(R Z5541 u127 127),Z1956,Z1956⟩,⟨Z2772,(R Z6328 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4244 u56 56) u120 120),(R Z7198 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5226 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2161,Z2161⟩,⟨(R u57 Z3033 57),(R (R Z6716 u4 4) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R Z7529 u28 28),(R u65 Z428 65)⟩,⟨Z1487,(R Z5341 u90 90),Z1487,Z1487⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z5800 u107 107),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,⟨Z3386,(R (R Z6787 u4 4) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z705,Z4973,Z7808,Z705⟩,⟨Z1743,(R (R Z5439 u91 91) u117 117),Z1743,Z1743⟩,⟨Z2602,(R Z6000 u4 4),Z2602,Z2602⟩,⟨Z3620,(R Z6863 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7038 u80 80),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5144 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,Z6428,Z2851,Z2851⟩⟩,⟨⟨Z296,(R (R Z4334 u91 91) u107 107),(R Z7255 u28 28),Z296⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨Z2209,(R Z5713 u117 117),Z2209,Z2209⟩,⟨Z3116,(R Z6735 u4 4),Z3116,Z3116⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4704,(R Z7593 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1572,(R (R Z5369 u90 90) u117 117),Z1572,Z1572⟩,⟨Z2426,(R (R Z5844 u56 56) u120 120),Z2426,Z2426⟩,⟨Z3471,(R Z6805 u4 4),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5018 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1773,Z1773⟩,⟨Z2642,Z6052,Z2642,Z2642⟩,⟨Z3694,Z6884,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u100 100),(R Z7085 u28 28),(R u65 Z63 65)⟩,⟨Z1077,(R Z5181 u84 84),Z1077,Z1077⟩,⟨Z2024,(R (R Z5624 u107 107) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6508,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4405 u117 117),(R Z7407 u80 80),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z5741,Z2253,Z2253⟩,⟨Z3230,(R Z6751 u4 4),Z3230,Z3230⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4911 u84 84),(R Z7691 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1639,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1639,Z1639⟩,⟨Z2486,(R (R Z5865 u117 117) u127 127),Z2486,Z2486⟩,⟨Z3531,(R Z6825 u4 4),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R Z5489 u91 91),Z1826,Z1826⟩,⟨Z2663,(R Z6176 u80 80),Z2663,Z2663⟩,⟨Z3739,Z6900,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4163 u84 84),Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5204 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z5657 u100 100),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6600,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4494 u100 100),(R Z7475 u80 80),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u45 Z2296 45),Z5772,(R u45 Z2296 45),(R u45 Z2296 45)⟩,⟨Z3326,(R Z6768 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4946 u90 90),(R Z7751 u28 28),Z652⟩,⟨(R u65 Z1692 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z5956 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3578,(R (R Z6844 u4 4) u28 28),Z3578,Z3578⟩⟩,⟨⟨Z878,(R Z5071 u84 84),Z878,Z878⟩,⟨(R Z1919 u109 109),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2694,Z6248,Z2694,Z2694⟩,⟨Z3795,(R Z6940 u80 80),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z6992 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5120 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1966,(R Z5553 u107 107),Z1966,Z1966⟩,⟨(R u62 Z2789 62),Z6352,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R Z4260 u90 90),(R Z7217 u28 28),Z269⟩,⟨(R u71 Z1158 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R Z5696 u100 100),Z2171,Z2171⟩,⟨Z3071,(R Z6720 u4 4),Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z4663 u56 56) u120 120),Z7548,Z440⟩,⟨(R Z1497 u94 94),(R (R Z5352 u90 90) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2365 62),(R (R Z5806 u107 107) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R (R Z6791 u4 4) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4988 u56 56) u120 120),Z7820,(R u7 Z714 7)⟩,⟨Z1756,(R (R Z5443 u91 91) u100 100),Z1756,Z1756⟩,⟨Z2610,(R Z6016 u4 4),Z2610,Z2610⟩,⟨Z3645,(R Z6867 u4 4),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7043 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5153 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6448,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4352 u91 91),Z7287,(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z5264 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2214,(R Z5718 u107 107),Z2214,Z2214⟩,⟨Z3120,(R Z6739 u4 4),Z3120,Z3120⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4718 u117 117) u127 127),Z7608,(R u12 Z499 12)⟩,⟨Z1582,(R (R Z5373 u90 90) u107 107),Z1582,Z1582⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5850 u56 56) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3498,(R Z6811 u4 4),Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R (R Z5026 u56 56) u107 107) u120 120),Z774,Z774⟩,⟨Z1791,(R Z5466 u91 91),Z1791,Z1791⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3710,Z6888,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,Z7091,(R u65 Z67 65)⟩,⟨Z1086,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1086,Z1086⟩,⟨Z2052,(R (R Z5640 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4412 u56 56) u120 120),(R Z7421 u80 80),(R u71 Z332 71)⟩,⟨Z1296,Z5292,Z1296,Z1296⟩,⟨(R u12 Z2257 12),(R Z5748 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6755 u4 4),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4921 u90 90),Z7729,Z599⟩,⟨(R Z1654 u94 94),(R Z5401 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3548,(R Z6830 u4 4),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5057 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R (R Z5493 u91 91) u127 127),Z1835,Z1835⟩,⟨Z2668,Z6192,Z2668,Z2668⟩,⟨Z3757,Z6918,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7154,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5208 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5665 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6648,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4542 u56 56) u120 120),Z7497,(R u1 Z389 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5315 u90 90) u91 91) u100 100),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u45 Z2306 45),(R Z5778 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R Z6772 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z659,(R Z4952 u91 91),(R Z7755 u28 28),Z659⟩,⟨(R u65 Z1700 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,(R Z5962 u4 4),Z2570,Z2570⟩,⟨Z3593,(R Z6848 u4 4),Z3593,Z3593⟩⟩,⟨⟨Z897,(R (R Z5077 u84 84) u90 90),Z897,Z897⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5512 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6268,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3805,Z6957,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z6999 u28 28),(R u65 Z19 65)⟩,⟨Z977,(R (R (R Z5129 u84 84) u100 100) u107 107),Z977,Z977⟩,⟨(R Z1974 u110 110),(R Z5571 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2816 126),Z6384,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R (R Z4280 u90 90) u107 107),Z7241,Z288⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R (R Z5703 u100 100) u117 117),Z2186,Z2186⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6725 u4 4),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4681 u56 56) u120 120),Z7561,(R u12 Z453 12)⟩,⟨Z1557,(R (R Z5357 u90 90) u100 100),Z1557,Z1557⟩,⟨(R u45 Z2402 45),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3443,(R (R Z6796 u4 4) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4995 u100 100),Z7828,(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R (R (R Z5450 u91 91) u100 100) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,(R Z6028 u4 4),Z2619,Z2619⟩,⟨Z3656,(R Z6872 u4 4),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7054,Z35⟩,⟨Z1054,(R (R Z5163 u84 84) u107 107),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z5603,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),Z6468,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4356 u91 91) u117 117),(R Z7303 u80 80),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5268 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2245,(R (R Z5724 u107 107) u127 127),Z2245,Z2245⟩,⟨(R u62 Z3191 62),(R Z6743 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4723 u56 56) u120 120),(R Z7633 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5378 u90 90) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2459,(R Z5856 u127 127),Z2459,Z2459⟩,⟨Z3506,(R Z6816 u4 4),Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R Z5039 u56 56) u120 120),Z811,Z811⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5472 u91 91) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2652,(R Z6112 u80 80),Z2652,Z2652⟩,⟨Z3716,Z6892,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4119 u127 127),Z7103,(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R Z5194 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z6560 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4464,(R Z7440 u80 80),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5297 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2261 12),(R Z5752 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6759 u4 4),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4930,(R Z7740 u28 28),Z620⟩,⟨Z1659,(R Z5406 u90 90),Z1659,Z1659⟩,⟨Z2507,Z5890,Z2507,Z2507⟩,⟨Z3564,(R Z6835 u4 4),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R Z5062 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5498 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2675,Z6212,Z2675,Z2675⟩,⟨Z3763,Z6926,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4210,Z7163,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5213 u91 91) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2141,(R Z5670 u100 100),Z2141,Z2141⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4578 u56 56) u120 120),Z7515,(R u1 Z401 1)⟩,⟨Z1458,(R (R Z5320 u90 90) u91 91),Z1458,Z1458⟩,⟨(R (R u45 Z2316 45) u61 61),(R (R Z5785 u117 117) u127 127),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3373,(R Z6776 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4957 u91 91) u107 107),(R Z7761 u28 28),(R Z676 u30 30)⟩,⟨Z1706,(R (R Z5427 u91 91) u117 117),Z1706,Z1706⟩,⟨Z2584,(R Z5976 u4 4),Z2584,Z2584⟩,⟨Z3610,(R Z6852 u4 4),Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5082 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R (R Z5518 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2731,Z6288,Z2731,Z2731⟩,⟨Z3818,Z6973,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7024,(R u65 Z23 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R (R Z5137 u84 84) u100 100) u127 127),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1981 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6408,Z2836,Z2836⟩⟩,⟨⟨Z292,(R (R Z4322 u91 91) u100 100),(R Z7251 u28 28),Z292⟩,⟨(R u71 Z1174 71),(R Z5251 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R (R Z5707 u100 100) u127 127),Z2196,Z2196⟩,⟨Z3106,(R Z6731 u4 4),Z3106,Z3106⟩⟩,⟨⟨Z473,(R Z4696 u117 117),(R Z7589 u28 28),Z473⟩,⟨Z1564,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1564,Z1564⟩,⟨Z2409,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2409,Z2409⟩,⟨Z3452,(R Z6801 u4 4),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5009 u56 56) u120 120),Z7837,(R u71 Z745 71)⟩,⟨Z1765,(R Z5457 u91 91),Z1765,Z1765⟩,⟨Z2632,Z6036,Z2632,Z2632⟩,⟨Z3677,(R Z6878 u4 4),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),Z7066,(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5607 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4364 u91 91),Z7396,(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5274 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),Z5736,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3200 126),(R Z6747 u4 4),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4904 u84 84),(R Z7650 u28 28),(R u12 Z547 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5384 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R (R Z5860 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3521,(R Z6820 u4 4),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z5046 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1820,Z1820⟩,⟨Z2659,Z6136,Z2659,Z2659⟩,⟨Z3733,Z6896,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4130 u84 84) u91 91),(R Z7130 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5198 u90 90),Z1106,Z1106⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5652 u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4478 u100 100) u107 107),(R (R Z7448 u28 28) u80 80),(R u7 Z344 7)⟩,⟨Z1360,(R Z5302 u127 127),Z1360,Z1360⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5759 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3321,(R Z6763 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4937 u90 90) u91 91),(R Z7745 u28 28),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),Z5906,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,(R (R Z6840 u4 4) u28 28),Z3570,Z3570⟩⟩,⟨⟨Z866,(R Z5067 u84 84),Z866,Z866⟩,⟨(R u45 Z1885 45),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2682,Z6232,Z2682,Z2682⟩,⟨Z3780,(R Z6932 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4227,Z7170,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2154,Z2154⟩,⟨(R u57 Z3029 57),Z6708,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4604 u107 107),(R Z7524 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5325 u90 90) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z5796 u107 107),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3380,(R (R Z6782 u4 4) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z7768 u28 28),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1726,(R (R Z5431 u91 91) u100 100),Z1726,Z1726⟩,⟨Z2590,(R Z5988 u4 4),Z2590,Z2590⟩,⟨Z3615,(R Z6858 u4 4),Z3615,Z3615⟩⟩,⟨⟨Z917,(R (R Z5088 u84 84) u91 91),Z917,Z917⟩,⟨Z1950,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1950,Z1950⟩,⟨(R Z2740 u61 61),(R Z6304 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3824,Z6977,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z6982 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5101 u84 84) u91 91) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1957,(R Z5542 u107 107),Z1957,Z1957⟩,⟨(R u62 Z2777 62),(R Z6332 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,(R Z4251 u127 127),(R Z7205 u28 28),Z247⟩,⟨(R u7 Z1146 7),Z5228,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,(R Z5691 u100 100),Z2162,Z2162⟩,⟨(R u57 Z3034 57),(R Z6717 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4618 u107 107) u127 127),(R Z7530 u28 28),(R u65 Z430 65)⟩,⟨Z1490,(R (R Z5343 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u62 Z2360 62),(R (R Z5801 u107 107) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R (R Z6788 u4 4) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R Z4975 u117 117),Z7810,(R u7 Z707 7)⟩,⟨Z1744,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1744,Z1744⟩,⟨Z2605,(R Z6004 u4 4),Z2605,Z2605⟩,⟨Z3633,(R Z6864 u4 4),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,Z7039,(R u65 Z28 65)⟩,⟨Z1038,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6432,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4336 u91 91) u107 107),Z7274,Z297⟩,⟨Z1203,(R Z5259 u107 107),Z1203,Z1203⟩,⟨Z2210,(R (R Z5714 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3117,(R Z6736 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7594 u28 28),(R Z491 u90 90)⟩,⟨Z1574,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1574,Z1574⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5846 u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3472,(R Z6807 u4 4),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u80 80),Z5019,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,(R Z5462 u91 91),Z1787,Z1787⟩,⟨Z2643,Z6056,Z2643,Z2643⟩,⟨Z3696,Z6885,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,Z7087,(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5182 u84 84) u127 127),Z1079,Z1079⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z6512,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4406 u117 117),(R Z7409 u80 80),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z5742 u127 127),Z2254,Z2254⟩,⟨Z3231,(R Z6752 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z4914 u84 84),(R Z7693 u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨Z1641,(R Z5397 u90 90),Z1641,Z1641⟩,⟨Z2488,(R (R Z5866 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3545,(R Z6826 u4 4),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5053 u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R (R Z5490 u91 91) u117 117),Z1829,Z1829⟩,⟨Z2664,Z6180,Z2664,Z2664⟩,⟨Z3741,Z6905,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1115,Z1115⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7476 u80 80),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5310 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u45 Z2297 45),(R Z5773 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z6769 u4 4) u28 28),Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z4947 u90 90),(R Z7752 u28 28),Z653⟩,⟨(R u65 Z1694 65),(R Z5418 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z5957 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R (R Z6845 u4 4) u28 28),Z3579,Z3579⟩⟩,⟨⟨Z879,(R (R Z5072 u84 84) u127 127),Z879,Z879⟩,⟨(R Z1920 u117 117),(R (R Z5508 u91 91) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6252,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3799,(R Z6942 u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z6993 u28 28),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,(R (R Z5555 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u62 Z2790 62),Z6356,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R Z4266 u90 90) u100 100),Z7220,Z270⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2177,Z2177⟩,⟨(R Z3092 u64 64),(R (R Z6721 u4 4) u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z443 12),Z4665,Z7550,(R u12 Z443 12)⟩,⟨(R Z1498 u94 94),(R (R Z5353 u90 90) u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2367 62),(R (R Z5807 u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3433,(R Z6793 u4 4),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),(R Z4990 u127 127),Z7823,(R u7 Z716 7)⟩,⟨Z1757,(R (R Z5444 u91 91) u100 100),Z1757,Z1757⟩,⟨Z2611,(R Z6018 u4 4),Z2611,Z2611⟩,⟨Z3649,(R Z6868 u4 4),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7048,(R u65 Z32 65)⟩,⟨Z1047,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z5598,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6452,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4353 u91 91) u117 117),Z7290,(R u7 Z314 7)⟩,⟨Z1210,(R (R Z5265 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2242,(R Z5719 u107 107),Z2242,Z2242⟩,⟨Z3121,(R Z6740 u4 4),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4719 u117 117) u127 127),Z7614,(R u12 Z503 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5375 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3500,(R Z6813 u4 4),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z776 12),(R Z5027 u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1803,(R (R Z5469 u91 91) u117 117),Z1803,Z1803⟩,⟨Z2647,Z6100,Z2647,Z2647⟩,⟨Z3712,Z6889,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4105 u117 117),Z7093,(R u65 Z68 65)⟩,⟨Z1088,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R Z2053 u56 56),(R Z5642 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4416,(R Z7436 u80 80),(R u71 Z333 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2258 12),(R (R Z5749 u117 117) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3302 126),(R Z6756 u4 4),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u45 Z609 45),Z4924,(R Z7735 u28 28),(R u45 Z609 45)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5402 u90 90) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z5871 u117 117) u127 127),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3550,(R Z6831 u4 4),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5058 u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,(R Z5494 u91 91),Z1839,Z1839⟩,⟨Z2669,(R Z6196 u28 28),Z2669,Z2669⟩,⟨Z3759,Z6920,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4182 u84 84),Z7156,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1124 u94 94),(R Z5209 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5667 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4543 u56 56) u120 120),(R Z7502 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5316 u90 90) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u45 Z2308 45),(R (R Z5780 u56 56) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,(R Z6773 u4 4),Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4953 u91 91),(R Z7757 u28 28),Z663⟩,⟨(R u65 Z1701 65),(R Z5424 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z5964 u4 4),Z2576,Z2576⟩,⟨Z3595,(R Z6849 u4 4),Z3595,Z3595⟩⟩,⟨⟨Z909,(R (R Z5078 u84 84) u90 90),Z909,Z909⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6272,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3806,(R Z6961 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7003,(R u65 Z20 65)⟩,⟨Z983,(R (R Z5132 u84 84) u100 100),Z983,Z983⟩,⟨(R Z1975 u110 110),(R (R Z5574 u56 56) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7243,Z289⟩,⟨(R u71 Z1169 71),(R Z5246 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u110 110),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3102,(R Z6727 u4 4),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4683 u56 56) u120 120),Z7566,(R u12 Z456 12)⟩,⟨Z1559,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1559,Z1559⟩,⟨(R u45 Z2404 45),(R (R Z5812 u107 107) u117 117),(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3446,(R Z6798 u4 4),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4999 u56 56) u100 100) u120 120),Z7831,(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,Z6029,Z2620,Z2620⟩,⟨Z3663,(R Z6874 u4 4),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7055,(R u1 Z40 1)⟩,⟨Z1060,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z5604 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6472,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7310 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5271,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2246 12),Z5733,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6744 u4 4),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4724 u56 56) u120 120),Z7641,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2463,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2463,Z2463⟩,⟨Z3512,(R Z6817 u4 4),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5474 u91 91) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2655,Z6116,Z2655,Z2655⟩,⟨Z3718,Z6893,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,(R Z4121 u84 84),Z7124,Z87⟩,⟨(R Z1102 u30 30),(R Z5195 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,(R (R Z5649 u117 117) u127 127),Z2071,Z2071⟩,⟨(R u121 Z2958 121),(R Z6562 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4467 u127 127),(R Z7442 u80 80),(R u7 Z338 7)⟩,⟨Z1353,(R Z5299 u117 117),Z1353,Z1353⟩,⟨(R u12 Z2262 12),(R Z5754 u107 107),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3318,(R Z6760 u4 4),Z3318,Z3318⟩⟩,⟨⟨Z628,Z4931,(R Z7741 u28 28),Z628⟩,⟨(R u1 Z1663 1),(R (R Z5407 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5894 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z6836 u4 4),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z856 65),(R Z5063 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u45 Z1873 45),(R (R Z5499 u91 91) u117 117),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2676,Z6216,Z2676,Z2676⟩,⟨Z3775,Z6928,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,Z7165,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5215 u91 91),Z1129,Z1129⟩,⟨Z2147,(R (R Z5671 u100 100) u127 127),Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6680,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4579 u56 56) u120 120),Z7520,(R u1 Z402 1)⟩,⟨Z1459,(R (R Z5321 u90 90) u91 91),Z1459,Z1459⟩,⟨(R (R u45 Z2318 45) u61 61),(R (R Z5786 u56 56) u120 120),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3375,(R Z6777 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R Z4960 u91 91),(R Z7763 u28 28),(R Z677 u30 30)⟩,⟨Z1712,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1712,Z1712⟩,⟨Z2585,(R Z5978 u4 4),Z2585,Z2585⟩,⟨Z3611,(R Z6854 u4 4),Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨Z2732,Z6292,Z2732,Z2732⟩,⟨Z3820,Z6974,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7025,(R u65 Z24 65)⟩,⟨Z1023,(R Z5138 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5580 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,(R Z6412 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z293,(R Z4327 u91 91),(R Z7252 u28 28),Z293⟩,⟨(R u71 Z1175 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z5708 u107 107),Z2198,Z2198⟩,⟨Z3107,(R Z6732 u4 4),Z3107,Z3107⟩⟩,⟨⟨Z484,(R (R Z4698 u56 56) u120 120),(R Z7590 u28 28),Z484⟩,⟨Z1566,(R Z5363 u90 90),Z1566,Z1566⟩,⟨Z2411,(R (R Z5816 u107 107) u127 127),Z2411,Z2411⟩,⟨Z3456,(R Z6802 u4 4),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z5012 u107 107),Z7844,(R u71 Z746 71)⟩,⟨Z1767,(R Z5458 u91 91),Z1767,Z1767⟩,⟨Z2633,Z6040,Z2633,Z2633⟩,⟨Z3689,(R Z6879 u4 4),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R Z7068 u80 80),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R Z5176 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z6496 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4380,(R Z7398 u80 80),(R u71 Z325 71)⟩,⟨Z1235,(R Z5276 u127 127),Z1235,Z1235⟩,⟨Z2250,(R Z5737 u127 127),Z2250,Z2250⟩,⟨(R u126 Z3201 126),(R Z6748 u4 4),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4905 u84 84) u90 90),(R Z7688 u28 28),(R u12 Z550 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,(R Z6822 u4 4),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z5047 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,(R (R Z5479 u91 91) u107 107),Z1821,Z1821⟩,⟨Z2660,Z6160,Z2660,Z2660⟩,⟨Z3735,Z6897,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4142 u84 84) u100 100),(R Z7132 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5199 u90 90) u107 107),Z1108,Z1108⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5653 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2962 121),Z6584,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4486 u100 100),(R (R Z7449 u28 28) u80 80),(R u71 Z361 71)⟩,⟨Z1361,(R (R Z5304 u56 56) u120 120),Z1361,Z1361⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5760 u107 107) u127 127),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3323,(R (R Z6764 u4 4) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4940 u90 90) u100 100),(R Z7746 u28 28),(R Z649 u109 109)⟩,⟨(R u1 Z1675 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),Z5910,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,(R (R Z6841 u4 4) u28 28),Z3572,Z3572⟩⟩,⟨⟨Z869,(R Z5068 u84 84),Z869,Z869⟩,⟨(R u45 Z1888 45),(R (R Z5504 u91 91) u117 117),(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2686,(R Z6236 u80 80),Z2686,Z2686⟩,⟨Z3782,(R Z6934 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4231,(R Z7178 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5220 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,(R (R Z5678 u100 100) u107 107),Z2157,Z2157⟩,⟨(R u57 Z3030 57),Z6712,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4607 u107 107) u117 117),(R Z7525 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5326 u90 90) u91 91) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z5797 u107 107),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,⟨Z3382,(R (R (R Z6783 u4 4) u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4965 u91 91) u127 127),Z7798,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1729,(R Z5432 u91 91),Z1729,Z1729⟩,⟨Z2592,(R (R Z5990 u4 4) u28 28),Z2592,Z2592⟩,⟨Z3616,(R Z6859 u4 4),Z3616,Z3616⟩⟩,⟨⟨Z926,(R (R Z5096 u84 84) u91 91),Z926,Z926⟩,⟨Z1951,(R (R Z5531 u100 100) u127 127),Z1951,Z1951⟩,⟨(R Z2741 u61 61),(R Z6308 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3825,Z6978,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3841,Z6986,(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5111 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1962,(R Z5547 u117 117),Z1962,Z1962⟩,⟨(R u62 Z2780 62),(R Z6340 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,(R (R Z4255 u90 90) u91 91),Z7211,Z267⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R (R Z5692 u100 100) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R Z6718 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4619 u107 107) u127 127),Z7542,(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R (R Z5348 u90 90) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2362 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R (R Z6789 u4 4) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4986,Z7813,(R u7 Z710 7)⟩,⟨Z1746,(R Z5441 u91 91),Z1746,Z1746⟩,⟨Z2607,(R Z6008 u4 4),Z2607,Z2607⟩,⟨Z3641,(R Z6865 u4 4),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7041,(R u65 Z29 65)⟩,⟨Z1041,(R Z5146 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z5586 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6440,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R Z4343 u91 91),Z7276,Z298⟩,⟨(R Z1205 u56 56),Z5261,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,Z5715,Z2212,Z2212⟩,⟨Z3118,(R Z6737 u4 4),Z3118,Z3118⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7595 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1578,(R Z5371 u90 90),Z1578,Z1578⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3475,(R (R Z6808 u4 4) u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z770 12),(R Z5022 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,(R (R Z5463 u91 91) u127 127),Z1788,Z1788⟩,⟨Z2644,Z6068,Z2644,Z2644⟩,⟨Z3707,(R Z6886 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u107 107),Z7088,(R u65 Z65 65)⟩,⟨Z1082,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z2041,(R (R Z5635 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z6516,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u117 117),(R Z7412 u80 80),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5283 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2255 12),(R (R Z5744 u56 56) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6753 u4 4),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z4915 u84 84),(R Z7695 u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨Z1650,(R (R Z5399 u90 90) u117 117),Z1650,Z1650⟩,⟨Z2497,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2497,Z2497⟩,⟨Z3546,(R Z6827 u4 4),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5054 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1830,Z1830⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3750,Z6906,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7150,(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R Z5206 u90 90),Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R (R Z5662 u100 100) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7483 u80 80),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u45 Z2299 45),(R (R Z5776 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,(R Z6770 u4 4),Z3331,Z3331⟩⟩,⟨⟨Z654,(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7753 u28 28),Z654⟩,⟨(R u65 Z1695 65),(R (R Z5419 u91 91) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5958 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z6846 u4 4) u28 28),Z3589,Z3589⟩⟩,⟨⟨Z882,(R (R (R Z5073 u84 84) u90 90) u91 91),Z882,Z882⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5509 u100 100),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6256 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,(R Z6949 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z6995 u28 28),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5127 u84 84) u100 100),Z971,Z971⟩,⟨(R Z1971 u110 110),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 Z2792 62),Z6368,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,(R Z4276 u90 90),Z7223,Z271⟩,⟨(R u71 Z1163 71),(R Z5234 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u110 110),(R (R Z5701 u100 100) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6722 u4 4),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,Z4667,Z7557,Z450⟩,⟨Z1553,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3437,(R Z6794 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4991 u100 100),Z7824,(R u7 Z719 7)⟩,⟨Z1758,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1758,Z1758⟩,⟨Z2612,(R Z6020 u4 4),Z2612,Z2612⟩,⟨Z3651,(R Z6869 u4 4),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7049,(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5158 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5599 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6456 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4354 u91 91) u117 117),(R Z7293 u80 80),(R u7 Z317 7)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨Z2243,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2243,Z2243⟩,⟨Z3123,(R Z6741 u4 4),Z3123,Z3123⟩⟩,⟨⟨Z512,(R (R Z4720 u117 117) u127 127),Z7623,Z512⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5376 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5852 u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3501,(R Z6814 u4 4),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5028 u107 107) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2648,Z6104,Z2648,Z2648⟩,⟨Z3713,Z6890,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4111 u56 56) u120 120),Z7099,(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2054 u56 56),(R (R Z5644 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2955 121),(R Z6552 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4435 u107 107),(R Z7437 u80 80),Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5295 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R (R Z5750 u56 56) u120 120),Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z6757 u4 4),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u45 Z615 45),Z4927,(R Z7737 u28 28),(R u45 Z615 45)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5404 u90 90) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3551,(R Z6832 u4 4),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z851 65),(R Z5059 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u4 4),(R (R Z5495 u91 91) u117 117),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2670,Z6200,Z2670,Z2670⟩,⟨Z3760,(R Z6922 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4199,Z7158,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1126 u94 94),(R (R Z5210 u91 91) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5668 u100 100) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6656,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4555 u107 107),Z7510,(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5317 u90 90) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u45 Z2310 45),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3341,(R Z6774 u4 4),Z3341,Z3341⟩⟩,⟨⟨Z667,(R Z4955 u91 91),(R Z7759 u28 28),Z667⟩,⟨(R u65 Z1703 65),(R Z5425 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z5968 u4 4),Z2581,Z2581⟩,⟨Z3596,(R Z6850 u4 4),Z3596,Z3596⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z5516,Z1925,Z1925⟩,⟨Z2722,Z6276,Z2722,Z2722⟩,⟨Z3808,Z6965,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7010,(R u65 Z21 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z1976 u110 110),(R Z5576 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6400,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z290,(R Z4315 u91 91),Z7244,Z290⟩,⟨(R u71 Z1171 71),(R Z5247 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u110 110),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3103,(R Z6728 u4 4),Z3103,Z3103⟩⟩,⟨⟨Z459,(R (R Z4684 u56 56) u120 120),(R Z7568 u28 28),Z459⟩,⟨Z1560,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1560,Z1560⟩,⟨Z2407,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2407,Z2407⟩,⟨Z3447,(R Z6799 u4 4),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z5006,Z7832,(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),(R (R (R Z5453 u91 91) u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z6030,Z2623,Z2623⟩,⟨Z3670,(R Z6875 u4 4),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7058 u28 28),(R u1 Z41 1)⟩,⟨Z1070,(R Z5172 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6476,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7322 u28 28),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),Z5272,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,(R Z5734 u117 117),Z2247,Z2247⟩,⟨(R u126 Z3195 126),(R Z6745 u4 4),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7646 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1606,(R Z5380 u90 90),Z1606,Z1606⟩,⟨Z2469,(R Z5858 u117 117),Z2469,Z2469⟩,⟨Z3515,(R Z6818 u4 4),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),(R Z5043 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R Z5475 u91 91) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2657,Z6120,Z2657,Z2657⟩,⟨Z3719,Z6894,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,(R Z4123 u84 84),(R Z7128 u28 28),Z88⟩,⟨Z1103,(R (R Z5196 u90 90) u100 100),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5650 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2959 121),(R Z6568 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4471 u100 100),(R (R Z7445 u28 28) u80 80),(R u7 Z342 7)⟩,⟨Z1355,(R (R Z5300 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2280,(R (R Z5757 u107 107) u117 117),Z2280,Z2280⟩,⟨Z3319,(R Z6761 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z631,(R Z4933 u117 117),(R Z7742 u28 28),Z631⟩,⟨(R u1 Z1666 1),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z5898,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6837 u4 4),Z3568,Z3568⟩⟩,⟨⟨Z859,(R (R Z5064 u84 84) u107 107),Z859,Z859⟩,⟨(R u45 Z1876 45),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨Z2680,Z6224,Z2680,Z2680⟩,⟨Z3776,Z6929,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4219 u107 107),Z7167,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5216 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,(R (R Z5673 u100 100) u107 107),Z2149,Z2149⟩,⟨(R u57 Z3021 57),Z6688,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u107 107),(R Z7522 u28 28),(R u65 Z415 65)⟩,⟨Z1461,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1461,Z1461⟩,⟨(R (R u45 Z2319 45) u61 61),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3376,(R (R Z6779 u4 4) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4961 u91 91),(R Z7764 u28 28),Z683⟩,⟨Z1723,(R Z5429 u91 91),Z1723,Z1723⟩,⟨Z2586,(R Z5980 u4 4),Z2586,Z2586⟩,⟨Z3613,(R Z6856 u4 4),Z3613,Z3613⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5086 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,(R Z5520 u127 127),Z1945,Z1945⟩,⟨Z2735,(R Z6296 u80 80),Z2735,Z2735⟩,⟨Z3821,Z6975,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7026,(R u65 Z25 65)⟩,⟨Z1024,(R Z5141 u84 84),Z1024,Z1024⟩,⟨(R u7 Z1986 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),Z6416,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R Z4328 u91 91),(R Z7253 u28 28),Z294⟩,⟨Z1177,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1177,Z1177⟩,⟨Z2204,Z5710,Z2204,Z2204⟩,⟨Z3114,(R (R Z6733 u4 4) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4699 u56 56) u120 120),(R Z7591 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1568,(R Z5366 u90 90),Z1568,Z1568⟩,⟨(R u45 Z2413 45),Z5838,(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3469,(R Z6803 u4 4),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z5459 u91 91),Z1768,Z1768⟩,⟨Z2635,(R Z6044 u80 80),Z2635,Z2635⟩,⟨Z3690,(R Z6881 u4 4),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u91 91),(R (R Z7072 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R (R Z5179 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5621 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4387 u107 107),(R Z7400 u80 80),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5278 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2251 12),(R Z5739 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z6749 u4 4) u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4908 u84 84),(R Z7689 u28 28),(R u12 Z553 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z6823 u4 4),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5048 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1823,Z1823⟩,⟨Z2661,Z6168,Z2661,Z2661⟩,⟨Z3737,Z6898,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4143 u84 84) u100 100),(R Z7133 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5201 u90 90),Z1109,Z1109⟩,⟨Z2083,(R (R Z5654 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6588,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4490 u100 100),(R (R Z7450 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5770 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3324,(R Z6765 u4 4),Z3324,Z3324⟩⟩,⟨⟨(R Z650 u109 109),(R Z4941 u90 90),(R Z7747 u28 28),(R Z650 u109 109)⟩,⟨(R u1 Z1678 1),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z5918,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R (R Z6842 u4 4) u28 28),Z3574,Z3574⟩⟩,⟨⟨Z875,(R (R Z5069 u84 84) u117 117),Z875,Z875⟩,⟨Z1894,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1894,Z1894⟩,⟨(R Z2689 u56 56),Z6240,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3783,(R Z6935 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4241 u56 56) u120 120),Z7186,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2159,Z2159⟩,⟨(R u57 Z3031 57),(R Z6713 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7527 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5336 u90 90) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u45 Z2354 45) 62),(R (R Z5798 u107 107) u117 117),(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,⟨Z3384,(R (R Z6785 u4 4) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4966,Z7799,(R (R Z703 u94 94) u110 110)⟩,⟨Z1734,(R Z5436 u91 91),Z1734,Z1734⟩,⟨Z2598,(R (R Z5992 u4 4) u28 28),Z2598,Z2598⟩,⟨Z3617,(R Z6860 u4 4),Z3617,Z3617⟩⟩,⟨⟨Z938,(R (R Z5097 u84 84) u91 91),Z938,Z938⟩,⟨Z1953,(R Z5538 u117 117),Z1953,Z1953⟩,⟨(R Z2744 u61 61),(R Z6316 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3830,Z6979,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z6990,(R u1 Z14 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1963,(R (R Z5548 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u62 Z2781 62),(R Z6348 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,(R (R Z4256 u90 90) u91 91),Z7212,Z268⟩,⟨(R u7 Z1149 7),(R Z5231 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2166,Z2166⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6719 u4 4),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4662 u56 56) u120 120),Z7544,Z436⟩,⟨(R Z1496 u94 94),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2364 62),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,(R (R Z6790 u4 4) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R Z4987 u117 117),Z7818,(R u7 Z713 7)⟩,⟨Z1755,(R (R Z5442 u91 91) u127 127),Z1755,Z1755⟩,⟨Z2608,(R Z6012 u4 4),Z2608,Z2608⟩,⟨Z3644,(R Z6866 u4 4),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7042,(R u65 Z30 65)⟩,⟨Z1044,(R Z5151 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6444,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4344 u91 91),Z7281,(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),Z5262,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2213,(R Z5716 u127 127),Z2213,Z2213⟩,⟨Z3119,(R (R Z6738 u4 4) u28 28),Z3119,Z3119⟩⟩,⟨⟨Z493,(R Z4716 u117 117),(R Z7596 u28 28),Z493⟩,⟨Z1581,(R (R Z5372 u90 90) u127 127),Z1581,Z1581⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5848 u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3495,(R Z6810 u4 4),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z771 12),(R Z5023 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1790,(R (R Z5464 u91 91) u107 107),Z1790,Z1790⟩,⟨Z2645,Z6080,Z2645,Z2645⟩,⟨Z3708,Z6887,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,Z7090,(R u65 Z66 65)⟩,⟨Z1083,(R (R Z5186 u84 84) u127 127),Z1083,Z1083⟩,⟨Z2048,(R Z5637 u127 127),Z2048,Z2048⟩,⟨(R u121 Z2952 121),Z6524,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4411 u56 56) u120 120),(R (R Z7413 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5284 u107 107) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2256,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2256,Z2256⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6754 u4 4) u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R (R Z4918 u56 56) u84 84) u120 120),Z7727,(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2501 u110 110),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3547,(R (R Z6829 u4 4) u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z5492 u91 91),Z1832,Z1832⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,⟨Z3756,Z6911,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7153,(R (R Z189 u76 76) u100 100)⟩,⟨Z1121,(R (R Z5207 u90 90) u127 127),Z1121,Z1121⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z5663 u100 100) u107 107),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6644,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,(R Z4506 u100 100),(R Z7491 u28 28),Z387⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5312 u127 127),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u45 Z2304 45),Z5777,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3333,(R Z6771 u4 4),Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4950 u90 90),(R Z7754 u28 28),Z657⟩,⟨(R u65 Z1698 65),(R Z5420 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z5960 u4 4),Z2560,Z2560⟩,⟨Z3591,(R (R Z6847 u4 4) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z887,(R (R Z5075 u84 84) u90 90),Z887,Z887⟩,⟨(R (R Z1922 u109 109) u117 117),Z5510,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6260,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3803,Z6953,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z6996 u28 28),(R u1 Z18 1)⟩,⟨Z974,(R (R Z5128 u84 84) u100 100),Z974,Z974⟩,⟨(R Z1972 u110 110),(R (R Z5569 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2815 126),Z6380,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R (R Z4279 u90 90) u107 107),Z7240,Z287⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u110 110),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6724 u4 4),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4671 u127 127),Z7559,(R u12 Z452 12)⟩,⟨Z1554,(R (R Z5356 u90 90) u100 100),Z1554,Z1554⟩,⟨Z2401,(R (R Z5810 u107 107) u127 127),Z2401,Z2401⟩,⟨Z3439,(R Z6795 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R Z4992 u100 100),Z7825,(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),(R (R Z5447 u91 91) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,(R Z6024 u4 4),Z2613,Z2613⟩,⟨Z3653,(R Z6871 u4 4),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7050,(R u65 Z34 65)⟩,⟨Z1051,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z5601,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),Z6460,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4355 u91 91) u117 117),(R (R Z7297 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5267 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,(R Z5723 u107 107),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6742 u4 4),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4722 u56 56) u120 120),Z7627,Z519⟩,⟨(R Z1603 u127 127),(R Z5377 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2454,(R (R Z5854 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3505,(R Z6815 u4 4),Z3505,Z3505⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨(R Z1814 u100 100),(R Z5471 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,Z6108,Z2649,Z2649⟩,⟨Z3715,(R Z6891 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4112 u56 56) u120 120),Z7102,(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z5193 u90 90) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5646 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6556 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4459 u56 56) u120 120),(R Z7439 u80 80),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),Z5296,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2260 12),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3306 126),(R Z6758 u4 4),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4928 u107 107),(R Z7739 u28 28),(R u45 Z618 45)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5878,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3563,(R Z6834 u4 4),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z853 65),(R Z5060 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u4 4),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2674,Z6208,Z2674,Z2674⟩,⟨Z3762,Z6923,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4206 u100 100),Z7161,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5211 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2136,Z2136⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4577 u56 56) u120 120),(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u45 Z2313 45),(R Z5784 u117 117),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3372,(R Z6775 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4956 u91 91),(R Z7760 u28 28),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5426 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R (R Z5972 u4 4) u80 80),Z2582,Z2582⟩,⟨Z3609,(R Z6851 u4 4),Z3609,Z3609⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z5517 u117 117),Z1928,Z1928⟩,⟨Z2729,Z6284,Z2729,Z2729⟩,⟨Z3809,(R Z6972 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7016,(R u65 Z22 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1977,(R Z5577 u117 117),Z1977,Z1977⟩,⟨Z2825,Z6404,Z2825,Z2825⟩⟩,⟨⟨Z291,(R Z4316 u91 91),(R Z7250 u28 28),Z291⟩,⟨(R u71 Z1172 71),(R (R Z5249 u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z2194,Z2194⟩,⟨Z3105,(R Z6729 u4 4),Z3105,Z3105⟩⟩,⟨⟨Z465,Z4686,(R Z7578 u28 28),Z465⟩,⟨Z1563,(R (R Z5361 u90 90) u100 100),Z1563,Z1563⟩,⟨Z2408,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2408,Z2408⟩,⟨Z3451,(R Z6800 u4 4),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R Z5008 u117 117),Z7834,(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),(R Z5454 u91 91),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z6032,Z2629,Z2629⟩,⟨Z3675,(R Z6876 u4 4),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3903 u84 84),Z7064,(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z5606,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6484,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7333 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5273 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,(R (R Z5735 u56 56) u120 120),Z2248,Z2248⟩,⟨(R u126 Z3197 126),(R Z6746 u4 4),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7648 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1614,(R (R Z5383 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2472,(R (R Z5859 u117 117) u127 127),Z2472,Z2472⟩,⟨Z3519,(R (R Z6819 u4 4) u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5044 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1819,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1819,Z1819⟩,⟨Z2658,(R Z6130 u28 28),Z2658,Z2658⟩,⟨Z3722,Z6895,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),(R Z7129 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5197 u90 90),Z1105,Z1105⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2960 121),Z6576,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4475 u100 100),(R (R Z7446 u28 28) u80 80),(R u7 Z343 7)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3320,(R Z6762 u4 4),Z3320,Z3320⟩⟩,⟨⟨Z646,(R (R Z4934 u56 56) u120 120),(R Z7743 u28 28),Z646⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5902,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R (R Z6839 u4 4) u28 28),Z3569,Z3569⟩⟩,⟨⟨Z864,(R Z5066 u84 84),Z864,Z864⟩,⟨(R u45 Z1879 45),(R (R Z5502 u91 91) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,Z6228,Z2681,Z2681⟩,⟨Z3778,Z6931,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4226,Z7168,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z6692,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4595 u107 107),(R Z7523 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z5788 u127 127),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3378,(R (R Z6780 u4 4) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4962 u91 91) u117 117),(R Z7765 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨Z1724,(R (R Z5430 u91 91) u127 127),Z1724,Z1724⟩,⟨Z2589,(R Z5984 u4 4),Z2589,Z2589⟩,⟨Z3614,(R Z6857 u4 4),Z3614,Z3614⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,(R (R Z5528 u100 100) u117 117),Z1949,Z1949⟩,⟨Z2738,(R Z6300 u80 80),Z2738,Z2738⟩,⟨Z3823,Z6976,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7037,(R u65 Z26 65)⟩,⟨Z1025,(R Z5142 u84 84),Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6424,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z295,(R Z4332 u91 91),(R Z7254 u28 28),Z295⟩,⟨Z1182,(R (R Z5257 u100 100) u127 127),Z1182,Z1182⟩,⟨Z2207,Z5711,Z2207,Z2207⟩,⟨Z3115,(R Z6734 u4 4),Z3115,Z3115⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4700 u56 56) u120 120),(R Z7592 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1571,(R Z5367 u90 90),Z1571,Z1571⟩,⟨(R u45 Z2417 45),(R (R Z5840 u56 56) u120 120),(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3470,(R Z6804 u4 4),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R (R Z5460 u91 91) u117 117),Z1771,Z1771⟩,⟨Z2640,Z6048,Z2640,Z2640⟩,⟨Z3691,(R Z6883 u4 4),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4068,(R Z7078 u80 80),(R u65 Z62 65)⟩,⟨Z1076,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6504,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4388 u107 107),(R (R Z7401 u28 28) u80 80),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5279 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2252 12),(R (R Z5740 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3229,(R Z6750 u4 4),Z3229,Z3229⟩⟩,⟨⟨(R u12 Z559 12),(R Z4910 u84 84),(R Z7690 u28 28),(R u12 Z559 12)⟩,⟨Z1637,(R (R Z5388 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2485,(R Z5864 u117 117),Z2485,Z2485⟩,⟨Z3530,(R Z6824 u4 4),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z828 1),(R Z5050 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,(R Z5488 u91 91),Z1824,Z1824⟩,⟨Z2662,Z6172,Z2662,Z2662⟩,⟨Z3738,Z6899,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7135 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5203 u90 90),Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z5656 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6592,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4491 u100 100),(R (R Z7451 u28 28) u80 80),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5771 u56 56) u120 120),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3325,(R Z6767 u4 4),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u109 109),(R Z4942 u90 90),(R Z7750 u28 28),(R Z651 u109 109)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5942,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z6843 u4 4) u28 28),Z3575,Z3575⟩⟩,⟨⟨Z877,(R (R (R Z5070 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1898,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1898,Z1898⟩,⟨(R Z2691 u56 56),Z6244,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,(R (R Z6936 u28 28) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4243 u56 56) u120 120),(R Z7189 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5222,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,(R Z5688 u100 100),Z2160,Z2160⟩,⟨(R u57 Z3032 57),(R Z6715 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7528 u28 28),(R u65 Z427 65)⟩,⟨Z1485,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1485,Z1485⟩,⟨(R u62 (R u45 Z2356 45) 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,⟨Z3385,(R (R Z6786 u4 4) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4968,Z7801,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1735,(R Z5438 u91 91),Z1735,Z1735⟩,⟨Z2599,(R Z5996 u4 4),Z2599,Z2599⟩,⟨Z3619,(R Z6861 u4 4),Z3619,Z3619⟩⟩,⟨⟨Z940,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z940,Z940⟩,⟨Z1954,(R (R Z5539 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2745 u61 61),(R Z6324 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z6980,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34368 ok34368)
