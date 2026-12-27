import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22660 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828887084204056) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526963769429) (lf 6124985642184786214924) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408153) (lf 8191327255104513048646) (lf 3408153) (lf 3408153))) (node (node (lf 1663115) (lf 1035951066443415576) (lf 1663115) (lf 1663115)) (node (lf 3288702993) (lf 1035933474525855808) (lf 3288702993) (lf 3288702993)) (node (lf 1876069) (lf 8191093040436098662420) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 46732801187861) (lf 1116987273641361452) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 123152416637014) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288167125515646877738) (lf 7969903249436533407766) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10469212171)) (node (node (lf 6375612447) (lf 17046683700) (lf 6375612447) (lf 6375612447)) (node (lf 1044945627757707400) (lf 8191029983444245594120) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543)) (lf 102261695397899))) (node (node (node (lf 1335443) (lf 139646432870424) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 17046683734) (lf 102815948431523) (lf 102815948431523)) (node (lf 14967005387) (lf 7969714092754625363980) (lf 14967005387) (lf 14967005387)) (lf 3440941)) (node (node (lf 7527046286980775231620) (lf 1035913683047710748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102266595197074) (lf 1008916274136924232) (lf 102266595197074) (lf 102266595197074)) (node (lf 9003074085041038983332) (lf 1071957876316946452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408249)) (node (node (lf 48929945346069) (lf 9371783753541599313964) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 9371981942711529554020) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 6493992592248802672672) (lf 1957999) (lf 1957999)) (lf 1116987274916986924)) (node (node (lf 1318945) (lf 1144026463994478644) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456441) (lf 107763280150566) (lf 136905775456441) (lf 136905775456441)) (lf 109960223342664))) (node (node (node (lf 13221568645) (lf 105558753935384) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 9150449853951027707962) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 69825498701911) (lf 6124994653782087483412) (lf 69825498701911) (lf 69825498701911)) (lf 3522881)) (node (node (lf 7600842271574581133446) (lf 900805693153017884) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 1144026463994544204) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870068535266394278) (lf 6051252714582900473878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 102814874558611) (lf 1026915279752036396) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878649892996) (lf 1507451) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 202317522370608) (lf 7969885240535582031904) (lf 202317522370608) (lf 202317522370608)) (lf 136348502523956)) (node (node (lf 1008911880453079184) (lf 1117018059967332404) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14966972615) (lf 6494019600652427411464) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 107763951239216) (lf 69826438225983) (lf 69826438225983)) (lf 123154631229526))) (node (node (node (lf 1122313) (lf 1117004865827602456) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 9372062984415078187066) (lf 3154468903) (lf 3154468903)) (node (lf 123710025179297) (lf 6051252713483388846100) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 1812127763) (lf 1116978477548617756) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866543) (lf 136347495612500) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258185) (lf 7305658333195195957270) (lf 7047258185) (lf 7047258185)) (lf 109960223064088)) (node (node (lf 88521223397517) (lf 9150611975841031946284) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 5903624711100845686792) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 7305703376888051138596) (lf 2007267) (lf 2007267)) (lf 15301927012)) (node (node (lf 6778363941) (lf 123158187999296) (lf 6778363941) (lf 6778363941)) (node (lf 47834326425623) (lf 107761266884616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 14497022040) (lf 3514795) (lf 3514795)) (lf 774704900767711256)))) (node (node (node (node (lf 1106053) (lf 1026915279751708696) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 704596) (lf 3288653833) (lf 3288653833)) (node (lf 66526426865689) (lf 7969660049559096819724) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 127557845188696) (lf 3293467) (lf 3293467))) (node (node (lf 81000833945388945089052676) (lf 1144039658134208536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 8265060189303468556360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 107598678058756990325784612) (lf 7969741118750436147220) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3441003)) (node (node (lf 85771907383428) (lf 109962706092076) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115221553312) (lf 1144039658134208598) (lf 106115221553312) (lf 106115221553312)) (node (lf 7315742797) (lf 8191327228716233981974) (lf 7315742797) (lf 7315742797)) (lf 85770967367708)) (node (node (lf 4228112407) (lf 900825483422728244) (lf 4228112407) (lf 4228112407)) (node (lf 58829174317131) (lf 6051252706886319079432) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800679) (lf 8191327236412815376420) (lf 8523800679) (lf 8523800679)) (lf 918839882200645643))) (node (node (node (lf 1089541) (lf 13690830872) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 136354475212896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122060556353738) (lf 6494001588452941152268) (lf 122060556353738) (lf 122060556353738)) (lf 3391797)) (node (node (lf 1302673) (lf 10469670940) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 8412724213885960978504) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 57731273252903) (lf 8560172037099036901396) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 18143619751945) (lf 864785693569187884) (lf 18143619751945) (lf 18143619751945)) (node (lf 112713432342723) (lf 666609718919331852) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826438324327) (lf 6494001599448057430048) (lf 69826438324327) (lf 69826438324327)) (lf 105562444922932)) (node (node (lf 53330676293657) (lf 126450682986548) (lf 53330676293657) (lf 53330676293657)) (node (lf 1062970472097464516) (lf 7969732104954111623176) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1121531563521933496) (lf 8560181054193896308774) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1117004867103031372))) (node (node (node (lf 11074183301) (lf 109956800512024) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1116994970223018042) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101321375) (lf 7453160227091591118868) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 3288473613) (lf 918820093004709916) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454618) (lf 8412724216084984234060) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870067985174806694) (lf 87970996813846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559)) (node (node (lf 12550627475) (lf 1008900880974135340) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007735) (lf 8191327234213792120864) (lf 1007735) (lf 1007735)) (lf 12483354682)) (node (node (lf 6644097059) (lf 1144050653250650164) (lf 6644097059) (lf 6644097059)) (node (lf 5839167571) (lf 828759097586614280) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544365527102) (lf 127555160834096) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 136348770959446))) (node (node (node (lf 79174032212100) (lf 125351037141016) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 8265042170506912530496) (lf 12819243183) (lf 12819243183)) (node (lf 123709958095008) (lf 7305631310497920057364) (lf 123709958095008) (lf 123709958095008)) (lf 3408225)) (node (node (lf 14161191059) (lf 1116978477548781596) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287689374) (lf 1117015860944044116) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136904835916005) (lf 7969759134248457289750) (lf 136904835916005) (lf 136904835916005)) (lf 9060401176)) (node (node (lf 88521223348365) (lf 1144008871808679980) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098123517960) (lf 828743704423596040) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023635) (lf 8781442902787499622436) (lf 2023635) (lf 2023635)) (lf 16643981319)) (node (node (lf 125905692565637) (lf 13422461000) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 999917876880851032) (lf 3178765) (lf 3178765)) (lf 918820090991050776)))) (node (node (node (node (lf 1597573) (lf 426008) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 868436) (lf 7046832165) (lf 7046832165)) (node (lf 136904298930377) (lf 82472767504396) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 8781695132953935151192) (lf 3178785) (lf 3178785))) (node (node (lf 112711552868493) (lf 774704903452196892) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 9371864833728054919240) (lf 105564995960976) (lf 105564995960976)) (node (lf 130307497681061) (lf 828759098391920660) (lf 130307497681061) (lf 130307497681061)) (lf 3408241)) (node (node (lf 84023517438318590189256710) (lf 123156845821996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 892973) (lf 6051252716781923729434) (lf 892973) (lf 892973)) (lf 85770967531548)) (node (node (lf 12819112095) (lf 109956800512052) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 7305631303900850290696) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 7305703377987562766374) (lf 16712130791) (lf 16712130791)) (lf 105562445103168))) (node (node (node (lf 1409392645) (lf 15301640216) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 122059885199514) (lf 7969786150348663422988) (lf 122059885199514) (lf 122059885199514)) (lf 3522869)) (node (node (lf 1433739) (lf 10469851164) (lf 1433739) (lf 1433739)) (node (lf 2031801) (lf 9150611991234194735176) (lf 2031801) (lf 2031801)) (node (lf 131407277777123) (lf 111060607123476) (lf 131407277777123) (lf 131407277777123)) (lf 3375485)) (node (node (lf 10330573015638421438472) (lf 8265042159511796252716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 112713432342661) (lf 9933119508) (lf 112713432342661) (lf 112713432342661)) (node (lf 139654017630382) (lf 96767761055776) (lf 139654017630382) (lf 139654017630382)) (lf 9328820276)) (node (node (lf 123705863954589) (lf 125351037157428) (lf 123705863954589) (lf 123705863954589)) (node (lf 8707854107422429315212) (lf 6494001586253917896712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007723) (lf 8781623047872106397734) (lf 1007723) (lf 1007723)) (lf 123154631229524))) (node (node (node (lf 1105927) (lf 109958276907032) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 1116994970223034426) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1144037465621381278) (lf 8559964871516177481748) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457357)) (node (node (lf 10805715085) (lf 1026906483659014172) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956091) (lf 8486529206778466173004) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032807) (lf 6272631657866327261206) (lf 8121032807) (lf 8121032807)) (lf 85763786211339)) (node (node (lf 18143888236557) (lf 1116987273641639980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 6124949611188743929864) (lf 1646665) (lf 1646665)) (node (lf 1007715) (lf 91270471270436) (lf 1007715) (lf 1007715)) (lf 1106004)) (node (node (lf 11476983971) (lf 12482953274) (lf 11476983971) (lf 11476983971)) (node (lf 12544308436063486623812) (lf 8781442887394336833544) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204243271870) (lf 12752191550) (lf 140204243271870) (lf 140204243271870)) (lf 1035953267949748324))) (node (node (node (lf 109960827576454) (lf 139646433132568) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 9371846814931498893376) (lf 16040452267) (lf 16040452267)) (node (lf 6913040483) (lf 8560009907512451268628) (lf 6913040483) (lf 6913040483)) (lf 3539297)) (node (node (lf 12013756563) (lf 837764092583641132) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 1144039658134208596) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 882806692101259286) (lf 136355080093924) (lf 136355080093924)) (lf 123154631229464)) (node (node (lf 720662262378037388) (lf 13690830900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502125705) (lf 5903633718300100444168) (lf 119310502125705) (lf 119310502125705)) (node (lf 1728691) (lf 972878685588357156) (lf 1728691) (lf 1728691)) (lf 17046757502)) (node (node (lf 125355399856260) (lf 126457259802696) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106603545) (lf 111059801817096) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 108864805060676) (lf 3293453) (lf 3293453)) (lf 1035913683047514136)))) (node (node (node (node (lf 1597575) (lf 123151745187864) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 15301640278) (lf 1400875) (lf 1400875)) (node (lf 136354476007624) (lf 7969687071156861091852) (lf 136354476007624) (lf 136354476007624)) (lf 3457321)) (node (node (lf 6346382602072256233604) (lf 864776894657495068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 1035937872303784008) (lf 3557187619) (lf 3557187619)) (node (lf 9003074085041039229124) (lf 891813891221798932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506545)) (node (node (lf 10604437638) (lf 139649520484396) (lf 10604437638) (lf 10604437638)) (node (lf 14161633475) (lf 1117015860944126048) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 7969732114849716273178) (lf 15906676941) (lf 15906676941)) (lf 918828887084204043)) (node (node (lf 14966579355) (lf 1035937872303685684) (lf 14966579355) (lf 14966579355)) (node (lf 12249124496039062568972) (lf 6125057697579801018376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1693419988264583272) (lf 12349390886) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 109960223178824))) (node (node (node (lf 4630814725) (lf 17046683672) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 139653412798566) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101305037) (lf 118756651761676) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 1695879) (lf 864776895999770652) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 1008918473160163404) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407277777063) (lf 127553281785876) (lf 131407277777063) (lf 131407277777063)) (lf 3473789)) (node (node (lf 10404224882845061103626) (lf 918828889097732140) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 918844288368394372) (lf 101166881923120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144045712428351662) (lf 12349341728) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125351036878859)) (node (node (lf 123708011454621) (lf 1026943867054456884) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449862223) (lf 91268592222216) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 7969786166841337839658) (lf 2007277) (lf 2007277)) (lf 136348502523988))) (node (node (node (lf 1122439) (lf 112155958018072) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1026922976736215098) (lf 1433647) (lf 1433647)) (node (lf 1585320401457315872) (lf 6125012668180596998164) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597)) (node (node (lf 11879587985) (lf 1144000075715477532) (lf 11879587985) (lf 11879587985)) (node (lf 106115691405471) (lf 1144026463994724428) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032805) (lf 7969732112650693017622) (lf 8121032805) (lf 8121032805)) (lf 1105944)) (node (node (lf 1279039888305635348) (lf 9150593961442522431532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333745223) (lf 7969624018563054534664) (lf 57730333745223) (lf 57730333745223)) (node (lf 811059) (lf 828755800930730020) (lf 811059) (lf 811059)) (lf 704523)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (node (lf 12544308436063486509076) (lf 12349145096) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195139) (lf 999907981276201030) (lf 3195139) (lf 3195139)) (lf 126453166194790))) (node (node (node (lf 614411) (lf 7114244120) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1116998268757901376) (lf 1450033) (lf 1450033)) (node (lf 15369789635) (lf 7305649324896429572116) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 29139004465171) (lf 94563771777068) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222913568) (lf 139646433312852) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 107762206408726) (lf 61030076604459) (lf 61030076604459)) (lf 139647037456408)) (node (node (lf 990879889489035404) (lf 15301640244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128106595131529) (lf 828744803935240200) (lf 128106595131529) (lf 128106595131529)) (node (lf 958549) (lf 7969849213937586257956) (lf 958549) (lf 958549)) (lf 102263641784378)) (node (node (lf 95668720124038) (lf 13690896460) (lf 95668720124038) (lf 95668720124038)) (node (lf 66526426882121) (lf 8560262102494514708488) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 8560262135479863541828) (lf 3162391) (lf 3162391)) (lf 94561490010136))))) (node (node (node (node (node (lf 286725) (lf 94563637493784) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 13691076684) (lf 3288653861) (lf 3288653861)) (node (lf 53332287332377) (lf 6272559594774731063308) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522841) (lf 8560289158177139441734) (lf 3522841) (lf 3522841))) (node (node (lf 1155085) (lf 1117015860944044056) (lf 1155085) (lf 1155085)) (node (lf 532529) (lf 9371981922920320254016) (lf 532529) (lf 532529)) (node (lf 57731139018789) (lf 8560027921910960783380) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 85771907383428) (lf 1144008871808237612) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624272048) (lf 1117015860944044118) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941613) (lf 118757322850326) (lf 1941613) (lf 1941613)) (lf 837755301926486044)) (node (node (lf 2080595991) (lf 900822184887795764) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874296258696) (lf 8559964864919107715080) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523817079) (lf 7969885242734605287460) (lf 8523817079) (lf 8523817079)) (lf 102263910383674))) (node (node (node (lf 1597587) (lf 12482723864) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 125359358771296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14967005339) (lf 6493992581253686394892) (lf 14967005339) (lf 14967005339)) (lf 3457325)) (node (node (lf 81605370723245044590002182) (lf 1116978477548339228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 1026930672914841672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1892455) (lf 7453367392674450538516) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 18143619768329) (lf 7379562415175108132908) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 1117018059967381604) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 828752502127362080) (lf 7449960551) (lf 7449960551)) (lf 1105972)) (node (node (lf 35736342732825) (lf 5772050484) (lf 35736342732825) (lf 35736342732825)) (node (lf 130305886871693) (lf 7305649318299359805448) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775325369) (lf 108862791794726) (lf 136905775325369) (lf 136905775325369)) (lf 1117002668079775816))) (node (node (node (lf 10000375941) (lf 1026926274868150296) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 8412616119798322495546) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12913153249393488019486) (lf 6272568606372032331796) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3547567)) (node (node (lf 1187857) (lf 8412616103305648078876) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 1035940071327055948) (lf 105015911276699) (lf 105015911276699)) (node (lf 8781695141208057757862) (lf 6125039690877872898070) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408255)) (node (node (lf 10537361555) (lf 94565114216492) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 16443277380) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317388120112) (lf 118757993938976) (lf 202317388120112) (lf 202317388120112)) (lf 136347495333899)) (node (node (lf 2885984291) (lf 1144039658134208564) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 828755799051681800) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529118) (lf 108863462883376) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 125353386082390))) (node (node (node (lf 4899151881) (lf 1144026463994478616) (lf 4899151881) (lf 4899151881)) (node (lf 4228243495) (lf 7527172407557188288576) (lf 4228243495) (lf 4228243495)) (node (lf 123709890961569) (lf 6125039689778361270292) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 10134659219) (lf 1008892085552283676) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866527) (lf 139646433149012) (lf 140200551866527) (lf 140200551866527)) (node (lf 8121032777) (lf 91269531746326) (lf 8121032777) (lf 8121032777)) (lf 9060384792)) (node (node (lf 86322065875085) (lf 9371972904725949218860) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 6051198663690790535176) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 7453277329477995986980) (lf 2007251) (lf 2007251)) (lf 15436144742)) (node (node (lf 6778429477) (lf 12885770304) (lf 6778429477) (lf 6778429477)) (node (lf 52232641372183) (lf 8560172030501967134728) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 14899675230) (lf 3383707) (lf 3383707)) (lf 10469212184)))) (node (node (node (node (lf 1138821) (lf 94565113888792) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 15033172052) (lf 7046832167) (lf 7046832167)) (node (lf 66526963769417) (lf 6051207673089068548108) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 130856380121176) (lf 3440925) (lf 3440925))) (node (node (lf 81000834017446539126980612) (lf 1144040757645852696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995961004) (lf 8412634141893413404744) (lf 105564995961004) (lf 105564995961004)) (node (lf 107598678076771388835266596) (lf 8560036929110215540756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457387)) (node (node (lf 10470203524) (lf 112161729380396) (lf 10470203524) (lf 10470203524)) (node (lf 4765294659) (lf 136347495776342) (lf 4765294659) (lf 4765294659)) (node (lf 7315742765) (lf 8560262110191096102934) (lf 7315742765) (lf 7315742765)) (lf 85771235803164)) (node (node (lf 6375596055) (lf 105560230330420) (lf 6375596055) (lf 6375596055)) (node (lf 13893214411) (lf 6125039683181291503624) (lf 13893214411) (lf 13893214411)) (node (lf 8523800663) (lf 8781623046772594769956) (lf 8523800663) (lf 8523800663)) (lf 105562176651328))) (node (node (node (lf 872488965) (lf 688152) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 139653010145376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122060556353690) (lf 8560036924712169029644) (lf 122060556353690) (lf 122060556353690)) (lf 3424565)) (node (node (lf 1433745) (lf 10469687324) (lf 1433745) (lf 1433745)) (node (lf 1573049) (lf 1008916274808094792) (lf 1573049) (lf 1573049)) (node (lf 61029808136231) (lf 108861583835156) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 48930482233365) (lf 9150449846254446313516) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907571876035) (lf 9396248588) (lf 125907571876035) (lf 125907571876035)) (node (lf 140203773452495) (lf 7305658338692754096160) (lf 140203773452495) (lf 140203773452495)) (lf 112155286732811)) (node (node (lf 87045020344130017658339344) (lf 136347495596084) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 990904631520952460) (lf 8560027915313891016712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1121531563521802424) (lf 118758396592166) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1144026463994478603))) (node (node (node (lf 13221666949) (lf 109956934729752) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1144016568389894202) (lf 130304007577741) (lf 130304007577741)) (node (lf 140202833862863) (lf 82473304375316) (lf 140202833862863) (lf 140202833862863)) (lf 3375437)) (node (node (lf 2214731785) (lf 9150503880653881835548) (lf 2214731785) (lf 2214731785)) (node (lf 104466155389082) (lf 8486511192379956658252) (lf 104466155389082) (lf 104466155389082)) (node (lf 1908841) (lf 7969714098252183502870) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 6862900449933387776138) (lf 1026915279752052780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035937878814244998) (lf 5682227753418909384712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947)) (lf 12483387450)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 7305703361494888349704) (lf 1728707) (lf 1728707)) (node (lf 140204310257855) (lf 8191327243009885143088) (lf 140204310257855) (lf 140204310257855)) (lf 139647037456470))) (node (node (node (lf 900799099506311300) (lf 126450682986520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8412616123096857378880) (lf 16040468655) (lf 16040468655)) (node (lf 123709958062240) (lf 7453205263087864905748) (lf 123709958062240) (lf 123709958062240)) (lf 3440993)) (node (node (lf 10403111059) (lf 1144000075715657756) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 1144037459110920276) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108608659657) (lf 828759098526138390) (lf 128108608659657) (lf 128108608659657)) (lf 5771558923)) (node (node (lf 121506840682645) (lf 9372062976718496792620) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 81372987424776) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603)) (lf 16644104312)) (node (node (lf 94569074278532) (lf 13422477384) (lf 94569074278532) (lf 94569074278532)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 1044953873154637912) (lf 3195149) (lf 3195149)) (lf 85767678558232)))) (node (node (node (node (lf 1138823) (lf 109955995041816) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 16643981396) (lf 7046733833) (lf 7046733833)) (node (lf 15034163400) (lf 6051225687487578062860) (lf 15034163400) (lf 15034163400)) (node (lf 3211553) (lf 8781695136252470034526) (lf 3211553) (lf 3211553))) (node (node (lf 112710479093893) (lf 774704904928591900) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 109956934828104) (lf 105564995944592) (lf 105564995944592)) (node (lf 130307766132933) (lf 7969786154746709934100) (lf 130307766132933) (lf 130307766132933)) (lf 3441009)) (node (node (lf 10256777031044682629126) (lf 125355869110316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 1026943867457142880) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 6125039693076896153626) (lf 7315693645) (lf 7315693645)) (lf 85769020735499)) (node (node (lf 14966595743) (lf 109956934729780) (lf 14966595743) (lf 14966595743)) (node (lf 42336231399437) (lf 87970057289736) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 96768163708966) (lf 17114783975) (lf 17114783975)) (lf 1008911878707740736))) (node (node (node (lf 2483134469) (lf 15435874328) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 139653278580836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843421) (lf 8560081960708442816524) (lf 1843421) (lf 1843421)) (lf 3359035)) (node (node (lf 1695883) (lf 136349911810076) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 9371972920119112007752) (lf 16644571321) (lf 16644571321)) (node (lf 128108608643239) (lf 7969903248337021779988) (lf 128108608643239) (lf 128108608643239)) (lf 3391869)) (node (node (lf 1269787) (lf 900814490588217388) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 10335772698) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407076245678) (lf 7969786161343779700768) (lf 131407076245678) (lf 131407076245678)) (lf 9060401204)) (node (node (lf 123708011454623) (lf 7114244148) (lf 123708011454623) (lf 123708011454623)) (node (lf 1062970472097415308) (lf 828753600028393480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007675) (lf 8560289140584953397286) (lf 1007675) (lf 1007675)) (lf 125353386082388))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 1144016568389910586) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843297) (lf 8781325800401094754324) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 11879456909) (lf 1035913683047972892) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956079) (lf 1026932872340865100) (lf 69823350956079) (lf 69823350956079)) (node (lf 860263) (lf 6493992586751244533782) (lf 860263) (lf 860263)) (lf 85771235328024)) (node (node (lf 15944730714125) (lf 1144008871808516140) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 6272523563778688778248) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007699) (lf 7969741127546529169444) (lf 1007699) (lf 1007699)) (lf 688139)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 12544308436063486623764) (lf 882806691161735176) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204243140798) (lf 13154844740) (lf 140204243140798) (lf 140204243140798)) (lf 125351439925259))) (node (node (node (lf 106507) (lf 123151745466392) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 918839884214009920) (lf 12819226791) (lf 12819226791)) (node (lf 7181475939) (lf 6125057704176870785044) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 14161240211) (lf 900814488306352172) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 126450951569492) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108541542600) (lf 12349259798) (lf 128108541542600) (lf 128108541542600)) (lf 125353386082328)) (node (node (lf 990879889489084564) (lf 688180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147913) (lf 6051207670890045292552) (lf 128106595147913) (lf 128106595147913)) (node (lf 1108019663920054450) (lf 999900283352629284) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 864793392365174842)) (node (node (lf 1026915284114751620) (lf 13422641224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332287348809) (lf 118756383326216) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 118760409858116) (lf 3162383) (lf 3162383)) (lf 85769020735512)))) (node (node (node (node (lf 1204363) (lf 125351036878872) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 15435874390) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354476007624) (lf 6051252709085342334988) (lf 136354476007624) (lf 136354476007624)) (lf 3309867)) (node (node (lf 7526974222789667537028) (lf 900805692213329948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 109958277005384) (lf 3557187603) (lf 3557187603)) (node (lf 9003074085041039229092) (lf 12349243412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359091)) (node (node (lf 86871553228934) (lf 8412553061706957799468) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 1144037459111002208) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 6494019610548032061466) (lf 15906676909) (lf 15906676909)) (lf 1026915279751708683)) (node (node (lf 12819095703) (lf 112155958018100) (lf 12819095703) (lf 12819095703)) (node (lf 1495254455082844172) (lf 6272631650169745866760) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1693419988264583256) (lf 972878685722574886) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008916276754251848))) (node (node (node (lf 9463472261) (lf 1008908577555300376) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292772) (lf 16643981418) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101304989) (lf 127552744914956) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 1433759) (lf 864776897476165660) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909034) (lf 1035940071327039564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108608413863) (lf 8191327227616722354196) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)) (node (node (lf 87421711769747) (lf 9150503889449974857772) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412634141899923931268) (lf 11812167728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944113) (lf 104464342564896) (lf 7449944113) (lf 7449944113)) (lf 126452897726516)) (node (node (lf 123708011454609) (lf 123152416636980) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198023) (lf 7969741112153366380552) (lf 13893198023) (lf 13893198023)) (node (lf 1941725) (lf 12349423658) (lf 1941725) (lf 1941725)) (lf 136348770959444))) (node (node (node (lf 1237127) (lf 1008918473160097816) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 9150611983537613340730) (lf 3288719403) (lf 3288719403)) (node (lf 193520556818464) (lf 6272586620770541846548) (lf 193520556818464) (lf 193520556818464)) (lf 3473749)) (node (node (lf 792721505079361672) (lf 1008892084881113116) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 140200686117051) (lf 123151745466452) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258185) (lf 8560027923010472411158) (lf 7047258185) (lf 7047258185)) (lf 1138712)) (node (node (lf 1279038238836817932) (lf 9371954890327439704108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964745) (lf 8559919828922833928200) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 7453250307880231714852) (lf 679987) (lf 679987)) (lf 1138774)) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232775721031) (lf 972878683709308936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 1044943977549987910) (lf 3260675) (lf 3260675)) (lf 1117019160754192486))) (node (node (node (lf 1155211) (lf 136347495612440) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 105560230510656) (lf 4362477613) (lf 4362477613)) (node (lf 15369789603) (lf 7453223277486374420500) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 29139004497941) (lf 1008900880973856812) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691389105) (lf 1144050653250650196) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609034) (lf 8560172038198548529174) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85770967089180)) (node (node (lf 2214846491) (lf 15435874356) (lf 2214846491) (lf 2214846491)) (node (lf 128107668906121) (lf 7305586267904576503816) (lf 128107668906121) (lf 128107668906121)) (node (lf 958517) (lf 107763145932836) (lf 958517) (lf 958517)) (lf 102263910219834)) (node (node (lf 1035923583015338118) (lf 13690912844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106505241) (lf 8781623031379431981064) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 118760544075846) (lf 3211543) (lf 3211543)) (lf 11543085080))))) (node (node (node (node (node (lf 286739) (lf 94563771711512) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 136353133035596) (lf 2617548809) (lf 2617548809)) (node (lf 66526426865737) (lf 7453151215494289850380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 8781650087062056714310) (lf 3195163) (lf 3195163))) (node (node (lf 42334217805837) (lf 1035953265466703896) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 1116998268758081600) (lf 106114751783085) (lf 106114751783085)) (node (lf 107598678076773038304280644) (lf 6494001592850987663380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359083)) (node (node (lf 10470203538) (lf 102266124582956) (lf 10470203538) (lf 10470203538)) (node (lf 106115624272032) (lf 1035953265466703958) (lf 106115624272032) (lf 106115624272032)) (node (lf 893035) (lf 122055857782806) (lf 893035) (lf 893035)) (lf 85770967351324)) (node (node (lf 4228112411) (lf 1008908577555300404) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874296242312) (lf 5903651732698609958920) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8121147495) (lf 118758262374436) (lf 8121147495) (lf 8121147495)) (lf 1116994970222804999))) (node (node (node (lf 1597603) (lf 12885426200) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 126458870415456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966939803) (lf 7453223273088327909388) (lf 14966939803) (lf 14966939803)) (lf 3522861)) (node (node (lf 1187979) (lf 1144000075715215388) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 109958277021768) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 61029942616135) (lf 107762072190996) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 48930482233367) (lf 8265006130714777223212) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042086981) (lf 1144039658134257764) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735147) (lf 7969732118148251156512) (lf 8523735147) (lf 8523735147)) (lf 1138740)) (node (node (lf 53328528777241) (lf 123151745450036) (lf 53328528777241) (lf 53328528777241)) (node (lf 121509793800333) (lf 7453223270889304653832) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835801273) (lf 7969885243834116915238) (lf 136904835801273) (lf 136904835801273)) (lf 1026932871938015243))) (node (node (node (lf 11074117765) (lf 1144019866924613656) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8412634134196832010298) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101321423) (lf 6493929535256949604372) (lf 15101321423) (lf 15101321423)) (lf 3195205)) (node (node (lf 1140957193) (lf 900805694495195164) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 1117004865827684428) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076843046387410583718) (lf 6493974572352735019030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441023)) (node (node (lf 12550643867) (lf 1116987273641623596) (lf 12550643867) (lf 12550643867)) (node (lf 56630687883331) (lf 14496522328) (lf 56630687883331) (lf 56630687883331)) (node (lf 974965) (lf 127554087092256) (lf 974965) (lf 974965)) (lf 139647037456436)) (node (node (lf 2886000675) (lf 136347495776308) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 7305676339897124077576) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 8560181059691454447664) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 136348502523990))) (node (node (node (lf 79791760533807327459983364) (lf 5772050456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 900825484228100160) (lf 11879702699) (lf 11879702699)) (node (lf 123709958095064) (lf 6272613642368306118676) (lf 123709958095064) (lf 123709958095064)) (lf 3277151)) (node (node (lf 10403094675) (lf 9150593952646429409308) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 1026943867054456916) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 991337) (lf 7969741119849947774998) (lf 991337) (lf 991337)) (lf 5637341195)) (node (node (lf 121506572230805) (lf 9371981911925203976236) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 6124985639985762959368) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219)) (lf 15435874315)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (node (lf 103367511432038939215151174) (lf 7453376393276635529224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 15570763880) (lf 3211529) (lf 3211529)) (lf 864776894657298456)))) (node (node (node (node (lf 1204357) (lf 1116987273641295896) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 15301640276) (lf 7046750217) (lf 7046750217)) (node (lf 53332287234073) (lf 6272568601973985820684) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 127558247841886) (lf 3490077) (lf 3490077))) (node (node (lf 95118293082253) (lf 774704901304713244) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 8486421118188385828936) (lf 97318457409680) (lf 97318457409680)) (node (lf 107598678076773038304034852) (lf 93468420816916) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539307)) (node (node (lf 1237015) (lf 11543412780) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 139646433312854) (lf 5033730115) (lf 5033730115)) (node (lf 893029) (lf 8781623039076013375510) (lf 893029) (lf 893029)) (lf 1026906486276390940)) (node (node (lf 10805829787) (lf 1116998268757737524) (lf 10805829787) (lf 10805829787)) (node (lf 13758980291) (lf 6493974564656153624584) (lf 13758980291) (lf 13758980291)) (node (lf 7986798679) (lf 8781695104366632828964) (lf 7986798679) (lf 7986798679)) (lf 105562445086784))) (node (node (node (lf 2483101701) (lf 704536) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 122060556288154) (lf 7969759128750899150860) (lf 122060556288154) (lf 122060556288154)) (lf 3473717)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 9150593976835685220424) (lf 16644571321) (lf 16644571321)) (node (lf 108203214782563847118798918) (lf 7969885233938512265236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075)) (node (node (lf 48929945329673) (lf 7527172396562072010796) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840311491) (lf 693635714730115092) (lf 125907840311491) (lf 125907840311491)) (node (lf 140203773452463) (lf 7969741125347505913888) (lf 140203773452463) (lf 140203773452463)) (lf 9060384820)) (node (node (lf 87046200935750735069642768) (lf 139646433132596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1062962225558880396) (lf 8781388844198808289288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121530463204868280) (lf 127554489745446) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 9060401236))) (node (node (node (lf 13221798021) (lf 1008916274136809496) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1008908577555529786) (lf 130303739076749) (lf 130303739076749)) (node (lf 17114587343) (lf 7969669061156398088212) (lf 17114587343) (lf 17114587343)) (lf 3391821)) (node (node (lf 3288604689) (lf 85767679016988) (lf 3288604689) (lf 3288604689)) (node (lf 102816283967642) (lf 1008918473831350348) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274597) (lf 8560009908611962896406) (lf 7047274597) (lf 7047274597)) (lf 85763786211335)) (node (node (lf 1286173) (lf 1035922479141011500) (lf 1286173) (lf 1286173)) (node (lf 1035941177416278150) (lf 5903588682303826657288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931)) (lf 12886007872)) (node (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 1728659) (lf 7969786148149640167432) (lf 1728659) (lf 1728659)) (node (lf 140203773386943) (lf 8781623053369664536624) (lf 140203773386943) (lf 140203773386943)) (lf 1117015861950873696))) (node (node (node (lf 900799099506311300) (lf 7114227736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 8486403099391829803072) (lf 11745452199) (lf 11745452199)) (node (lf 123709823844512) (lf 87970862596116) (lf 123709823844512) (lf 123709823844512)) (lf 3490145)) (node (node (lf 12013723795) (lf 9372062967922403770396) (lf 12013723795) (lf 12013723795)) (node (lf 1144019321196232862) (lf 1035953265466703956) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136904835915977) (lf 96767089967126) (lf 136904835915977) (lf 136904835915977)) (lf 123154362794008)) (node (node (lf 121506840682637) (lf 12482723892) (lf 121506840682637) (lf 121506840682637)) (node (lf 128106595147973) (lf 7969660047360073564168) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859795) (lf 891813892295540772) (lf 1859795) (lf 1859795)) (lf 16643981323)) (node (node (lf 125355869642914) (lf 123158724870216) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106603593) (lf 8560181037701221892104) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 1071975470918910040) (lf 3244301) (lf 3244301)) (lf 1008892084880637976)))) (node (node (node (node (lf 1204359) (lf 5637570584) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 17046683732) (lf 7046832137) (lf 7046832137)) (node (lf 16644833497) (lf 6125012663782550487052) (lf 16644833497) (lf 16644833497)) (lf 3244321)) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1008916274136907848) (lf 1466419) (lf 1466419)) (node (lf 130307766132901) (lf 8560081965106489327636) (lf 130307766132901) (lf 130307766132901)) (lf 3457393)) (node (node (lf 86871553228934) (lf 126455380754476) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 9150612004428334268512) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 6272613645666841002010) (lf 7315693613) (lf 7315693613)) (lf 94561490010123)) (node (node (lf 10671579287) (lf 1008916274136809524) (lf 10671579287) (lf 10671579287)) (node (lf 1495254455082893380) (lf 7969714090555602108424) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2039929) (lf 7969786164642314584102) (lf 2039929) (lf 2039929)) (lf 1026926274868150283))) (node (node (node (lf 4630618117) (lf 868376) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 15435907174) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810637) (lf 12349177868) (lf 1810637) (lf 1810637)) (lf 3391803)) (node (node (lf 1302663) (lf 9150422815860589019164) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 1035937872572366920) (lf 1531963) (lf 1531963)) (node (lf 135805726957799) (lf 118757188632596) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 85231410240267290920763402) (lf 9371846803936382615596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 972867687720615972) (lf 125907840311429) (lf 125907840311429)) (node (lf 139654017433774) (lf 8560081971703559094304) (lf 139654017433774) (lf 139654017433774)) (lf 5771788299)) (node (node (lf 106113677893777) (lf 136347495612468) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 8781650069469870669862) (lf 1007725) (lf 1007725)) (lf 126452897726548))) (node (node (node (lf 188423) (lf 1144024264971190296) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 9150593969139103825978) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332690018337) (lf 5903651739295679725588) (lf 53332690018337) (lf 53332690018337)) (lf 3539277)) (node (node (lf 10805715081) (lf 85769021194268) (lf 10805715081) (lf 10805715081)) (node (lf 11732417495893935505438) (lf 9150611993433217990732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121032807) (lf 828752501456273430) (lf 8121032807) (lf 8121032807)) (lf 9060122648)) (node (node (lf 18143888187405) (lf 8412724198492798189612) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 6493884492663606050824) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007667) (lf 8560036937906308562980) (lf 1007667) (lf 1007667)) (lf 1138772)) (node (node (lf 15235080355) (lf 12483117114) (lf 15235080355) (lf 15235080355)) (node (lf 102762974708232082422267924) (lf 891813890416492552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203706269886) (lf 13289062470) (lf 140203706269886) (lf 140203706269886)) (lf 1117018061242564708))) (node (node (node (lf 221195) (lf 125351037157400) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 105558888316992) (lf 16040452263) (lf 16040452263)) (node (lf 7181492323) (lf 6493992585651732906004) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 7748434236364146507923) (lf 918828887084269612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 1144040757645852756) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080077512) (lf 972878684648833046) (lf 136355080077512) (lf 136355080077512)) (lf 126452897726488)) (node (node (lf 990879889489084556) (lf 704564) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668906181) (lf 6124994647185017716744) (lf 128107668906181) (lf 128107668906181)) (node (lf 991349) (lf 1044936279626416164) (lf 991349) (lf 991349)) (lf 918836583665713163)) (node (node (lf 125355869642884) (lf 136352864600136) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526963769431) (lf 127552476479496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 122058944790596) (lf 3260687) (lf 3260687)) (lf 1116978477548142616)))) (node (node (node (node (lf 1335435) (lf 126450682724376) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 868438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14967087307) (lf 6125039685380314759180) (lf 14967087307) (lf 14967087307)) (lf 3375405)) (node (node (lf 7527046280383705464964) (lf 85767678754844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1117002666804412488) (lf 12550824099) (lf 12550824099)) (node (lf 9003056068993060733092) (lf 972878684514615316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3252619)) (node (node (lf 18143619768341) (lf 837764095804915756) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 1035953265735155812) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 12349292570) (lf 15906480301) (lf 15906480301)) (lf 1026915282369413164)) (node (node (lf 14966579351) (lf 112157300195380) (lf 14966579351) (lf 14966579351)) (node (lf 121509793849541) (lf 6493992579054663139336) (lf 121509793849541) (lf 121509793849541)) (node (lf 1693419988130267224) (lf 1044936279760633894) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1026930675263766600))) (node (node (node (lf 10000343173) (lf 102261695397912) (lf 10000343173) (lf 10000343173)) (node (lf 90673421184014633310388236) (lf 17046683754) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14832738461) (lf 5903633724897170210836) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 1695903) (lf 9150449837458353291292) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909018) (lf 112157300260940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143297191) (lf 8560262109091584475156) (lf 131407143297191) (lf 131407143297191)) (lf 3539325)) (node (node (lf 102815008792731) (lf 94563772039212) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026930679425286276) (lf 1507445) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 202317522370664) (lf 8560172043696106668064) (lf 202317522370664) (lf 202317522370664)) (lf 7113965579)) (node (node (lf 864779649745649808) (lf 1117015860944044084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 8560036922513145774088) (lf 14966972619) (lf 14966972619)) (node (lf 16376496348) (lf 12349472816) (lf 16376496348) (lf 16376496348)) (lf 139647037456468))) (node (node (node (lf 1368199) (lf 1026932871938015256) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 9371972912422530613306) (lf 4228259887) (lf 4228259887)) (node (lf 193520556769312) (lf 6493947549655459119124) (lf 193520556769312) (lf 193520556769312)) (lf 3490133)) (node (node (lf 1204243) (lf 1035913683047989276) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 125351037157460) (lf 140200686117039) (lf 140200686117039)) (node (lf 860261) (lf 8781388851895389683734) (lf 860261) (lf 860261)) (lf 102263909990424)) (node (node (lf 1279039888305586188) (lf 8486529189186280128556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259986953) (lf 5534689829625983565832) (lf 57729259986953) (lf 57729259986953)) (node (lf 111830139851395718072385586) (lf 7969759141945038684196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15033491552)) (node (node (lf 1351717) (lf 12885590080) (lf 1351717) (lf 1351717)) (node (lf 52232775720983) (lf 1044936277747367944) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 1071965575314260038) (lf 3293443) (lf 3293443)) (lf 136348770959466))) (node (node (node (lf 1269899) (lf 139646433148952) (lf 1269899) (lf 1269899)) (node (lf 401453) (lf 1116998268757917760) (lf 401453) (lf 401453)) (node (lf 15504007363) (lf 90169885884436) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 46731190542357) (lf 1035922479140732972) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691389089) (lf 1026943867054456918) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288176133265261609002) (lf 108861718052886) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 85771235524636)) (node (node (lf 2214846487) (lf 868404) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874296258756) (lf 82472499068936) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2040053) (lf 7969876235535350530084) (lf 2040053) (lf 2040053)) (lf 1008908580441292858)) (node (node (lf 126455045701766) (lf 123158993305676) (lf 126455045701766) (lf 126455045701766)) (node (lf 66526426882073) (lf 8781695088973470040072) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 122059079008326) (lf 3227927) (lf 3227927)) (lf 864785690750451736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 139651667968076) (lf 7046750245) (lf 7046750245)) (node (lf 48933972287513) (lf 81373255860236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 122060286967896) (lf 3277083) (lf 3277083))) (node (node (lf 80999653353768227677749252) (lf 125351439925272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 1144019866924957760) (lf 106114751766673) (lf 106114751766673)) (node (lf 107598678076773038304280612) (lf 91269397528596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391851)) (node (node (lf 10000416900) (lf 105564659515436) (lf 10000416900) (lf 10000416900)) (node (lf 106115624206496) (lf 1117018059967332438) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315742821) (lf 127553416003606) (lf 7315742821) (lf 7315742821)) (lf 85771235786780)) (node (node (lf 6375596059) (lf 102261695397940) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 6493947543058389352456) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 127554355527716) (lf 8121147479) (lf 8121147479)) (lf 900825487650652224))) (node (node (node (lf 7158066364012550996100) (lf 13422362648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 15033253984) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14161633435) (lf 7969732107153134878732) (lf 14161633435) (lf 14161633435)) (lf 3375413)) (node (node (lf 1187975) (lf 109961632350236) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 1117002666804428872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029942616103) (lf 7969876226739257507860) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 48929945346057) (lf 8412580083304722071596) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681079912863791333380) (lf 1144050653250650218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735143) (lf 8560027928508030550048) (lf 8523735143) (lf 8523735143)) (lf 102263909990452)) (node (node (lf 53330676293661) (lf 125351037141044) (lf 53330676293661) (lf 53330676293661)) (node (lf 130305886822541) (lf 90169080578056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933528) (lf 8191246172719034187814) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 112157300195339))) (node (node (node (lf 13221601413) (lf 918844280247222296) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 102261695610938) (lf 97318390243469) (lf 97318390243469)) (node (lf 17114603743) (lf 828744804740546580) (lf 17114603743) (lf 17114603743)) (lf 3408201)) (node (node (lf 2214731789) (lf 9150485866255372320796) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454634) (lf 1144026463994560588) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076870068535266164902) (lf 828750302432985110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473791)) (node (node (lf 12550660251) (lf 1144008871808499756) (lf 12550660251) (lf 12550660251)) (node (lf 927851487757353094) (lf 1103509466550960216) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 958563) (lf 130852622024736) (lf 958563) (lf 958563)) (lf 139646432870411)) (node (node (lf 3422871587) (lf 139646433312820) (lf 3422871587) (lf 3422871587)) (node (lf 1728595) (lf 7969759126551875895304) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 118759067680816) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 136347495612427))) (node (node (node (lf 110510650499205) (lf 123151745450008) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 900825484362317888) (lf 11879702695) (lf 11879702695)) (node (lf 1013431976714764448) (lf 828750302298767380) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3318163)) (node (node (lf 12013707411) (lf 1035913683316555804) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287689390) (lf 123152416637012) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 860233) (lf 6494019608349008805910) (lf 860233) (lf 860233)) (lf 9328820248)) (node (node (lf 121506572230797) (lf 1116987273641803820) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532535098123534404) (lf 6493920521460625080328) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651)) (lf 15436177510)) (node (node (lf 125905692565667) (lf 112163608428616) (lf 125905692565667) (lf 125905692565667)) (node (lf 103367511432038939215151126) (lf 108860778528776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 15973417070) (lf 3227913) (lf 3227913)) (lf 900805692213133336)))) (node (node (node (node (lf 1335429) (lf 1144008871808172056) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 15435874388) (lf 3288637449) (lf 3288637449)) (node (lf 66526963769369) (lf 6493929530858903093260) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 8560289168072744091736) (lf 3522845) (lf 3522845))) (node (node (lf 112710479126669) (lf 94568469331996) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 9150503904843137646664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130307497681093) (lf 7969759133148945661972) (lf 130307497681093) (lf 130307497681093)) (lf 3285391)) (node (node (lf 10256524826167014998022) (lf 11543429164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 1144050653250650198) (lf 13356277955) (lf 13356277955)) (node (lf 893005) (lf 8781695096670051434518) (lf 893005) (lf 893005)) (lf 1035913685531148316)) (node (node (lf 10805829783) (lf 918844280247222324) (lf 10805829783) (lf 10805829783)) (node (lf 927853687049044106) (lf 828750301493461000) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114800375) (lf 828759099599880230) (lf 17114800375) (lf 17114800375)) (lf 105562176667712))) (node (node (node (lf 4630585349) (lf 15033171992) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 15301689444) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960373571738) (lf 828759097855049740) (lf 120960373571738) (lf 120960373571738)) (lf 3506485)) (node (node (lf 1302667) (lf 126454307012636) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 1026930673317609544) (lf 16644571321) (lf 16644571321)) (node (lf 108203214782563847118798886) (lf 8191246162823429537812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 48930482233353) (lf 900814489246040108) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840344261) (lf 720657312494387220) (lf 125907840344261) (lf 125907840344261)) (node (lf 139654017630414) (lf 8560036935707285307424) (lf 139654017630414) (lf 139654017630414)) (lf 5637570571)) (node (node (lf 106113677910173) (lf 123151745466420) (lf 106113677910173) (lf 106113677910173)) (node (lf 1062970472097464460) (lf 6272640657369000624136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1040507) (lf 8191327237512327004198) (lf 1040507) (lf 1040507)) (lf 123154362794068))) (node (node (node (lf 7231862348606289805445) (lf 1026930672914726936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 102261695627322) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 17114587295) (lf 8191029990041315360788) (lf 17114587295) (lf 17114587295)) (lf 3440973)) (node (node (lf 9731940489) (lf 1008892084881096732) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 7047274597) (lf 6125057705276382412822) (lf 7047274597) (lf 7047274597)) (lf 85770966892568)) (node (node (lf 18143888236565) (lf 94565114232876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 6051162634893771505672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899)) (lf 13422878792)) (node (node (lf 12013838499) (lf 12482936890) (lf 12013838499) (lf 12013838499)) (node (lf 48933972254741) (lf 8560081958509419560968) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204243271902) (lf 8781695110963702595632) (lf 140204243271902) (lf 140204243271902)) (lf 1117015862219309152))) (node (node (node (lf 109960357789828) (lf 136347495596056) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 900825485704495168) (lf 12819226795) (lf 12819226795)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 14161207443) (lf 11543150636) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1117018059967332436) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 7969786155846221561878) (lf 136904835899593) (lf 136904835899593)) (lf 123151744958475)) (node (node (lf 121506572181645) (lf 13422362676) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107668906183) (lf 8559955857719852957704) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859763) (lf 12349374500) (lf 1859763) (lf 1859763)) (lf 16644137080)) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526426882133) (lf 8781541966586139164680) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 1071984267011932264) (lf 3260685) (lf 3260685)) (lf 1026906483658555416)))) (node (node (node (node (lf 1335431) (lf 5771788312) (lf 1335431) (lf 1335431)) (node (lf 1333122667527831560) (lf 15033172054) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16644776136) (lf 6272586616372495335436) (lf 16644776136) (lf 16644776136)) (lf 3260711)) (node (node (lf 112711552966797) (lf 10469408796) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 1026930672914825288) (lf 3959857203) (lf 3959857203)) (node (lf 128108474179749) (lf 855785094202769428) (lf 128108474179749) (lf 128108474179749)) (lf 3482023)) (node (node (lf 10134634630) (lf 136350985551916) (lf 10134634630) (lf 10134634630)) (node (lf 15235342531) (lf 9371981940512506298464) (lf 15235342531) (lf 15235342531)) (node (lf 7315497005) (lf 7969714100451206758426) (lf 7315497005) (lf 7315497005)) (lf 900814492534374444)) (node (node (lf 12819095707) (lf 1026930672914726964) (lf 12819095707) (lf 12819095707)) (node (lf 1495254455082893324) (lf 8560009900915381501960) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116998269764829248))) (node (node (node (lf 4630683653) (lf 16643981336) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 136354877866086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810589) (lf 107761535320076) (lf 1810589) (lf 1810589)) (lf 3440955)) (node (node (lf 1433735) (lf 7379562406379015110684) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 1144024264971468872) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777095) (lf 122055723565076) (lf 131407277777095) (lf 131407277777095)) (lf 3441021)) (node (node (lf 10404098780955983101962) (lf 8265060173910305767468) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878649893058) (lf 101166881873968) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1144045712428351662) (lf 882806692772347936) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 123154631229492)) (node (node (lf 123705863938193) (lf 139646433148980) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 7453232278088559411208) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509228) (lf 8781695105466144456742) (lf 208915397509228) (lf 208915397509228)) (lf 7114227723))) (node (node (node (lf 319495) (lf 112155823800344) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 8486529196882861523002) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 193520556818520) (lf 6051225691885624573972) (lf 193520556818520) (lf 193520556818520)) (lf 3391829)) (node (node (lf 11879456905) (lf 1116978477548601372) (lf 11879456905) (lf 11879456905)) (node (lf 106115691405487) (lf 1117004865827848268) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274569) (lf 90170020102166) (lf 7047274569) (lf 7047274569)) (lf 9328558104)) (node (node (lf 10477894764999764770828) (lf 1008900881645305900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091)) (lf 1106006)) (node (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 12544308434414017740820) (lf 909828288926007304) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1148553160883421374) (lf 972886383511928902) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1144039658134208523))) (node (node (node (lf 352267) (lf 126450683002904) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 105560230494272) (lf 16040583343) (lf 16040583343)) (node (lf 15504023779) (lf 828752501322055700) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 1220629) (lf 94563637559340) (lf 1220629) (lf 1220629)) (node (lf 1441187619047604256) (lf 136347495776340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930564976683) (lf 999900282413105174) (lf 59930564976683) (lf 59930564976683)) (lf 136348502523928)) (node (node (lf 990878240020267148) (lf 15033172020) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119310502109321) (lf 6493929528659879837704) (lf 119310502109321) (lf 119310502109321)) (node (lf 958565) (lf 1071957877390688292) (lf 958565) (lf 958565)) (lf 102263910203450)) (node (node (lf 10847144907794593103878) (lf 139651399532616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287348761) (lf 8191327221019652587528) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 127556503011396) (lf 3293455) (lf 3293455)) (lf 1144000075715018776)))) (node (node (node (node (lf 1597579) (lf 136347495333912) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 16643981398) (lf 102816082665643) (lf 102816082665643)) (node (lf 14967087259) (lf 6272613637970259607564) (lf 14967087259) (lf 14967087259)) (lf 3391789)) (node (node (lf 7527046286980976582794) (lf 1026906483658752028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 1144024264971288648) (lf 12550824083) (lf 12550824083)) (node (lf 9003074083391570215076) (lf 999900282278887444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375481)) (node (node (lf 13745439023113) (lf 9150422824656682041388) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 9150621013826612281444) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307430383788) (lf 6125057710773940551712) (lf 130307430383788) (lf 130307430383788)) (lf 94565113888779)) (node (node (lf 14966841503) (lf 1117004865827602484) (lf 14966841503) (lf 14966841503)) (node (lf 130305886871749) (lf 828752500516749320) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775456473) (lf 1071957877524906022) (lf 136905775456473) (lf 136905775456473)) (lf 1035937874518523976))) (node (node (node (lf 11074084997) (lf 900825483422728216) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 139654620758136) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1826911) (lf 6051207677487115059220) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 1695919) (lf 900805693018800156) (lf 1695919) (lf 1695919)) (node (lf 11585104749883086422042) (lf 1117004865827668044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394310) (lf 8781623037976501747732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359103)) (node (node (lf 10671595675) (lf 1008900880974118956) (lf 10671595675) (lf 10671595675)) (node (lf 1026932878448541828) (lf 2007224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657385143260479536) (lf 108862389141536) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 9329000500)) (node (node (lf 1008894837821505680) (lf 1144037459110920244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040714443) (lf 8781397851398063046664) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 1044936280431722544) (lf 2089087) (lf 2089087)) (lf 123154362794070))) (node (node (node (lf 1630343) (lf 1035940071326973976) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1116994970223198266) (lf 7449485359) (lf 7449485359)) (node (lf 123710025212121) (lf 7969687075554907602964) (lf 123710025212121) (lf 123710025212121)) (lf 3539285)) (node (node (lf 1543675923) (lf 85769021210652) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 7114244180) (lf 140200686117023) (lf 140200686117023)) (node (lf 8121032805) (lf 6494001593950499291158) (lf 8121032805) (lf 8121032805)) (lf 105562444922904)) (node (node (lf 88521223397525) (lf 1026915280154820652) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745221) (lf 5682263782215928414216) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669)) (lf 15033171979)) (node (node (lf 3557138469) (lf 12885606464) (lf 3557138469) (lf 3557138469)) (node (lf 48934106488855) (lf 1071957875511640072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 13557497930) (lf 3482023) (lf 3482023)) (lf 1144050653854679160))) (node (node (node (lf 1400971) (lf 1026943867054456856) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 1008911876761583680) (lf 4362477613) (lf 4362477613)) (node (lf 1035953273856082082) (lf 7969732111551181389844) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408231)) (node (node (lf 46732801155093) (lf 94565113954348) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691323553) (lf 1035951066443415638) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288176133265261412394) (lf 111060741341206) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 10470088732)) (node (node (lf 4228128799) (lf 16643981364) (lf 4228128799) (lf 4228128799)) (node (lf 972888033719779464) (lf 7969669054559328321544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007269) (lf 8560172045895129923620) (lf 2007269) (lf 2007269)) (lf 1026922976333217803)) (node (node (lf 126455515504774) (lf 125358016593996) (lf 126455515504774) (lf 126455515504774)) (node (lf 53332287332425) (lf 6051198665889813790732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 127556637229126) (lf 3277079) (lf 3277079)) (lf 900814488306286616))))))
set_option maxRecDepth 524288 in
private def p22660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12262bb8488891715dc245413580ea04d2045c073011504de03a8136827301d409c408780e6021a0fbc05703ed044e02a811282230154088410f80aa043a044c07301110a9e2bd82a6854b15ec15242a98af60aa21eac57907a90f662bc83d887af15e41eb43d38af20f4a151c57b054516662ba85988b8716bc2e142bb8b660aea15fc5b3057d0af62d982bc8b3b15d42ce43d18af20f422e2c5af0b8917262d785c8891b15dc24644858aee1212243c577090d19de35286808cc31a94330466f8d4a19da326c6b50d65190e35a864c8c3f1ad430f46418c86190231cc6430c7118c632186308c4b190c312460f8c86183a301c6430c0519b6337866c8cbb19bc32e46538cde194a306c66f0c191a2e34b868a8d071a5c34146518d2e1942324c6970c9119e634b86788abb1b042ae46858d821a12332c68f0cc9176635785d88c8b1abc32245b78d7a16da35bc6bb0b6d1ace35985b68d371ae42db45dd8d6e16da2aec69b0ab9001e2ee80068bb7176c00345d98bb2001a777c049020507e602e81f89d4715ec75145c78b5e171a731c07f1cc5399603f8e64814301ec050409d80f6027224dc57f09350e3e040838e83fb01740fe41fb80ba07ea115c07f0455088e03f8222844b01fc112422780fe089a114c07f0451169e2be85a68693017c1a4407180b201c204dc07b0135026603d8098813f01ec04f411580b6045224cc57f093112862bf84a0893b15fc24e449f8afe127a036c05900d916a62be85a88b5715f42d5414b80fa052a1a5c05f06950d3602f834c9c8f0c4c7234e35807e38d21bbc04106ed080602e82009ddb18b4311c6970c453bae0c781189dd3147412842e980b6063c1744ee78a3a0ea2772c19308c206fa1a7c05f069d3b8e2308ee183261142333ce5108a118ee333863a9caf00fc72b4edf81be04740874edd81a60a4276dc1e31c4d3a3602e8e8c9c53072c13a86108beb01fc71440a38bea028a30bc03b00b2185a76cc03f1c810ba608a800d05d13b5e321864105f13b5606c81be9da7034c02e826701813b4605680bf05193b3e1e282750a6907fe02e81fe9d9b00ac0454ecb815a0a42764c0a901760a3230ac1230c293b1e1348ea08c37199c30d411b80b6046a762c05b01c63b1208bc05b022d3b160c781148bdb014c062808700ca179e2f385ec843b0adc10e4eab80ba3aaa75fc0bb1d7d3b0e03b821c9d5315d47544ec184f60be231ac6b50c69185602980cb02fa06ac08785fd8bfa185275fc0a905213af62d282b29d7703641484eb98092041a2f8c61b0cce17c275bc26705213ad6351863e8fe71fcc07d80ff11a91fce43681010fe507e613381f89d671664758c5b70d421ad43594eaf8c5a186634b861880d302a405a80689d5b016c07181168bc3178432e4eab84ce3a32754c5830b311a8e35286a28bef17dc05146638cc619bc36446578d6a195a753c57b052e0a92752c1b9060d171e2c584410b8d3a8e14b82a29d1f03447474e9d9d3a0bb2750c19705d93a660678e989d3f02b429a4e9d817a14d20cdc19b02311a7630a85e78d3a179a08cc05b023118ce36086328bd71abc2f54e9b8bc6171a740c5750bc63a02356ce1b0ce517ce0dc830882f705ec0a880a3011217cc35685e89d3301ec01d80989d2f00ec01e817680d300f403445fd8d3a17f247ec52911f93a3e03d81691d1d17e635685f89d2309cc308c05d03f1181e34786068c0b1abc30240cd819a06ac0518e910c21185e06780688bff17fc347861683eb01fc0fa4e958d861a1e35a86869d2709a4069828c83eb09bc11341ed83da003c0fa4e918d5a17ca747c04301313a360e581f880df016403746958a7e177e2ef86949c3b38742cb4e8b80be0c3c1a54e89802200940f546bf8b8a178e35f85e30d631ac42db4e8781ae0a32174c0d500d10b9e17480bb05cd07560e981d50ae5399e21e8e668bc317843544e85834a1162741c08f07653a062c18e728c531ad43144e7f8af20f241e94e7d8b1a0d0c1f24e75817e114222dc5b708b639d43594e7b83520bd273cc4571cef195c73ac6b50cd139ce2d785c69c930a94315c5b71c9218aa2cdc5750b35196635286589ce3163c2e84e6f837211b2736c2c905960a741124e6b8d4a18aa23fc021004611fa734c43d011e06dc0ba4e67836a023c0ba45618ac238aa732c26f0445398e13682248cd7115c35186a50cd539862bc83ed07920f4272fc00d00460ce272ec1cf039a0b3272dc2c9059a01fc0e6826f0449396616d82c89caf016406b80689cab2fcc5fa835917cd394e081802103e1394605680bd037d0d1e02f834680d7016406a806a8237067408d4e4f816602e40134e4d8a1a15dc2468e4b8b6e19dc724c6a50d6d391e02f83bb068d391602f85a70b220d3a657c3c50181313e65d8c4f07be32ba721c0230211390606a8e3f80b201a21bbc0d500b20ddc0354e3d88720eca2d6c4110b5938ee2be85ac9c7315f42c785aa9c6f13d427985910b5538d602c80d700d938ce13585369c6316dc17986b30d6a18f2717c51d1c5b158c715c43d0b7938a613882269c4f15d42cc84870d4219d635a86749c4b16dc31186970d71388e2b18e218a3a387e21c85bc9c3b1a7c70dc6c10d7d38662ba858707fa166a70bc51104fe150a100c1d104da080270ac27f0a2208ea2cbc5750b2d) (q (ReplayFast.packedGroup 6 0x16f40398261086e107420f81bf1bbe347469c8393076a05ea7eecfdd0db13f8e37a86e106861ba27f0c209040a357a7efc05917b201746cc80b7014e0a441048dbc9fbb016c02c8cf317b2048c69c4fdb80be01747ecc47709893f5e004801703e1227e07f8f5e8c1339c42c782fb0b5117c61bd80708bdf003c30841db8ada15c40ed4349886e05e212dc03b113d08761e18348826b12ec7c140059a6a0824697400383aa1842000c2b70462000c09a8001000a096a001c6090c0e186c2f7821d0006021a12dc25b0be13f560c180e102250c6e18d85729fa7029c05283110096009a468c04b067d058e07781148217058c085489f819e01b23f7c38708591c167988fc88dc71b8c38287ef01fe2342382c0fb020221a2371c81b113e03f44d346cf8d9e1b8c08086d48df73f4c37d80ff0e093f4e07e80fb0e5931e663c8c7f07be30fa7e8c5930b9d3f3e01e806e9f9b15641534fcb88e612122a6c54d0a9e3e6a7e4c43b08d13f1e0c881c29f8b160c2cb4fc38b7605d40b9804301393ebe23b8fae9f83148c23a84fa9f7f147404b82529f7b0cac19980269f77011c0504fb9860609e429f462b8af618aa7dbc66f0d253ed62c885a89f67177473582a29f6319342a983d29f5f13ac24c4c1198220e4c67c4f059e0a0c0a7d6c0b11f5700743084fa99ede11627d3c65d07a13e9603d801b001601f47d1c10702ed305e2198c169f430a947cfc6310d56166a373c0f70dcd3cd633c862c8e9701ec03e874a98cb03dc0bb4bff98c205445ff462b8c563a8a60fc473090d305e040807d088e10b2601c07f182e300c0a8815318c9300e60b807b00fe300c0a78c1e8eb715d4758875589ca16623a5c43b037205d2373c57508021adc2ee865d1e691b6e37386da8e63137424346e780f6006c005807d020e10dc0bb46db8dae1d2c36d87250eaa0a5c152862f0cba3e743ad46d79f3e1cc436b81010dcd1cc607e80fb0e613e7e36986fd01fe1c1a7cec3c907e20f4a7cdc3d31f330a947cbc6310cbd345603d801b001601f40838170896312c42b94c5b8d36177c29e46958d2a1a6a60bc07b00fe01f460b8d1502aa316a7cac0b1014a0a427c9cf2b09f93e462ef85409f1f16cc3264f8d89b2121a0ecc5b303b13e2e28786b69f130a5c72446818056014c2f386809f0f02c4052828c9f0b177c34d4f399e721772610cf4d07a10aee0a98c20847315ec314864d04720aa20ecc50b04361ac431982ba83af075c0ec85729f07072c0fd4f81832e0b140a54f7f8b1217127bec0d91ef706440604f7981b23dde0c980c09eeb0f0c1a64f73832209a417f82e49a1b14347b0448b88e6122a65fc27f1c61314e2ef86a6989311c423a8a2e98873124621811f025a343427c8ce8988732fc0938c4309f2314a65fcc8f09f232fa761c2ab0b5517c611880870be23b0a7b8c4bd03f53dbe33686b6838701fc13780c0832b070c1198ec281d7065407581149edb065c162826f05c939961628e649ed70b3c10c82c69ed3092c149c0d301390a2e14980ab051518fe735863e9ecf10f404b81789ecb139426e89c09ec7134c29f4f1d859e3c727b0c471090d3d7e1e483eb07a53d7622c8f5b8cda1b22085c0e502950416085800d02093d6629285c49eaf09bc1754f558af21a6a7a9c66f0d110d062bd869a866f0cdc00883409ea31a6c2ef85429e9f169c2b3849a9e9b197435b4f4b8cae19d4242855707a13d261e4865707a13d0e2828f429e8f05140bb4f458d361a2c28046378c6e39ac7534f438a4a13fa7a0c1b906093cfe21b8f3d828a10aa79dc47b004d3ce632c83d29e6f160c2cd4f358d460f4c2a6859a9e67152c242447988f611e40134f31836e06c40604f2f8202056a796c3ef1e3d3cae345869a9e5316dc2a4859a9e4f0a5c15f4f2580f201cc1cb4f2380f201dc78c4f218d461a2278fceb10b35172e2e582c89e3b06841824f1b8d46166a78cc4730a013c5e1df85329d4309bc1628ea09e2b01ec06880c09e2700340f5463b887a399c060807b02e9184e21a842e86d70c3c1b583468bf306ac30980868bef011c04d42f1809207c2018c03100aa031c178868f0bd317e42f442f182aa021a16ac25d05e217dc31d82d49e2310ec0bc4f0f8a3a0ec2786c269051906b6043861303593406072818d02be052a079c14b01e610a2659c043020d3126624811f025a3402624cc49024e32ca785c269051d0c5e18b83150ae5022602985e701113c2606b86c09e0f09ac1444f0584d60a32781c0bb037932be0cf8cae9e03045401183468c2717ac3094eff87820d3a657c277195d3bf61e0834c9df70f041a34ef98042041a2ffc297057507de2ff81f68bfb09342de4455861e0d1a19dc0250675044622a83dd035a17f40884ef784ee14da77ace5d03d53b3676682e49de70c3c1a74ef1802e07aa76fc03f1c7d3b3613b85ce8ac30cbc28c856109313a6e24b833c9d0300840844e538b6e190417a4e458bc6170a721c0d50d8300f471f46bd8d6e1aee336845680d301a408a4395872a194c35b46b98022390a35ac5af1d3505ee063817a843b01dc10e46b38b5e3a022f6c0730bd91abe2be8e448d4b132c72a46978092394a347c17d1dbd1a060398ecc8b5b01240f540658afa16b2029c05300c913fe2d884fe8a0316c428044fd8b6213f227dc5b109f5) (ReplayFast.packedGroup 6 0x3fe422f85bc839333f402887b50392047c1a884189edf07243da811f204a01423dac73b19fa185402887b5203539560b0809a8f6b01643da44199ede10623dac5a520551cee67e8615203a0d4467e861500a2072472a811f0032002419e873b1fb6168c20b473b80ba01647f2873b09522ee239dc7b501fe1cea7f2c05917e93f8e32b866908b93dbe81280309cab33f430a805106a200640048e550b463f947f14e5586a2105c67e4e058a1a12326e1cf6f08b917e606385f8968740145a14c1982aa053c60c4cfd80a233f41ad83571be601746d58e5506a239f47f74da9834219b422e4cfd839233f402881211ffd33f602c8bf28e5b047c5ec461580b22f64028835d00be01747f68d991bca08147028d6e80a3017c0288dd48bb308246d4405199fa40b42ec861500a2381439640518c2a017c02e80511b5208246e24cfda05a017c69f902d00be407467e4d3f9be20d8c6ff4cfd9bf60d846f84615860232522ecc5d900be34fa2ecc5d9205a017c02e8dc28bb3176481681c900be016c67e80df192a0bbc30a4dc39b86368a396d00f00be40343964ef180123bc22ecc1c9029a1b3a0e2c077038a1762816c05900be2f9a815cffd17e940a602d805916f9409e23b8498a04b0f8c37450238412083c6395021840a31d280fc209188140762d2901b86a2105a256c5270959406631882a8a02f161c2cd4dc38412370a72ac05f00b2395480ac35b06ba3822809ccef04123392808cf350919403e13c82090e5940361028d60a017080c5e550098b1e169a803c64906d1401600c80090afe0cf25f8cbf107262d5a0e4cdb303913e7e7cf8ea6a00708146b750018a9e0a9269bcdfb06ca37fa0e4c1c900be32aa0e4c1c906ba32e41a881c906ae01746438d371949072602c8b6a838f07240e3855c9fff0f7c3744ffd86aa2f827fdc4730a0e121a5e7c47709352ef65e78bbc9ff302dc05384f50a360a327f7c2051b09131e31482a88987131c2b384c29a6f39f41028c7c99e333c40918d369fdb375474dc3571ba539f600c80091d35381624b8fd6874b0e942de4d938b06170a6a8c51d012e0eca5c2c6a1169b18a41514b4b83c63a8a5a4cb4b16c22d240a88b5e96972d2c5a6815317092d2e0aa814f1695353e2c785a89a0b0f2473e4c9986863262667c50d1f511f0e28d85bc8f670a0c5e6478f87920f423c5c3df199d1cb602f805d00b22ed436acd4f041e3642018c0311a0a381436a85a71fda3fbc3c78e050b4e3fe4004801703e202dc053805d05221e2c39687b30506078c6a5479380ba01645dc8d51041e364a3c7ce050b4e3fbc7fc80b7014e0a443e182830f260fac3c747c38012005c0f8805f00ba016c6c88cdf1a960f7c39981e30f853fe605b80a700be017402c84ef1772368c148835b1b261e1e14187869fdf3fbc3ae83f30ead3fbe7fd8009002e07c405b80a700be016c1488ff9040a08246b08fef19a53fee277874e9ff3029c05b829100b2002400b81f11ff22e74141874c9ff31c8c0f187609fdb00c436a8fec9fef080c1028bcc9feb34347f8cf350545354e05380b70522017402c879b97761e6c6a94fed816e029c02e80590522383e5f98dab0412371a6feccd91752048c6924d2d96c604845b94bf7841204b463a4beb96ee04845b3479999ca048c69646d59a0a3814018805d0b4e1e6436a8daa8f37083c6ca46f380ba016c02c86f316ea04b462046f380ba0164093812116c91b8602e805b00b21e6a36ac05f00ba016c00480170dc213bc0f88bf717d61b5437981e3199e0f7c6a74bf78012005c0f8805d00b6016437487330f86078c3cdcb99024e333a3cccbf71bf91b86370879b0f7e10343cc479b87ee0fec3cd46e18dda1b841f986e89c0b02e405a8e049bfb00c402c8bf31bfa00c402d8d030412371c1808d4302461b62682c03100ba002400b875717022fdc6d7820d040a383c6c481f109de34125fbc7570db22fae1fb875c9703017c02d805917ee2e041ef8bea9bfb00c47f68ff09a0b016c02f8e071a0a37f41ad8ff387be1e627f8c05b00be37a46ec8cf71fdf0f7c3ab4fed817202d42d58e058b1e1142701c11d16f1319e63381230252311a633cc67023e331a6dacb7d023a2daa6d9c0150012041a018c0b5006202e42288fef1b663fb43b14db3817202dc02f805d094614dc6d3ce031b66369c2528db49c073fc470184a71c093fc625484ab1c253fbe2d28de29fdb02e405b805f00ba16447f5c535098d3fa629385c28d771aec36446cb85e619043654bcf84062f3a7f3c1a90e99312e091812918953f967ed833c80a3017c02e835d041a368a018c0510b4a00c26d6cb8b04162e3264ac0b7014e0a4261dc20d042a34a237dc2db060d1b3e37d86ce883b10dc2de4261992a2d9c1068c848063098405b80a700ba016c02c8015001210747f28bf51b5a341c1048dc905220a341238301045a30ec0838d45006232e27f2c58f1fb6017c02e80591fca2f9c5dc84a90ec53f962c78fdb017202dc053805d042a08346c982910a66182220ecfd704c3017402c8261083a107e6a8820d174d107602e8059076b081c1098bb884c3017402c817b97ea36b41028d8680a3163c2be80b7016a029c02f805d00b201442d4841306ea374c6f18dd51b322f641048205005e36f46b7828d048e09141248c351b76))) (q (ReplayFast.packedGroup 6 0x2b12825c1010d6e4104152865d0ab60f5a824c65d07b1411e7f183d882930f340a4842aa08b078c7b050438ad63962820c62f0c6219742db855307ad40fe2bd8f1ea07b3d341ec503b88823ea21bec37d00820e0a325c64b0ba5236e1f788daa07316c42398507206f392c24350358b221322819c1a51b853c6e2c18f1a8f4301443d04f2782663c9a80ec50d203940c6011902f8022041a816c4e70a7940ae1fa8adc9e33141c78c4f898b6615ec7c44e7d8cba19ea398c5851cfa1cc2814c3ef1601409e1978faea04b166c3c0c6a10c52195c3c04f9b87d23e6a5c2cb850b391f4e16d87d29e4b16bc792501d89b21d52800c64d0bba1a8473590010b31406e2748477200940562749026a01f3d341eb4fe98b123fa2806c4730c3912be397853f040612ba802c591097d3ffe2938af29beb39ac15447f7820203fc3fb47a588061e92352c6a51be91f9608080ff0fc93b6e26f8eda9d6b0be475a85989ffb00440f84ff98abe16f27fac4d91c4d3fbe2be85bc9fdb02ec0e04af58a462bd27e2c1011ebd3f0626484c109da0d1a7bfc3eb0202069c7f18f5e994310442324c9f87fe0fac55249c7938e171c4d94c97992e32842e08c9e9efb04041e488de9ee315641524f639cd60a927a2c5750af226aa7a1c5271efd3cf60c680c09e57078c26e8e4c9e4b19343508ea88fdb03fc08087ec99af12a466b4f2387d62c2a758c5af0c9a1a847e24d518a92193268dc2831ea1345e1ec8d0d9f2e0aa20acc1a702b130ee54d83f315bd2cce1ff83eb14cd261e1ff83eb13251f5e0e8826d04551f4e2ea85d30b2634da3dbc0ab015208ac010814a8f57163c2e947a787fe10041f58aa68f4b0ffc1f5884a8f2b0fd44324789839a07c23bfc5b10a0e1dfa3c0c3d30ab60a923bfc4731e891dd62d785831e3d1d962868b228eab3ac42ce47478b6616c44c347438802100c40f425d834e370a0d6c4cd1fe9000612e8000818f031c0d6411183020442256c5890959001661d80048c3b143430e473d8a0e345a0e2c0570389061e1ae8ffc8273061c09c473984d23df22f6c02b0bd91c6621b871883a7074c0fe4735887a3542245c50709151cc62828fc08e5f1334686468f84ea3dc202ac0550d1d0afe15f871f01391cae1c7802506323cf4114471f801e004438dc225017e0e3a162c5bb0b9e17542b482c508551c660a2842c8e2b16ec389c1450d0f10ac2b882cc857f02ac0568225004a0e3a11ec3c504e203020adc3c106d501de11e80770ca2195430782bf02b61c4c2bd850300ea1a6c3438b3282b70afc03a807302b604043db407780ee140c7924687857e01dc28181451e4a19442bd85030d3616cc3c0464b8ad60b1a304c1b91f910afe28182bf00ed140627485a7098212fc13983c106d63a3424e42bf8b6215ec03c8073047f1a6c328839680ef15ec281807900e601dc15f851b0a321e9c38c85b11e5613fc7a18fc10a0214843d587650ab2164c2e886091c4a08fa304c2cf04fe1e240ec8608857f192c2bd850300e601dc3d2851d0e361f4c2d88687047e09fc3ca8f2b0b6201d403c807709fe3d0c7e085010a421f5c3b285590d62164c31985d1057e0b6c3bf46878b623892325c5030e2a1a1c28e864b0f4d1c56281807700e6079412086211cd618942bd82a30aaa16da343c5030e3e192e79184730d1219bc30e461f81fe3e7230ec1e30e6118263ba82db0f5508f611e86090e56147430e46098c3e1ce4281807900e60e5c32586850c11187e11e851b0c3b09f438a46099e461cf211ec73d0e5e1a34312872f0d0e1a4430e87430a06187c3b28591047a1d1c2928fed0a7e1c5426586090b51187e39786870d22140c2918f62847b1cbc344866f0a0608f438a851b0a3a1ce4395847309ba187c242423d8c3a1d0c281807300ee182411e8d4f03c213a439c472f8c3a1d0c281807900ee3f047a18f230eca1d1c39c84e90a36353c30487148c3f0c94397461d8e7a187434486a30eaa161c39a461d8a0601e403980771e46140439c854b0a361d5430f87148c13140c03c807300ee18243a1823f0c42187435186850eaa152c280461f8d42187c11f4609845a140c0398077055618243468625047d18262dc850300ea01e403b84ff1f823d0c79185010a421d943a3873908de13a42c88fd10c12174426082dd168618440ea84231a353fb6281851b0e721cf479184dd0d0e1a4429f4fe5899e078428a8f609fb7099c0ff4f6f804200340f84f21839607f273ecf210b35398e2b784c498a7150c629859c9a6f0efc13885329a2f0c942454ad38a0a143c2868ad2983314444a142bb98320aec68b46a59a6e1a9270ec2cd048a396a6facd3717e9230e4cb8a970202230a69bd0151a6d33f627384e5156133e6286848d19c73edc29f4cd78b0638742e14b7d859a0bb210ec4b704392d0e0e88e628dab1b54104900c8a6303542f8452f8a5e02fc29847bf87e20fdc1fe8ae88f6b035c2f847af80e201bc0568011068d144e28984848e771cec3d783f50f591cee20083ef0f7d1bb637683eb0dd118561018b72839310f40bc405180b6072402c805116f910661018b7480a30d4402881c90832016c02e835d1a0e338c73e820519ad106602d902906ae33e20e4c1c919fa185402887b506ae0d7439d8df70b4a0d445a1805d1b4208247b78dc11bea) (q (ReplayFast.packedGroup 6 0xe521d7c07b01020eba205cdcb040636ba202c07d002624ca1fcc3f90f4e102c43787bf15c10fe61fc8405155929ce53988e687f32b6c57483f915292cae03e801d21192ab655683ed16052bce1de83bf0e252b662c38974956f0ef42284ab587ee264a53bc3f3102d29ce05b822493bf42340b98177001e06d404e499d91620b240c881728eab15d43aa49398a2e2672499c2c9059601fc471484b80fa01fc165440b881e0fd4205884a91d7029405781c11a29239e47180270283050484648e3853a0a7c01348df8b36161c4ef48d585960b2403f856b0e2123262bd8e48918b410c35148bb85b60c12458c17302ee03440e0489384fe259a355c6ab1e511c4616d8e6d05961b2e13885d08d4f161c50b46a385b6174a349c6430af61af232ac311071d194e2bf829d08f615ca327c5251b25190e28290a48baf175c284850b1275175e4b3851715ad167628289388a9306d418344e38d9617121cec49920e212821ccc1df05450e5e26284c107860d1a1cac0bb033e39b217bc519204d0a3e10c8fca84bb149427d854b0b89090621b817702e60afc1c58f14847f3e8c06041498af6177434d8e6b0c460a9c120808318c904262bd8387072e0c74188831b047e1f4c513810912720e3c2a480bf015a0efc14787130292224c46488bb04fe2cec1ca4149a0a60bdc54241098fa60c4418e839d065e0cd450881090a22224c499892902020ffc0d3904682131f4c2bd8081029204241cc810104ba193c537425d820215ec4f983ff166209721ccc57f0e22224c46288bb004e0ffc13f829d08f61674474858f0e2615cc29083c70a820f4432c8692847f0c6c1cb831d0af60e1c27189391f760e6411f90a10ca625a45958ad88733255c58d88e3159a16bc1cc44e386360e5c18e8519073a0cbc19a85d709c6190c8518149021214444498101213a32da321c4e3063a15ec0a481090c8623ac55b81010c9f0ffc598903c8c87327c2bd85af0bba196418e8c211efa0f62271c57b18322be454d84e31fde2bda271c40b09c63ac22ebc57b15ce255c58d88e30a2216bc825459d89c6314a2c2c64d09a318f417c4397870e0c6c46f87d3144e134449c85491162040482982f714e6193c32c8f5f14f50bde080838705ee3dfc4a742f7834e09fc2c287ab059e280c17b83970c8618f22c2cad71e4a021482a86548a9324e44a18abd11aa29dc1cb81a704fe3b5c32a44d18fa6146478b84d1183214444b39053112513462688a3b080215240808f628a93146444988bb04fe16142a485550b361a8435386ab0c52177c32082a305e60774167849f0942159c26585d70a4214fa2c2c5190af6177481f86a30b0a167447390271569134628c894311aa29dc57b827f1aa2134475a8ab491bf0c6c2bd8387144e2bcc49c823f0ca625a44758ad902020e5c833864e8ca724e42bd83870b5e177435b86590ca6237c0808f5f14060e5c4a748df8b5e1adc33688df07d63f1a539c929072e29ca792c96715ae0e5e0428396847f24e44a18af9157a23542d78085047d2bce513831b086a14645798f250a223fbc4b34f2598321004288905111252bce21a8519144e0c6c7928af31fde2c9a83ace990701419e32c8f5f16192bce18d8a27086a14647928af30af616bc2ee86591fde23a4080906695e714642bd8af915ee16bc80a86b115e6386c83a8fe89e4b15ec7928af920a623aa1d0c27f16750c6e21b831b0e3614641d050a78afe146471550a58a22259a851c51112d13c9628c8f250eea134455a84011d6b409c5794d51834e15ec17c8eb51aa218f2850c8c911d616bc1ca4e8588823a1284fc23505513aa626c85831d512cae1ca808516554276220894e956b132c27184d1093211dc55a507d834a3ea249cc50f0a2224e278bd0150b1e1eac2e782e11e2d1f4e3e9907ca1371444286895ea133160c51e50978b0e40fa7b1cf630a9215547d04ea99d52425671386a10ab22d32849c54f1fe1424679a8f60a11f39ac7e6508d859a0b2413782249ec715d47b1508b9b3208245ec4fcb859e0b2a75ac1a71d690d661af83591be13d8e81f85dd0a9e3d8a7d3cfcb1f4e19ea741c43d1d05392e7258fcaa11303fc1e950878c221312842c04d0679420e0f08e26a10339ac2a782a2a0ff03fc8124f71802238fa410cf7109f51cae0f290388e2b03f441042c58b761c5439583bf058941f616d864aa0f73e641ec5049a09219ea83cc4410b85051e0a382e3085641de2b485d2a0eb110456f4f3b8942126c19a8f3aa0e73cd41544fc78882115a1d0c43502920e2c0a2831b085615b42b88e5b0592127c13783a1066a08940ba8fa3002e3f1a838c56f1cb541be3208ec0a0db15e450b8a270792142c79c506b8826169a202c3ef080a2a82610c579184141962bc90650d6d41a607f87e6a0b7051482d4fa3811e3e8a833cf5f1615419632e861ea0c73e6430f46038cbe180c098506183420be247ec8fd12051c4e2c785ce81430114050448b879e122a18dc4370e250c6618c831aa03340642db505f87de100457e505d83ca0aa247ac50b0a1223d238dc71b0e3e0afc0a28fa2a0b710ac2b185bca0b30efc06050578ad210aa82ac60f02b91c6e01080230e350e6604286b70ca60e62829c40120a30404812504f80a21d3a826c045013523361fa88cca04b15348124ac587d6) (ReplayFast.packedGroup 6 0xb0433849b394e626cc2be8e2b13be051454085550aa60fa4475843d0dce15c414f86131e7e0e841d1843f089e06840e0817708b202ac07b86691cda195c16783d314f92a061f48a7f8af6140c21e814505021b9c79f829f087e0e840d08fa894fb27744158e7b0c7e0a92539c97d028a29ca53dce71078a1eaa11fc43d14ea2cac84682cd0592003c00b802104de0b8c11f4a75889a0e2c2164a738b6215f44d98e2b13be0fa4538c43d0dce0a7c1d081a10ae2140c79f843f12e615e47d446e78dce42324d9c6a7136529be0f28fb294cb035403849df8b1e3b0a4d9c145086e0a041ce8f3f085e4234226844f053e0e3c81788b091ff0c5c1a748f58aee40e2426ce7d09191c461928fa68ce339c41388224873b003c010839c8ca703fc7cc43a182e632cc0ba417f81fe41ea084c17f021225ca18dc3a115260fdc424417f821205fc4bb42bf8ca62a841f8884c82ff429c084817f11fe10dc2888579028a15fc18d8893131626cc2de827f07d619c44ef417fa14e05fc084831b057e0fa451a89868637051421b831b072a1c4418d817f086e3fbc0a2839508a202cc05f80ad077a39b47e1842f05fa15a42d485ab09de104a15fc8f50b6215e415f4a3589de40224efc437028a0b1421649c5880e26524cec4cb0a42402438983e91dad140623b850092d3148421f871292cb03bc08b493780c62fca491c283124524a608e845890e741bc2db469984fa14fa34ac27f0d29194e1f6840710e50e861f9840d10c9042608490a7028a10dc18d83a1211a277c327c00f1df10e8621b81450ae20a7c21783bd071e00441cec107196d0e262208fe8865b19b434c410982fe0cb42c784370212402420982811e7e193c21f80308503051421b865282130a040bf90a709de15fc21b85bd092a16740a2857b071204242d882bf166629941f98a74821313bc27484cb02120e744948a6f14f62a0477e85a503be0d0c6b64389850205fc85384ef099616742bd838907420e761ce8b45193e30ea1c4c28102fe429c265859d0af60fa42d2838916820e7249ac2ab1a9d24960238176874316c468d439d8b3a15ec1ce8c5312510e762ce8d1a865b05fc1d08437028a0c6c539843f072a00c419687690ae20a7c21783bd071e0044188839d196d237e18f8c2091ab3ef424c47118ed215c41d7cab7085d0e860bf90a70b3a0e842d884e909de132c2bd864d0d2223543888e17075d23562d8857b0b3a193434885250a791da61668f5705910ebe49a83af12c91c465388a83075f148c81643a182fe0a2c27484cb0af6429c2ce831b087e0ebc2d78a87074225a2373c00f004226721d7c64d0d221b0c1d78fe914690ebe4b48e17150d0a061d782810d4f0514449428182fe0ebc140900907d2289c2d88a0b122241b407f882e8d2703fc83146538ae20f34846800f1339193e475814514e615fc2b986531e7e0a7c1ca8fbd11620e7675c849c8503429c49b857b09960e7414085b11ea10e76145895714fe09fc59d893712ae09f41ce43af9456429c49b81450af616bc513864d0d621b0c342831b087e14942e185c90a960b3c78b439d89963d4219ac523162d0cb621e8519073a0cd41d7832c850309f4141892482ff429c2ce817f1e8a0a044d589bd138a16c43a182be8503429c0bf8f450b3a0a044b9840112fa0e262d882be85ab02b42284281a14e05fc4dd85b1134a3d142ce8eb482ff429c0a286a711260c6c21f864f14522c9c2bd859d056a284c34986b10d0a19343618691140a28fc3b489170eda149422d85c90b8615040bf854b05020b541c484fa8d272c9c79186928c9f1a9c18d843f214e1c440a288930af6167421b864f080223542d88fa903421b9c0b948d588020514449857b0b3a28f42d782be8c9f15ec50885b10c9a1b0c3278a148e230514353871111270b6c46a4711a14e1674388857b063610fc44985b10c9a1b0c3278a2a912715ec58d90990b5e40a478f4711828a1a9c2bd90a70b3a1ec457387110b620c6c575843f1b251a9e2bd90a70d4e175c46f8a1311262a1453e85b107d60afa449d0a70d4e175c46f857b1426224c2d882bf0d0f0fac50f42bf8c9a19a40a284371b86115c0d0843f02ea1a1c15f842c9127429c0a286a70bae237c21b857b1426224c58583eb021219c621f84571b523df43384109821210b2593c5af0b622c9a6d4c4570cd2195c7d848df8d4e28a2354c3bd071d1a9e0a28437214e16743538f2908021c7c200859d1ec6237c07b86a91b5205ca794cf291eff0fd45044f298b3a3ca2353d0a70b3a1a9c5058f7f1f470fbc50b4f7f8af63c7c38f85b114fd3df607b864120c205ca796c31f1cc13ca64ee871f8af6051421b8f630d5603dc3208cb702e6003c0d0908d05ea15c4167842f0e3e0b2a18dc145086e0c6c2164f25887e1c6278bc2cb043213f276bc43f08ad364e29286b11c36364a75acd51135d1c4682187109d63102483f4e4988ee12726e5ca171aa3161c7964939887e174a47ac8f5127223fa65bc17302ee034404e4c65801e009419c4acd8d5618c415185550a9e3c7a49bcacd0a12142c49b4acd959a145c4ab48e78aaa0a8a196ca730a32126424d832d1cba239a60cc5051831314e13e8f50955b09f411d4a738ade11ec846440585920b2c202829d14e52676083899c8f4f09ec1794395815e)))) (q (q (ReplayFast.packedGroup 6 0x50611f81470efe04240a0856b0b861caa11fc77f150a051c11f87ff0fde1c7a3ffc23f07d21fbc0a082950ad6169c2658a7d12de0b661f68407102d08fe3f7823f142227a416c83fb10551fbe08485c30ad60502395c72b12191dfe0a3810907d210ec3bac44708c91c7e38f887907da214239ec525101d1cae395880507da1ffa395c40707e224ba38fc40707e22a9216cc2d915c51c5e80882a28dcf0e0c1be8e3e8d97014438b46b3828a10ba355c0ab01520baa19ac47309f508fe2d785b115f1070e192823e828f051c0e18565021210ec19a851f0b790cd62b28571021210ec19a81b90b7a0514540842e874305141d046a78d4e28fa19ac29f0ae2042421d81451e7e0abc1d084611bc1070e19a81c28cc7018c5d44335853e0cd40a286628b871044761439d888e3cfa19ac10908763fbc2b58571028a3cfc21783a302ea118476142d989b6149419a4147828e0514846810908760e720a3c14705b10e5609e839487cf162c1f385c28d4f162c50f44438b22110a331c109037210ec1d0444388220b8e27685a685b30b640a042e1882211b216cc14505920b5c16c8b2b021205148468e69002e03041c584450e3105060a08109087605143b481b107410b16171813d059108fe1918a8e8387042421d851f1fdd052617086cb058d051e0848b2b0876051422382c9211a051c38c905b05c2005c1628e6914ea0302084c4430292042411f81c3162a417c57244438292042411f8b130b62255428581c3162a26e484b8afc847f04240a48a2f021205242218663047e1a9c28589128d4f15d43ba8a328cc7417c81541498d4e0522202d093090d05263318149080a255c0f28515088608fc7548b1a880b0524331823f08861014283871e880b141c2d8857715d6256c2ee8e6b0cde1012331c1491376052447d86630d66160c35546b3829208fc4df46638292070c4de43e78cc60f9a355c4730a0e1aaa0a4c4430dce051416482cd0d6605241fa84011411052616781490e56253c2e38f1b0d891cae0848a850e3f160c2398eda829308640a446b3828a04245428219059e10dc359414983ca145421b81450b5e15dc0a485dd0ab219bc7c646b38b7e16bc2bb864d0d361acc361868b087e271c3f78f188dcf110c11f8a3d0aea246426f872b13011aae26f90828887070c0848a310886070c48b4443847e1aac14a81c3088615dc5938a6f0dcd1aae0e1823f0d551b9e0e1897e8d572c9c51f8a3b028a0b3410c82c9059e10dc221857712fe19340a4877f0d86153c1c38f251ce51a9e11f8571150d1a1e13e82168917149426e8334888714542838966847f08fc084848b12aa110c5728b130a1616c42ba8d5115f9122e221823f02122834245895f0b6215d4343894a8917110c084823f141a10042454687950a3542245ca2f0b62142c4bc90971431110e11f8109038628c2202c5770a2a079482e848b15990cd628a85770c9a1ac481c86910d0a14fc1178aa0847f1a9c11f81c3066a110c2024613a1021772221ca270b62141c2bb8dca880b15dc0e18b1912b226f426e872a866b2b9c574893f134a2b6c44986e6847f042454288b10886184c2008577028a10dc19a871f204a1aac11f80f70c8215c40b98177085e0684049838d080a0bd219ac401066a25f2309c1c31476070c2218687038625fc2bb85b10bba19bc30981e5122d184e2d881c308861cf43098a049163042454284431162100447589070aee136439589e291d7262c19acad90b620cd2458c1c313c9224e28a850712851b9e0f2847309b2161c71346658aee4072309c145086e08fc2b8842f01023cfc227829f053a2adc458808f1fa60ecc53f8a708887070c509857712e63ca411f82951efe136480e8b850b6207944a1423f828a08fa19ac5771e3d0b062a480c084830c941918a88838709040e18109144509060e18241144d028e05186650885050601081408503024c0e44241886e051428381c30afa042412088930b7a2a1c28f856d0ae2399c59582c9059a423416782d905ae08645a1801701820e2c38c843f078a0f0481a82c1167628aa120c24105010b06292833485030a0454342418482070c21b81450dce23ac14a829f058222c41d082cb01ee068416782a50c5218f417a89e0848325dc0e1c1c3136604241208a32838705144d98a870ae20b24167857d086e16f428181c30b5e15dc32686c30b8e28740a285770b5e15f421b85bd0a061ac434282cd04322a4a0e1c6131366042454385690ae20f340a2908d002e0b3416482d90afa10dc2de851f1cce070c1c58719087e28f42bb85b10afa16f42818b45074216ac0d083e91f5130ee0998172962f399c14642418212184c58b89b3150e15a42b883cd028a423400b800f05920b5c16c82cf059a10dc1d08b45020e06842d5824107d21c6421f8c1f9eba39ca481c1e312052d16164908d05fa00841d04b3b95423a542e44b33823e33ba58bc58b143105260f28148956f07041d048b182e622c405d81911cd92a8623984fc952711cc38dc52509f9184e4d98613028a2a1c2b882cd0e360e543b4471b886e051438d842c950f10dc0a28f3f085e0e5455b4a858a0a426a541c5b11c95101616784048c2726cc14081450c263cfc1c5839508a12a061d1817493671a9c4d94a7d83ca29ce7f88c1e8ce303540bc42c1853a) (q (ReplayFast.packedGroup 6 0x166613a81fe8a97111423244058b32152c2024599a12a1662301c04d03e50f6630183d88dd3149c7b086e90cea1bb616786911f711ba67a186ad0e5d1a8603083a30f491a7e25584a71bb51a760c6814a82db05b42de45db861a00e42ed4677869e00940fe463581aa11b2044c361072602222e3c129024631122cdc6350c790f8632b8646806300c43ab43d382463362131cea7038f3e5c7af410f859e24e2018c10f087e00c43ae87230db21dac70c86a10cae227c3a8410f821e166c36c81c70d461c8c3a486530ea1071e36c875d1fce071c05380b503821b6402f8059002a00241f081c7014e02d40e083d3021e1b64131805b00b2331c5b8820d0566169466645838f5610521f0c3e31722047c0838c6887a7017c02e805b19860f8c695426387a6098c39143d38b360f4c351874887a71d741fb80b5014e016c02c8015001207040838a6e84c71d741fb869d0b3602d4053805f00b6016413183d30382278c1f087970352332c1f18d4087c3161c7cf43d380b601642e9876b05fa161c4f18f9e84c70a5c02890090e9e28d427687610ec607de0f181ac838f1b64087859b0eba02d4053805b07ee071c3848b811a12048c6a481c105fa174a0e3c0310829043e08781c70b2a10520e3c7570eba071c3a08745088200c20e3c7710f89043e6d980b9016a11443ae805f00ba016c37c85af0dda15d42c186f71e6e1a7c70d83d30882171c5c08e011b5e3424627826307c21f3406f8189023e043c0e381f687a71bb437c86f71e6e1a8432b85831b6602e405a8451014e016c02c87330f5a1ba453780ff037e3e7c1e9814d078e19da37bc73b0ddb1d7437c86f70dda11041f580310f711bb637b875d0f5a100c37646f78df236cc05c80b508a21d5c3ae805f00b611040188b811a12313c08f86f68df31d143e5875d0df20fdc3b887bd0fbd1dc63ae877100611c2602f805b19ee37a41ef8dd88b9715ac2b481450b963cfa34ec05f00b6375c1f18cf48cef1c2479f87788cd7051416446358c6a0af22cdc6770d3a1d7439d85810cd6166a33bc7230eba1a7433b8c668fa71f4c21446778cee0fd420786e88cef10fc2c0859b0d42195c33b87570db21bfc5fb8b8e8cef16042cd86a10c6a10fc2c98569086e3cfc21581330cee17541678749057b0a5c15e4c678ee21d725c7c40f171d1ef680b86a10cae227c3de4bf78ad20a5c3a48f3f0dfe3f143a847cd8956335a34ecc670ed506ae06581ab0d3a014a3e2c75d17ee02e405a84510f8a1f343dc801500121bdc083841501fe32ea633c75d18ce00c264ec3571bed319e2c7877097ef1f7c22087c48ee31d5c220877097ab047c08e8b968abb16cc14b855c95432ecc2558bd494eb164c29a489388ee017c02e88928cef02e405b8532895f11c428686c30d8a1b1c33a86770bbe12ba3e6c73b0f720fac3e6487988723282395c09710f10b8621c82e0866b141c19a46b3886e1aca2dac43514e914062838aa089a310dc395447b8a3611ea1d6c577199d0eae1028bf685f316442804239875a16ec1d5423785f216d411b823909a10be632685dd0c7a39ac84f82f898a70a1c14280c0963710cc58d46538c3e0a5c329447d88fa0d1a626c58f0b9e09dc3d54c319cbe23aa616c5930a5a1742612c1011d4d0ce6025833897b71c640de4b9583762cea5c7c0fb1f412e161c5842881e703cc2164b7f967617442e9830506062d161358f7896770b7c16e80c096570b742e8826b1d492c6e223846895af14142878ad6963332745ed811f19e92c56020806e962702ac74f43b180f602041d84aeb80fa020421740f58ad215ac07a40cf819e0272000c0c900012ba6094811d16ed2b9e0dc8f1095cb0b444114a7d9af229f46c5447b88f6079c24d4acd81563fb255cc17902ea039475c4ab788821af2549c40f157108ee10d823a951f319c5c78e0316d129fe14b8a7e8b8317046b54a8980fa01fc1664a87984a358c1188d5a95032a046dc8c3104663592540ca81045e08d46164a81984e08c46ae4a7f85a20af253ec5c11b111cae0a1872a94e300847894a6f93c631bc5b681231899278e4f08b7f0252332a4f0c11d023e2e524e9c26f0455271e2bd8f44937f09cc0fd413b827605cc0c780f4900b10dc1e68143100a1aa42174805886e2014215838f0286393a09fc13f085522c645889e4937b145c1214907920e2e7c7f08d4c9377077c75149b394f20b4452440ef81de15ca4a1c9431bc524fe05580ad0a71241e49f8906931709d40fd495b9b3635c41028bda92af050c21749439bce17046e8493f841e080c5d9493d97ba1e966df82091b390c6e3d2831a920f363c7f08bc891d7012c08348b185a2275a074c43b1fdd039e07380e90ae5224e274859109890e8e1d18d8f041a2f2243cc43d1e1d201621b84288fff0a5c4e947ef8b4a374a3c3c08d02e91dfe02887868e570f34215471f898e1a422e1c50f1ea10e8e10582151765051e79f871907960e3a0a0c1470282042421d83e91cdd0e5613585d0847f0f041c141418282051c542823f072a0fbc2048804872b24f41fe8802847f0e5411f847315be0ff4436423f847e28221cac3ef081220b211fc58707fa20540f28ff482832a140a3877f02820fa4084843b08ca0e545938109087605143b48571052a1594359897f0b7a0e8c0bb80f71191) (ReplayFast.packedGroup 6 0x83410a8c28890730cc2e38b5a87470e8c49e436b95ca2092002c0051b5a2e5a15dc7f70e2a229215cc207041a2eb2130c2611a3e08345c442618426081c5c5401384c2004c5b78209191503c6078814a8027004c1058b64856f1ee415c84db056e1ee415c84db17390ae63dc82110426081c5d842b784162e620fdc0d700e1056619e80250c0502ce16887ee8163040446440af85761d8200fc43b0b79002e272800b0e4207ec3dd80af02b2002c0fd80b3003e0d1c0588bc082b31f74059801f069e1ea428485b10f9e02cc040801f00fa10c421683470f920f1c2dd83eb18420c741928faf0fa902c6040807b065e08e2057c00b0fba1eec390843f0b621f3c2bc870d0f920fac35e400b83f602cc00f800b069d006e1b18ca48027083410a8c84801707ec059801300f6007c00d800b00fe007403e84cb015e3ed435786db059a24cc1b581070ade0bf417d8171098a1b5c0f5849d090502be0588721015e02940e0807b00fa002c00d810702e21b5c04084f70572056439f8297056e1df43b88782857313dc05780a50382002c00d810700f601f40b886d70da61c9436e82970e6e1bf40d38c030572315236ec7270ef61ddc83286dc8da701ec03e81710b662cb45948b2f02a21c0a27bc7290f221b7c3c686530ee5056603d807d0016006c08381710dae1cfc152862f0c52183431e82b702b21bc43be87b10ca61f0215bc6d30e161c1c329870282b302040d38c0302b231ac17a84f7056e1e0a39fc07b00fa05c404087370dfa1cfc3b8c1a7180613dc63547258e4a02bc05281c100f601f4005801b020e05c436b88c881631644059801f00fe01f405882cd0ade3eb47e040b1816602c4040807f00fa212c16685350b9a15c4218476f846608c463a44838ee2120a390c1fb0166007c3b7834708860d3a387c51d1c551c3628287dc894b144465f435d89960d7469f41fb83f612943b746a197fe315a29ccc1b1a22054c63044a5894a14e415544a5802602bc05980a501621d0429c84cb0162029425245398db6004c05780b3014a02c42658741001601fc00e807d10960b6c5be856b0b520bec26281eb09b7083410a82131a95131603d800b00fe0074127870d03e1129614886a085d7054c60e41fb89b6132c26282eb0fa201fc03e84cb094a1b6c42582db059a0bec0fd856b0b521f6a252cf9505d71f4426d85390db61c3417582db09491c3603d807f0a36094a252c00b003a132c0f587d9126a1c82175c70d0a72136c05980b1015e01ec03f807d09960bac5be8ef703f615ac5c087db094a16a417e8d1504161c3c5aa8b8702a22e32386c53909b602c400e84cb0c2202c4057807f00fa3f64386859316f91f6603d807f0ecf2d4c3b38b4f045e2d523b3c23104662e7229cc76f09b602c400e84cb0a72163c3b38477210d1d9e73880b3016214ca29cc4db0fa229d43b381fb816202cc29c801d03f61f645c84a75816602c429a901a8fb312a425244c5814a004c05780b301621d0423b84c314ea131226dc7d109b51c362b58e62890701ec03e8171010231ec65184830e1a30123b8c08100f608e403f87708fa302940058e3e8ee331f46468c070ee2329226dc4db0fa22e3a252c0b1016614dc058801d03f602045db807f175e2efc25287d88fa32ef425484dd0fa12ef6058801d03f62ee25d7cbaf09f22efa26dc4db1782132c2c880b301623eb47f544db89b61e8e03f807d05961b6a26dc4cb178a353c3ee808100fe2f0c5eb84db09f22f7a26dcbc50996353c3ea85cd09b62ef43d14bc585560b6c36d4bc189ba1f525dec08100fa2ef42164b5396a62e6c11a8bc0977b007c0058435067e0e025c7c0b1003a18445da800b171d2e465f784a717692e3e10381f117452e0603f8bc501022f945f784f90fba406c3ec4b4d8a323cea5a2c02500460a8226fc5190931101626f8404963f0e2c22284288537034c04d40f9853603e41524ae982c210ba4dcc9b913552a0e40889c1905604043f149b9864a267a4aacb4d0ab2122249cc1e31c99246e4e081e1120123ee4dc81e111f5242e0f181df12a90a8e2ac82a28583314c16048f18a0e2a0a432c8d701fe228a40bc8170fd6040443248c58326063446248158a4614f23f7c5b31c611f7e3f78df28443088416647cd974e0d6c6c0433b801e0cea3e5c273000510160f184048937146c24d47c581aa06fa17cce7105f21c4a3dec3c516891ee63dc8bbd17551ee63dc8209040a359a3dccd55041e365a14cc29905491eb62dd8174819f16ec129403b8076033a3d2c91b03c623c23cbc5790af62052250c51909411de60aa814f18291dc611983931215178e2978533078a174a2a3c271045509762d885050ee21a2c27d825d0a8e178a3b8c6c70d3615142e247639676174a3aec75d180101b6008806c8ec3302462f815118dd1d7662c815118c51c76272871c8e93077c0f089c08e8b1d144bc81df12251d160f181e111dd1c7626e84d3163d1c36386871d0466300a3a0cfab0181171e1048c2a87a70f4c097812319dd0f4e2e38b76835706ac09783d28b8f04945e641ab975204945b9419d82fa048c0d54163833a058a136c19d023107462e38ae916cd038e0e8826d0c2101a607180688e77035c75b4733807a041a384c3bb06260d3a37cc26b1d9638ca1dcc3b908ad1bde21984470855))) (q (ReplayFast.packedGroup 6 0xa2436c80b900b6016400c8009002e0acc44980e90a3202741c782250a661e846218766800b005c004800500ba016405380b705122e420e8c2611a4e2e5c1028d2e800b017402c80b7014e0a4436c8fdf0e9a016c1418bb1056607040028db303a1070605a80a703822e3c0de4bb180ba016405b80a705223f5c15b4baf87c633925d0c05b00b208cc5b8812116c12e6602e8059041e080c5dd42a38cea18a4151861c972307ac15b4b8f8a3603a2255c4ab1ad92e2e2c885aa9703104401844ab895635da242c471099a12123c3c1b50f0d24960258924867b0b6c425833c96fb2fd464e8dfe96f309b40cd87aa89bf0cbc26f4b2996520a942aa855b201d23ee27786a18b4e159c24e43359ea60cd229cc90b11f5053e0a786a080fb01f479e414f8a7205540a78c1296b730d40648dbc96ab189411d477189ba33f2322c3551bf506260be81891a750976292825c864f17ec3228326881f103c3b84b538ae62d461e683cb004d2d3e6088cfe9697147471e431186220cbc1c7499d8a1e150c4ce854095a316bc2d98a6095770efc1c7423d80fe08f2161c4f309e20dbc71c40f1832e0b0c0784a8d951a2aec1918ad092070b6c163440983c2240a1fec3fd081220dc1f7882c88130fc42048a1e87fb20ac50483fd14251dbe603876f19192ad63b78c068a77382c29d8dc68f7b17443de85d285cf0b9c6e84a77851636f210bceaf042d271619290490a2526962b5856f09810f860f18b4b099e42421b3c3ed1cc20f841b348d98a1a21ea46ac50f0d6113263ea84c885eb04cc17a487b89ba21ea40cc81911aa27144d24819902629dc40c48d5881a2ad22cdc5752001043e334863d035239ec087845885eb166c17a486f846604ac36bc12516b90aee15d86d711b203ec4d648658a1a21ea40fc47b11a91fd63fa886501fa03ec4d547f590de1fd4080881e969b31c45ea8ccc965f34c429d8d4694e70a5c0f18a72957b141455e4a9388122a4a402c50d10b91c6e2c590788a17141438d423b8a1608ea2a5c4330a9506160108804828312040a04001830a00023d3c4390f4d2cb61e08ee2963f10cc58f407b80f63b4a539c50714e51c462838710891716bc2454b298af24102402c00d1009278609089e0963307b40f881cd019d2c0e06885f695cb034472a4111824a044256dcadb0de31bc41ad835317c12b6e6fd8df106c22f9a1d4c4390a320cbc1d44aad84e607fa53cc4710fde133473e851294eb1c3c0844585850616124d4c5710ad21a8c2118e58843b0dbc10e493d8b22406c7ec8e29179d24d61c28ef3070524ce2768fb491ef35142d28d388ccf064c333453d8a1e14f225fc4771fb23b3c25f48df8a4e12bc7f448d3887611b2433c0f718751dde2bc87768f8714442ee473f8afe1f0a243c51115590a9e2438f35054d090e0428e250485107e13e841e863715dc2bc8a96857f149c39f423186360afc54a886707f62b6a019c0330462303245cc0d9038122c65a28316854f0a5c15348a191d61272397d0730e5d22460f190730c3922362bc8f3883ab07544c548838aea3aca19ec2db067a1a8a430c861121921ee0f1881c90c3100c3fd481d8af61a6c2db86790c622072412c51503ca19d4314881d8546121a3fbc0ff12811fc61fa90168fdf0fac39447e18b5e41923eec14505d91f6e07d80ff11711c5e14b87168fb312e42cc444b8b26112c29585ce89430cbc250433d860a0c0c3de85d0846b012c818833c8067020c1188cd1046a339a015c02b006600d45d047d5862e0d1a3e8c00f1d011f3e0558f028f9300840128c65169a0cf2262c4c50f9203f4080881c8f9321ac07d89a88f83034404f47bf8b26174a3ddcecd0ba51ee60ba804302e51ec6024804502ed1ea6021809a8f4f157c38a448983c6122415447958f2a1e9c5c682051a511e9e107820317151e566908b890412347a3c8c03f00dd107e26e85110a4e338c7f243b588f2127215cc2b91b6e36341028bfc85730ae45df82131aad05ee0bd83b5083d1e3616d8a7a8a270c9428944899e6a12223c1c50d08091df628788de8eef03f479c440f8f7e1ddc204840f15b50206040805d04ea41623bdc081077a3dda3bbc7bf16061efc2018ae08e5b33cc3968c9a8ee31dc4441886f07d621ea3b9cb190ee6311c0968b788ee7049c0908b688ee31dc47d188668ee310043ca476190ae216c20088608e7f143426684710a7a3edc24247378a36127a394c3c9064a0f42393c51d02111c9613b8f7a8e43147421a83b2811b3e04732843701191c5628e85bc8e1b12042794707808238fa132c2650e0d1c2e135853283af075c1154707848a0a32077c0ed01dd1c0e02c80d701811bf61bc8b148c6f118420944b58c6e0af2258c4b50961023604681788c7f1e9c31f83988de337cc1ab8bf286d70dac41c46df916228fa119c127025a04bc61e4231846208cc1178c0e8463302c1188cd28dbb29e445e810113191b5e15d88708da71b4c36b889101fe223236bc0fb01fa23da369c8030fc204043fc413f886e04fa347ccf117a51a066588393180d12f61e1868f097a00941a7433f809a0cfa301c0c50d0107160e285e48b8f0f0c1a744f787de2a8a26dc4db1aea36741028bdc89b7136c1068207173d136e6a68213176513163f888d301fe2282241c483098a2d541058b50898b) (q (ReplayFast.packedGroup 6 0x17c1d683e92012132c43243ad80be0eb42ad8f38883703bc83443ad80be232211ac05f132a226c40981a50759005611e8255003207ac16d884b0f561e342098015185a042422782c083d708d40f543f9813208e211ac23d07f2095400c823d083608d402f85e10a262a9c42988c70a1a1c8e1e487768cfb26a43e945e18bc22ac211ac2db14ea1c9c2b2855f058e0b1435185d1000a06d40478e83046a072220dc23d083619f4289c5130bc308f45548aa3109e265c44f85e10fe108f612a801900a3111c0284005800a08f203ec00500f91c160028b7e8dff00145a946f5800a2d4219ec00506791bce00287bc8dd3001440f43b5800a0ed2370c0050ef51b6600287c88ccb0014382463b800a1c92160c005058111e600284788c1b00143b14605800a1d022cdc00518a516160028b3a8a8f00145ca44f7800a238a1e7c0051f7909ee0028738846f001478a4147800a3cc2081c0050c7503860028cae818300140604027800a009a00cc32d0636017c00c8a6b0a1a038453483cf0032038453581030afa095402f8a7514c60c94795898881c30064535810304aa26240a3883f14d6143418d805f1e9a03820a3c83f0afa10ec3328a63064a299c286861f0cb619e42428a6d089615f421d8665088e051a070c8b701fa3e74533401981c2006418d82370a1a09ec27b81a700be161213dc50d04f513de286805f10f6265211bc0e100320c6c02f8aa9118608dc27b85dc846f19647af8aa282bb343430f401981c2040c2be831b13de006421c871500be143435b865d0c1a151c0ae887b1025057602f81a301fa05747ce8993046e24ba2a3c05f0fce2304832889a803300644f740ef820203f440940198636017c28686b70cba279c19280ef154a006442840e1820615f412a854714ea166c286831b00be038402f84dd0c0a21ec4c389948c0b0fbc302459b8afa095453a831b00be2aa4545850f0d6e193433686910b35151e08182550afa10ec2a38665063603a428189e700be1adc32e832513d6006441346cf864a211a2a3c0e90a06151a365c50f1b8519f619b805d1be5199638a8140879f1adc32e88b7131204047af8a6684ab09541e789e88c2b001405e87048c0b09044788aaa8bf73edc29e45ad95e60e3a2cdc2831339151e02f8aa3109e41944cb42f385e6086413c8fbe8a27017c33244f78a0a2aba20cc51d1fdd0fbe192850d1e9619a4348845712d214f21e9c22b0a8e09bc2e843cf92de209c32989ea865b2a5c4c882f18a1a017c43d427b80be21ec44d41c183823fea12ac05f1486143443d898283df017c43241eb952e2a7428684051321040e3b8810313e9070e28e809704a9040e18d810300be070c80e83ef1325070e286869b0cf2070c7998882838714342cd83cf2039040e557877100be141455881030ea907065aa867c820713dc55840ef89ba23c2070c87b131d017e2d8897d0b622a6c2aa8aa50d26214202eca9d03862ac202dc4470b9d01662898e7d0e510146351856908661f4a018c32d0a79005e28c8e3c802b13cc804400981de0452002c6d903de00240028015020e0144018801700b6016453781c103721b3c070405180a2040c5c0874e802f00c400b8009020607ac0f8889300a209ec02e8059171e36cc367805f0f3e1bd45c084ef0382004a02fc103002e00240f881eb171e1b3c6d9827b00be01748278b8109de32b464484a919790a2626686e884f71b640f7c75107e21d5a0e0c00500b601643b9830114dd060e1e4888c826f0ac42f9411388ae14f421f85210b9d040e081803081c3017402c80e102262d941018b66822708141078c848207040c37f800503720ac47ee410385621dac36c814d00b6016400a800902061c8c3b983e920a21d42070c05d00b231cc5b1820918e9029e642902116cd00661f8878e800b3f7c0028ebd0032029a05bcb331925029e0538059016e2ea45cc8c95179902de05b8209192a1e7205bcd53014f1b6405b81ef00323aec053879d0412083c37040a7816e07bc00c8ebb00ba016c02c80a716ee02d630a8b74814f02dc0f780191d761e4c05b81ef016a00640e08ebb014e06f40af814d00be016413d820317962e1c1ef80e10306044c2fd8605026d09ee05b81ef00323aec3a6805905062e720e0c6d9016e016c02c86f304f63aec0e082031a5909ee0968127040a30fa112c12d024e31120e0c05b00b22faa00cc017003200240f8800503823f7a0f7c019000a1b647ef805b00b2005c11281ef10de2e82112cc950db2017402d8059025f1e541e9812f024a10640d541ef85e2070627782b2803300c464a80510e9a017c02d8059003207041418b771fe62f2a0e0c05900321ecc3a6401980321b647ef8015002e07040f7811f0efe1e746498eef05e22e3c15941ef80ba016c80941c180321d3414186d9024e04bc0968fdf00b6005c3ce8c45198a0bc40e082b280331b643a680b7014e016c02c82890d9609ec1e98019171a33140938d32803307bc3a686cb04f6029c05b8289016a016400b81bd003216b40b4879d044a1d9a3cec6d900ba1e740938d65040a36523cec05d00b6334c130c20519bd07be3a686cb04f6029c05b82890db2014402d80590012005c0f7879d03c22e7466981271ac9006605a80a7003206f205cc7671502049c01940199de23f7c36580a7016e) (ReplayFast.packedGroup 6 0x1ad23fcc5af207511fe0f081e30ff10026004847f022920f62d985b1107929ae2d78ab68a2f145c38d46ad8d5a1212190c481151a0c94190492f92fa219e2bb88668acb15943874095812a0cc45a5467f91ea25f21edc67f0d860f6a463c43915d62c7c06048678bba423c4634783889a2e12162c34707821822160c6e1125d052616d82c502921a8c16085d08ec311342958fd08bfb039447545e9804a3ff22cac59515261d8215ecea710ce0af2283c5fd157100660cc801889b307341e9440589b217a43c1850708091e0e2f485070b6229aa2f4c78312f90f5e19283d68117022c2f48fd490d316bc2ee432186422a621edcfe907b612b2427c85d10d20c7c42746cf8fe21b3a0aec0ff02b9212e240884a8d7b143c35e48158a1e2052144c50d05112a6e3a28d74952f415c2e748838e9a220a54ac27d0485061621b818490970c94190884a95170ac41814319968a0c62536c00f03f907ae0568b1303d5293e2d785b11619291e2d985b1148d1e062d985b1149d15761e4855c89d71b545218ba282b713ac0ad459786ea11922a6c1010a9a1e042cb4a6b95b2220a534c4eb1c91299e06b825694c710cc2154a5f87ee3a1252dc6170471296613e8d6494ab185c72b825280830104720846c94871b548058bb493270a0c4c949d594aa29241f58a50938b195c4d249bd81c633924d2c6690d22044a149c0450525265e2878ac885bb0b746164995959e2b1455f499384fa24aa406c945112a2544391880c931f349c66d812317552626721846c930f239446b83eb11c10b7e16f814a806300c422e4983899616a234ac5110d291d96282876492d33c2c2ea423f847e24d249ecc4d0a65233618f885c80bb233402e48df91be2c8a497c3bf0b9d24766258db48beb16cc2d88a5e83eb17d40fa85d091e3066c13685d2827f113c09f47a98f52230605688c09027048c61f43ad882a204a1b2c3f10e4500ce34083ad023e2d3a016c033023e1d9a015c02b184e00b45ac42eb86ca0bac5b746cf90921b3c42748e38a22143440448df94b6086c4b048db905a20ac4198829106229e441748d391a614947ff48d395ea2be2322c5af1c890d66322835911a637da322ce090c8a37ca469c3531bfd233e2928afa919b2334577831f06462b52466c32106462afa402c50f1009231e2bb903691830d3c1bf47b38a461eca1d7c3af08551c461e4871083af075c127424184822a523f3ccbd0fce2fe2450c0851379053e0a78b488f3337f4102879886cb2d34094812318a10d7e46088a106ca0d7c5f046818d023292461cb6304062d92460c8a11bee0d845fa48b79a7a2f8c0918cfa914337cc5f983631c110f0e1e185ce85d72f545c1414f829e0814175489b90a600520fcc1f91d220c1a3cdc79b1fee2ea41048d64816f226c10480b69137322408f8ce49127125c56d486f866e214a0acc49702b121965dc835b1b4506fe05580bb037d13e65d28bad09f22e6a42bc2771d390cd619a8ffa830f061c5be48539baa3a6c5ec453b8a763822420c4e91f6912a66ee8d9f095237ba41ac4410db11f966f28bd906c6374a1b3c31f06cd155e266847113890ee618f834306cd097e21b873e8303155c1eb40cd8a1e14f422e84570a860ee412f818101990d761ae82388837111c7e843fd8a0a19321d0c3a10b2a0ff21d0c3a1106a25f47588a1087431394282841a830b06141d0467180e2096c7e786708fb71f943ed884090a307f4007806e883716c43aa40ef81de106c44d47cf8f9e08da425c015153d04ee08b811901da04ea01ac0c50069199660b8664889310cc224455d8af6157218dc2db06351b662c486d88bb700742ed40f18ad603c2242c50d0909211e21b8f46830b008c0c2483f802a2aca40fc16b020912be2d88f92811313742574035806a02223bac4e912791b6626e88de8bb7003c36c407980f2176a315c5b30c5510063ba8401119920662b481ea9027103c6f540f18ae203c437b47f186460c8442b404f8126013a3f3c11f1a151f4e04781c88f9306e421d8ae701ca05d23dec5b30b622752332c44708963f4429686648527091c14947b38a4a2c823bcc5710ad6000c4d2475d871e10c2175c75d0ef20bac68947a181fe20e23cfc70920e911260d9844886bb004404c40f1888e03c42e9418786ba061c5f3479d8afe146470f47938b6616c448e478d8b8e3bfc2e743978a1e2af2187c4771fb20c3c1cb46e99d7222820adcbcf0b763924236815b08d112fe28d86e882b7056c25f477f8866112622484688ef702b449a47778156026a3bac8db119d1dae7dd803b07091d8e080888c8eaf10cc2de474d8b661d3216ac0a905a9145e7a486c2898711440cc842e898333cc0918bd888fb130c26083c108f9090e28b82428ea310cc3ba42c1878a0b023a7c52d0a56030235fc5af0d7d1d362d88a588e8306e446947398b76095a394c5d503220b92393c0ad017a06f2392c0471ed11bce0da81af000a05141654615836a06bc17e8a7b185a03020d5c1ab0c2a34940938cc08c2b06ac5c445e19e1a0c12289c2ff0de513262388890875b2fc45f0432d986a377c1c98dd286371b6c2c2425585623d0211ec2b1061108d65a287d483d715b42b884c8803302ec30a4015865a095400c82db03d61eac21f831b047a00544f783ad103208d21d6c50d0836))))) (q (q (q (ReplayFast.packedGroup 6 0x7d42b8856d087a06d40d78fa5082a103c02781db0f361bfc74b842714b5013e02785d10e9e1662027c5850ec22ab201ac009079a10f47d2803505ba1d840278611001e024c0a483070206023c2c24149836a06bc3024103820e0d22049c04f006a1d8416e843d001214742dc83e514ea3e942b48ec90a2601ec081806782160722027c0350ec20b7421e80090a3a16e41f28a751f4a429c0f6856903ea15c42b681db0dfe024c033804f01b63b24289810b0205019e33880e51d2e019c03e40db856e241c27688be806b10f4004851d0b720f9453a8fa5214e07b42b481f5079a15c42b6814d15920c5c22781db022a1bfc04980db1cce16d474b87b902ee0c6c382860d0a2603dc2e88421056e14842d2879b04c2209429c803515fe1cbc4d740358996218413e876701722a1c67c80351845042e08580db884e08e2004d0a70a3a16e400480ab000607b406d400383fe164c00140db8b720e2c28e80090156089c733808f036a10f4575813f0f06429c06d870304720e3421281490e2624f43d582fb1c72353c499821d1135052611c8387039203dc28e8503214e052417d84db099613c427a8fd10a4212dc1bf83e903a9048e66a8b9f0246348a0eac1d5066a184c202858711050cd619a874d0eaa237c6ac4335880a0cd42fa892e83ab1e043a281d5080a0cd458541d5960e15d44d841498f7e0e7206dc0091cce050c0da808f03921ccc06d40098b720e2c21e8aeb027e1e0c1f2851d214e16140608c2d09b23134738858f0a4209d43858705060e00240a4859b0e56075443a84cb0ac921d60ea85a50f3515961f4872b04c220942b285398a720784430482595ba21d42018afc8e5710f4360861714b610940bb459b8b8e2d1447f45658aca25f45138861104a1a4434c4565887a0cd41c3842f02c208e226cc43d15d6052421e8783027e2bac2c280c1185a429c278871d0a3a0ac454d439d8baa1c2c545438b873a29d20a4d0a7087a07b404b851d0e5638bc2b28ff9071604fc0a4859b09b2094a0eac2b703aa1a7e34f896117fa083c6c64961842a08445d6469f9b9e2f441098d688bc3178418444a99b321a7c254495784723b9c74c493b8afa29d2494c5b50205070613e81e109ba07022b0c4ef0ac1246e0bb82191e4d1bd637a8957004d113e05e844f127922fe2d282310f3521262c885a681df03bc42488bf01f6264246ac2b1151918f61f68d048c4f148c2ffc3a114750bd621e873e857b15ec2d9850f11aa394c2db863303420af2179c2f501ee3a9c31386290c6618f417985fe85eb10f404b8f6702ee068417a40558a220152480c57916510af631882bc830319740c044af8af616c425785591191141e28381ec918f1b8c20287f4892f125c19b47b793c222ca130c2610f351c6e4cf81df12750246223851d0872158c2af842b00b6174c0cb8277118e02443db8b1b01b2094a35dc4410d761c6a2bbc411047e21e20c7c577031d00b6016876e90cb21946d5475b952624023a4c1b50181184e309874912c1184e0f1891a8aeb15d4309875a8d33144434c49278b561644279410f81fe100c087866f8c52195c152855b211118862bd8f8e847709f411d448783c6121c3108e6b0cde0e642ac861c8477077c11d8eed13751f3617c80148cc70a0c331477d8f9a3612331c27d124d07a61fd866283cf07a40f38026880310044c346c992ee25cc4ba89291021176636485d917da082c5da45d9842a1762364cdc5179608346c846ad97d20f745bd46099b4a0f7467045179ade2f641028d9881a3034482640e582f205d4072873288b313a424d43e79282077c4d343e5888e18221a2c6ad1fd10c9e1e483ed0ef901560ef862a806f0f242c4844107d61c6c28b83e70d861b1436486570cc219b47af83e508b200dc02a8345064d24a61f5844107921c6c1f386c30d92195c33689291f3929be2738542948707743154235846a0d1a4f0c10114251ff62bd90188f17045c08c800d015238fa36ac27d05061ff2130c2610daa1e2c1018a4307be2dd23c5cba307be2dca36ac6d5041e08243c546d78322064c3d543ab825a0eac0938c40846729bc11986d713c204ac5b846d784661b5c5b0478d8f1a33b2205c40b1b111e360928d30862f0c5c3c64261959e0f7c669826116ed04be097879a94c7118434e8a62956f2adc3ea4a91991e2f1c08f8ce88bdf01c403780ab0bdd212e05f8eca907f005441f884b152122e645c80bb1d751f9e00987e715de04840968b7704162dd2577c0b71776082c5e647e78fce04840968b8295b3038c7ed824e94cf185c53380708c6b18d40384ad584d239c2567ca431ac12b2655685991ce100ce01989e6958b31b45c9811f199101b61a6834b015a01b242ac85511160d0c43e4abd9c66325a55cc2bb0a4e131255bc3c108d12ace0758ec50f592ac65978d44927b24f43894aaf887e1af24c5c9bf131639c2546ca8d06092aae21a8418955314143b14aa78afa1c3a3cfcefd0e120d2c18a842887530fb43b142f785ee0ea428c832f0f3e38f2552c51109a6149c7c286989547110454e4a9f8af215ec4c84a9d88ae3d6c7f44a998a4e2c920c7c5790af6269a004c18f00112a4e4a2810111292a3676a8302924316bc2d9892091e7078c0f088f291eb078c47a4a5f9ebe39dc52f46b58882162c2d7903b1e3a) (q (ReplayFast.packedGroup 6 0xfdc18b44898e8212c424284a101fe20b4244882e896312145c58a0f01fe20ca242c47f0909128671c89810f422852244c44107d62a72242cb8b1c72225c4c0897b0e82149c364447f850220441408101105511de277839913d111664bc83eb1cf2227a227c1df1295111e05a882c87570a0c4214225844a2fac5e64225844a02da05ac0a70756111c09080b4889733bc08f8bcc814f029c81188c2889331645af820918b9111e1d58bea883709ac56a441784fa248a1fed00317b10f962778d4e80b311c402c43bf8f1a34cc677811d19250eee1dd83bf1a52084469743bf840e080c69a43bb9a42347c1058d26876f401c32d43b381fe24020aeca0b105e057450b439987e62a8a19acc3718720d845ab42e38b220b8a197c5b107f90b963fd8439083106060f182a90912060431742df8cea078c4aa406797e6340c08f80668583145431542af88761cfa13ac4ef05c2128476c827484f7159c26f42778ac6206213ac4430aed09c67908ad884b31bf452d40ed81da045a10bc47708b107ce030879882b316544ca404d809a05620d9c9ef036606f61d089f48367209c02f81b3214e229c07d8aab121206de2bd87c303be37d20d9c9f7104e27ac4f3850f0fc227a20c8c11f1a0d06362a284e283173b2408c41618a920c1c0c9874e829714344cb40f18af6144435b40a384b62c541d9409184fa077c10b8398806b26143ff8034810322442a888d880d71a4c2aa906480cf326c2d28cb480b70a0c537405781fe282a01aca4d14161a4c41d4017802e00d41d0805b00ae1fd41578c9a80b7041401ac6650069015e01a8751002e106c2088c17089614b402b80c100b62c6c2c9806701aa03c42be87d5055615f46a78841097212c400a83cb10a64214483405b81b22c6a02bc6d70efd00d658d8c17088e10cc02b805b036e057c37b842d0ad200d4160806680b7041402bc05b00d6111c2e98569086610a438481b3088e10cc2ea85d30ad210a41df809104b2005c37b818d0742020407587ab02c20abc6f18cf31b32015c5ad84531baa062c1db83e30f8e028a035c05b088e174c2b485d5086610a41df80ab0a65016e223805b015a06dc49e8017055e0e840a5405b8322005c60b844700b618ec13b83bf17b60b9202dc19100d606cc00b84470866016c2b484290dee3db40f980bf037a05841388fbf049e17a41c74271888e005c389808e83e7111c02d85690dee005c60b81f3018106ce00b8c170366212c13d41b381b2111c21985d30baa15a41358429077e0242035c017088e10cc03580d90e7e3c1c4b4406b802e111c219806b085a10a40c685690f7600d402d81450e4e14ca035c44700d6005c02d85690dee07cc0d980d50f3a3dc41c7416182c21f3a0f9c0bf0e4e051439441b3802e111c0358713055e10cc23285d500b615a437b83a10e1215fc20b814b028a107439480bf04e60c441c084950a2d052e3fa8c9a80d70efc035853281e71f6c44c4091982e111c03e863b20ee1bda035c4330e7e0efc0558035088e31342b3827504ee34dc290838708661e7432a84650c96005c1d08a3703420abc035849d0be2241a035c3a10bea190c0ee85ff08ea13ec344868d0d1639ac320806b131a3a8c520406b9d823d544a24017982e111c2198051012201ac58d81b90366151c19a81bb01e603043d585d30baa0e1c13582710ad21bdc680869d004200340118099071e119420b814b065e005a0a5c3e9150a07cc463876f0f262034202895f0e622572035cb1b0ec202f405680bf0122111c0288433037203cc1df83bb15e60b0423285d50ad2298c17e82ff004200344df82df00d6052a16fc14b06f611fa0a5ca71120d0246223805108661cfc22783e505be02442148449017a0efc0a58b1b0baa00840068ae505fe274c7b7824e88ff379425484e5146d11261f284490123014421980910e291126219844700a2113c16f8429071e008c224814a85bf15a41e682df0ba5113e22384330dee10b454b83cb1c462aea213c5250d750f0e1e083c2884338e417e87aa81670a0c05943db864a11c4266848500b219d41ed440989d221220cdceeb03360c1a201c10112010fbe07784c50686205a1d8c65b0cbe1a2c3188820873b0fb46eb43959c6a224a1c6c5c11ae50e2e204896303be270a081c47f02050cd60dd81b305ba112c060413b9d5a259409d4317941e2a8c50442d788ba39dc30f42cb8af215ec4b942b387d615e4535428181fa03ec4b9423d833e1f7201dc03b01c9089e12d80e4843b087c16b82ca8387100c1f74097887a025c48d81c283eb28e42918a3c83b710e47f741d595422f7a0d6c5af11b105263c88a66827f06443e2410b8a1a078c43d85550359024e075826d12ca10aa047c08f080a024a081c80903be206a049c66305160acc6de408f8516264c0f68613055a357a03dc81d0cfd019e01a8146809f0e844c94035888e016c13b85d2801310f485380091fde107471683b10f0604fc01a81b50372030416e84f10e3a10542078b46806b002421e87351c5a1e0c01a83071d060c6a01ac43d07623fe4741828d0b0a0e52004d0a7087a16e428e83e5001229d42b4856d0ae207d40f680351d923b447c38513009e076c37f87b902160a02027c5690a26099c03d8067125100d601a823d006a147485380090b720f9453a81ed0ad2) (ReplayFast.packedGroup 6 0x53c4554225808e04bc1ac818b04490d66023812f105a0e447568eeb06b10e460238225025f08040fe8f2103fe3f6c138800f004202ac41681171c7e02e4487404786f2030c30b812f008e08040fe8f2103fe3f6c00780ab01363ba404c412f89de169c2b384df0ed6126c3bd904c808f185c06180470d2e07b47b781171556034420640478c2e0de40618047025e08960618037020a20b405ac233060202d2097c6170afa045c08c800d004602a405e8099069e14741d2837e808f030c1c88617018608945818047053604bc4164225806e185c1bc80c3044a107c18084470f35107e112840d846620b21c8c1170336003414d42258d721ea2064c81103c62172045cc07045a0e4420c8b19005208945b38b5d0192022a112c603044a02dc093901e87ff029c10081fd03fe09c4774800f0eed074e10081d3155a0b1a140ca83050222a407f889686b30d643ca43f3877e080c1d4cc6118fe049461f439d8d0208e44144379905a030c1bc839992ea03ec455437993d6030c1bc8399020a018c5b6840d142d0e664f581fb00e23f3c3c8878b015603540ff83bf190e080c50b840d18fd0de61bc8385886618d21bcc9eb00c6030c0828b6d080e28221b6c24f0a3d0d663cd812b014d02d605a879a843307b4119882702062e9c6bd83611b09030e06183590432030c2768a1a86b3169c2c88a1a868b078c22742198e8220b44f583450b7619c40318a17081a2fca061c4a3018627ac10c835904be13ca1acc2a7162a01b41ac42a78d4a3a2c1af4219818627ac4ba882d00c6135c48783790387077c154862d0c321a1a061c9750186070c27781f7921e286420f848703ee288410c8295052e240c4e841c392ea030c804857b1442243c2d78aa48223134c06eccbd18a2049463840c3806e0a9c30b81c32012030c51080cf01ba0c041a440dd8946185c13883071db214bc26985271b6e36341018dce819f0bf417d817902e23a8406740c3a0121e2c251861704e205343608e431e1202b4061893f0e820b5451090310e660d3c06e8da709a62ac429d85270222343a153c36d038713bc265897503860a9c416837981fe2822153c52712ea15f450c84710a1a078c26382a70e821a444e88a750a7a27ea0e1c97506f215f450c8a21105a078c553801f02ba27ec0e18a0886f325d428e8a1913f6312450e861d0a4617ea1b6c4a320120d142dd813b0a5e288426985271a1e2ff4708812710590d162be841c864f17a419f8384862f185c76f8256857f254c294894e851336c46e682030412362c76c8bfa81130cfc1bf4037806e0ea471d8e3912ea2604044897909de25bc1448fe90d8a198431e8972851300dc4ba8e3913020ea44b7839912ee0d0c5c584330f3e204431a809300c61ab2044c037051225dc3a08e3913020ea429383170b5616045c586d9011210fc2e2854b059e041455e8302851300dc71c89810752149c4ba85ab0b0202241c441f59ede3ae201bc1f50752149c1f98e3b099616ac5c58e39057e0d44277837906da0a2424483271fd21b1c2ef8699122600dc242852f0a7e366410481d4864f10fc2208a230866165a15fc1f507e60c741d482bf064e12041a2843f08ca10e419b43278b560c5c1d483f317163a2c15f8e39036607d471d84cb0dfa1d0429385af020a0c9c3d38c99121e077c25643279cbe045c3b9882d10520c9c41542bf896212045c583f31d1607d41d48e3b057e38e41ce81b2857f2e2c745831d07520c5c71d857d13d620b450b82bf1432124c20e88ab034a0e7450b8a0907fe411a1cec343073a11da0face3b1c722884264848109de06cc23f83a91c72288471d84ef090206cc1a18b8b03e9132671c8a3309130ea418b84c887e70ea471c83f31442122451984710c3a19ec32e8a150c3e20e2244ce3907e628841d48b8b1c76120427781b3068607d423fc3ed142907d66eb8f7503ea37b21f9c57b075238ec71c8489090213bc0d984cd07e60e6423f44cd9c76122427783a90a4e0c5c26585ab1c72282424081b3099a27ec18f8dd2899b159c28c849f03ba12b4555890e895b1c7c34c44899c7615f471b83a9051212b41a885270af60c5c71d84cb0b561334154862d0bbe1a642448912899b0ea414483510af616ac3a28489806e1222256c57b0a1a1222144ca1903c60a22244c3a90a4e38ec26585ab0b02133201bc5270a1a143c4ff87a7141a00dc511447f8752149c71d84cb0b56160426685030a2216747fc843912210fce2d5831707520e6423f84890686149c2bd8e3b099616042b3873703ba12b41f984cd0a0a2842266c5af0d7e193437644ad8cb6197c34186311f9a12b2244c5af144628341f68183064e14444ff87a7122511fe1a8847e87e70fb473f43a997160ea451283f31c762e2c24484ef13e10fce5c58a1b07e63782244c489062e38ec2658b8b1c7228e451681e30b5e143443344b1924e38ea1d4cb8b0752143c2888a01171616ac3d3891487531d042448e3b171638e425884ef141e28e450d85af079222bc1d489f089632e2c71c8a390b5e122418b8e3b099612c40f1886689632e2c51644a184fa22821ebc325109a0f5a244cb8b12f512165568fdb060511fe5c5870d1c750c5e18b848508fe040407f87e288ff0c5c23f88a888ef282c41a847714190c5e2508b8b0e8212245048a0b1056))) (q (ReplayFast.packedGroup 6 0x444049819d0209024e0888617008e024c004881112ee0fdc0af81930392066405741c9812604440af81930c2e011c004881112ee0fdc0e4900904b21094057c0af112d072616a8451086a1c1c1de89568327064c3e2415f8222185c049843d02ee05e421280d50e0e08e2088c047006e024c1368009102225dc1fb8aab022208cc17e8301086a3fbc4be851903da01f405a844b01c62a440af81c91dc223bc1e283bd045e310c27c41c985fa1e8c30a8ac882bf06fc33381ff201212e473841118222429c0824111801225dc049826d0221024e0238009102225dc1fb8435012607240af90a7039a0446555800911de2aac0f68047001220441fb8111155600dc004881106023a3c3cd80e30171073601b8aab00122044119807d0602112c13e88ee82bf072401b8435008e024c004881112ee0fdc555810504663fbc17e81bf1ca2108428c853503da01f40af86d303c21b8a0e4c435008e0024408897707ee2aac0e481051fde07344be85190cfa01f436986e309160aea0e6caab086a011c004881107ee3fbc3a385030a3201f436986e303c2137403d41c9806e185c21a8047001220444bb83f7155615f453a90a70ce225f40ce81ed05c6072418084211c8214bc007822903fa2a0447e8288833b10f407241118e8a06aa06eccbb1a1204746a4407f850232d2004caab008e002421c808b009a01fc06e8111088621e417081bb0e8a06743848eff00220ca41fc419d820a062a088c0090222037403f804d008e10e4045810503371d140c5c28118f1044606e80090872391c232846d07823bec0dd845506b903763a0800881173bac136846680ff1e74004404d8f3a07b2004caab009a002404581ec801301341718aab00fe002408880470e8a03740c5415f98fe29f415d40dd81ea0a0406e882e822314642778f4e809b2aac03f800904620134088815f02da062e1408c7e82db077c3698c93041e080c5b688511911057e204815d8e8a053e63f8d6504fa1b4a088c00900fe2aac026803704620c040fd81110996053c2748ec9023208cc471810318fe2cd440e86e2829f00245558037046201fc02681fb1fb6062c05a88271da20d343be886503be08143698b6c822300dc0fd83010b4e1644088818b046504460fd82a7104d013601b8e8903da29c43c88409022e0d2c02683010466209c1ca82a6809b3a240f6840906963c843c88a71022e04bc0268110825f176400987e707dd03b64b280ed0ae504461188adb01f7209c07780b716d9029e14080a681eb0fc41fb8a0a80ff2aac853843d008e04ec2be8a75001203ec088807f0ff6208c16080f480ff00dc8538047001210f42be8a75027603ec08881ed01fe282c1fb807f06022964486411183be078c3fb810281f707b42be812f18fe31e461f823107ba32041e0804b062a0c4c458858f0985012e1e08eff09da1aba004c0fb020a40c421e8fef1f4a0024475804b073e008437a4009820a057c0d7843d0afa011c07b8a75214e2a9c097814f022200241d785690b4e13b406e815c81f70414853857d01f62a9c21e80e5008e03dc53a812f150a3ab40d5862b1045053e082843d214e15f453a80f7008e053c20c812e81cb041430b8e4301c9053e2be80fb1b0904be0ef81e312161e94131894082230414853857d01f610f411884190e8a361207dc1051d721c3c53840f58476221a000cd7d006e3ab466c814d05de2ea4017819d1a4a0bf4180816902be35e43cd8d65184e346407180011ab903761fb88310e5e20ca06bc43b027606e457386170465030e67781dd040626f41274095849a05b203fc0f713c6185c0e4407d83da1d1463f4047818601f40238a1d08e622441cc882c808f011c2c885a709d2286203ec0c3020a01f402385910b4e13b44f5881100c613a44d889a305b20c8c5b68b15194d01f6061889d00fa2042023c04712e901f607e89a2808f030c023882d14362864455847101f62242023c37909de169c2b3807d0936011c08c8ec90335011e1bc84ef0b4e159c03e8a350a5e00dc24d882d11f60ccc0618105008e01fc1808e41016a1a7c10080b9057e253203fc37909de01f451a852f105a030c47d8333020a08cc71f80ab01ae07fc1dd853b025604941d480dd0422311203ec0c306f204142778a3500fa077403f8a71022e20b404a8ed9149e03d444e89a311f2266c2bc8a9481eb15ec07a88dd15862a544a640f5915603ec0884095806e01fc4168a71022e3c840618379020a13bc03e8047012a0c041194095820a004c24187e70da61fac042885880ff20b401b8f2101860de408284ef00fe0c047758ed90fcd01fe1bc84ef0b4e159c28d84990ad2030c0828a3500fe08cc075811904da02f4188843080ff146c2b3878b14aa395c03f8307097e3a8407a407d86f201f4045c4ef04f6169a03ec0c3029e1a5c0f68f6f0a3a045c03e882d046600fc3c48a5480fb00dc0a78f6f022e07b428e837901861a5c2f48047025e0d441808ed904a607340f88331012a230472881bf050201f40458448829f011c0618037044a25d4082814f0602243c0fb8b05098a2ad4243414f81860414112814f12ea0d143c580c303ee21dc26283a8844b00dc0a7878b008e030c28e882d04ae0c0478488ab12ea03ec1d481e31431053e01b8047025e030c112851d04ae0c041c880eb1d5a) (q (ReplayFast.packedGroup 6 0x185c49f80b701a2033c0238025013603d403f40cf815202ac2a480cf02120bb2068c7331ede13bc29d40b7804a0b5404980b7020a134439940b7815607fc0238025013603d416a893f0126035405780b701730dcc29d40b7808e009404d80f501261e2c02583bf040636aa057c78b00de3f3c038879103f629943d7800f05aa0efc06e81fd0096080c5d7860881131c1c044409b813640243cb804701261e2c0128009015e382468383dd07be38346ff803305aa3dc2057c4d3110221ac42f888b07d6143c53540a389a61374442409b8136009400484ef11b5026e049802500de1e44118800f03fa36ac0fd8d850406371a049c0250012011c04d84cb015e13bc05b80b9141620bc07f89ed014640c419c8092817300dc0238009004a026c26585a1015e13bc05b8231017227c449b88328173002424080470172209c1a180988173011c0128231001224dc4f389e90366271430f40b7846220444b980b712de0ee44b840b7926e2662057c0af12e625e405780470012009404d84cb00b225c453c897a815f011c00480250136132c05b80b901a2143405740d1806e011c01280090136132c02c80b70172236c23885a10c3a19cc33a8e1b071227e4023802501ea269450a40b98012009446d8a0d008e009430f86570cd2196c2ef80370012026c265805908b2110432980f50b4202e452e8113148902e60238025006e002404d84cb00b21164220843f0b421a8c51940b7806e011c00480250136132c02c85a1016e2bb444284590ca610fc2208a570d462c8205bc009004a236c02380090136132c507850d03c60f2407f83d7140102be822867b0cba187c46d405992ee282c02c80f511b501660a580590c3e196c33c80af16222b2c0f183251c0902be8228a2280b321fc42d80591101029e01b8233060202da04dc0470012009404d80a7015e0c9c0bd40af84620cdc1af89ef09ba37e4120883f106a0c82053cfdb0b3201f41c182310a75026e057809b00fa0e0a04dc047015e026c06880b920120adc05382b71d120e0c11f85c701ae0fac29d40d19da224d205cc09b015e0094023803712ee282c4178653014e00d40e981090172041405a409b8a36169c7f7856709363c8405780b901361264195831d201200940238383047e24d42e380ad01a220bc06b83eb1c1d035e435887111a6134c2208e1281a300dc40881dd0b4e15ac80480250012011c17d8265058e208c751862f0cba034406b83eb105d035e1cb862a81a3381c3c78a0b088221c205cc119017a24d204dc09b086e0412057c5a70ace00241538827015e3c84053851b0932397c4758117013502be01b8009054e209c3508e5f18ca23ac08b81fd0169029e7908a71022e3ae404dc03704660c043f3409388120d2c56d407d8126164425d85a68097102c66c83e31b0500ce0258efa804b1d040128eeb04da11aa012c281008e00240128033081216442d384cb0116041403e89ef03de25ba03ec025008e0fec051807d0c2e18d43c881fb0e71022e19b8105104e0a0441583ed194e1fc44664033820a0094004804701161ebc723834d1d160d2c0568011013600cc40889c1073900ce08280330502028a045c105004a011c04584c5106627c41fd80a30c2e18d43c881fb0b7631e44bd825702d9028e03183fb16d9026641483671055022e01b8105004a0024023808b0c2e026456d882701de08cc18080d107fe1f0204cc617020a31942fb81fd01a6098424b812e811700dc08280250012011c0458b1518ca07f404c8827054e0d0c24b84eb060210cc2364099806e2c540048233016a0c0424b87e6811700dc082802501160264219863508da2b6c05a830101c609c40168908813300dc08280470f223c8456d8233060227a41f880fa81170094413838515b50096219802480270a040094025804a11b2044cedf11f5013615c8fdb0d3d01065b2820716c50096221803706020094277873f0082013405180931d120ada026c02509de06ec373404180823b6447d4025837606e42218009004a02247f781fd001e026c138851e804b00dc023844301160c040538025013201340dc8ed90082185c408804701160024232818b03c6032437186a90d01022601b804701160c04053808904c1009601280110bd207f47208260814f00dc04c81b90602110c04980a3002217a472080a6813306e401b8301008e022c22189890d721f4434b81fd01460982026c08b0886013404980990147012c2324099806e00442f48e410169024e0ff80bf0ced01360dd81b9006e0c04023808b088600240268617209a026c5368260809b110c01b804d04e206e418081a1008e022c0048089049e09840498e41001e02642c7805107a502664bc897112f625cc1ed8980811300242f48ed90111024e1388009008e098456980610316078c3718c0713fe28345168a2f07e2187c1ec852307260ec2026c1b9008e022c0f6819a8013011c01b800910222aac0498439009a022c05780d701320104051863508860b8400b830112ae14bc3848745029e31e40908ab919b9028e21c82750a32028a04cc0930f3a02bc01b80091022011c0498439011608cc0dd83011556013405a80e301ae044422181fd11de003c04c80b882231d140f4896e815f024c21c8989020a024c21c808b155601340048811037206ac3ce87448127) (ReplayFast.packedGroup 6 0x11841a88d4f11b636641b785310b1e1b6c2898b790afa241c7b78eb9060600dc2e68209012a039a06dc01d0f560bf46a780010a6231340ff8f730059007600e87130f5614ac17e831b1a9e24cc42080d5096e21bc00a402da11636f200ec2dd0b1e00040778611003a174417c82fd1a9e24cc25d85310f9a0cec429401d85ba03bc308801d0b1e144c2be800302c6000474687d708c210fc1f486d7034214ac3ec85cd097a1d3c0b0823701aa1f44127859d019a1ef41c0831d01b600b43cb8fa8805b093c016888f059641f2077c0010dae163c07a8e710db61d3c289816101aa03bc2d28105002503d617e80ef926618dc00040ed83222fd204ac14d120e07b47b7822d012a3ae48458bc9185e00dc2f640e7820a2da40ea84c481c707b448340dd9ce20bf41f240898602022206dc97714161ffc3f6907a81b316342ae40d7836625ba05bc1e5016d034626788f4819f23242ad888c819b163c83540c38a222412021c0430199001e021800680eb143c2bd8074817b23640f188e68173077c25040b78a2a207205ac5a510a502be203817e814f018c270836905be191a04dc64d08b61a440d0854104f21bea04cc4d30d31025e07f866e812714440d38872811b0e8441b408b8b523ed42b38de501160c247ed82871b3202343c58e571c7e126c01e82070146348c66a811d18ed02367da8de501160c247ed8d99041a2f62045cfb5011612141d18de501163ed46a7852f090a366404684a7041a2f7a046cfb51a9e28e4000828701160234124857d0b7a024c7da8d4f0a5e0bfc2be881f192e107426240938afa1074772408d9f6a121426d408b811637940008fb51a9e15f406a8377090a3b64721807100ca0dc4046828505fe024c387852f0952025c370832d1401025e2978d991bce081c1c68a38812736647288537095213141038c76811b035471f8ed906060c5c127813f0b763a8474b408b8c2e3ed424284db048e0e8a044c089002e164c2428305060603642c7855f0ad2023439f85bd051a3b44135808b074228dc0498e89092a0d3c25440938a32025c1c78ae90125025e5148a1f106e0fdc0088e3f082a256a045c1a10115024e51b85191b320d3c1c784ab09521c6c249832c811b005c0d0858f086e022e1d08a29143e1fd45098f5f07d63f8a044c0170b26163c2af856b011219ac20e850309e2022c2028a2d09aa0eb2045ca37146225fc1f089d68113005c2c7808b145228c44bf8a1f03c60222045c0170b2610145118a19145a25e445683f509aa1534506408992fe284c04480ff106d02260e382a880ff0e8451b407d8b66236203bc8e90a4a23b203ac62b0c42316c34882110a8101ce07b809680cf15e42db40599f223d52025c3a70f5a17f40bc40438742010c3b6857d00ee1d5a023c4130001010e3b680430dde010c2be804700ee1074368404790221b9403a807302023cbc30586591ebe1baa021c57d0ea601dc20e875f0e0201d403981a501fa055c30586591ebe1d6201bcc9119d6047c5e440338af640ca015c91d1589009e01384f7044100962db88c90c620a5c15481df123d00263b28ad705ea190a000c03305c600ac2f780330b22169c01584b309760004004802505c6102419b82310afa2b6c41380ed00cd00ae0198009004a0b8c118802b0f2200dc1498e0e806f00dc01982e300561e440048025008e08c4204804b0116383c1808042809700cc204802b1ede045c17187910002009411880a717e5010e00083488057000401982e3008600ac532834900660b8c01581fb00020094118840902ba00cc1718591005601c4055806f001a003c53281fb00860004012857d0292093c18385bb011a08ac37d82d503d610aa015c009005625940758117023209b401180bd0eb900ae01b8025008e00cc06d82fb06020b8c11880430812002419b802b00020bbc05a8219104e022c1168d031a860cd40a681890bf1010e00080330b22169c265800905c6102419b8047006e185c0218117016a0162021c0250066185c06d80090afa003414d8f6908390006012803305c608c42048009020a3f3c0fa800102d205bc65980431fde00847b481f90f350006019840905c63f3c02385910b4e132c00483370002012c02cc8270de20262000c033081207d41718025046204147e78009066e16442d3857d01c601f42598adb01ce27bc000810711e6003c12782850c21012e01b8033081207d41718fcf1d5a009411880db060207cc5f94033812600cc082843701c900ce0238025013603d403f8037012600cc80486fd0c2e00242be804b00b20bf41808ed901aa06bc7388005083a093c53288fb0a3d016630b83488097024c019861708420d22019c0370126185c01983011e120d2402380250126026c07a80331e1201fa019c047004a026c07a80930f1602dc3608e3f1dbe003c0fe804b0066064c14083f3191100ce01b804700120094049809b01ea02bc05b80891c7e012c008803306fa132c02c85a1087e063c0078edf0d82185c2be8349083a211c21b81a11dc2140c0bb80bf0846075c1118a8112423ea2025c093016e38fc0088047004a026c07a80af0172011c004802501261e2c04d80f5015e02dc71f800f03fa3b7c20580890c2e0df402584cb00b211041c580c307c637ea05cc5c7017102de01b8047004a024c04d80f5015e)))) (q (q (ReplayFast.packedGroup 6 0x5c49d422389021b3a0e8c50b1ed63d62020c1d105d60104094811d16e6081c5ba40418082084c40940d98b1e03642d64221852e061202dc3a100b5035e1d080d6843b0e8451840ef874203ba03bc3a100ed08661d086a6804b0e84012421787421d6a104c3a10f6d080e1d0871a83f30e844ea41f78742233a0f9c3a115a107be1d087f483d70e8436e41e9874226ca0f2c3a1164d07861d08ae083af0e8450f41d5874229420e9c3a1136907361d08a4083930e8455f41c7874228120dfc3a1133d06f61d088ca83770e8447241b3874222520d5c3a11319069e1d089aa834b0e844f241a3874225120cec3a112b1066e1d0892a83330e844b54193874228a20c8c3a114c1063e1d08b0e83170e8451f418987422bea0c3c3a1123d06161d089d683030e84524417f87421e120bdc3a1139105de1d0891682df0e8445e416d874222d20b4c3a111d9058e1d0895082bf0e844514151874223820a0c3a1116504de1d088d682370e8456b411381fe3e22074c3a10282429c518408985620222004c3a1001102be1d089670a4a25aa02fc3a10fc228fa028c05f00a100de1e38036814f1ec477a4091802a2cb4429401b800200542dd81b90226089c00d408389ce005200cc43b0e7e006202dca491f1226aa00cc0190c2e1f243998ae68033006402d805d026d016e00c843b025e092c573824900ba0444559808315ce1f240dc88eb074220dc091805b0d1d020e00c82b100bb10440004019803200040dc843b0ce20054088805c80330064158843b0be6092c0974019822210ec3388019000206e400a805d866e006a00cc111087606e41d083370e9605d400c87c90ce220dc3b884f500ba045445b405b874228c40f189b8806f10dc0a28f3f0d6608743c386e10309008e2088015002e008c18f8a068047104400a83e9002e008c431887d09ce3cb428783670cb6215432885df0736020c01b80f705762b9c02d8844806f060468b888903ba077c10b880e80470fa401180ff0ab60f5432d8649082200541f484e700c60da2011c023082200541f48017135a139c031809106d2029c4a3864715e218a428d82a501d20aea011c411002a0fa400b80af002a26844db84e700c60edc796401b803610cc234401b86a2008c01b87e5030e168c7238efb07820c54818801b02a21acc140402386a2046c011815e806f16941a88163006e3bf477d84e90d722a3c64d85e910221b8c0f18d6e82c7167c22f8351006e391c77d831502ae1acc5a2416195b60dfc00a401b9972006c5b5401188220054008815f9df600da039cea31d4e077403941078b62041a06cc0d90631057606c850682af036455b415181b208d20a7c0d90839053606c8778803f036400f414b81b21c5209fc0d914e904c606c87ca825f03642de411f81b215ca08cc1e307cd044e06c801f0372012a088c0d90e1d043e429801482170c8c00a41078a0a033a07ec3e9019d03ee06c8e2081eb078c15140ef8516264c1568c2e81cf282c3f6897681b315f41588b3e81af233c57b40d187421b7a04cc2b1151d025e0a8808680bf148c54c40518f662c7200ec0fd14bd005600a805f01ae23644b74015837a00542c7801d00a240543ba82f909d212f4187405193e225bc02889f301a2035a028c051037a017c54f809713b6242428884a50c9a0b3c3488e710a42026204bc82700a206f400a89df0b1e134c4b789db13d2043c4f68b8f012e229a028c017008e06f200ec96f003a276c0de857b0a06017c02880d904fe1a6c25285df059e39c4290854081b316ec17889ef0e7e00740de84170a3224b4028857b00be036400b893080a30bc406b401d93e600742dd8051002a1cfc4b7823b1211037626e8a7280a3007406b84dd14e625ba00ec1bd01ba27dc4e58051003903762df80d70a06017c4b7900d0cf20d0206dc1df0ff9025e07f8b7907d215f40a681a3020a025c300813100c2036c28d80dd08c616f206ecc710b4a2a3a06dc3e9034603fc04b86010262018c00a40d98a1e3e2c34d866d0bbe2672066c43b1f4902d61d0897e8027005c00940958742284a009c3a10025001600286fa8113001445d40138b1e25fc04a858f0b2628dc00989c7019a036c0448a1f0bae0f243b188b30b96275c35880d908ea28ea044c0db012a163c00980b504be022206dc58f01b503362c780cd01b716c451d40cd8b1e164c51b89c7019a190c32689170c4e1a4404c40cd812a0224009858f05ea02d650f8a3b11660f2455440958b1e284a044c0890b1e28c2044c58f0b26042c51b40138b1e103a002c01700060b6c00280130d45001600182db000a1bcc2e8801381122a2a002c2db118a2352001c57d0002163c00282db067a1a8c738830108c21bcc4d48193037e000c2c7833d020a00042d28012803b00042c780950679001600080db08c200742c78005016a0f9406e82fd0bc606fc12f8461087e0fa40d0859d0f7a03344bb80351416039c329882e81cf252411d8b00819b0b2c7d440b594ca02d400e858f15921b6c289802c816b000406d8461012b1694066400581b6007400080051dfa00545328337006f02d40c340058b1e007401b82fd1ce215f40008a7b0b36036c2d286db1592001476c85e9067e0e02002c58f0a26000423086d70afa0adc06a86170f8a00141b6841c806f00740008ac901b6) (q (ReplayFast.packedGroup 6 0x2142bd80050bfe007c00982db00fe1a8c21f809a803f056c0428039004e15ec0cc819d1e9a007a01cc0950bfe16c4003819901b604040a040278072009c0f28005002215ec0cc864d0d3616dc361868b0c62054c04e40398142066401c8189031e017c04640398b5e00140088199019a1ff2013c0fb013d0096003819903de3e2200fc0070346085c7af8162800f02840138006801306647c4805b03e6052a003c0050332001c098801f028e0794008808303be0aa4256863100ce035a003c007021600140088185033201540d1819d0566058a003c1f3138e06640124005800a06642ff85b1000e069c0af807303a5001e05085ff00b2001c00285b102de06ac0f58579033216dc31881b7184a066c0ad81cc800f0664002800900b2013c05a85790bfe16c42db86390c620cbc3618051007214940034039984a0642003c5790b6216dc318810105521a6c345860f00ee0b44169817f0162100c07c8299095e156401c84fb061a01e400386070c3606542a78f2f0272191203bc5790d7e153c05840518bfe05a40b68077037a0b4453f825d0b9204cc21a83870285013e2ff85b1000a056c0278525015e01440bd404f80b215e42ff815b065e1a440cc804f0a81016600485ff0b6200140c489dd026e07240fb805902b6068c070821d138e1a5404984cb01060bdc50540098bfe00244ee85b1031207dc02c815b034609fc0028137138e08fc121405993ba06640c081e90506063405940098bfe002402c8199000a05b42d881d500e70d94046405980e617fc0c5852502b606640bb85b100b101ce00485ff033200142d881cd02de056c0cd80670c4a02e40d54009833200140c5857910d239ac004816f184a06aa004c1990165001603982b501d2001405a8199012a062c15a80e9000a08642bd800880b309fc02c40098bfe14942d88f550d7e1a2c0a2828f001101ce05a8221030a01cc068808f014e18fc0bb40a78af6066c0ec85fe811f069403980d1030a02d404782f3038d023e21b82bc80e702d404f81850b6615ec0cc86b10b6e18cc318808f014e01cc0cd40a7830a015405a408f816a15ec0cc81850b661a6c31185ff011e05dc10d81df1c29023e04f82f5011d028604a80a1011a03fc08385fe8143005c207409f816a025404f811b000a16cc22980a1017a037414b89c70c9a19a42ee865900260fac1e487ef0ec6087405385cf0ba6148416785ff015607640d940dd839205640ab8182817b02d40468005017a046c089823f0c5502f62ff809f014202f40df81a70e86053c28d821d1eca1c4205ec9c7000a046c2d985dd1cd602f2050c0a1138e00142d9811b03c2074c2ee8e6b052e16cc0588151017b053c28d80bd043902ae28d80050b66046c4e386210d22004c15a8c5b0a82132c13c847b07a6290c12840a1800a074c02a8162813f005c0c9408f816a17fc06e821c80ff1484291807f0ba102262268428800b047c0028184810b16c42ff40058112001400b8130800b001414582ad1672046c59b869b0bbe023c0a6809f010a03ba04fce99013e3eec05080ab14d207fc483400584f20014027414b83f2033a08fc11b0bfe16c40138017032602d42bd86b70cba082404a8f5f03ad02b621a814a814b02b405580a5023e1f4a0adc09502b6066628285fe82b7079401385790d621a1432686c3016a050408081539192054c2ff405180a206da0abc1c9020206f2028c0510311054e2ac82950a9e07440c54143887e10b2042c085028104f661a8d1d02a6326a066c1df02ed01fe2c9807e814f06ec21f840108ad01060b681010301007e0a281430b76009c0538041003e0a2c0278109019a03a409e85ff0b62140c15687691abe15bc14f829d047e080c1e78f55093a29a42ef84cb102a01fa020c027028604240dc814500821eb20a6c0830a85007e00f8130827b02a40d8813d1f85007e00f80e9004e147a074c02701d1051e01381768287009c00f81088263009c084411f835e1d22013c5ff016a097c10e85b111b10026280821d001213f423a807f09fe0e1c2378145086e047c217857107960f3454481310a36009c0f38925093d04c60a28571059a0b241378a890ad2042472d8b43002e11140a3853502b609da08fc719070e002427f410b8332064411d85fe81c3122c0c4408582ee02140e3409d84420a9204cc223109d01460bd810102d100460088280809b2ae41a68e3317be377403183ee802310ec0dc801108d101060dc843b056208d2008c0f7037210ec0b98ae7002202ac0698549002e08f2008c0f7037210ec0b98ae700220104075861701320232020c1b915ce10ec11a805d08761d0433881b90e96038400c8ae705f616942d1801f00820adc556813104e605342b68157200901060f680450a320272008c0f70e8206e421d817300321d2c5738f41060e03ac146826704d6007c11b861704aa16942d1805d08fa05142118143009a014402080830021014624881ec802316946c3810308f2123c008404d80ba007c28180f700321d2c0dc811f0542003c0e785db076a0134020808311a6014440881031046042c38b423f834e077c0d1423780262caa11ac309025e034c12585e0846733cc08e8d3880a70d44029401586ae0052118c35b002908be1b0801480c7018c00a422b86aa0052114c3630029089e1a98014844b) (ReplayFast.packedGroup 6 0x19a434880428063001400a801d01fe078c315882309ba009c00f800107d2123433d865d006e0f42013c01f002a007407f80110502005401380550061009e4038801004e00c60848822804f001400380010b4600542bd83e900ea1af4290880b087e173c39e401f802a007407f801f004e00c485382808063004400a81030c56208c09f8030804f009c00e403191b21b8a013c1110501007e00a80ff0a22141400f81110fe5007e36990a711c5007600e80050a1e14142818fef086a280a00ec005000203f400a401b800a017400080070b4a320c0828ead1f9e06e44c74007800e0a0400381051935001e002801b000e000c1128aa7214e353c265801d003e06d42c7843d1f4a1c14542801500020fa41d9883d000a2bcc61083c70111007e00a8a0d148e24e200ec0050036001c001843d1f4a163c0da831d0072185c28990a7154e00744998ac901c50076002801b000e000c21e8fa50b1e06d418e80390c2e009c3824007800a006c0dc80010826001400d81a1002a00041f48007003e007441c82d714290076002801f000e007400d8933037204fc0d0801500020fa45718a1b158e21f407f845d0aae326c3368b41161205ac078873f1231007e003801b037228aa003c01d003606e4003801f0a1e282c00a8a1700d620ba00fc01b037204fc4fe4007800a24cc018801d003606e40da800107d2007c21f8006806316242c58a1a803f378c0028933003a006c0dc813f034200041f480090882149c4fd8437028a10ac01885691305001e0d08c1f059e378c0038437028a0b242b8842e803b001400d81b9034200542bd800107d200ec2d7801d0d96143c5058035022620ba00ec03b003a27e441480050b5e005400083e901fe007c067401d803a006c0da811110ae3c1201dc015007601f401d883900a2292a01dc005003a28cc420852e803b00ec41c8005002a00ec02c801d0996006c0dc81a10af600041f4804f00b616cc0288a0b016e1b2c4a381111581016e00a8a4b0d26294a02cc29713b1014600a80ff0101013e002803b003a006c0da804f146500ee002801d00b224cc2428d9900363bac00081b50be200ec02883fd03ea1cb202cc005003a006c00081b50be2011c01d4051800a006c0da804f89de01c4023c06317b100ee002801d003606d4000803b09de210403884851b32429c01683fd05fe125c0488942807700540d68830803b001400a808b003a282401d85031fde10f42ce403b905a044c4e8401d800a022c00d81b9034200542bd800107d200745058c190ff2285200ec0050116005400e8653000a006c0dc80150af600041f488390ff620bc28886b4803b001400d81b9002a15ec00083e9006a276406186b48037001400e80010036006420940278786043a00dc305061209a47438005003a006c013833706123b441828e930002043c209834720623c42013c3050612006c00e8e93004e30c41a44027800a21041848ed1003a009a015c0991ba5007600e8437046a05d200ec145000a03ac099830506120b3c00a8001003a353c1f2837b00560a1c06981ed029e16ec0bc80f7096a208c3a2812280570014000801d1a9e0dd4182830904d234540cb80eb0266006c14680c115e600ac097816702ca0cb402788288057006c18282cf061200542dd824b02f20cb407b84b5139900761828ec70611006e0028305061209a41678015087a044400d805d1266158409f8fa5003a04cc0cb80eb1da20a340ae8703014a03dc32784b5137e208c6cc8123040a2f6200ec305061209a40888b168037001400d8046802b01444b8800512e615e44be85090b62005402e897700020fa400e805900762abc015403b800a25d400083e90502060a015c00500a200542c786a301b223c40018811029e10dc268851f007610a4277856d0dd200aa02cc00512fa25d400a805d12ee00041f4842713010076002897300b225f44ba8015102201744bb800107d2016c21389c30a3600740a788a480b7001400a89730af201644be85b100ba25dc00083e912f22abc002858f0d46000400a805d0b0623c40288003102213bc23d873f0a360f944e9843705f6094452a8105005501664b9897d000a25d400083e9064a0f2428485b11841009600283e906ea1f7a00ac005000220442098011002a041401285a500b22c54020c063008101660028001002a04142098011194a001440880630002009400a8105082600445b58057800a16943d78cab045632e2012c005002a041400084130022326a00ac005102200042098051037210ec33880150be63d047f78fc9033e015c0878c310049015e1e08efb1e0240c45474015810600140008413087604ec2d286710372204402882eb20620ce4162801480a30014000805100ae104c00dc0050036076a02bc051022223bc00280510ac225e4002805d00a204fc4be81c112d901464be897512e6225c00285b1102200041f485050e45007600e8980809f00140008a8f0f6a0c22025c05712ed01060418b6e8073001411c8af30e09005601c80151bed00e601c822904562f9a00acdff002a2fd201ccbe1041a084c10a8da11af63aac6e04027869a043a012c17900961c9200fc503029d004e14188448013286c51284411471001e37080bb1ce9001605a8007004a009c01c80050082061c00480ad013d001601381930332))) (q (q (ReplayFast.packedGroup 5 0x1e6f0800719363ab46798125024e2f647218d38800f04ac09681211a722f641748cf28007000400280171022004c0088c9b000e16ac71d8591002a36f400184ef0756078c6b78f212116185c76c803f163211b200ac001002e1be46f388390a4e20ca009c0010daa29da008c005020a10ec81882af022223440728dd30132104422184651dfe0582003c0050822000c6de81fb000d000e000845304fa1b540098bd92116004410a820f017e37946b780fb0005004e12d8a6500de01c461a8d39001a00a40548155018e04540be8cf280232f648458215041e37946b780fb092e043c25d834c800f0004002800708260a2c425822d05ca00441578337005500460028811009a21040d686e2800f000400288110026001c1458413057621c40888022800f00146de85a501063722001c135092e043a000c0050002001c00d8019214e000c0088a0b0b4600542bd83e913f200744e785b300ea1af42908a11087e173c2928a14803b006c00c8011003a146c084401d829e006e00c8003003627e428c8435025d006e00280030022282c2878105004e005400083e9050222a459880328033006400a801b03c6137400e80150502020200ec50d0006004409f8a4700f5006e0018a0c8033000c4fc80190036001400180150022001c50581e309ba00042d183e9003a2b8c4d286751ff62b7a00ec1ad0029006e00c800315b900660018a0d000a000c0088a0b0a1e005400083e903c618ac00c8823003a006c22b401d800a000c0088a0b0002001c2d1843f08821a8c438401b802a03d43344019800a137400a81e3000e00042d280191b0e0014003810d000216940fa8cb901da047476c88f68033001426e801503c6001c00085a500323dbc08b8d068033001400380010b4a361a008c005000e006c00c810500ba007c0188337002200042d280831952015c02080988037001402e801f00620cdc0088003000e00042d281ed003a020c00d80991afd00c6002805d0022005c0018015006221c404180351006077c256852510d900d600280110002001c2d28019020a32e2018c00500ba004400080070b4a00c400c851b029204140204031800a01740088003002a020c03181c31219007e3ce801e804f000c415401f800a03ec02e8011000607b4041801d003620aa00ec1190029000e0028015003a16bc2d9801f002203fc01380f7104610dc0a2813f02e6000c41c4027802a007400f85b10fe5007e00285550aa600547cd8000803b0074140802704be007c00a801d01fe201401a882910620c940184035800a007c00a801d01fe0044080800107d20bbc07387e90d9a1b8c19284dd05be) (ReplayFast.packedGroup 4 0x379400882cd0402366410582071b7a38746b7400b9bca002c00380030ade004c25f80a2803700144998002801b00140018933000200840fe8011053e003468e8019000e004c16482cd0d56087c1488e3f0059004668e80110033001400080070006353c71c8013004a0dec1168bd9005e005469c80cb00a617942f580171b7a106c76e80971869005e00280031c72353c1bd8bd909da422c107898b039635ba00ac0050002000c71c8d4f06f62f642768017159a22e46de908b041e3e0c6b740118002001c1b582e68007000c6f080150022375200ac015003201b45ec4019802a000c6f0822f1d16374a00ac00500062e2a008c231044e2f6458a8dd28007104c0038002801f004c003c00700222f62003c00f1a72001c6f08125025633cc0348c9a800f001400a8007001e0dec6a780190466326c01e8733020a38fc16a84d0803300040038617001e34e403480eb193605c409e804b035203ca00ac00f0029001e002800f000e104400acfcf00de01c464d800d01520454119400f800a000406a8e4305d2299476c8e3f193633cc6b7800f02423784208837b159a379430882071b3100460008061003234e40088acd117200546de401180223bac396401980c204a42608ead19350056030908b041e3a346b74011800a001c2088fcf008d)) (q (ReplayFast.packedGroup 3 0x346de8e3908360dd476e85c30e420322005cde5000200246b782110426081c6de8bd90e763662004c01b000a002c00180070012353c1f28e3905863dbc0f6802506f637540758eb9002a0c2c5ec801719e6326c69c802f1b7a2b2406f80cb048a366402981c51b75002600481dd000a000c6f284ef001a2d04286807a801300140008003099601947908d99041636f437c8ebf1096379c22884a70012378a005c0051a3a000c00388110032004400d800f045a002c277800d03c635bc72e81f1007e00a4022804917b230d409e80c5010e179c029400d8002001c44483ab110a36f429386f91bcd002e006801b0016) (ReplayFast.packedGroup 1 0xc00082aa80070014000800716822cf400180091ade002c26584ed09de204400781e30756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22660 : (runProg 6 (evenMask 217) (s22660,get4 s22660 0) p22660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h76 h84 h90 h91 h94 h104 h106 h107 h109 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22660 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4773 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R Z5459 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,⟨Z3433,Z7827,Z3433,Z3433⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1198 56),(R Z5643 u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2560,Z7092,Z2560,Z2560⟩,Z3787⟩,⟨⟨Z459,(R Z5206 u90 90),Z459,Z459⟩,⟨Z1649,(R (R Z5798 u107 107) u117 117),Z1649,Z1649⟩,⟨Z2744,Z7279,Z2744,Z2744⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1867 u104 104),Z6761,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3018,(R (R Z7547 u40 40) u104 104),Z3018,Z3018⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4798 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1054,Z1054⟩,⟨(R u109 Z2332 109),Z6942,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3530⟩,⟨⟨Z298,(R Z4947 u90 90),Z298,Z298⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5673 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2612,(R Z7136 u28 28),Z2612,Z2612⟩,Z3859⟩,⟨⟨Z550,Z5234,Z550,Z550⟩,⟨Z1724,Z5856,Z1724,Z1724⟩,⟨Z2825,Z7400,Z2825,Z2825⟩,Z4248⟩,⟨⟨Z758,(R Z5372 u90 90),Z758,Z758⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨Z3106,(R (R Z7607 u40 40) u104 104),Z3106,Z3106⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4828 u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),Z5519,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2407,Z7040,Z2407,Z2407⟩,Z3619⟩,⟨⟨(R u71 Z333 71),(R Z4993 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1484,(R Z5716 u106 106),Z1484,Z1484⟩,⟨Z2661,Z7188,Z2661,Z2661⟩,Z3881⟩,⟨⟨Z631,(R Z5271 u106 106),Z631,Z631⟩,⟨(R Z1764 u106 106),(R (R (R Z6551 u28 28) u40 40) u104 104),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7470,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R Z4306 u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z5406 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2021 71),Z6818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,(R (R Z7707 u40 40) u104 104),Z3231,Z3231⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4857 u76 76),Z141,Z141⟩,⟨(R u7 Z1141 7),Z5586,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2487,Z7068,Z2487,Z2487⟩,Z3719⟩,⟨⟨(R u1 Z398 1),(R Z5027 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1594,(R (R Z5759 u106 106) u107 107),Z1594,Z1594⟩,⟨(R u20 Z2682 20),Z7220,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4002 u76 76)⟩,⟨⟨Z680,Z5301,Z680,Z680⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨(R u121 Z2951 121),Z7515,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨(R u20 Z877 20),(R (R Z5436 u27 27) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2204,(R (R Z6858 u40 40) u104 104),Z2204,Z2204⟩,⟨Z3337,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3337,Z3337⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2258,Z6897,Z2258,Z2258⟩,⟨Z3447,(R (R Z7844 u40 40) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z269,(R Z4893 u76 76),Z269,Z269⟩,⟨(R Z1229 u84 84),Z5656,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2584,Z7103,Z2584,Z2584⟩,Z3805⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5210 u27 27) u91 91),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5806 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2780 62),Z7287,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z5340 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1874,Z6779,Z1874,Z1874⟩,⟨(R u57 Z3029 57),Z7561,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4427⟩⟩,⟨⟨⟨Z35,(R (R (R Z4802 u27 27) u76 76) u91 91),Z35,Z35⟩,⟨(R Z1074 u117 117),(R (R Z5492 u27 27) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6960,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3564⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5687,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2623,Z7150,Z2623,Z2623⟩,Z3863⟩,⟨⟨Z557,(R Z5243 u117 117),Z557,Z557⟩,⟨Z1739,Z6031,Z1739,Z1739⟩,⟨Z2836,Z7412,Z2836,Z2836⟩,(R Z4264 u90 90)⟩,⟨⟨Z777,(R (R Z5377 u90 90) u106 106),Z777,Z777⟩,⟨(R Z1971 u104 104),Z6802,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3119 u128 128),Z7616,(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4839 u76 76) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5549 u106 106),Z1115,Z1115⟩,⟨(R u109 Z2431 109),Z7047,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3656⟩,⟨⟨(R u7 Z337 7),(R Z5008 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5732,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2665,(R (R Z7197 u40 40) u104 104),Z2665,Z2665⟩,Z3885⟩,⟨⟨(R u109 Z644 109),(R Z5278 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R u57 Z2938 57),Z7483,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4314 u27 27) u91 91)⟩,⟨⟨(R u1 Z827 1),(R Z5417 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2086 57),(R Z6829 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3235 u64 64),(R (R Z7725 u40 40) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4862 u76 76) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5591,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7075,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3759⟩,⟨⟨(R u65 Z422 65),(R Z5052 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u91 91),(R Z5772 u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2694,Z7234,Z2694,Z2694⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z689,(R Z5309 u117 117),Z689,Z689⟩,⟨(R Z1844 u40 40),(R Z6738 u28 28),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2956 121),Z7521,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4361 u27 27) u91 91)⟩,⟨⟨Z909,(R (R (R Z5444 u27 27) u91 91) u106 106),Z909,Z909⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3372,(R Z7763 u28 28),Z3372,Z3372⟩,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2285,(R (R Z6912 u40 40) u104 104),Z2285,Z2285⟩,⟨Z3469,Z7851,Z3469,Z3469⟩⟩,⟨⟨Z289,(R Z4927 u106 106),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u120 120),Z5662,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2593,(R Z7118 u28 28),Z2593,Z2593⟩,Z3827⟩,⟨⟨Z515,(R (R Z5215 u27 27) u91 91),Z515,Z515⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7293,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4106 u117 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z5353 u90 90) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z7581,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4807 u27 27) u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5497 u27 27) u91 91),Z1079,Z1079⟩,⟨(R (R u109 Z2347 109) u125 125),Z6988,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5696,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2640,(R (R Z7158 u40 40) u104 104),Z2640,Z2640⟩,Z3873⟩,⟨⟨(R Z572 u28 28),Z5251,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1751,(R (R Z6151 u40 40) u104 104),Z1751,Z1751⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R Z7439 u40 40) u104 104),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z788,(R (R Z5384 u90 90) u107 107),Z788,Z788⟩,⟨Z1975,Z6807,Z1975,Z1975⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7629,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4845 u76 76) u117 117),Z88,Z88⟩,⟨(R Z1124 u94 94),(R Z5557 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2452 u107 107),Z7051,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3675⟩,⟨⟨(R u71 Z362 71),(R Z5015 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1557,Z5738,Z1557,Z1557⟩,⟨(R u56 Z2671 56),Z7203,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z3975 u76 76)⟩,⟨⟨Z654,(R Z5283 u107 107),Z654,Z654⟩,⟨Z1818,Z6718,Z1818,Z1818⟩,⟨(R u57 Z2942 57),(R (R Z7496 u40 40) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2157 u46 46),Z6838,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7736 u28 28) u40 40) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4676⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4867 u76 76) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5597,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2509 57),Z7080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3764⟩,⟨⟨(R u65 Z430 65),(R Z5194 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R Z5778 u106 106),Z1614,Z1614⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7249 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4024 u76 76)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5316 u27 27) u90 90) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1853,Z6749,Z1853,Z1853⟩,⟨(R u121 Z2963 121),(R Z7527 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4366 u27 27) u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5449 u27 27) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2246,(R (R Z6869 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3378,(R (R Z7798 u40 40) u104 104),Z3378,Z3378⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4792 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1023,Z1023⟩,⟨(R (R Z2293 u76 76) u107 107),Z6928,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3512⟩,⟨⟨Z294,(R Z4939 u90 90),Z294,Z294⟩,⟨(R u57 Z1244 57),(R Z5667 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2607,(R Z7130 u28 28),Z2607,Z2607⟩,Z3831⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5221 u27 27) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5848 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z7316,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4211⟩,⟨⟨(R u71 Z746 71),(R Z5358 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1949 u46 46),Z6793,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7592 u28 28) u40 40) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5502 u27 27) u91 91),Z1095,Z1095⟩,⟨(R u126 Z2388 126),(R (R Z7027 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨(R u71 Z329 71),(R Z4981 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,(R Z5710 u106 106),Z1464,Z1464⟩,⟨Z2646,(R (R Z7165 u40 40) u104 104),Z2646,Z2646⟩,Z3877⟩,⟨⟨(R Z625 u45 45),(R Z5264 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1760 u106 106),(R Z6495 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2877 u117 117),(R (R (R Z7448 u28 28) u40 40) u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4291 u90 90)⟩,⟨⟨Z800,(R Z5397 u90 90),Z800,Z800⟩,⟨(R u7 Z1997 7),(R (R Z6813 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z7639,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4850 u76 76) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5573 u117 117),Z1129,Z1129⟩,⟨(R (R Z2477 u46 46) u64 64),Z7055,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u71 Z368 71),(R Z5020 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1582,(R Z5749 u117 117),Z1582,Z1582⟩,⟨(R u56 Z2677 56),Z7211,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R (R (R Z3990 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5296,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1826,Z6727,Z1826,Z1826⟩,⟨(R u57 Z2946 57),(R Z7502 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5430 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2162 u46 46),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3319,(R Z7751 u28 28),Z3319,Z3319⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5615 u106 106),Z1182,Z1182⟩,⟨(R u121 Z2541 121),Z7088,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨Z446,(R (R Z5199 u90 90) u107 107),Z446,Z446⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5785 u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R (R Z7267 u40 40) u104 104),Z2735,Z2735⟩,(R Z4046 u76 76)⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5321 u27 27) u90 90) u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1860,(R Z6754 u28 28),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7535,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4386 u107 107)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2250,Z6879,Z2250,Z2250⟩,⟨Z3422,Z7813,Z3422,Z3422⟩,(R (R Z4768 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4774 u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2255,Z6889,Z2255,Z2255⟩,⟨Z3439,Z7830,Z3439,Z3439⟩⟩,⟨⟨Z247,(R Z4887 u76 76),Z247,Z247⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5646,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2576,Z7093,Z2576,Z2576⟩,Z3789⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5207 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5800 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2772,(R (R Z7283 u40 40) u104 104),Z2772,Z2772⟩,Z4068⟩,⟨⟨(R u7 Z716 7),(R Z5328 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1869 u104 104),Z6762,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3019 57),Z7548,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4799 u27 27) u76 76) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5488 u27 27) u91 91),Z1070,Z1070⟩,⟨(R u109 Z2334 109),Z6948,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3531⟩,⟨⟨(R u7 Z317 7),(R Z4950 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5674 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3860⟩,⟨⟨Z551,Z5235,Z551,Z551⟩,⟨Z1726,(R Z5858 u117 117),Z1726,Z1726⟩,⟨(R u56 Z2826 56),(R Z7401 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R (R Z4254 u27 27) u90 90) u91 91)⟩,⟨⟨Z770,(R (R (R Z5373 u90 90) u106 106) u107 107),Z770,Z770⟩,⟨Z1960,Z6799,Z1960,Z1960⟩,⟨Z3107,(R (R Z7613 u40 40) u104 104),Z3107,Z3107⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4832 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),Z5526,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2423 u45 45),Z7041,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3620⟩,⟨⟨Z334,Z4996,Z334,Z334⟩,⟨Z1485,(R Z5720 u107 107),Z1485,Z1485⟩,⟨Z2662,Z7189,Z2662,Z2662⟩,Z3882⟩,⟨⟨(R u109 Z632 109),(R (R Z5273 u106 106) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1773,(R (R Z6610 u40 40) u104 104),Z1773,Z1773⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z7479 u40 40) u104 104),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5407 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),(R Z6819 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3232 u64 64),(R (R Z7713 u40 40) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4858 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1146 7),Z5587,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2493,Z7069,Z2493,Z2493⟩,Z3722⟩,⟨⟨(R u65 Z415 65),(R Z5038 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1595,(R (R Z5760 u106 106) u107 107),Z1595,Z1595⟩,⟨(R u56 Z2683 56),(R (R Z7222 u40 40) u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z683,Z5302,Z683,Z683⟩,⟨Z1834,Z6734,Z1834,Z1834⟩,⟨(R u121 Z2952 121),Z7516,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2207,Z6861,Z2207,Z2207⟩,⟨Z3341,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3341,Z3341⟩,(R (R (R Z4736 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4780 u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2259,Z6903,Z2259,Z2259⟩,⟨Z3454,(R (R Z7845 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z270,(R Z4897 u76 76),Z270,Z270⟩,⟨(R (R Z1230 u84 84) u120 120),Z5657,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2585,Z7105,Z2585,Z2585⟩,Z3806⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5211 u27 27) u91 91),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2781 62),Z7288,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R Z5348 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u109 Z1899 109),Z6780,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3030 57),Z7563,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R (R Z5493 u27 27) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6969,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5689 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2632,(R (R Z7153 u40 40) u104 104),Z2632,Z2632⟩,Z3864⟩,⟨⟨Z559,Z5245,Z559,Z559⟩,⟨Z1741,(R (R Z6083 u40 40) u104 104),Z1741,Z1741⟩,⟨Z2868,Z7416,Z2868,Z2868⟩,(R Z4271 u90 90)⟩,⟨⟨Z779,(R (R Z5380 u90 90) u106 106),Z779,Z779⟩,⟨(R Z1972 u104 104),Z6804,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3120 u128 128),(R (R Z7623 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4551⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5550 u106 106),Z1118,Z1118⟩,⟨Z2435,(R (R Z7048 u40 40) u104 104),Z2435,Z2435⟩,Z3671⟩,⟨⟨(R u7 Z339 7),Z5010,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5733,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2666,Z7198,Z2666,Z2666⟩,Z3886⟩,⟨⟨Z646,(R Z5279 u107 107),Z646,Z646⟩,⟨(R Z1815 u107 107),Z6715,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4316 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z5419 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6832,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3256,Z7727,Z3256,Z3256⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4863 u76 76) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),Z5592,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7076,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3760⟩,⟨⟨(R u65 Z424 65),(R Z5053 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1604 u91 91),(R Z5773 u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2695,(R Z7238 u28 28),Z2695,Z2695⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z691,Z5312,Z691,Z691⟩,⟨Z1846,(R (R Z6743 u40 40) u104 104),Z1846,Z1846⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4362 u27 27) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5445 u27 27) u91 91) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,⟨Z3373,(R Z7764 u28 28),Z3373,Z3373⟩,(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4787 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6918,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3470,Z7852,Z3470,Z3470⟩⟩,⟨⟨Z291,(R Z4933 u117 117),Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5663 u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2598,Z7124,Z2598,Z2598⟩,Z3828⟩,⟨⟨(R Z519 u27 27),(R (R Z5216 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5839 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2789 62),Z7294,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5354 u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1931,(R (R Z6788 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u121 Z3055 121),(R (R Z7583 u40 40) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5498 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6990,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3589⟩,⟨⟨(R u71 Z326 71),(R (R Z4964 u27 27) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5697,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2643,Z7159,Z2643,Z2643⟩,Z3874⟩,⟨⟨Z599,(R Z5254 u117 117),Z599,Z599⟩,⟨Z1754,(R (R Z6275 u40 40) u104 104),Z1754,Z1754⟩,⟨(R (R Z2874 u117 117) u120 120),Z7440,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z794,(R (R (R Z5386 u90 90) u107 107) u117 117),Z794,Z794⟩,⟨(R Z1976 u104 104),(R Z6808 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7630,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5558 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2454,Z7052,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u71 Z363 71),(R Z5016 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1562,(R Z5739 u117 117),Z1562,Z1562⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7204,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R Z3976 u76 76)⟩,⟨⟨Z657,(R Z5284 u107 107),Z657,Z657⟩,⟨Z1820,Z6719,Z1820,Z1820⟩,⟨(R u57 Z2943 57),Z7497,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5424 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2159 u46 46),(R Z6840 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5604 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2512 57),Z7082,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u65 Z431 65),(R Z5196 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5779 u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1854,Z6750,Z1854,Z1854⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7528 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4372⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5450 u27 27) u91 91) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2247,(R (R Z6874 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3382,(R (R Z7808 u40 40) u104 104),Z3382,Z3382⟩,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4793 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1032,Z1032⟩,⟨(R (R Z2294 u76 76) u106 106),Z6932,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3524⟩,⟨⟨Z295,(R Z4940 u90 90),Z295,Z295⟩,⟨(R u57 Z1245 57),(R (R Z5668 u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2608,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2608,Z2608⟩,Z3833⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5229,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5849 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z7332,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4231⟩,⟨⟨(R u71 Z748 71),(R (R Z5364 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6794,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7593 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4819 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u126 Z2390 126),(R (R Z7029 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨(R u71 Z330 71),(R Z4987 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),(R Z5712 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2649,Z7167,Z2649,Z2649⟩,Z3878⟩,⟨⟨Z626,Z5266,Z626,Z626⟩,⟨Z1761,(R (R Z6515 u40 40) u104 104),Z1761,Z1761⟩,⟨(R u56 Z2885 56),(R (R Z7456 u40 40) u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4294 u90 90)⟩,⟨⟨Z804,(R (R Z5399 u90 90) u117 117),Z804,Z804⟩,⟨(R u71 Z2016 71),Z6814,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3207 126),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4852 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5575,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7056,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R Z386 u104 104),(R Z5022 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1583,(R (R Z5754 u106 106) u107 107),Z1583,Z1583⟩,⟨(R u56 Z2678 56),Z7213,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R (R Z3992 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5297,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1827,Z6729,Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4336 u27 27) u91 91) u107 107)⟩,⟨⟨Z859,(R (R Z5431 u27 27) u91 91),Z859,Z859⟩,⟨Z2194,(R Z6844 u28 28),Z2194,Z2194⟩,⟨Z3323,(R Z7752 u28 28),Z3323,Z3323⟩,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5621 u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2542 121),Z7089,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨Z452,(R Z5201 u90 90),Z452,Z452⟩,⟨Z1637,(R Z5788 u106 106),Z1637,Z1637⟩,⟨Z2740,Z7270,Z2740,Z2740⟩,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1864,Z6757,Z1864,Z1864⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7541 u40 40) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4388 u107 107)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5455 u27 27) u91 91) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2251,Z6880,Z2251,Z2251⟩,⟨Z3424,(R (R Z7823 u40 40) u104 104),Z3424,Z3424⟩,(R (R (R Z4769 u27 27) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4775 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R (R Z5462 u27 27) u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2256,Z6895,Z2256,Z2256⟩,⟨Z3443,Z7831,Z3443,Z3443⟩⟩,⟨⟨Z267,(R Z4889 u76 76),Z267,Z267⟩,⟨Z1210,(R Z5648 u117 117),Z1210,Z1210⟩,⟨Z2581,Z7096,Z2581,Z2581⟩,Z3801⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5208 u27 27) u91 91),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5802 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7284 u40 40) u104 104),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4082 u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z5333 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1870 u104 104),Z6764,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3020 57),(R (R Z7557 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4800 u27 27) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z5489 u27 27) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z2336 109),Z6953,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3534⟩,⟨⟨(R u71 Z318 71),(R Z4951 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5676 u107 107) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2619,(R (R Z7147 u40 40) u104 104),Z2619,Z2619⟩,Z3861⟩,⟨⟨Z553,Z5240,Z553,Z553⟩,⟨Z1729,(R Z5859 u117 117),Z1729,Z1729⟩,⟨(R u56 Z2827 56),Z7407,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R (R Z4256 u27 27) u90 90) u91 91)⟩,⟨⟨Z771,(R (R Z5375 u90 90) u106 106),Z771,Z771⟩,⟨Z1968,Z6800,Z1968,Z1968⟩,⟨Z3117,Z7614,Z3117,Z3117⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5536,Z1103,Z1103⟩,⟨(R u109 Z2429 109),Z7042,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3633⟩,⟨⟨(R u7 Z335 7),(R Z4998 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,(R Z5723 u107 107),Z1487,Z1487⟩,⟨Z2663,Z7191,Z2663,Z2663⟩,Z3883⟩,⟨⟨(R u109 Z635 109),(R Z5275 u106 106),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1779,(R (R Z6675 u40 40) u104 104),Z1779,Z1779⟩,⟨(R u57 Z2933 57),(R (R Z7481 u40 40) u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4310 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5413 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),Z6822,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3233 u64 64),Z7716,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4859 u76 76) u106 106) u107 107),Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z5588 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7070,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3754⟩,⟨⟨(R u65 Z418 65),Z5040,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u91 91),(R Z5768 u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7223,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z685,Z5306,Z685,Z685⟩,⟨Z1838,Z6735,Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4351 u27 27) u91 91)⟩,⟨⟨Z882,(R (R Z5441 u27 27) u91 91),Z882,Z882⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,⟨Z3352,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3352,Z3352⟩,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4782 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2260,Z6905,Z2260,Z2260⟩,⟨Z3456,(R (R Z7846 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z287,(R Z4921 u90 90),Z287,Z287⟩,⟨(R (R Z1231 u84 84) u120 120),Z5658,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2586,(R (R Z7113 u40 40) u104 104),Z2586,Z2586⟩,Z3809⟩,⟨⟨Z493,(R (R (R Z5212 u27 27) u91 91) u106 106),Z493,Z493⟩,⟨(R u1 Z1666 1),(R (R Z5813 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7289,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4100⟩,⟨⟨(R u71 Z733 71),(R Z5350 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u109 Z1902 109),Z6782,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3032 57),Z7566,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5494 u27 27) u91 91),Z1076,Z1076⟩,⟨(R (R u109 Z2345 109) u125 125),Z6978,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3568⟩,⟨⟨(R u71 Z322 71),(R (R Z4960 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5691,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2634,Z7154,Z2634,Z2634⟩,Z3866⟩,⟨⟨Z561,Z5247,Z561,Z561⟩,⟨Z1744,Z6107,Z1744,Z1744⟩,⟨Z2869,Z7419,Z2869,Z2869⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z780,(R (R Z5381 u90 90) u106 106),Z780,Z780⟩,⟨(R Z1973 u104 104),Z6805,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3123 u128 128),(R (R Z7625 u40 40) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4842 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5552 u107 107),Z1121,Z1121⟩,⟨(R u109 Z2441 109),Z7049,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3672⟩,⟨⟨(R u7 Z342 7),(R (R Z5012 u106 106) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5734 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u56 Z2667 56),Z7200,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z3973 u76 76)⟩,⟨⟨Z652,(R Z5280 u107 107),Z652,Z652⟩,⟨(R Z1816 u107 107),Z6716,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4318 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5420 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6835,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3257,Z7729,Z3257,Z3257⟩,Z4666⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5593,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7077 u40 40) u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3762⟩,⟨⟨(R u65 Z427 65),Z5056,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u91 91),(R Z5774 u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2700,(R (R Z7243 u40 40) u104 104),Z2700,Z2700⟩,(R Z4022 u76 76)⟩,⟨⟨Z693,(R (R (R Z5313 u27 27) u90 90) u91 91),Z693,Z693⟩,⟨Z1847,Z6744,Z1847,Z1847⟩,⟨(R u121 Z2961 121),(R Z7524 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5447 u27 27) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2244,Z6867,Z2244,Z2244⟩,⟨Z3375,(R Z7765 u28 28),Z3375,Z3375⟩,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6919,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3471⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨Z1235,(R Z5665 u106 106),Z1235,Z1235⟩,⟨Z2599,Z7126,Z2599,Z2599⟩,Z3829⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5217 u27 27) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),Z5841,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),Z7295,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5356 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6789,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3071,Z7584,Z3071,Z3071⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1088,Z1088⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3591⟩,⟨⟨(R u71 Z327 71),Z4977,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5698 u117 117),Z1447,Z1447⟩,⟨Z2644,(R (R Z7163 u40 40) u104 104),Z2644,Z2644⟩,Z3875⟩,⟨⟨Z620,Z5257,Z620,Z620⟩,⟨Z1757,Z6387,Z1757,Z1757⟩,⟨(R (R Z2875 u117 117) u120 120),Z7442,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z798,(R (R Z5388 u90 90) u107 107),Z798,Z798⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),Z7631,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4848 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z5570,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2461,Z7053,Z2461,Z2461⟩,Z3679⟩,⟨⟨(R u71 Z365 71),(R (R Z5017 u106 106) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u27 27),Z5741,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u20 Z2675 20),(R Z7205 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z663,Z5292,Z663,Z663⟩,⟨Z1821,Z6720,Z1821,Z1821⟩,⟨(R u57 Z2944 57),Z7499,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4332 u27 27) u91 91) u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2160,(R Z6841 u28 28),Z2160,Z2160⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7749 u28 28) u40 40) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4870 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5608 u106 106) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2518 57),Z7084,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨Z436,(R Z5197 u90 90),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5782 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1858,Z6751,Z1858,Z1858⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4379⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5452 u27 27) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2248,(R (R Z6876 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3386,(R (R Z7809 u40 40) u104 104),Z3386,Z3386⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4794 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1044,Z1044⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3527⟩,⟨⟨Z296,(R (R Z4943 u90 90) u107 107),Z296,Z296⟩,⟨(R u121 Z1279 121),(R Z5670 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2610,(R Z7133 u28 28),Z2610,Z2610⟩,Z3854⟩,⟨⟨Z547,(R Z5231 u117 117),Z547,Z547⟩,⟨Z1712,(R Z5853 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2818 126),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4232⟩,⟨⟨(R u71 Z749 71),(R (R Z5369 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1955,Z6795,Z1955,Z1955⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7595 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4822 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R (R (R Z5505 u27 27) u91 91) u117 117),Z1099,Z1099⟩,⟨(R u126 Z2394 126),Z7038,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩,⟨⟨(R u71 Z331 71),Z4989,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),(R (R Z5713 u106 106) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2658,Z7168,Z2658,Z2658⟩,Z3879⟩,⟨⟨Z628,(R (R Z5268 u106 106) u107 107),Z628,Z628⟩,⟨(R Z1762 u106 106),(R (R (R Z6549 u28 28) u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7466,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R Z805 u76 76),(R Z5401 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2018 71),Z6816,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4853 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5576,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7057,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z387,(R Z5024 u107 107),Z387,Z387⟩,⟨Z1588,(R (R Z5755 u106 106) u107 107),Z1588,Z1588⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7214,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5298,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1828,Z6731,Z1828,Z1828⟩,⟨(R u57 Z2948 57),Z7508,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z864,(R (R (R Z5433 u27 27) u91 91) u106 106),Z864,Z864⟩,⟨Z2196,(R Z6846 u28 28),Z2196,Z2196⟩,⟨Z3325,(R Z7753 u28 28),Z3325,Z3325⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4875 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5623 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 Z2547 121),(R (R Z7090 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨Z453,(R Z5203 u90 90),Z453,Z453⟩,⟨Z1638,(R Z5796 u107 107),Z1638,Z1638⟩,⟨Z2741,(R (R Z7273 u40 40) u104 104),Z2741,Z2741⟩,(R Z4060 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1865 u104 104),(R (R Z6759 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7542,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4396⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5457 u27 27) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2252,Z6883,Z2252,Z2252⟩,⟨Z3425,(R (R Z7824 u40 40) u104 104),Z3425,Z3425⟩,(R Z4771 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R (R Z5463 u27 27) u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2257,(R (R Z6896 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3446,(R (R Z7843 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z268,(R (R Z4890 u76 76) u117 117),Z268,Z268⟩,⟨Z1222,(R Z5649 u117 117),Z1222,Z1222⟩,⟨Z2582,(R (R Z7102 u40 40) u104 104),Z2582,Z2582⟩,Z3803⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5209 u27 27) u91 91),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5805 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2777 62),(R (R Z7285 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z720 7),(R (R Z5336 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R (R Z7559 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4801 u27 27) u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u109 Z2339 109),Z6955,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3563⟩,⟨⟨(R u71 Z319 71),(R (R Z4954 u27 27) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R Z5678 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2620,Z7148,Z2620,Z2620⟩,Z3862⟩,⟨⟨Z555,Z5241,Z555,Z555⟩,⟨Z1735,(R Z5871 u117 117),Z1735,Z1735⟩,⟨(R u56 Z2830 56),Z7409,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4260 u90 90)⟩,⟨⟨Z774,(R (R Z5376 u90 90) u106 106),Z774,Z774⟩,⟨Z1969,(R (R Z6801 u40 40) u104 104),Z1969,Z1969⟩,⟨(R Z3118 u128 128),Z7615,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4838 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5547 u106 106) u117 117),Z1114,Z1114⟩,⟨(R u109 Z2430 109),(R Z7043 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3653⟩,⟨⟨(R u7 Z336 7),Z5000,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5724 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2664,(R Z7192 u28 28),Z2664,Z2664⟩,Z3884⟩,⟨⟨(R u109 Z641 109),(R Z5276 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1813 u107 107),Z6694,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2935 57),(R (R Z7482 u40 40) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5414 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2083,Z6825,Z2083,Z2083⟩,⟨(R Z3234 u64 64),(R (R Z7723 u40 40) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨Z180,(R (R Z4861 u76 76) u106 106),Z180,Z180⟩,⟨(R u71 Z1161 71),(R Z5589 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2503 u128 128),(R Z7072 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3756⟩,⟨⟨(R u65 Z421 65),(R Z5047 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u91 91),(R (R Z5770 u106 106) u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7227,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z687,(R Z5308 u117 117),Z687,Z687⟩,⟨(R Z1839 u40 40),Z6737,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2955 121),Z7520,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4352 u27 27) u91 91)⟩,⟨⟨Z897,(R (R Z5443 u27 27) u91 91),Z897,Z897⟩,⟨Z2212,(R (R Z6864 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3353,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3353,Z3353⟩,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4783 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2261,Z6906,Z2261,Z2261⟩,⟨Z3458,Z7849,Z3458,Z3458⟩⟩,⟨⟨Z288,(R (R Z4922 u27 27) u91 91),Z288,Z288⟩,⟨(R Z1232 u120 120),Z5661,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2592,Z7114,Z2592,Z2592⟩,Z3823⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5213 u27 27) u91 91) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1689 65),(R Z5816 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7292,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4104⟩,⟨⟨(R u71 Z736 71),(R Z5352 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1920 u117 117),(R Z6783 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3045 121),(R Z7578 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4806 u27 27) u76 76) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1077,Z1077⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6982 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z324 71),(R (R Z4961 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5694 u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2635,Z7155,Z2635,Z2635⟩,Z3868⟩,⟨⟨Z564,(R Z5249 u107 107),Z564,Z564⟩,⟨Z1750,Z6111,Z1750,Z1750⟩,⟨(R (R Z2872 u117 117) u120 120),Z7421,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z787,(R (R Z5383 u90 90) u107 107),Z787,Z787⟩,⟨(R Z1974 u104 104),Z6806,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7627,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4843 u76 76),Z87,Z87⟩,⟨(R Z1123 u94 94),(R (R Z5555 u107 107) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u109 Z2443 109),Z7050,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3674⟩,⟨⟨(R u71 Z361 71),(R Z5014 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u20 Z2670 20),Z7202,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z3974 u76 76)⟩,⟨⟨Z653,(R (R Z5281 u107 107) u117 117),Z653,Z653⟩,⟨(R Z1817 u107 107),Z6717,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2151,Z6837,Z2151,Z2151⟩,⟨(R (R Z3258 u125 125) u128 128),Z7732,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4668⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4866 u76 76) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z5594 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2507,Z7078,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5777 u106 106),Z1606,Z1606⟩,⟨Z2706,Z7244,Z2706,Z2706⟩,(R Z4023 u76 76)⟩,⟨⟨Z696,(R (R (R Z5315 u27 27) u90 90) u91 91),Z696,Z696⟩,⟨Z1852,Z6746,Z1852,Z1852⟩,⟨(R u121 Z2962 121),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4364 u27 27) u91 91)⟩,⟨⟨(R Z913 u84 84),(R (R Z5448 u27 27) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2245,Z6868,Z2245,Z2245⟩,⟨Z3376,(R Z7768 u28 28),Z3376,Z3376⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6920,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3503⟩,⟨⟨Z293,(R (R (R Z4937 u27 27) u90 90) u91 91),Z293,Z293⟩,⟨(R u57 Z1242 57),(R Z5666 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2602,(R Z7128 u28 28),Z2602,Z2602⟩,Z3830⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5220 u27 27) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1701 65),Z5846,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2792 62),Z7303,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4206⟩,⟨⟨(R u71 Z745 71),(R Z5357 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6791,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z3092 u64 64),Z7586,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1092,(R (R Z5501 u27 27) u91 91),Z1092,Z1092⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z7011 u40 40) u104 104),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3593⟩,⟨⟨(R u71 Z328 71),Z4979,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R Z5704 u117 117),Z1461,Z1461⟩,⟨Z2645,(R (R Z7164 u40 40) u104 104),Z2645,Z2645⟩,Z3876⟩,⟨⟨(R Z621 u45 45),Z5261,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1759 u106 106),(R Z6493 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2876 u120 120),(R Z7445 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4288 u90 90)⟩,⟨⟨Z799,(R (R Z5389 u90 90) u107 107),Z799,Z799⟩,⟨(R u7 Z1995 7),Z6812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7632,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4849 u76 76) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5572,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7054,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u71 Z366 71),(R Z5019 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1581,(R Z5748 u117 117),Z1581,Z1581⟩,⟨(R u20 Z2676 20),(R (R Z7210 u40 40) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z674 u46 46),(R Z5294 u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1822,(R (R Z6726 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4334 u27 27) u91 91) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5429 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2161 u46 46),(R Z6842 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7750 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4691⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4871 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5613 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2535 121),(R Z7085 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨Z440,(R (R Z5198 u90 90) u106 106),Z440,Z440⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5784 u106 106) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2729,(R Z7254 u28 28),Z2729,Z2729⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5320 u27 27) u90 90) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1859,Z6753,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4384 u106 106)⟩,⟨⟨(R Z943 u27 27),(R (R Z5453 u27 27) u91 91),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2249,Z6878,Z2249,Z2249⟩,⟨Z3388,(R (R Z7810 u40 40) u104 104),Z3388,Z3388⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4797 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1051,Z1051⟩,⟨(R u109 Z2325 109),Z6934,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3528⟩,⟨⟨Z297,(R Z4946 u90 90),Z297,Z297⟩,⟨(R u121 Z1280 121),(R Z5671 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2611,(R Z7134 u28 28),Z2611,Z2611⟩,Z3858⟩,⟨⟨Z548,Z5233,Z548,Z548⟩,⟨Z1723,Z5855,Z1723,Z1723⟩,⟨(R (R Z2821 u117 117) u120 120),Z7398,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5371 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1956,(R Z6796 u28 28),Z1956,Z1956⟩,⟨Z3105,(R Z7596 u28 28),Z3105,Z3105⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4826 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),(R (R Z5508 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2401,Z7039,Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u71 Z332 71),(R Z4992 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),(R Z5715 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2660,Z7169,Z2660,Z2660⟩,Z3880⟩,⟨⟨(R u109 Z629 109),(R Z5270 u106 106),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1763 u106 106),(R (R (R Z6550 u28 28) u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7469 u40 40) u104 104),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z5402 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2019 71),Z6817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,(R Z7695 u28 28),Z3211,Z3211⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4854 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5582 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2481,Z7064,Z2481,Z2481⟩,Z3715⟩,⟨⟨(R u1 Z389 1),(R (R Z5025 u107 107) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1589,Z1589⟩,⟨(R u20 Z2681 20),Z7216,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4000 u76 76)⟩,⟨⟨Z679,(R Z5299 u117 117),Z679,Z679⟩,⟨Z1832,Z6732,Z1832,Z1832⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2198,(R Z6847 u28 28),Z2198,Z2198⟩,⟨Z3335,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3335,Z3335⟩,Z4730⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5634 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2556 u117 117),Z7091,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3786⟩,⟨⟨Z456,(R (R Z5204 u90 90) u117 117),Z456,Z456⟩,⟨Z1640,(R Z5797 u107 107),Z1640,Z1640⟩,⟨Z2743,(R (R Z7278 u40 40) u104 104),Z2743,Z2743⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1866 u104 104),Z6760,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7544,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4399⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5458 u27 27) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2253,Z6887,Z2253,Z2253⟩,⟨Z3427,(R (R Z7825 u40 40) u104 104),Z3427,Z3427⟩,(R Z4772 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22660 ok22660)
