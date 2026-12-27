import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s14299 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9150503897146556252218) (lf 548869) (lf 548869)) (node (lf 97318457409680) (lf 1044931881579905060) (lf 97318457409680) (lf 97318457409680)) (lf 66527500738601) (lf 900822184887795723)) (node (node (lf 81000834017446539126980612) (lf 8486511200076538052698) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4765294659) (lf 1007707) (lf 864774695634141208)) (node (node (lf 1677910037) (lf 1071978766232436744) (lf 1677910037) (lf 1677910037)) (lf 44535388921869) (lf 3375425) (lf 9150422815860589019164)) (node (node (lf 12013854883) (lf 882802294054748182) (lf 12013854883) (lf 12013854883)) (lf 122060489244826) (lf 900803497686532120) (lf 7084387488397454164012))) (node (node (node (lf 1597603) (lf 9150485886046581620800) (lf 1597603) (lf 1597603)) (node (lf 12416508055) (lf 909823893161197610) (lf 12416508055) (lf 12416508055)) (lf 16040902830) (lf 1035933476740448320)) (node (node (lf 1695879) (lf 96766151008264) (lf 1695879) (lf 1695879)) (lf 97926090784102505085681668) (lf 3227913) (lf 83569997676568)) (node (node (lf 32437673631771) (lf 792724803277864972) (lf 32437673631771) (lf 32437673631771)) (lf 14966972619) (lf 3391835) (lf 8265123215508996046876)) (node (node (lf 15503515811) (lf 765696601867157530) (lf 15503515811) (lf 15503515811)) (lf 6510223393) (lf 85770362912779) (lf 1116987273641803820))) (node (node (node (lf 11074183301) (lf 9150611986836148224064) (lf 11074183301) (lf 11074183301)) (node (lf 1531963) (lf 1044942878038360132) (lf 1531963) (lf 1531963)) (lf 811091) (lf 7114227723)) (node (node (lf 1204243) (lf 828743704423596040) (lf 1204243) (lf 1204243)) (lf 44535120453701) (lf 3326235) (lf 900803493995544600)) (node (node (lf 10537361557) (lf 675621310113693716) (lf 10537361557) (lf 10537361557)) (lf 1008921229322158224) (lf 3441009) (lf 125351036878888)) (node (node (lf 783720904639398026) (lf 7305676349792728727578) (lf 783720904639398026) (lf 783720904639398026)) (lf 13134604253569890156580) (lf 136347495235595) (lf 109959619084340))) (node (node (node (lf 900799099506311300) (lf 112158642438220) (lf 900799099506311300) (lf 900799099506311300)) (lf 1564735) (lf 991351) (lf 136348502524010)) (node (node (lf 46732801187861) (lf 6272631650169745866760) (lf 46732801187861) (lf 46732801187861)) (lf 114912455598217) (lf 3457325) (lf 8412697165899917639704)) (node (node (lf 14966579351) (lf 1044936278552674324) (lf 14966579351) (lf 14966579351)) (lf 794697) (lf 3441021) (lf 136347495596072)) (node (node (lf 11611185293) (lf 999892582073188384) (lf 11611185293) (lf 11611185293)) (lf 127008828350631) (lf 105557411659787) (lf 1035951066443415604)))) (node (node (node (node (lf 1138821) (lf 9150566947541339553850) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1071984265669705764) (lf 1466419) (lf 1466419)) (lf 7047028777) (lf 1035930178205564986)) (node (node (lf 7527046286980775231620) (lf 119855224012890) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 13624713411) (lf 1720444884832141374) (lf 1116976278524985368)) (node (node (lf 18143619751945) (lf 792716007184711692) (lf 18143619751945) (lf 18143619751945)) (lf 114912724033677) (lf 3506497) (lf 8486367050803601473564)) (node (node (lf 1351717) (lf 999895884366594070) (lf 1351717) (lf 1351717)) (lf 6510338139) (lf 83571339624459) (lf 9150485875051465343020))) (node (node (node (lf 1409359877) (lf 8486421113790339317824) (lf 1409359877) (lf 1409359877)) (node (lf 16577257623) (lf 8560181056392919564330) (lf 16577257623) (lf 16577257623)) (lf 131407076245678) (lf 105562176995392)) (node (node (lf 7600842271574581133446) (lf 122053643190304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 125907571875973) (lf 3260685) (lf 837753099212242968)) (node (node (lf 85232590957989897410068490) (lf 7453232280287582666764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 16040845519) (lf 3424613) (lf 8412724189696705167388)) (node (node (lf 57727112241189) (lf 909811792090497050) (lf 57727112241189) (lf 57727112241189)) (lf 1859683) (lf 102263909990440) (lf 1008908577555300404))) (node (node (node (lf 188423) (lf 918844280784126024) (lf 188423) (lf 188423)) (node (lf 11585104751532957843482) (lf 1044949475108126800) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2023635) (lf 1026943869403299936)) (node (node (lf 10403094675) (lf 792716006916276232) (lf 10403094675) (lf 10403094675)) (lf 4899528713) (lf 3178785) (lf 900803495471939608)) (node (node (lf 2214846491) (lf 7674521155976508391444) (lf 2214846491) (lf 2214846491)) (lf 14698569875) (lf 3252619) (lf 981886979388424232)) (node (node (lf 1417261) (lf 891809493577941018) (lf 1417261) (lf 1417261)) (lf 128108474179749) (lf 9329164328) (lf 119852807913524))) (node (node (node (lf 106507) (lf 119855223881812) (lf 106507) (lf 106507)) (lf 69823350956079) (lf 16712130791) (lf 702645107438092312)) (node (node (lf 85772108734610) (lf 792724803009429512) (lf 85772108734610) (lf 85772108734610)) (lf 8560226109437932765320) (lf 3424565) (lf 1026904286380720152)) (node (node (lf 53330676293661) (lf 6125012669280108625942) (lf 53330676293661) (lf 53330676293661)) (lf 598041) (lf 3359103) (lf 119855223881768)) (node (node (lf 11879702699) (lf 108863999754272) (lf 11879702699) (lf 11879702699)) (lf 9076870068535266394278) (lf 5637570571) (lf 1117018059967332404)))) (node (node (node (node (lf 1204359) (lf 9150593969139103825978) (lf 1204359) (lf 1204359)) (node (lf 1532083) (lf 891809494383247398) (lf 1532083) (lf 1532083)) (lf 136904835915977) (lf 102263037575179)) (node (node (lf 1302673) (lf 9150621013826612281444) (lf 1302673) (lf 1302673)) (lf 14161600707) (lf 3227907) (lf 8043555118842196099096)) (node (node (lf 84122774184073) (lf 6272586616372495335436) (lf 84122774184073) (lf 84122774184073)) (lf 5436465223) (lf 3342661) (lf 9150485866255372320796)) (node (node (lf 55528894341157) (lf 909828289865531414) (lf 55528894341157) (lf 55528894341157)) (lf 123160269373646) (lf 85765396856843) (lf 94566456393772))) (node (node (node (lf 4630683653) (lf 1035933474257272896) (lf 4630683653) (lf 4630683653)) (node (lf 1107986675349635222) (lf 891817191635730494) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 974965) (lf 1035937874518523976)) (node (node (lf 2214731785) (lf 15973351541) (lf 2214731785) (lf 2214731785)) (lf 1026932878448541828) (lf 3244303) (lf 9150422813661565763608)) (node (node (lf 1286173) (lf 891809492638416908) (lf 1286173) (lf 1286173)) (lf 6510223437) (lf 3424615) (lf 1116978477548781596)) (node (node (lf 1333122667058085924) (lf 792724804217389082) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 15504023779) (lf 9060384808) (lf 981890277923356724))) (node (node (node (lf 1368199) (lf 1117002666804412488) (lf 1368199) (lf 1368199)) (node (lf 855786745484361882) (lf 8191291221909447508030) (lf 855786745484361882) (lf 855786745484361882)) (lf 1728691) (lf 125353386131556)) (node (node (lf 12013723795) (lf 7453160220494521352200) (lf 12013723795) (lf 12013723795)) (lf 7047094345) (lf 3408169) (lf 8412634115505134338072)) (node (node (lf 2080595991) (lf 101165002129428) (lf 2080595991) (lf 2080595991)) (lf 778311) (lf 3449251) (lf 981890277923356712)) (node (node (lf 164929764409356) (lf 7453376403172240179226) (lf 164929764409356) (lf 164929764409356)) (lf 127558718357668) (lf 94563637493771) (lf 7114227764))) (node (node (node (lf 1155211) (lf 1117018059967332436) (lf 1155211) (lf 1155211)) (lf 1581121) (lf 1693419988264583272) (lf 702645110390882328)) (node (node (lf 1237015) (lf 855780695350951944) (lf 1237015) (lf 1237015)) (lf 99739700883462732043010058) (lf 3359035) (lf 7084324429206577840156)) (node (node (lf 87046201075363972919787536) (lf 7305604289999667413014) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 6510256153) (lf 3539327) (lf 125352782102568)) (node (node (lf 11745452199) (lf 999903577189629984) (lf 11745452199) (lf 11745452199)) (lf 7047274597) (lf 126453166161972) (lf 8456585268)))) (node (node (node (node (lf 1335435) (lf 1116994970625966138) (lf 1335435) (lf 1335435)) (node (lf 1387172460461703188) (lf 7674737338654227218470) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1630370142498865226) (lf 105558753935371)) (node (node (lf 1433739) (lf 1117018060370149476) (lf 1433739) (lf 1433739)) (lf 46734412161093) (lf 3482023) (lf 83568521281560)) (node (node (lf 828746454143238280) (lf 1071941383104970764) (lf 828746454143238280) (lf 828746454143238280)) (lf 14027448523) (lf 3342667) (lf 1008892084881096732)) (node (node (lf 125355399856260) (lf 7674737329858134196246) (lf 125355399856260) (lf 125355399856260)) (lf 122610177917086) (lf 85769020735499) (lf 9150593961442522431532))) (node (node (node (lf 11074084997) (lf 8412697187890150195264) (lf 11074084997) (lf 11074084997)) (node (lf 16711688377) (lf 1044943977013116998) (lf 16711688377) (lf 16711688377)) (lf 974899) (lf 1117004867103031372)) (node (node (lf 14026940557) (lf 5534653800828964536328) (lf 14026940557) (lf 14026940557)) (lf 927851487757353094) (lf 3227927) (lf 8043645190834743672856)) (node (node (lf 18143888187405) (lf 7453376395475658784780) (lf 18143888187405) (lf 18143888187405)) (lf 123709085573321) (lf 3457387) (lf 94566456066088)) (node (node (lf 58827831894059) (lf 7453232287984164061210) (lf 58827831894059) (lf 58827831894059)) (lf 57731139018789) (lf 125353386082344) (lf 109956800512052))) (node (node (node (lf 79790579942186610048679940) (lf 109959619362888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581229) (lf 8560226107782356140102) (lf 1581229) (lf 1581229)) (lf 958549) (lf 126450951569419)) (node (node (lf 29139004465171) (lf 96766150311944) (lf 29139004465171) (lf 29139004465171)) (lf 114912455614661) (lf 3309867) (lf 83569997938712)) (node (node (lf 6375858207) (lf 130851816079380) (lf 6375858207) (lf 6375858207)) (lf 794709) (lf 3219847) (lf 112155823800360)) (node (node (lf 95119232770189) (lf 765703198936973344) (lf 95119232770189) (lf 95119232770189)) (lf 131407277777063) (lf 1116987273641295883) (lf 1035947767908483124))) (node (node (node (lf 1155085) (lf 136347495776340) (lf 1155085) (lf 1155085)) (lf 12953575609) (lf 136905708339384) (lf 9150287705672744402968)) (node (node (lf 711652314142883974) (lf 891813890416492552) (lf 711652314142883974) (lf 711652314142883974)) (lf 981896882577490058) (lf 3506491) (lf 981870486713958428)) (node (node (lf 2886000675) (lf 936831191234117654) (lf 2886000675) (lf 2886000675)) (lf 12765696389844703002650) (lf 83571943833624) (lf 900814488306352172)) (node (node (lf 16040452263) (lf 792724804888477732) (lf 16040452263) (lf 16040452263)) (lf 7047274537) (lf 8456142859) (lf 9150449853951027707962))))) (node (node (node (node (node (lf 548883) (lf 1008908577555513402) (lf 548883) (lf 548883)) (node (lf 864788446912544912) (lf 130853696208932) (lf 864788446912544912) (lf 864788446912544912)) (lf 57731139051561) (lf 900822189384204346)) (node (node (lf 6346382602072256233604) (lf 9150593986731289870426) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5033730115) (lf 1007675) (lf 900803493189976088)) (node (node (lf 18143619768329) (lf 1071984263790657544) (lf 18143619768329) (lf 18143619768329)) (lf 42336231399437) (lf 3408193) (lf 864776895999770652)) (node (node (lf 15235080355) (lf 891809493309505558) (lf 15235080355) (lf 15235080355)) (lf 122060489179290) (lf 83571944095768) (lf 9150422824656682041388))) (node (node (node (lf 7158066364012550996100) (lf 900825487046672448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16577405095) (lf 909828291207708714) (lf 16577405095) (lf 16577405095)) (lf 131407076245678) (lf 105560230330379)) (node (node (lf 1433759) (lf 747674511809495052) (lf 1433759) (lf 1433759)) (lf 97926681115941660810297348) (lf 3178765) (lf 1116976278525083672)) (node (node (lf 32437539397651) (lf 828753600296828940) (lf 32437539397651) (lf 32437539397651)) (lf 16040714443) (lf 3318163) (lf 8412697168098940895260)) (node (node (lf 15503581351) (lf 101165404782618) (lf 15503581351) (lf 15503581351)) (lf 1843422) (lf 94567328481320) (lf 1116987274044571692))) (node (node (node (lf 13221798021) (lf 9150620994035402981440) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 936857586492899398) (lf 34638576050203) (lf 34638576050203)) (lf 811059) (lf 136347495596043)) (node (node (lf 1543675923) (lf 7305577260705321746440) (lf 1543675923) (lf 1543675923)) (lf 4899528773) (lf 3440925) (lf 8043681219631762702360)) (node (node (lf 10537361549) (lf 792716007721582612) (lf 10537361549) (lf 10537361549)) (lf 696403) (lf 3457393) (lf 136347495333928)) (node (node (lf 837765199746654346) (lf 7674611231267590848538) (lf 837765199746654346) (lf 837765199746654346)) (lf 13134604255219358924836) (lf 136348770959400) (lf 112155823800372))) (node (node (node (lf 900803497552822404) (lf 1117004866230616140) (lf 900803497552822404) (lf 900803497552822404)) (lf 35738356244527) (lf 8523800679) (lf 136347495776267)) (node (node (lf 46732801122309) (lf 792723703497785352) (lf 46732801122309) (lf 46732801122309)) (lf 128106595131529) (lf 3522861) (lf 8412724187497681911832)) (node (node (lf 35736342732825) (lf 8560181044298291658772) (lf 35736342732825) (lf 35736342732825)) (lf 991329) (lf 3473789) (lf 8456405032)) (node (node (lf 1433647) (lf 130853292556320) (lf 1433647) (lf 1433647)) (lf 135805726941383) (lf 105562444922932) (lf 1117015860944044084)))) (node (node (node (node (lf 1204357) (lf 981886981804605498) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 792727004045983782) (lf 3959857203) (lf 3959857203)) (lf 108807751456828358694338600) (lf 102261695397899)) (node (node (lf 81605370723245044590002182) (lf 1117012562812010586) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14161584323) (lf 14093884496544902398014) (lf 83571339755544)) (node (node (lf 2214797333) (lf 828744804203675660) (lf 2214797333) (lf 2214797333)) (lf 114362968260804) (lf 3522881) (lf 9150449837458353291292)) (node (node (lf 29140078370853) (lf 1044931880640380950) (lf 29140078370853) (lf 29140078370853)) (lf 8523620447) (lf 85764591550475) (lf 9150503889449974857772))) (node (node (node (lf 2483101701) (lf 9150503900445091135552) (lf 2483101701) (lf 2483101701)) (node (lf 855785096216887446) (lf 111063023878218) (lf 855785096216887446) (lf 855785096216887446)) (lf 3014760) (lf 105561572507659)) (node (node (lf 1140957193) (lf 127551201411104) (lf 1140957193) (lf 1140957193)) (lf 918844288368394372) (lf 3326221) (lf 8264979098121896673304)) (node (node (lf 6862900449933387776138) (lf 792727002301153292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1712209) (lf 3457381) (lf 9150593952646429409308)) (node (node (lf 57727112241161) (lf 6125057707475405668378) (lf 57727112241161) (lf 57727112241161)) (lf 6913040483) (lf 105562176487464) (lf 1116994970222805044))) (node (node (node (lf 581639) (lf 8486421118188385828936) (lf 581639) (lf 581639)) (node (lf 11585104749883086422042) (lf 1044957171689521246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 2023603) (lf 1117015861950873696)) (node (node (lf 12013707411) (lf 828744803935240200) (lf 12013707411) (lf 12013707411)) (lf 57729259986953) (lf 3211553) (lf 9150485864056349065240)) (node (node (lf 2214846487) (lf 828747003763834900) (lf 2214846487) (lf 2214846487)) (lf 119860928987282) (lf 3375481) (lf 1008908577555300392)) (node (node (lf 24741897609229) (lf 130853696127002) (lf 24741897609229) (lf 24741897609229)) (lf 127558718603460) (lf 94561490010123) (lf 123151745450036))) (node (node (node (lf 221195) (lf 123152416637012) (lf 221195) (lf 221195)) (lf 69823350956063) (lf 2040055) (lf 702645108243398680)) (node (node (lf 83572884127876) (lf 7010510420318724866056) (lf 83572884127876) (lf 83572884127876)) (lf 1044949476249747592) (lf 3473717) (lf 1035911485635477528)) (node (node (lf 53330676293657) (lf 792718206879088662) (lf 53330676293657) (lf 53330676293657)) (lf 991257) (lf 3383707) (lf 1117015860944044072)) (node (node (lf 11879702695) (lf 127555697704992) (lf 11879702695) (lf 11879702695)) (lf 9076843046387410583718) (lf 119856096297012) (lf 125352782102580)))) (node (node (node (node (lf 1335431) (lf 9150611983537613340730) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 1044931881714122790) (lf 1466531) (lf 1466531)) (lf 136904835899593) (lf 102263910547514)) (node (node (lf 1433745) (lf 1035953267077333092) (lf 1433745) (lf 1433745)) (lf 15235342531) (lf 3260675) (lf 8412490000317058220056)) (node (node (lf 101715094446217) (lf 828747003226963980) (lf 101715094446217) (lf 101715094446217)) (lf 6376005711) (lf 3211591) (lf 918820091528314908)) (node (node (lf 125905692565667) (lf 999900282413105174) (lf 125905692565667) (lf 125905692565667)) (lf 123160269373598) (lf 837755296490422283) (lf 8265123224305089069100))) (node (node (node (lf 4630814725) (lf 1116998268757901376) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287171734) (lf 891820490170613828) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 958563) (lf 109960223342664)) (node (node (lf 5436088337) (lf 15973417077) (lf 5436088337) (lf 5436088337)) (lf 6912811079) (lf 3260687) (lf 7379562404179991855128)) (node (node (lf 18143888236565) (lf 130853696012300) (lf 18143888236565) (lf 18143888236565)) (lf 5436448785) (lf 3309929) (lf 1116978477951549468)) (node (node (lf 10920940888539839889416) (lf 828753601236353050) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15369789635) (lf 5637472267) (lf 1008911876090232884))) (node (node (node (lf 1630343) (lf 109959619182664) (lf 1630343) (lf 1630343)) (node (lf 1581243) (lf 8191291225207982391364) (lf 1581243) (lf 1581243)) (lf 135255098540210) (lf 1117018060974129252)) (node (node (lf 14161207443) (lf 7674521149379438624776) (lf 14161207443) (lf 14161207443)) (lf 5436416009) (lf 3457321) (lf 981868287690965016)) (node (node (lf 4228112411) (lf 891794094777696276) (lf 4228112411) (lf 4228112411)) (lf 778263) (lf 3473785) (lf 1116998268757737512)) (node (node (lf 1351104630041640972) (lf 7674737332057157451802) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1892455) (lf 1008900880973791243) (lf 136347495596084))) (node (node (node (lf 1269899) (lf 125352782102612) (lf 1269899) (lf 1269899)) (lf 21475369022) (lf 16712122600) (lf 8043483061248158040088)) (node (node (lf 17044108140563) (lf 891809492369981448) (lf 17044108140563) (lf 17044108140563)) (lf 120410416455883) (lf 3391803) (lf 8043555121041219354652)) (node (node (lf 87046201075363972785569808) (lf 96767089836054) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 8120868937) (lf 702645113813434392) (lf 1117019159478976552)) (node (node (lf 12819226795) (lf 936856480001851424) (lf 12819226795) (lf 12819226795)) (lf 57731273498665) (lf 136348502523956) (lf 136347898544180)))) (node (node (node (node (lf 1597579) (lf 7527172407557188288576) (lf 1597579) (lf 1597579)) (node (lf 1387172460461588500) (lf 1071984265803923494) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1630370142498865194) (lf 1008911876090232843)) (node (node (lf 1695883) (lf 1117019159479009382) (lf 1695883) (lf 1695883)) (lf 55530505183301) (lf 3383707) (lf 981868287690702872)) (node (node (lf 101165338640520) (lf 101164465258508) (lf 101165338640520) (lf 101165338640520)) (lf 14966989007) (lf 3178833) (lf 1026906483659014172)) (node (node (lf 1026915284114751620) (lf 1071965573032230934) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1843297) (lf 1116978477548142599) (lf 9150611975841031946284))) (node (node (node (lf 13221568645) (lf 8486484164185122619456) (lf 13221568645) (lf 13221568645)) (node (lf 16711622809) (lf 130855172702278) (lf 16711622809) (lf 16711622809)) (lf 1007715) (lf 123154362794068)) (node (node (lf 11879456905) (lf 5534689829625983565832) (lf 11879456905) (lf 11879456905)) (lf 1035941177416278150) (lf 3277079) (lf 8412580072309605793816)) (node (node (lf 10477894764999764770828) (lf 7674737324360576057356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 123709085556937) (lf 3539307) (lf 5637570600)) (node (node (lf 58827831861283) (lf 7674593216869081333786) (lf 58827831861283) (lf 58827831861283)) (lf 13134604255219359170628) (lf 125353654517800) (lf 1008916274136809524))) (node (node (node (lf 79791760533807327459983364) (lf 1117002667207360584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1581213) (lf 958517) (lf 1117019160754192486)) (node (node (lf 29139004497941) (lf 101164196823048) (lf 29139004497941) (lf 29139004497941)) (lf 110514274869385) (lf 3375405) (lf 1116976278525345816)) (node (node (lf 10671579287) (lf 792723704303091732) (lf 10671579287) (lf 10671579287)) (lf 696393) (lf 3375485) (lf 123151745450024)) (node (node (lf 11611234445) (lf 96768163627040) (lf 11611234445) (lf 11611234445)) (lf 128108608413863) (lf 1116987274916986924) (lf 1117012562409111604))) (node (node (node (lf 42334217805837) (lf 8456585300) (lf 42334217805837) (lf 42334217805837)) (lf 106115691389105) (lf 16712007864) (lf 774702701744554008)) (node (node (lf 1253401) (lf 936849886690279432) (lf 1253401) (lf 1253401)) (lf 981897982089117834) (lf 3522875) (lf 1008892084880834588)) (node (node (lf 11208532131) (lf 792727002972241942) (lf 11208532131) (lf 11208532131)) (lf 122610245066907) (lf 837753097467133963) (lf 1008900880973856812)) (node (node (lf 16040583343) (lf 1071947981785448484) (lf 16040583343) (lf 16040583343)) (lf 66527500754985) (lf 9329164340) (lf 900822185693216826))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970223018042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105564995960976) (lf 1044936279626416164) (lf 105564995960976) (lf 105564995960976)) (lf 8121032777) (lf 102260219002891)) (node (node (lf 7526974222789667537028) (lf 9150612001129799385178) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5033746499) (lf 25502367860) (lf 83568521183256)) (node (node (lf 2214797335) (lf 828743704692031500) (lf 2214797335) (lf 2214797335)) (lf 44535388872717) (lf 3440961) (lf 8043645193033766928412)) (node (node (lf 12013887651) (lf 909823891819020310) (lf 12013887651) (lf 12013887651)) (lf 120410617757850) (lf 1008889888475185176) (lf 8043645201829859950636))) (node (node (node (lf 1089541) (lf 918839882737614912) (lf 1089541) (lf 1089541)) (node (lf 12013854871) (lf 999900283755282474) (lf 12013854871) (lf 12013854871)) (lf 16040706222) (lf 1116998269764829248)) (node (node (lf 1695903) (lf 81372115107860) (lf 1695903) (lf 1695903)) (lf 125907571876035) (lf 3195149) (lf 83571339853848)) (node (node (lf 50031738724379) (lf 7010510422517748121612) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3514795) (lf 8486484144393913319452)) (node (node (lf 1035923583015338118) (lf 855768595756744730) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15101313232) (lf 9328558120) (lf 900822184887795764))) (node (node (node (lf 1105927) (lf 1116998268758081600) (lf 1105927) (lf 1105927)) (node (lf 11585104751532957909034) (lf 1044943977549987910) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 679987) (lf 8456405003)) (node (node (lf 1812127763) (lf 5682272789415183171592) (lf 1812127763) (lf 1812127763)) (lf 57729259987013) (lf 3490077) (lf 8412616101106624823320)) (node (node (lf 10537312397) (lf 828744804740546580) (lf 10537312397) (lf 10537312397)) (lf 745555) (lf 3482023) (lf 8456142888)) (node (node (lf 837764100167843978) (lf 8191120065332397817882) (lf 837764100167843978) (lf 837764100167843978)) (lf 128108474425509) (lf 9060728872) (lf 1008918473160097844))) (node (node (node (lf 900803498022609030) (lf 1035947767908483156) (lf 900803498022609030) (lf 900803498022609030)) (lf 35738356244511) (lf 1040503) (lf 136348770959466)) (node (node (lf 83418980732527781374738436) (lf 7010501413119470108680) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 128107132035209) (lf 3375413) (lf 8486529178191163850776)) (node (node (lf 53328528777241) (lf 8191291198819703324692) (lf 53328528777241) (lf 53328528777241)) (lf 794649) (lf 3506557) (lf 1008926169741606952)) (node (node (lf 3154468903) (lf 108863462883360) (lf 3154468903) (lf 3154468903)) (lf 135805726941351) (lf 109960223064116) (lf 123153758814260)))) (node (node (node (node (lf 1335429) (lf 8412724206189379584058) (lf 1335429) (lf 1335429)) (node (lf 3557187619) (lf 828755801064947750) (lf 3557187619) (lf 3557187619)) (lf 136904835916005) (lf 1116994970222804999)) (node (node (lf 1187979) (lf 9150621011627589025888) (lf 1187979) (lf 1187979)) (lf 15235326147) (lf 1720444884831944766) (lf 774702702281457688)) (node (node (lf 1677893641) (lf 7674521151578461880332) (lf 1677893641) (lf 1677893641)) (lf 114362968211596) (lf 3547567) (lf 7527172387765978988572)) (node (node (lf 55528357437477) (lf 130853696094230) (lf 55528357437477) (lf 55528357437477)) (lf 8523604059) (lf 774704900767711243) (lf 1008900880974118956))) (node (node (node (lf 1409392645) (lf 1008911876090396736) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974287270054) (lf 127555698294888) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 3014736) (lf 1008916276754251848)) (node (node (lf 2214731789) (lf 96768030105636) (lf 2214731789) (lf 2214731789)) (lf 8412634141899923931268) (lf 3162383) (lf 8412553050711841521688)) (node (node (lf 8043492070650799079562) (lf 7453250294686092181516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436465229) (lf 3539301) (lf 9150611967044938924060)) (node (node (lf 57727112224777) (lf 7305649328194964455450) (lf 57727112224777) (lf 57727112224777)) (lf 7181475939) (lf 105562444922920) (lf 900825483422728244))) (node (node (node (lf 1122439) (lf 1026930672914825288) (lf 1122439) (lf 1122439)) (node (lf 12819325083) (lf 130857454469224) (lf 12819325083) (lf 12819325083)) (lf 1859795) (lf 123153758814219)) (node (node (lf 14161191059) (lf 7231799291609604079624) (lf 14161191059) (lf 14161191059)) (lf 44535120437257) (lf 3244321) (lf 900803496814116888)) (node (node (lf 4228128799) (lf 7305604288900155785236) (lf 4228128799) (lf 4228128799)) (lf 5704818709) (lf 3408249) (lf 1116994970222805032)) (node (node (lf 1351104630041640972) (lf 909828290133966874) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 127558718603428) (lf 837764092583575563) (lf 125351037141044))) (node (node (node (lf 352267) (lf 1117015860944044116) (lf 352267) (lf 352267)) (lf 11732696719070832476190) (lf 2023655) (lf 7084252369413516525592)) (node (node (lf 85771907383428) (lf 1071947979906400264) (lf 85771907383428) (lf 85771907383428)) (lf 1663051) (lf 3506485) (lf 1116976278928293912)) (node (node (lf 87045020344130017658339344) (lf 828747003898052630) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6510256201) (lf 3408255) (lf 1035953265466703912)) (node (node (lf 12819243183) (lf 909831583300042784) (lf 12819243183) (lf 12819243183)) (lf 9076870068535266164902) (lf 123154362794036) (lf 1117019159478976564)))) (node (node (node (node (lf 1597575) (lf 9150620990736868098106) (lf 1597575) (lf 1597575)) (node (lf 1466515) (lf 891813892429758502) (lf 1466515) (lf 1466515)) (lf 136355080093896) (lf 900825487650652224)) (node (node (lf 1695889) (lf 1117018059967381604) (lf 1695889) (lf 1695889)) (lf 15235375299) (lf 3293443) (lf 774702707247513624)) (node (node (lf 84122707067016) (lf 7305604284502109274124) (lf 84122707067016) (lf 84122707067016)) (lf 5302214727) (lf 3227975) (lf 9150503880653881835548)) (node (node (lf 94569074278532) (lf 1044936278686892054) (lf 94569074278532) (lf 94569074278532)) (lf 1008928926708908190) (lf 85770967351324) (lf 981879283881033772))) (node (node (node (lf 9463472261) (lf 105561572671552) (lf 9463472261) (lf 9463472261)) (node (lf 1107989973884518550) (lf 936857585956028486) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1007735) (lf 1117002667811340360)) (node (node (lf 9731940489) (lf 130854635348030) (lf 9731940489) (lf 9731940489)) (lf 98531217785703672605851654) (lf 3227925) (lf 7527136356769936703512)) (node (node (lf 18143888236557) (lf 891813890684928012) (lf 18143888236557) (lf 18143888236557)) (lf 6510223433) (lf 3359083) (lf 94563637493800)) (node (node (lf 1400875) (lf 7231871359099246788634) (lf 1400875) (lf 1400875)) (lf 15369789603) (lf 9328820264) (lf 1116998268757737524))) (node (node (node (lf 1122313) (lf 981894678385999944) (lf 1122313) (lf 1122313)) (node (lf 1532077) (lf 8560199086184591867974) (lf 1532077) (lf 1532077)) (lf 991349) (lf 1117018061242564708)) (node (node (lf 14161240211) (lf 8191029983444245594120) (lf 14161240211) (lf 14161240211)) (lf 57729796874249) (lf 3522857) (lf 1008889885857841176)) (node (node (lf 6375596059) (lf 936830091722489876) (lf 6375596059) (lf 6375596059)) (lf 581655) (lf 3539321) (lf 109956800512040)) (node (node (lf 164929764360204) (lf 8560181047596826542106) (lf 164929764360204) (lf 164929764360204)) (lf 57731273252903) (lf 1026915282369413164) (lf 8456405044))) (node (node (node (lf 1400971) (lf 126450951569492) (lf 1400971) (lf 1400971)) (lf 175926223028256) (lf 136905708339384) (lf 8264843990133075312664)) (node (node (lf 10256524826167014998022) (lf 1044931879700856840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8043708269824413548682) (lf 3440955) (lf 9150359765465805717532)) (node (node (lf 2617548835) (lf 101165136347158) (lf 2617548835) (lf 2617548835)) (lf 5704851481) (lf 83565568262155) (lf 136347495776296)) (node (node (lf 16040452267) (lf 999906875724562464) (lf 16040452267) (lf 16040452267)) (lf 8121032807) (lf 136347495333899) (lf 8043645209526441345082)))) (node (node (node (node (lf 1335443) (lf 900825484228100160) (lf 1335443) (lf 1335443)) (node (lf 12416606375) (lf 855780697632653354) (lf 12416606375) (lf 12416606375)) (lf 1630370142498668586) (lf 1026926277485690944)) (node (node (lf 1302663) (lf 1117019159881777254) (lf 1302663) (lf 1302663)) (lf 55531042054213) (lf 3178761) (lf 1008889885857579032)) (node (node (lf 101165338624136) (lf 891789696731185164) (lf 101165338624136) (lf 101165338624136)) (lf 16040730831) (lf 3424597) (lf 1116978477548601372)) (node (node (lf 125355869642884) (lf 7674755344256643710998) (lf 125355869642884) (lf 125355869642884)) (lf 6510338129) (lf 1116978477548142603) (lf 1026915281496997932))) (node (node (node (lf 10000375941) (lf 9150566950839874437184) (lf 10000375941) (lf 10000375941)) (node (lf 136902151184537) (lf 130857454403688) (lf 136902151184537) (lf 136902151184537)) (lf 1007699) (lf 125353386082388)) (node (node (lf 14026940553) (lf 666607513789169672) (lf 14026940553) (lf 14026940553)) (lf 1035941177349128326) (lf 3293463) (lf 9150449835259330035736)) (node (node (lf 1279038238836817932) (lf 8560181039900245147660) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 941365585509941392) (lf 3285391) (lf 119852807651368)) (node (node (lf 90067113590792198824411146) (lf 1071947981114359834) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13134604255219359170596) (lf 126453166161960) (lf 1035937872303685684))) (node (node (node (lf 110511187435657) (lf 1026932871938080844) (lf 110511187435657) (lf 110511187435657)) (lf 1417373) (lf 8523817079) (lf 126452293746699)) (node (node (lf 46731190542357) (lf 891787497707929608) (lf 46731190542357) (lf 46731190542357)) (lf 114912455614601) (lf 3391789) (lf 83571340115992)) (node (node (lf 12819095707) (lf 792724803814735892) (lf 12819095707) (lf 12819095707)) (lf 991317) (lf 3391869) (lf 125351037141032)) (node (node (lf 11879686309) (lf 891803990382395424) (lf 11879686309) (lf 11879686309)) (lf 131407143526599) (lf 94566456066059) (lf 119855223881780))) (node (node (node (lf 80999653353768227677749252) (lf 136347898544212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953526449) (lf 1040507) (lf 83566373699608)) (node (node (lf 18143619768341) (lf 8191246156226359771144) (lf 18143619768341) (lf 18143619768341)) (lf 1679437) (lf 3162431) (lf 1116978477548339228)) (node (node (lf 11476967587) (lf 101166882144278) (lf 11476967587) (lf 11476967587)) (lf 122610245001371) (lf 864774695634010123) (lf 1116987273641361452)) (node (node (lf 864788446912544912) (lf 101166882258980) (lf 864788446912544912) (lf 864788446912544912)) (lf 8121032805) (lf 864793387331960843) (lf 8265042167208377647162))))) (node (node (node (node (node (lf 1106053) (lf 8412697184591615311930) (lf 1106053) (lf 1106053)) (node (lf 105564995944592) (lf 7674737337554715590692) (lf 105564995944592) (lf 105564995944592)) (lf 8121032745) (lf 1026922978950807610)) (node (node (lf 7527046280383705464964) (lf 1026940570264436826) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 13356277955) (lf 1720444884832141406) (lf 1026904284635398168)) (node (node (lf 1677910025) (lf 7305577262904345001996) (lf 1677910025) (lf 1677910025)) (lf 114912724082829) (lf 3473729) (lf 8412580074508629049372)) (node (node (lf 15235113123) (lf 936845489583292438) (lf 15235113123) (lf 15235113123)) (lf 1826911) (lf 1116976279532273688) (lf 9150449846254446313516))) (node (node (node (lf 872488965) (lf 8412634137495366893632) (lf 872488965) (lf 872488965)) (node (lf 12819161239) (lf 7674737340853250474026) (lf 12819161239) (lf 12819161239)) (lf 131407076245678) (lf 1116998270033264704)) (node (node (lf 1695919) (lf 96766956363796) (lf 1695919) (lf 1695919)) (lf 125907840344261) (lf 3244301) (lf 7379535382582227583000)) (node (node (lf 85232590831888008332066826) (lf 7305658327697637818380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040714439) (lf 3391845) (lf 9150566931048665137180)) (node (node (lf 22542605918217) (lf 891797393312579610) (lf 22542605918217) (lf 22542605918217)) (lf 1843408) (lf 102258474024971) (lf 981886979388424244))) (node (node (node (lf 73735) (lf 1116998269160849472) (lf 73735) (lf 73735)) (node (lf 11585104751532957909018) (lf 130855172767814) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2023651) (lf 1117012563684425818)) (node (node (lf 10134659219) (lf 675614713043927048) (lf 10134659219) (lf 10134659219)) (lf 5436416071) (lf 3522845) (lf 8486403077401597247512)) (node (node (lf 86321998758028) (lf 7305586274501646270484) (lf 86321998758028) (lf 86321998758028)) (lf 14698569923) (lf 3539313) (lf 102260219002920)) (node (node (lf 837765199679471754) (lf 1071950180137648154) (lf 837765199679471754) (lf 837765199679471754)) (lf 125909316706469) (lf 8456044555) (lf 1117004865827602484))) (node (node (node (lf 1138699) (lf 1117012562409111636) (lf 1138699) (lf 1138699)) (lf 69823350956091) (lf 974951) (lf 136348771008632)) (node (node (lf 702645114753925252) (lf 1071946880394756104) (lf 702645114753925252) (lf 702645114753925252)) (lf 936859236700815496) (lf 3391797) (lf 9150611964845915668504)) (node (node (lf 35736342732817) (lf 693636808134836246) (lf 35736342732817) (lf 35736342732817)) (lf 991305) (lf 3539325) (lf 1117012562409111592)) (node (node (lf 4228243499) (lf 127555160834080) (lf 4228243499) (lf 4228243499)) (lf 9076870068535266394310) (lf 9060384820) (lf 1035953265466703924)))) (node (node (node (node (lf 1597573) (lf 8486511182484352008250) (lf 1597573) (lf 1597573)) (node (lf 3557187603) (lf 101166882275366) (lf 3557187603) (lf 3557187603)) (lf 128108608659657) (lf 1116994971498381370)) (node (node (lf 1187975) (lf 1117015861346893920) (lf 1187975) (lf 1187975)) (lf 13624729795) (lf 3195139) (lf 7379472332187444281368)) (node (node (lf 2214797321) (lf 6125012663782550487052) (lf 2214797321) (lf 2214797321)) (lf 5436465227) (lf 3178821) (lf 900805693018800156)) (node (node (lf 55528894308389) (lf 891813891356016662) (lf 55528894308389) (lf 55528894308389)) (lf 8523604047) (lf 85770967089180) (lf 1116987273641623596))) (node (node (node (lf 4630618117) (lf 1026926274868314176) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974287270038) (lf 15973417136) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 24696914000) (lf 1026930675263766600)) (node (node (lf 5435957261) (lf 127555160940648) (lf 5435957261) (lf 5435957261)) (lf 1026930679425286276) (lf 3211535) (lf 8486340027006813945880)) (node (node (lf 8043618172539877081226) (lf 1071950179198124044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 5436448841) (lf 3408231) (lf 9150620974244193681436)) (node (node (lf 1333088032240467976) (lf 6272640667264605274138) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7181492323) (lf 109960223064104) (lf 105558753935412))) (node (node (node (lf 1237127) (lf 1035937872303784008) (lf 1237127) (lf 1237127)) (node (lf 12550758555) (lf 8560181067388035842110) (lf 12550758555) (lf 12550758555)) (lf 1859763) (lf 1035953267949748324)) (node (node (lf 10403111059) (lf 7305586267904576503816) (lf 10403111059) (lf 10403111059)) (lf 4899512329) (lf 3375401) (lf 918817892505059352)) (node (node (lf 6375612447) (lf 96766955618324) (lf 6375612447) (lf 6375612447)) (lf 12544308434414017740820) (lf 3424633) (lf 105558753935400)) (node (node (lf 164929764409380) (lf 7305793443383040573466) (lf 164929764409380) (lf 164929764409380)) (lf 125909249589412) (lf 864785690750451723) (lf 126450682986548))) (node (node (node (lf 614411) (lf 123153758814292) (lf 614411) (lf 614411)) (lf 864796144299262110) (lf 2039929) (lf 7379400274593406222360)) (node (node (lf 85772108734596) (lf 101166882029576) (lf 85772108734596) (lf 85772108734596)) (lf 58829979623499) (lf 3522869) (lf 1116978477548240924)) (node (node (lf 87046200935750735069642768) (lf 7010456384819777716246) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8120967253) (lf 3473791) (lf 1117018059967332392)) (node (node (lf 16040468655) (lf 936853181466918944) (lf 16040468655) (lf 16040468655)) (lf 1908841) (lf 125353654517812) (lf 136347495776308)))) (node (node (node (node (lf 1204363) (lf 1116994970223198266) (lf 1204363) (lf 1204363)) (node (lf 1387172460461703204) (lf 909828290939273254) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 136355080077512) (lf 105562176651328)) (node (node (lf 1302667) (lf 125352782151780) (lf 1302667) (lf 1302667)) (lf 1613893) (lf 3449251) (lf 900803493190074392)) (node (node (lf 101165338640532) (lf 7453178237092054122508) (lf 101165338640532) (lf 101165338640532)) (lf 6375989319) (lf 3244363) (lf 981870486714220572)) (node (node (lf 125355869642914) (lf 7305766419586253045782) (lf 125355869642914) (lf 125355869642914)) (lf 123160269275294) (lf 85767544340491) (lf 9150566939844758159404))) (node (node (node (lf 10000343173) (lf 8265123235300205346880) (lf 10000343173) (lf 10000343173)) (node (lf 12953526425) (lf 999907980739330118) (lf 12953526425) (lf 12953526425)) (lf 974947) (lf 1117004865827602439)) (node (node (lf 11879456909) (lf 130856782831710) (lf 11879456909) (lf 11879456909)) (lf 127007486189767) (lf 3162391) (lf 864774696976515096)) (node (node (lf 15944730714125) (lf 1044936278015803404) (lf 15944730714125) (lf 15944730714125)) (lf 101553310987325458780586000) (lf 3391851) (lf 1116987273641295912)) (node (node (lf 58827831877675) (lf 7305658335394219212826) (lf 58827831877675) (lf 58827831877675)) (lf 1876069) (lf 123154362794024) (lf 918844280247222324))) (node (node (node (lf 40134926082057) (lf 9150611991234194735176) (lf 40134926082057) (lf 40134926082057)) (node (lf 1532061) (lf 8191291226307494019142) (lf 1532061) (lf 1532061)) (lf 958565) (lf 125353654730852)) (node (node (lf 1220629) (lf 6051225685288554807304) (lf 1220629) (lf 1220629)) (lf 7047028745) (lf 3244331) (lf 1026904284635758616)) (node (node (lf 4228112407) (lf 999880487445200916) (lf 4228112407) (lf 4228112407)) (lf 6375923735) (lf 3187075) (lf 1117002666804314152)) (node (node (lf 97318390292621) (lf 96768029392928) (lf 97318390292621) (lf 97318390292621)) (lf 13208400238713586335814) (lf 1035922481624170540) (lf 1026940568519524404))) (node (node (node (lf 1663115) (lf 1117019159478976596) (lf 1663115) (lf 1663115)) (lf 21475368992) (lf 16712122552) (lf 8412417942723020161048)) (node (node (lf 10268893331) (lf 130853695979528) (lf 10268893331) (lf 10268893331)) (lf 927853687049044106) (lf 3473723) (lf 85767544537116)) (node (node (lf 2885984291) (lf 855766396733489174) (lf 2885984291) (lf 2885984291)) (lf 52232909840411) (lf 774702701744422923) (lf 136347898544168)) (node (node (lf 12819226791) (lf 1044943972181000224) (lf 12819226791) (lf 12819226791)) (lf 7047274569) (lf 136348770959412) (lf 8486367067296275890234)))) (node (node (node (node (lf 1597587) (lf 900825485704495168) (lf 1597587) (lf 1597587)) (node (lf 12819308711) (lf 891809494651682858) (lf 12819308711) (lf 12819308711)) (lf 16040902862) (lf 1035933476472012864)) (node (node (lf 1433735) (lf 136347898544234) (lf 1433735) (lf 1433735)) (lf 55531042086981) (lf 3211529) (lf 1026904284635496472)) (node (node (lf 1269787) (lf 6272640659568023879692) (lf 1269787) (lf 1269787)) (lf 13893198023) (lf 3490133) (lf 85770363371548)) (node (node (lf 1368103) (lf 8191291199919214952470) (lf 1368103) (lf 1368103)) (lf 6510338081) (lf 1116978478823964700) (lf 9150620983040286703660))) (node (node (node (lf 11074117765) (lf 8412724209487914467392) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261784) (lf 909831590682116158) (lf 136352328261784) (lf 136352328261784)) (lf 1007667) (lf 126450682986507)) (node (node (lf 14027202705) (lf 792714907404632072) (lf 14027202705) (lf 14027202705)) (lf 1646665) (lf 3277083) (lf 7527172385566955733016)) (node (node (lf 1279039888305586188) (lf 8560199054298754662412) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1008921229322190992) (lf 3408241) (lf 123151745187880)) (node (node (lf 6862972516324592599178) (lf 828755800259641370) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 107598678058756990325784612) (lf 136348502523944) (lf 1117002666804314164))) (node (node (node (lf 684626317392527492) (lf 1117004865827668044) (lf 684626317392527492) (lf 684626317392527492)) (lf 105565599924380) (lf 8121147495) (lf 126453166358630)) (node (node (lf 46732801155093) (lf 6125057697579801018376) (lf 46732801155093) (lf 46732801155093)) (lf 128106595147913) (lf 3440941) (lf 8265123213309972791320)) (node (node (lf 14966579355) (lf 1044931880506163220) (lf 14966579355) (lf 14966579355)) (lf 696345) (lf 3416479) (lf 126450682986536)) (node (node (lf 97318390243469) (lf 909818389160312864) (lf 97318390243469) (lf 97318390243469)) (lf 131407143526567) (lf 102258474123275) (lf 1026943867054456884))) (node (node (node (lf 81000833945388945089052676) (lf 8412724223781565628506) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115624272048) (lf 1007723) (lf 837753097467265048)) (node (node (lf 13745439023113) (lf 1071965572092706824) (lf 13745439023113) (lf 13745439023113)) (lf 44535388921925) (lf 3350935) (lf 8043618171436002656284)) (node (node (lf 11476983971) (lf 855780696290476054) (lf 11476983971) (lf 11476983971)) (lf 120410684874907) (lf 900803497418096664) (lf 94566456131628)) (node (node (lf 105564995961004) (lf 891809494249029668) (lf 105564995961004) (lf 105564995961004)) (lf 7047258153) (lf 900822189115768890) (lf 9150485882748046737466))))))
set_option maxRecDepth 524288 in
private def p14299 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b0424245ef94da2a422ddc5ef031606442dd45ef8b4a06342f74ae1875a0ef256fc40708e12b761ff83bc95b70ffc2e14ad98a86158256bc5610a560eea49cc93908352b562b08ad3893210b2568c48302d909162418244959f082c53c4acd83e205fc0d24acb83d627d2564c45b02d909160db854b151209120c3c185030e114a4fac17b034926d64dc83031369154e1ce83a113e914862318488895b10ac24c855286f314841bc40e5806203920dec4ad03792b1e021802282ef05dc0e581bc840f11b4229400d814e02540d2800d00c107fe103809303fd141653b85048e831d043a183ff0fd11d0620383fd0e812b161fc842a95870eac1de40ef819204aa074c0ef001603a232ec4130cb311ac239463f8cba11f4037806d0cb21074299863f067f11642b040b981720cfa560c4c702792afe22d8560957b158424c842e957702e40434ab988e6111c1e64ab78a3e158a55ac47d02d92a761338248950f152c155c51108390a2e22683cd0796010c14582aa89eb13d453b8a7c87670ed41d98022927f038409e49398a661582125c54b04162a24125456b8416092a2b3c00b032901060208198896f00b402480ad00fa03d425b84a280fb04e403e42cf85920b3c5194423806a021218ec1ef063a108a1f1c15b019e04aa1eec07d0aa205ba149c3dd07c6114a148c2930522114a2b2c25d03f902fe05f82048abf02ec29ac0370a69156612b826e8aaf05bc03f8551894a132a192c32505711526182807e8a8b24e41ea893e8a7b0e840b745399512152a143c2870571132604584c881cb0d34072453582262a0a1e0ca6f078112761e482ae816f09c405b444b890a142c13a428d851a0a2c22940c580b2127406242338936121a115c22b089608ca298c0690a79139623e84e481eb052c07a452980d22a7202cc04700b1016e023805a883b11fc20e441b88fe106a20cc47f08310efe22b83be8783115c1e0408180d20202093c06b024d04a60358128856b012c15a407d80d201f2178c06f05e101fe034807e8433116c10c421b88b6086a1a7c459069d085e22d821688e31154238448788fa121a122c48304890de624083788497120c125424989060922123c483048d122623e8488891b11f424643c388ae0f0a1ddc45707750ef622b83bc80bf013c02f45258aa214c2286c5510a5113762af84dc8923152424844b58a9212d2045c5570115142e286850a89f7143427d44ef8a1a13ba271c50d09c5135628684d4898f1434263451f8a4a147a262c525098914ce2a285388a57151429545118ad614d227fc4ff0a21148e2918532891f156424744858ace12122b1c565090915862b18484892b15842424005892a0012249c493000912462488004891f123c00240c5818a01245434ab3816a00d45414a9188b62a42245c47d0915070603a81c085eb01dc17a408980e20222043c071010d0bde03b82f685f301dc17c41a580a206920e3c075038d06fe03a81be838701d40e14a6380ea298a0e2c075038901960268064810b01c4042408380e2020a07cc04f01f101860268060825b01cc096412b80e604aa15dc053057529a601c8a68956313ac270c54509c10af602982bc8a3313fc28c4a75807229d202fc03700bd03d606180fd01e92abe11b8204955b07ac1004aab82f60662554c091012a0e62532c07514c907d60fa8428954f013401c80608a7b14f4040405f8222017a552c323153d2a8e17e833c85f701dc17d4aa186522a7e0fc8424953b009c04044d7812a0812256c4a109ad02de08180b6811712b40454a9b84c208d2015c047034e00ac02c4a99814a028c21244af800a022c257848e89b3148c26c453d8a7a022a0bec17d032907b60ae81ed04dd06f603681bc89a706c42698552952711545494a9784ce09ca2aec56d09e7157c279416d8abe157424240b7808e02c40a5816d01ea12e4266403f80e202dc0ef803e952b11c4242854d0abe1572269c54509a52a4e22e84708a4315b42af85208a9f15442a74a7d88b6082c10c44f184e629f4278448b88ca0e2c2454a918416085a28ac0b50a292a3e0fd8424951b05ec0ca44a18a921282545c04901e92a262b584f0894b1564252403f807e020a29ec4ad0aae128a28ac071006a020a258c08b056a12c425dc5490a2912ce259808a8973152425c44b3896612ec07a44b78aae12da25fc53d097d2a1e0a880f4950b103c0cc4a83809a017a257c559095d1326264816e893b12dc2ab849c8a6f15b40cec55f0a6d065e0cb800d0339018e02680628ad315bc2a1c42b093312642a142e180760b822adc489093715a424d854b8ab61212097c073025d139622e854a8307139427841818302060c2294a818a9a139e2af84e6892f153c24b850504e529fe235823908ed29f624d850094f711f424544e989d209d424b850489cb15ac2724a79843229b62428a6d09d114762a8851c94ef154427441c183e2070253ac04d0176017a27ec55709f90ae602982b8897714f425d4a73813602840114a7188ae0f0c537c4850a5229b62a8856094d711a423c4a69809a02ec030439383de109a1c8c393014a0e42170c04d017a0b840304a67890a09cc2ae855f0a0529960fa81c294c705fc0df4a6188aa11c41de854d0a4f157c2934a5f839e297624284e10a8a158a2a5c4710912152c52dc56b0ad1) (q (ReplayFast.packedGroup 6 0xf4200fc01d003e071c05382fa8043028c052802082bb07cc0ae826e8a53120c22d8ace852b0a5414483ca8043071c01082fa82b70a9c573412d82b6033c09644e582da12542a68a770bda11c226fc0e104350b5e20682d689972adc1a7449f88c6121a247c3ad03c9114653b821a87af038406f866c830715ac0c18a9085670acc1eb442384ce204a210c45508b21f4a20fc0150bc90f760b286ba83e305ac335417f82fe07c40e34395888a0862125c48304950d0622c80e115810c26184839d0742154c1a6895686130c24529839f13e50cf623e847f0fe10c261a68965073e2552173c3f112a10b5605683dc807f02b401f415588c60f5a094c155025101f60578548805b00b403e42d388aa1392022c15f00890b3e016848e859b0fc456140f5809203d2058c15f01610b2601a8af4858f07c4531427980d601b42b5413d827a0384320424f94ba0742126c4df14ee138c22d8217087e12120fac211045907960c78adc83b706740ebc53f085507061f9818d158506f6228823082f300e45464175864607d20b8c46708c2119444e412b88da0ec41f340bf8176081205bc50d085502c606a8af6810702d4211405982fe0702022c32106fa0e52020c41f014e1082015c1eb034900a61af836506d621b200ac01500560b24027804d058e234c01488c8807f00b4294402b86aa0052014c09f011e02fc12c8200802b014c00a89e9049e279200ac053009e0114015803f002a052c4c1401580a628d41738041021202c401482bf059a0b5419a816f099a128402c817100a628cc00a8a38807f0b9c169802b008a0b9c0208053009e266406180b70b2900ae02282e700820424058809d011e014c0288011000e04c409c813302f2286449d89d3010604ac0e4824103b600fc0eb8a07144e00ac0ba81e50379076e0298a3482f30b4c1734045813e0274029804f008a052c0a4814d131e25c44cb8279049a09ba022c2bf0142023c022834082e3014c4cf81a713fd0116173804102e205e40228109009a035c15f80a1011e013c08a8573067a027c047805304ba0c2410082ce82f30b9c02080b10052132c25282bf0142023c0bc81db154601fa0edc053013e24d431d893082f3027c04e808f00a6004409881390af204ac129817882e30e6c1738041021202c404f809d011e014c008816f02e204c409c8271008a15e4095817984aa07f449840458262023c003808506120c1c0478131000e020c0998109016200a404e805300a2013c022801103b6078412a812b13a226b44e089cf136e25c4141802b018605e424f448f8272155a0bcc06d02f2123a2abc0ad00fd14a609c855685cf01040268053009e233c46e80fd01ae04542db42d787620f2a0e5c257025903be277821a8083072c16480ef00a6013c4c183530081097e2388a810431072e02080ef00a601341a888f281df01040e580ef049f09f42ca41cb870e0afc050808f07460d02077c0530c7a0b241698a42808318b41648040818b2b8c1e1404185ce0e9c050809f00a6013c026804102362bfc1b3858708ee11a42138a46808318b416b85850082014c04f808f0022001c51c80c504fa159407340c5813e023c55740418c5a027c02980410c760b3a020c08f057e028419e82fd0b0a18b40098041061202740298051009e004400381cb04a6096c13e80ef01ce28444c189e5126227fc4e480fb0162009c0d380c48397014c028804f0b2a28444c189e5126227fc08380b1004e00ac24f84a50a5201fc0e481cb026204d450f825f049e2722316c2e70c5a0e9a31ec053009a23e416388fa8c5b014c027804d0c5a23e41aa88ca8c7709f405f462d80a6013c026862d04fa0dca316c09f017e014c027804d06e723cc1aa88c885cf0d84173864b06e618ea2f6c4390431161602680530b0a230c0278947022a041c2dbc35b0b051616164804d009e0d5445d449d87620f321e7c417082a0f261d883ce80830f240204015802a001c24e45798af2269c09b891c8af304e4099891489d3139c10b447589d229f2175c46b047211d2173c5b714fe18b41958053009a001c00985ed0b0a15e4175863d07de104c0cc82e68bdb013c026823b023515e62bc83650bd918f61958053009a0bac209864906b218f2173c18f011e027c102832b00a601341738297115a29c251bc50304ed267e0298051142116de2db83590b61254656188fd95c6085a316c95111f916162c2836506d218b22c2c58506c215fa47ec04f11fa267c53f804f013e02fc4c448fd91fa2c140838a37047a16141ac8582946f014c1aa8a5700a6027c05f8a3691fb014c027804d11aa0d5447e4b0588d611da4a8c0a1013a0e5a4a2c0fd119503fe07f81030212251207fc95101fe25d21f6c42507d92c0e1398b018a1615c22cac09f011e08122c7c58f0b292bfe029804f009a263c47c810313d12bf60d389fc95f7014c0288af987620faa57bc37b025d04a61bb812895eb02d403040ef828203ba579c5610a6610622f3c04f009a04522cac5730b0603842bc458f8bce163c06f85948bcf037406d85e695e30eb41dd4aef883214dc2434aed8a7e10ba573c3b115cd2bae1d7841885530a9415480228bdf116c2f7450d8a1a1502574c65b07f2170a573c40f07952b9603b80730705252e19d83a6920b25444a5813512092b8e29584ea9583) (ReplayFast.packedGroup 6 0x48409184ae855f011c03b807100ce01d40398a17124626cc50a8a0d0156009c0908123062a0a140dc81bb095d066e0cd83ef0cb22ba20cdc19b07de0ab6489812a844f15e429e419b83360fbc4a6846b011a002423c8a828337089c04c809707de066c156865b0cbe1824175826f0c42099c04c8009003206942de819911d606a447242ad8336089c47f83ef07aa0ab41f985c30132025c00c82eb04de06942e485a90b5a23aa156c099012e006432a86570c0e0bac137861d04ce0694475419b844e23fc04c8009003209540cd82ad07aa0abc2ea85bb034a237a157c8ff07aa002400c819b044e0fcc04c8019034a16942d1819111bd0ab6004801904aa066c1298099011a193c2f885d7032207f44714227855a246c11388ff12260d5c48042ad80ee01cc1f783850892113448983e6844f100c03b807307de089c48d83850892113419483e682df04d40b74227855a100c04d809907de11b411383ec855b0f4c47f80770036002403988c511aa23441bb8317050a0ab4178851709760ad415f82c5055e2332156c8d500ee234403988c506ee0ab45728646855b01dc46880711172006c00482fd060623341bc82ac8807253403980750bca0fbc17588e10bf616b430385a908060de430145ad801200640cc807500e6099c30e85e311ae16b22fdc0090032066403a80730cae184c2e485fb11af063c46b48e18132023410288f091af235c12188e0929b2b6c32a491b8136025c1cc48ff91fe244e04d809908490ac600d800905610a462008290841f099c4e8827481b3083c06c8218920f0a7c57848f5831e1bba448c18f0a1d1db622182168a1f0f0c29684ef119629c2151c50f05451cae39580e110d918ce38e80df0df9154623682348a1b120c53344e98196008a044c03d01110a460c7829087ef14341e142b387ee0aca188c8f51426069c500420d841a0862043c311147500d601a808686530ca454741378aa204dc2744551827213a2219c47f0aa214cc20c86490866126a2a8c56f0ac210c4244453d920e254c09a894c89d3246c0998912826f04dc4d142cf89d20b3c3b783f10ee514863b7874303221cda27fc18b031a1fa2274c40707fa0fd43b642cf87fe0fe44484173815a04e4167855102e5040e0a6896e80b7009c02d40fd820603f445f427f844e088413f44d780da01ac48844ab89fe12aa249c039079606621c9c0b30a790c7e1d8840d07990a3e18f828f05790c1e581852083df07bc26b839285230a4421b8632852313a423840b9860e02e210ec2830066124a084c21d04460a42081c1090206250a531c04f009a046a530cb0104e9295e028804f089e111c1184a5380a60144027846d07d6113c11a402d815a00b2405c47d10150f3e22d83ce88ef11ac23b44b3809212ca4b8c0e114f925164b8827491b700ec03148c984ce19b2043c0b5010d1e9613387a481fb042407e88c89183113c223822e87cb0f9422943eb88da0faa0c9c3b503260f3224bca9b092d073e0db81ce81ff03fc46d89451181294610581e89487062c521480b8902120c405424780ee29420f4c267048d070e0f481c2837f07a40df456780860f2a03ec02f00f9007600e856694a30a240114a07940e1df2523c38d0716220a210c45b084107de0fb81a484eb099c13a4a4384e614145484a3788da084c2294a338316060a0d8c18b0361289e0c58a90943320cc13388049423034c2294a078f5606dc3f742138426281a04ec051013e0272507c0f70229281e10a802283f307e40d2455d84ce29ec2ae82488497116c12548ef941e2bf447740cb8196033422949ff84ce148204ec04f013a09bc11549f393e60d6c4f749f38dba0da442949f193e60d6c4f849f3903a0da435b49f186be1aca4f7c35f0d990316062821693d3118424b49e588da0fa243dc47d08fe21ea4e9c18d13812746580848886f311a42088472868b11941c6834506f2121a319c6330779273e26e85029393115c56c49c187fe155a2c2c1910b0926b657181e48b0b16143bf49a78ada121a4cfc3ff085511de11d8476932f063433e48fd91fa2b824c7c96504e51436286842e92e3141410c429185220af22abc4570aad259624c850692af0dd43dd495588b22b624a8c23d08f5251e15483ca88f308ec23c493b88b62b6249ac47f15b124c61f78ad8923b010451749158fa60d643f148fb88fa11fc44f48f986420bda479c47f02d923761ae87ca91a7062c3b348cf82d609da103c3b1040d190623f8640919710fc10b42f386360bcc185457f802a15fa20dc3af08350e261c583890fb9230e4618a51074227c2461c39f073a27ba444c45b14f11fc61c58465090d1ce620684788cdb2c0c244466b895a2a4a325c3ef0855192620c84370911190623e8481111118f623e863b82da28da174c51505d118d61c5849e85f30a2417c44e994c2153422184e88c6710e447e462d84c2125a261c45b0986131c53b8485087e086230ac191031e1cda2f6c21108d6114a24bc49708e1179610882508a6f2bac29b849e8b6f11640b64585831e1ce22b5cae3043515960b481630d3903be0778484887b13b4277851f090a10f41a74395872a0d3a2abc47f075a29bc1de455388fe0eb4579454982d2058c37143dd87ba1c1a1e7c45508ae1fa217dc0150c6907ce00a8614838f005431940a5879e))) (q (ReplayFast.packedGroup 6 0x144c252802d12f1023600d801705b60b8453a8077130e0d5451a4077807211b40bd804d044a090c069853c807b077c556401b807205ec0cc80770036026c54f401b854a01dc0bd81f907be00f400d8039009a0aa44c580d3146d01de01e801b007205ec0268153034a02640498a8303320aa407b898a80e72a94144817b0072054c0d280a703320a9c17b403d807a2b2c0a9803902f629d40cc82a503d602fc11b811701ee29cc212401b86aa006c16d89f680bf01dc19182f508f2143202ec2a500e60aa406a8a36803700f416d814b011a006c02e80f5097213341aa8311026204e449e81d90a2901761aa8962803703c401e80c7003629d41328116803705e416d808d018e27d423680b3029603c401e8039009a017454180fb022e087c4af80c300be0d545148a4f14aa0c3c00d405d839202d402e825908e608fc49b84b712c1031e16d81eb018d023617082db0ab1017e0bd8247042a066408b83c7054e088c229834905f100f6170853100be0234082803d0192044c52440c9819a08540bd80391506024c29e89f4807b023406480c10a62017c0a582db02f600e454584b9099a0d544ea83a1072605bc098893d016a00f41538198811b023429a455986aa296229ac53500be0b6c1aa8a44818f0d5451c408d807205ec026808c80bf00e40bd804d0ab2017c063808d811a14622acc98b0abe26522a9c0cd0a7b081c0cc45318a62044c4f5453194ea279a28cc2a90331054e0a9815780722aaa0a9c12b05b62b9a0a8c47d09062062081c10302a2052c0ab89a48207040c0a4815312ed040e08189668a2f116c07080ee8397072c128450d80a2008c0d28349040d1426207812a89d30bfc20c44e5809a00dc27444d789fe1d32269c5850e8a06340c7877e818b063c1ff80c489830ffc15044bb89760d944ab87ca89771a5c1b0869c8967115427244b188be0fec23844af881e1272256c105117512ae0c98946855f0abc36980e10d3508ae05e822a895312a431980dd01b61f4a254c6db0cf20384351427582d209d2250c45908b61eba248c20b031e23f2244c45908b61cea23cc44f042a251a225c473047d1126446849f111d0c66099827482df05240b740b9863202e20b8c46f02e110f603484d68847116421e440388aa116c3ed416f815a05ba0dec44903790c2e19d82a706150fce0d28acb076a0f321f3c3b115f22a841f343ed8ad2127a1f2c46504ce2a5c5808a7a87b711dc07c43bf877e1fbc3e8847706be1a82096c22d045e04b402c43d5895a11c21dfc35d0fa10ef620682ea877701ec52e81d486df140c54b42cd8ad60b321abc18f0ad607920c0c18103f10c7622a8a948543063c18e402f805e0a84255807e863b116c2b084850a5613bc18e43298322149c273831d8eda0ef218bc161072d0c4e133848a8623042c1c9430381b6037c38140c584160312180c2a707a10bc60db841a810b125421d83ba807b00f404242df948e223a15dc18f0576086a165c9d711b2069c4ed40638072018a0e0c3ff016e0702162c45b14cd04860908a1b1412069c4814121824223b40d689fa857b101c2698ade85772b8c1df42b5931e10aa158c32b07490abe157871701b61f22157c0dd01be1be2156c05104850a160e68ab1042d056623e8ad8826b0c4c0ac808a824f25b409a890a80030c4c057830106ee049c26084bf0a3212a4178800100fd090e0bd8242801b0b7c1ed800d057509ee1ef83e480b3095402c825084df1314284827684cb02ec5574263850a0ad2068c0d11421090e1468ac684570b9403242038ce219d41b7867883fb04dc48241bb8eb61d3c461876304ce1d1a0dcc42310810436083810d021e25020d5c8330e1603843da401b80da006a0d4c67d0d0a03843344121835206ac47340198622048400c88e28337048c1b4835f0e1d048e337835b0ce1048618881ad035223a2055c46b08f1025e11d822a807700ec030407584ce143200bc017080e0d742da407181c2222200dc1e70965005e00b809b003601c415c8379057901c603885db04b2025a038c09704a6183c332825b0b3e026c04c807100ea01cc0db8425138e24bc09a89e2812f026c04c8097011a01c403986270cca11fc0558261084a09bc2ac82550b3e17dc101845b1266272c09a844a81e7115c2a940ab8c4e01d403985e50c1e199423f809b0132199c2128267116a126c040c4650911019e1058944802f005c235805b87de11ca023c3ef05d500660d581ad13f1005e00b825b0c4e005c2e18665033606ac0238099011a01dc038806700ea0064039805b0bca183c12e81fd0bb606dc5058a21143e24ac50e81a505960c5414280ab04ca098c1e984b080b7005c04c80970ab1005e0cd85c3035a06ac04c808d001201d400c8073002e183c12985e504aa07f40ca89f9043e27f200bc5c30cca066c0d681ab013200641f78017034a0ab44a6402782d218ea00bc59f004e016c00b807100ea01cc4d7891f026a276202dc07700e201cc49489b9026a277a013c07100e6249c4db813513b9005e0cd82af00e201cc1f782cb002e248448788a30486249413d850d0c4d005e1428315037606dc0dc8047012e019c00b80730156009c09089bd136226ac09185310102129c250849100b603cc07d80f912d1048e03b807305fa0c044da89bb05620f1c1f5831c8243) (q (ReplayFast.packedGroup 6 0x2b84006852c809711f4429804b10b611dc4f7404b88fa00f61ae8852807309dc4b2842a802b06844f2401381a203e2003c00714fe0052008c3af0565001e01c8015007a014c11b800704b615ca003c01500a608dc0258013000e065404f808f040200440758051009a0b2c027804d01f9014e00a8259013e023c028804d000e004c100819511dd012e12c8014807b005412c803c8093120c2f7403d8262004400380ed0bce163c04f808f040201440268011000e004c0ca80e712ba22fc0d3895a802b1654029804f009a0dcc00a8107021e013c4b94015807a012c23980150afe00f42088048809711ac01ec015047e00f200ac0150093027c0478205009100e62df835d0b61005600a846d0072103c57d4039807a012c11d803900aa194c2dc840713d1015602a803d009608ec01c805d0be6063c139850300e7149c273876d03c90176028804d013e023c1028013000e066402a801907de00e402589e880ab00f411d85bf00960ff416985c4809700f411d826114a60fbc025805d0b7d012e1308a5307de00f411d804b00ba17ca025c261007a0054529840f07de08ec025866105221942025c42b0a7e149c247805d0ca5005601e823b002a0bec2d7841f009601541f7805d88c20f5202ac015031e18bc0c4803900a2013c1e6849d089e111c318823507f6117c316404b807a107c11d82fb002a16bc00380130096015431884b10a9a139c54885ff00ba09540ca405d8142027c028804d0852048202ac01508da2bec31781c70802155a025c3ef007200f420f823b05f61054236804b042e13bc2aa846108e1012e028804f041210e424b40498142027c029804f084e02d201ec049007a298c2c1403d86ba00f4024804f009a046c2c34049809e0134008800701f603ac07f403d80a2013c0de8a570bda027201cc62903e6028404f8053009e00f431283790072109c1a88353133500f61ae8616807307cc1bc861f07da0fe42d54031854e0f2a016c423043210fc22284ca80570ed40bd83cc805324dc09c89ea801b138c0e74001807205ec0008061012602544fa8029001a0a1c0164029807200040308029012a2a7a014c00114d228ec1aa800114d226341108a2e803701a40378916800305ec01481f90056006c000800d013500060bd802903f2069405381f70056006c07880010092042404d402982f600e4542803c803700040bd801b005200c4016817b007201340d280f7033202641d98492806300c40bd802b03f22632024c8c1092500c601e802982f600a40d280a70062028c024802b05ca0e6c1cb8989073a261a024c03102f600a40d280a7014602640fb8acd0056006c1728001007206240cf804d022208a4112827f01ee06641d9841300960e640e588c307360c240dd8049143221f2018c17b0052069405380a3013207dc566802b00360b941f780390312067c02a804d0332104c1e280310452089413f80f70096072c1cc83a500ba06ec1ae876a80bb06cc2678a5b00920b7c224404982e20af2018c029007205ec02e8199076e06940f181f903ee2b34015800d05ca000415f8073130e01244c1897f128625ec4c0808701660534018806d05020d3404582a280e700a40bd802b12e501760bd80290056006c088811312f900a601c80288097114c011c349068e008a01ec00102f600b601c81990762124a014c17b1509006e01c8a83012627d4000817b00360f641ef8492803700a4006801a805300e4541809313ea05ec2848198803700e4541809313ea00040bd83e10925000601c817b009a0b8c00d8017005a2a0c04989f508da00f412180c9005200b401c8a83012627d423682e30036005c026817b007a0b6c12180c1051a2acc046807700962aac1e3812b00ba14345528aa912ea25b44c8890b1326049c0a4800080970b8c00d8017007200b4541809313ea01dc046802908da01340bd803d05b629d4121809501222acc03980bf009609ec1a4839880e70b8c03940bf843e0304025827b01aa040c05f4029805a00e4541809313ea05ec06382e3007200b4541809313ea006c026817b002e00f423680cb0486114c06a834901860b8401c8a8315520e941718a6b1566051c16d80cd0052080a066c355044d030e0168a7505b6030c10f83551461032e01c8a83012627d4236801702f6013412180c98196031e1d88198818700b401c8a8304c2024c4fa846d05c6006c00b804d02f600f4078822f02f20964225403d842a1462016c17b005a07e4015803d05b602d202fc71306ba1c52016c2e302ae11b416d83e705c200e40bd804d05c6006c00b803d08da0b6c0258157054a0aa4109819504b202ac1ef84e5022e0e9c02e821f020609540d1850d1016108406083b707a603ec15f8189033e01540168a8b097a148c24284d5035e102c1ae81ba805b013401c817b02ae0b8c16d801b002e012c1ef805d007a11b415282a9032a139408b821f020607840ee80c103460a9c02f802d017f02fc4b5402d807a0b840168948817f26244a18973121226140998000809705ec0958198809301240258982816b263404dc355147500f6171801b002e05ec01c804d033203dc154402d805a0b844c3402d85c6006c00b82db05c20afc0bd8039009a02ec53a8acb03d62ab401e83d3033204ac0e482a5054e0aa402f80f7133a2664486831504c6) (ReplayFast.packedGroup 6 0x95c01e823b123903ce1df877b0e7e274c3ef80f308121eec0ad810c81e70efc3bd873f13a61f7c46e87e3081a09c40ff847f115e2b62047c0f3157a0bfc047410d8fca02cc3e2833d021a1f8c19e83bf067e14ac1ad835f0f761a740a480ab0fbe0fbc48341cf885614fc2db80b2838b0d7c05941b188b6158a09cc1b10322075422d8a6d043604e431d41b18322093205ac1cf016a20443d481b10166037c3558149038a20320e7c0b5102206c405981cf101a05241af86aa839f1ea43a581cd86ae10ec26041c5816a20443d481b1015610443a580a3101d06c6059835b0ff9005e17e801681eb03d40e286a481eb03d40e681b10397104c0e58472839b29fc0d841cb82f211ea0e3cabd06560e9a0d8c1b10d45071623e867d0d3e06f61ff89c883630d7434c41ad81c200b20d3c5670799067e22c80ca820b134c3b8879d03161faa057c105015d03d634c835b0d2d02ce3e5845b01ea20b405988030906299c059880301ea20b4133886e816702cc12a878c830311f426040f594fe21ac23f81a6816721ac23f81a7016629fc41640b390d603d4059880308fe06040cf81a7810a21b20cfc47f08d608ec3e5845b058a05b413084d103ea067c05583ef03621d6a0c0c71908fe1b540b182770a0605b422d87ca81eb1d6c0c387ca81cf099c072c4650cd9028e0c784c1087e0b9a03ec07d08c2028c1ea807c815f1a4c34f818b0d0d028e000807d814601f407a873680fb07fc0cb81a7014622b43a083cf090a012403e850b09c613bc073827703aa086c09c825702561cb2051c197034e07fc1e788ad15b101f63a987b50982210200cc019030228f447b81ad140500be0518390800701f425384b5015e0d340728003005d066605f8914805f0c14017418d87e20662006c18d07fe00320d9c9ad042d014e02986c10e1e036c3dc4121824207bc00c410b84ce042a0d7c1b3035e095440a41b38f3e071439788770fda06f40d98516838b06bc12b8814837b11fc44d41bb85de10ca0d7c89d0fda06bc421826704e6142c22d8483090900b622c802c8183147c06041af84b606ba0d9c18b0ee506be3f68253102a1cbc241820b00e221da04ec45b08fe027422188888267115c099411b82361df20d3c521034e13fc30a877c834f1dbc27f879a834b11a439c41a394c20c4a0d0c45b0096052a0cdc18f013d066619481d6832b116c56841878316073c5588a2682fb0ab418f40c38a1613bc27d80c282f71e943d6417988d608fa0b8c38b07c90436000845d0639042e22d848308662b442a5856d151212341bb8a5081df116c0774101821a05c4080810b118d05c608684ad117905be11583a682af104c175401582b60cec18582a7002a0c320aac15b0f9d022628a808882a70ebc04e414b87f22b620a4c413015504ce22c845b0f990226044811c82570ffc377412781c21d8208dc78f01c21bd2082c1050cf6063c346411988ca032a089c465071a032a088c4570211043e23e8abc8213119c1c580ca820b06444cb40f986ba03e2081c52f0ada041207ec45702d9005e00b80858002008a00bc085002e0262042c085000211bc07e805f0522040c070875881fb0d743e14085800203f41488001010a0a7c335876281fb19ac07e808588aa021421b843515ad041e23e8494820b127c1a88154809f1b4436b82990d89007600e804e820712cc21a843f04bd03fe09882ae81fb0a7c3ea4017802e12bc0b8800107a9005e00b80010cd503e61b3875480bb057c02e40f7939e073207ac3ff0f3503c64088359100903b61fc888c81d71d841ff887081cf1d341ff881281bb1e3c1ac879881a7115c1e040d18f1e217c03d871c816b0d7405a40cd80f6093a027c6c1009e1b12065c47d0465032624084831011031e03d81d48187294418c8a7c810b11c42a6854f0a4e0212060c441069d02fe1ae83630f9502ce12b880281530f5c18186b6814302fc3f2403d8aca00f2021c0430a920f7441f401b80d6006a04ec47f1271021622b8084812b07ac1f9407780de0872008c4670021010e383867702d61ca201ec1f10df500ae1ae836b0d51007614e829b0d9d005e1b3803c802b0a3c1744001880e00041fa835d0ebd0006000835d06d61a12000c0170142027457382a5018e010c03b83ef076200540c9808708da00040218553141d005606380a1012a08dc0548017013a2b9c152804300ee0ec423683ef003a05f40ca802b002a030457c82d905260d2c1d2838706f62a3c12880c306ba1d8c1f28746812b005c04e8ae7054a010c03b83b107de02540c980b3010d025600b8ae7054a010c03b83b107de02540ca40c7813a0fbc24e40c386ba1d3a050c4050141025623681a1002a02540fd822c8153101c1ae80a881830ec4236802b002a0c9c57c40bf8f52099c3d940b586c6200a000c2db00022be2059c0f708da08c400085530231018e03188db07a102a61b1875a81470e5c0af838481430d743aa409d87fa027204fca910a0a2a5a04ec40706ba1d7204dc47d0ab5026623e847f112d025623683e907d60adc212409386ba2132048c1870389023e22b8ad6811b058c31d408b836e076c20d402388c20c72003c0070045021e00384aa80ef001c109405d800e02a202ac16904ed014e0cd80e101ba1a5a028c16304ed013e14f86be809b058c06d8474801b)))) (q (q (ReplayFast.packedGroup 6 0x11dc00d401f8042007c12a86108043007c00585a1003e01ac0348645004213e4262893f0bf10086067801f84aa0084037806d083a14ec27d800b00d600d454e801f0b2500d608480c0803f01bc036841d0a7613ec263801b00d601a454e84770bbe014c0b1801e8043042412a800b00d601a403685990c16188c54e84f9098a04f41df401f81b604ea00dc66300de01b423f8a8708b617d2005c0f30212002c12b803504ba01ac036801b012201ac03680b90bb9006e235801b04ba01bc03680b50b9a007c130802114460b1c1168185037e28aa010c06900da08ec02985df0b4e05ac0c580f704ed007e035806f0042273411d801f13510086037806d004207b40ae8a20804301bc51f823b13da007e0b580528037006c1c3825d006a0454010806b00da007c0694091953a0116279836e803f008412e801f058e006c19080910a062a5c13988cf04c201142bd409180d201b426e81d08043097400f82c700360c8431586110042140c27980ce80430084130864d119e1624022c317012d0086035806d09e2092200fc25d012201ac036802100360114080801f00d601b44df823b00a605ac4d0401f870e01ac036811280370974086825d012201b400d811113c2007c2fe816b0af608ec512401f822201b403584650aba007a08ac06b00da173c2e685dd022711942ae411184ba02441c5810c817317e451985c6812301a403685dd0c22044c2fc401b8172097400d837f08d6024205cc25d0172299412e80b9038601ac4e5410184ba043205cc25d00d601a4036843d138a02e44e1839d02010436035806900da040630d864d016a174c0888a9c81a702d4059847d153a116429c40cf84f217e2060c5fd04f2178201ac06b00da00862fe801f84961782005c25d0015006e010801f025d002e08680d306f218fc037806900da095c1d383390746002c0a0814302be006c08082e505ba0e641be892d02fe030200dc0cf07b5002e1d1825706f2006c0a280351576002c080816107b5040608a8101024203d200dc06b00d201b4488801b02ea2462086c94b01a7034c2e582570bbe05242f440d388ee095c090810d01be034c1ba8600821b095c086414989061164092c06900da093a090c06900da15dc2bd811384f2044627b84e103a10436035806d0ba218140c1818b0b65042653f825b0b3a198c32185f508fe01ac034834081e709742ec86630b8217d4034806d031603cc26d81d281e701bc03682aa81a713d413c40c180de01a42a28928816f03d453e8052812b121444484ef0416086c3a6818b0f05021623e814a80c70d7443d8084808f121406984ef0ed900c614f850e805f00bc19887f115a615ba017c02f0716119409980ca805f011c03182a702b6025420980410062113405b80c106ca0d6401781490db100be1c5839b0a6e00bc08440c1882600c41d4844d02b60104153838b08ca11f41cd87f10ada0304577816d005f0bb445b82f3005d03061ac8874816f018c023815b0716119405b80c1024a0d12060c19f10c902de1cd8391008e018c0ad8041071611f431a88b709350256023806302b60d64020815b06c606bc31a83650ae2142c13a815b035e20cc36d823711660422031c361071611944d38195033a018c1b1809506ca000204ac24102f61efc11e8259034a1de41df82f10f79018e245856d06b20d840ca87b8808f018c079804680c702dc53f8063012a02dc06083131052104405583650d69030623e856d0ae203f42858275104d018e03180f30181018e23e83610f6e04342608092808f02dc098804700c603061b0881a80c70ef40314047816e0d641db80c1091615c42858365008e09d441240c184ce055c41240b786c60d6442f409586c60d6442f811106b20d9442e81490d9d011e42e80470d9d018e0318361109618d42b684e70f6e25c4424406386c21c32029c02b14fe00ac03183790d5e025435683ab01ea014c0d480b703c902560e5802a80c700041ad86a880a706a4015840907f200041bc86ae805700ac3584023831e086c15d80c109d9006601180f4800f062c02440018d9206a4000868f009603d422d818b030e1a9c24a8a770436095c0294001800229fc00383ef009610ac29f8ac901e9001e0d48001000e1b1c1fc842b0a7e149c273846b01ea123c04980630032062454882550d4d00661e68121089a025400c40078352073c35986cd01ea116c000831f03120ec40d381930b02027c35385ed000e044c36141cf812627040c780f48047063c0d440018d96000402580228353075c34080f5039e1a1c22b868b08fa06a412a867f04ba19a4061848483531a2c23e80f5039e1a1c22b80af0092125433f8a7704ae06a410d41d988fa03d413382c483af073c12c80af01ea094c024867e839f073c344835d0d09073e342835b0cba068e07c81a308ee1a0a0d1c35f0ea9043653f80f981f21d5a079c169034502fe0708517005a062414b83d08143116c24a818b08a1024e049885708ee1b141af884c808f104c4a8403d808e29fc01e810c811710c4336403d8e7e00f404587e108120ffc3dd815b0fbd00f601e87b3056a0954050408b81160fe439f408b8fca1ecc01e856913fe095405a4047817e1f8a01ec8dd0fc600f43d98047077e11fc0e7403d8ef61cfc1df88dd0fc609c40ff80f30fc20fe40458039016a) (q (ReplayFast.packedGroup 6 0x46007801714fe20e2007c031009a1f5c00b846b004a00c4007804d0fae00443ec8017081a1cf42f584090856151c2858a970f4e004c23d40118062019402687d70e7a005c23583f9085615042928011002e0096012800080cb00c41df404d80621cf44cf853f001e11f407e403d87fe01cc5764031801e11f422d89310cb2005e031800904ae2024004825d0f2e005c3ed4029865e0002004c00f08fa018c01487270012116c4338065110a24c405f40098012018c23b87da805311dc004c0310da600c407a80090d2219cc070801f8a520132004c0310ce600a4031801f007a1b840e480ff01d203d422d806700122ae41f78641038d019e0188063160a007a004c18901de0024453403d8062003c23e83b7007a03d2026c25500a500f604681a880730a74000403180c601a4018806700721ec4026806700d200e43d880db007a1e141b4800100620de441d8191059900e60338163006219641f7803880cf00f401886f306d200041bc87250df2063432e8722807b0da4000803106f2003c07d8069039600f439187050e4a115c23182550dfe099c04d403d80d20da40008379001e00f43d887d902c6118c10782550f4d00f603480fb06d2000401e81cb01b6003c026816300ce0954403404d86d2003c23e800100d220e42098092807b036c007847d08d611cc1f78529054209543a44031801e01a441e872702c6100c31e4029801e00c401e806900521fd40178704807b00c4014803d0df21e9c017800e807b00a4018803d0dfe05c4007403d801e116c23e8026806300a40348837007a02d4018887f001e066c3b24031807a01a401480b5106e1c84007826700da013444080630dbe11b4441823b0e7100a603180290e4200c4393846b012208ec33983710e2d0246108812c806300a4130800f00d20394382402980d2018c014803104aa1e12018c063005200c412a8792806300c422d8063005209540b482770a0623cc3ca403180d21ec401e8169001e11f431d803d07220e244544029801e11f40348029007a1ec401384590f9100a6034847d08b600a40b6853f0122192c22d816d0a0601a40498277015600c2049c069107202fc02c409180d2130409c875080e7063c039406994fe018c034408d89821b82034c7db00d2202410580c90e4e01c4433406984aa003c3b387970806041c53b87db144e094c40440658e4e1f6c43380e1039a1d9a025c34d0a51010603184a88003019453f804b00820002025c47700c90106020809106be1c3c12b87fa8083010404981a300d2012c046809e81270194020846908e6010402581a300ca0fbc20680930922207a048c1a300960104032808d0122086c06d84770001024653b80690096116c083408d80ca06240c7831f01250106020884f00ca11dc1af800080d3019423b800106be214a025c06508ee00041af87b880830f4c025806900ca01040d183f9012208e404681a103450246459815880d321643e0845b03460fe449a404b80d209c41e9804b0082068c1fc8ad903fe22c2034c0690f5a208c22d80850345023e47983be811b1eb4183825502f501b64ff80c30ae101ae1d6808e80d329fc032c0630f7e0194388806904ae1ffa034c85b00ca1c44035882104ce0974034878880cb01b4032809280db01b40528297035a2142036c04b0312145c428406b8f7e096c388885101c214a412987fe80cb012c0324069948603e2032c4c101f1018603181ae80bb017402cc06110620de402c823b13e1016641a847d0f5e1d3c40e840900b201840d2883080b30a84417401387620844206846d047601641f583e9064e2a3c009855080b30ec42f6821108da087c02c80d502fa0b5a030c8350e9e1284042405d80c620ca01dc1e515c600ea009c3e91532004a005c00b099101260058134800b002c002403f88ae023201dc4c1031e232a01bc18b018d00d605e82e1154e0292018c03102ca058c41b40318d7205a436f40299106009c41e4021831e00c200bc8d30091003e0078021111611ac00b8855004b104c239402186ba21a2007c00f110d005e1ad8868801f1f743b484c1087610fc3b4818f0365002613e81fe8007000c05d8a2c80070024525800306a22912001c0091496018401b802500762a9c03282c9000603ec5208961069a24dc4f58029029e0e7c01f82d505fa005c0e4847b01a1000e030800f00060ae2004c061001e00241928a4480132a9c01d8061006e25845208a05069a0b0c0d187b9031e0f44049400380c200dc16481470262029c0308009006a29140018a4900420d44525400380762904030803712c2019407d82c9126e0b040014035864e2932016c3bf031e2252015c1270e85008618d805c803f007c35e825b003e1af4010825300550086254852901e9007e37680f508b611f400f86e7004219e436d84a90a2e00b42b083b90a85007e00f802183b2095c015401f803e14fc07a867908fa1b6c32580be803f11f42db86da80371164242400b80c6002c08486190212002c010835f0af9002e00f801b0b96006c005801f00d601a4010857702c6036c137813a8037002c00d806900da0744270850704ee058c0488097006a01ba04bc01b031601ba048c4770ae900d622d806900da00d2037c47701e9002e00f800b00d201b42c6859708b216442c5818b006b0a1421f81248043) (ReplayFast.packedGroup 6 0xe1c09d400588b200b423f848509f613bc479856d001200144b880c6800b116423f848509de038410d85610a66131c007826704d202e403881ad01b2083404e8443006610641418077000a12fc26c8177087224fc09480ca801f116404d843900e10026016809f014e099c528810b0866123408f82ed00c9000612a800b08b200b400388f30ada14fc004842d08560fbc0008011001e027c080805f0fe2056c00a80ec801f002c22c802d11e614fc2b68011085a10ac00083ef0a06002400780c902121fc4139827704d2059c024400f84aa001c016847f002a0c040c485170331002e004802d08fe001c061805d00ce0454005825501aa01a4015800f08422b6401383ef010200540594009805a002423f80c30016095406a800700ce10840a283ba8017017405d812f011601d2004c01308b200b423f8a67002600b4003800908b2041c28e8a7704d609a422c800b011204ea005c34308fe001c19f853308b223cc281835908fe116456a8333065a09dc00d80e101be0494005401b869e086422184e88027004c016800708fe0484055825501a6006c271803101f9004e003800908b2041c53b8075015625c407e400988b200b423f809f003613bc00480c7002603444b8804c802711fc0db80cc8013033c22c825501a201ec06681b508b20844533826104a202d408f8340800f001c0048257018d002612e80d10482021c0724007805a001c01b800904ba044a004c009001e108423e803500d500262108013000e095c01b8025022202fc0938113008a042c5288267023e00241f782b480130164004829500c5009623e854b14b62a24288804704ce192404d81bb091a0bb421c8387004a07a2023c25704ba02f2009c00704ba034a003c257002603f400381208027095c03e845b08fa00dc1628267025e02fc0238079052e004c052808515ce018203cc47d058a099c046847d0362147c22d848509de0e5406b82c504ce011c271821703aa082403c8147014a0214030820701e202c41d14047801e04f4023407d84ae03ec07c8a970a1611f400d403784ba00b403e8257006e021c06880e701a5021e0168187001900de03680e5006e024a03ec257017604e412e8087015a01f2024c465090e0e3c024851b020502b60ad895501020292043c25708b204e456c806104ae021a03fc14d0ac213840778a5f03aa038c0f380ad00fe09b427e84a2811b062c0524045808a0432003c00700d9021e1fc80a480b3113402c80870515002603188f9001101961c38064811302d421083870231020e05380e10175013e0408029085d011e14f804680830d64061403581d601f412e800f02561d040968517077206b2015c9d300d1009608f8064803b0074027400384b629fc0208003129629fc012825b00ce035c11b8253022e04741f18083026d0096129825b000629fc020894b004a00ac11b825b01ae045c04483e303f900ae12d8a7f0056009408d808d000e029a012ca7f009a009453f825b01c21164083809e804b038422c8a77000629fc12d802b006a0624012800f095e01841fc8159013d00d65488253014d000e12d814914fe00ac04080d7046e29fc08e8003082e00d41d3400380060472015c02b0201052653f825b0081051607c80d5031601a2023c457008d050e1f78659059d04ee0cc80b508fa0ac456a4103857e0cda000c2d10001015e02b800081ff0dd400040f7866a0002079c369000103061b0800081230db4000408188120002004c381001101961c1800880c70e1400440598692002200ec3b70039013612a80fb016a108412c807501f9003609d802d01f6120c2108081001a003c52f8ad902a606241f7849d00c100de4648267086210e41224031806e01b2016c12d01e600c407f85b701220efc0328071035a0624221829700b200b41e483d100c20fbc081403184ae0efc048804d01ee03041338030804b018c012414180c61caa007c063001d04f603184d681bb018c06e402d80c600b2015c0630055025603180948237018c08d413b80c6281a095c063025503b603180ec81d7018c07540f180c603c209cc06302a104d603181aa825f018c50c412d80c623ea093c0630c710496031859a8243018c3fc411580c6217a089c0630f15044603187c6821b018c415410980c618da080c0630ddd03fe031873081fb018c3da40fb80c61eaa07cc0630fa503de031884481e7018c43c40e580c61dda06ac0630f1d034e031878681a3018c3d140cf80c6211a064c06310c5031e03188188187018c43e40c180c6205a05fc063100102f603187828177018c40240b980c6183205ac0630fe502ae031870a814f018c38040a580c61d3204fc0630e65025e031877c8127018c39b409180c6227a046c0630df90206031874280db018c3a9406980c61d82033c0630e39019603188790e6223ec28b404d84b2018c1df87a104a6013440b405980c61dd2026c0070ee900c603181510589009647a86fc80270a64000400f8026003c01240138e5a1fa443880e10026003c1298840801f003c44c402584b6210200bc35b0001004e2948812801f003c138801184aa01f2007c2710372003c13881b904e5003e2808a5b0101002600b8a7f0012003c000801708ee1ae41ba80588013005c32e801714fe003c0088751002e29fc0078379107600240e0825d0f09))) (q (ReplayFast.packedGroup 5 0x974091401f800203ca006c015001e003400089f300520fbc00f400d801e04c4074800d002a038400c83d30012010c4a7804f12b1004e007801d0032008c3ce879100261a52011c0150022062c011801509d6085c21f8abe80471264562401f88fa24ea00ec02907de11f449d8014803300540518010802b00440148019005e005400e87d4802b003c00a8019006200a401a802f01ea12ec07f80570f9e02140b788a0803300a400c81330fd61f3400780f501fe00cc04287e6802b00a400c80150f9a003c1af80f4802b00bc00780f501fe097400a401d81fe015200cc02907de115c49a83be802700a401780fe8023004401483ef09120562005c05d00460052004c0e900b200240058163114a18ea005c031003e03d2004c013001a03a400488a7004a01840d480f5001616dc28b81ad0a7e006400e8049158a1b92005c0f504aa252c02980b70016139c1b786e880c303a40b1894e804b03a4006819712b60d7c057400b804a002a02fc35f00890176006871e80b700e42874017802e0304059405988b2116c00a40018cba000202ac06f00010026004817880a3002405440438012010a027c00903dd013600489f080930de4000404780121c22022c00900b901060048828807f0024378403780121aea01ac40d000100ce2088000806300240ff402f88260002016c0090f0100ae00487f6805319640004027874e02ca012c05b0001008e22d810e8037003438d4015801a1bda009cb0500010046000801108ee06a2008c35f0ec50036007800d002202cc003800908b6017402a850311e61b62008c001001a00440d486dd03021b5c32e845b0dba11f40408ad880070204001401181e60004006865d0022252c430885d03021d62008c00901b601740b18529098604fc03d80110e8e095439a40118012116c02e8277039a140c55a8872801b0024000805d0e76003c07a8051001a141c3e18499009e0de456287ce801f11dc000400d8012017400687cd067a00fa006c73b001a02041fc8154801b0004004805d00a2140c0b180f3082622ac047400b8072008a004ca7f0001001e1b281c4800700a455e40018002000c004800d012d000e026800180020964003800301b9001e016847f000e00261298000800f0724005800908b6020c04a400380020964096800104a6000400180068017116c241820b001612142778219001200040018140801700240208359005e019a004c25b0001001e2108094800b116c24284ef152201fa000c02d00160004003847f015603f409a8459090a13bc03680a112e2034c12a81208003001c0058001000a00b422c80b501f623cc2b68267091a) (q (ReplayFast.packedGroup 4 0x1c0068009001e0004008847d037a1b92004c00d0002224c008801500e614fc4cf40018002000e0078017000600a401a80f3001a1bac002c47d002a00a41f7845b038d000e00a8011000610ec01d809880070064008800b001204c400a801308b6000c12e819700620074082879d13ae00145334019802a1304008400b802a116c014801107de0564439803d065603dc01340098012002c00d80ff001e19da004c00b003603fc048800f00360054070801300121b8a005c01900520fbc00a8011074e0cac005818f00520fbc01c83f6803300a41f780150022063c02d80b301ee00f2009c0110052007c022800d002a004c01c80330032095c025802a803300a400f8045002600e4019800d002a011c07081cc8027005400f818f00520fbc022800d018a0f0c29684ef002600cc015825709be011a009c015003e00a41f7818f078614b42778013031e086c12e800f00a1004e00f802907de00540c783c30a5a13bc27180c500260bf40228031032e086c07080df003200b412b803e803301140ea89d7012205ca009c01f00520fbc0228013007200544488010802700a41f78045001a0054019801100420102006c0190026003400fc00f00be00da009c00f001a0004026400d801e003400a801907a602640a1893a801b0034009801f0002) (ReplayFast.packedGroup 0 0xc0248009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14299 : (runProg 6 (evenMask 217) (s14299,get4 s14299 0) p14299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h43 h44 h46 h54 h55 h56 h64 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s14299 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7520 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2681,Z4375⟩,⟨⟨Z270,Z5818,Z270,Z270⟩,(R u1 Z1663 1),(R u62 (R u57 Z3130 57) 62),(R Z4755 u84 84)⟩,⟨⟨(R u44 Z550 44),(R Z6882 u55 55),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1928,Z3614,Z4977⟩,⟨⟨(R u65 Z851 65),(R Z7240 u24 24),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2344 u110 110) u125 125),Z4004,Z5222⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1375 91),(R Z7637 u24 24),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4452⟩,⟨⟨(R u71 Z329 71),(R Z5985 u24 24),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1734,Z3353,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨Z602,(R Z6960 u24 24),Z602,Z602⟩,(R u71 Z2018 71),Z3735,Z5029⟩,⟨⟨(R u91 Z958 91),(R Z7295 u80 80),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u44 Z2472 44),(R Z4119 u127 127),(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1447,(R Z7746 u28 28),Z1447,Z1447⟩,(R u57 Z2945 57),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨Z387,(R Z6738 u28 28),Z387,Z387⟩,Z1819,Z3449,(R Z4839 u106 106)⟩,⟨⟨(R u94 Z684 94),(R Z7038 u80 80),(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z2081 u120 120),Z3828,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z1072 u117 117),Z7336,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2585 u54 54),(R Z4183 u84 84),(R (R Z5362 u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5716 u106 106) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1553,(R u57 (R u43 Z3021 43) 57),(R Z4714 u117 117)⟩,⟨⟨Z459,Z6794,Z459,Z459⟩,Z1857,Z3531,Z4877⟩,⟨⟨(R u71 Z749 71),(R Z7135 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u44 (R u43 Z2247 43) 44),Z3876,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R u94 Z1119 94),(R Z7431 u80 80),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2655,(R Z4263 u90 90),(R Z5398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z7566 u55 55),Z1235,Z1235⟩,(R u56 Z2685 56),Z4404⟩,⟨⟨Z298,(R (R Z5834 u117 117) u127 127),Z298,Z298⟩,(R u65 Z1692 65),(R (R Z3233 u55 55) u64 64),(R Z4766 u84 84)⟩,⟨⟨Z557,(R Z6906 u24 24),Z557,Z557⟩,Z1963,Z3618,Z4986⟩,⟨⟨Z864,(R Z7245 u24 24),Z864,Z864⟩,(R u43 Z2402 43),(R Z4047 u127 127),Z5256⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5603,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1387 91),Z7671,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2877 u117 117) u127 127),(R Z4466 u127 127)⟩,⟨⟨(R u71 Z333 71),(R Z6337 u80 80),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1754,Z3376,(R Z4816 u106 106)⟩,⟨⟨Z625,Z6965,Z625,Z625⟩,(R u71 Z2023 71),Z3778,Z5036⟩,⟨⟨Z974,(R Z7301 u80 80),Z974,Z974⟩,Z2507,(R Z4136 u84 84),(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5653 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1471 u30 30),(R Z7761 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2956 121),Z4650⟩,⟨⟨(R u65 Z418 65),(R Z6753 u24 24),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u44 Z1827 44),Z3469,(R Z4845 u117 117)⟩,⟨⟨(R u7 Z707 7),Z7048,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2128 121),Z3854,(R Z5107 u84 84)⟩,⟨⟨Z1076,(R Z7346 u24 24),Z1076,Z1076⟩,Z2602,(R (R Z4188 u84 84) u127 127),(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5767 u106 106) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1562,(R u121 Z3046 121),(R Z4733 u84 84)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z6807 u24 24),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1867,Z3566,(R Z4893 u127 127)⟩,⟨⟨Z774,Z7175,Z774,Z774⟩,(R u44 (R u43 Z2251 43) 44),Z3880,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7446 u28 28) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2661,(R (R Z4275 u90 90) u106 106),(R Z5406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7581 u24 24),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2700,(R Z4419 u127 127)⟩,⟨⟨(R u71 Z320 71),Z5855,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1700 65),Z3321,Z4776⟩,⟨⟨Z574,Z6920,Z574,Z574⟩,(R u7 Z1984 7),Z3641,Z5000⟩,⟨⟨Z882,(R Z7251 u28 28),Z882,Z882⟩,(R (R Z2448 u107 107) u127 127),(R Z4059 u90 90),(R (R Z5276 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5612 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1391 91),(R Z7698 u24 24),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2933 57),Z4494⟩,⟨⟨(R u7 Z339 7),(R (R Z6529 u24 24) u55 55),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1763 u106 106),Z3385,Z4824⟩,⟨⟨Z652,(R Z6985 u24 24),Z652,Z652⟩,(R u56 Z2044 56),Z3787,(R Z5052 u117 117)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z7321 u24 24),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,(R u121 Z2535 121),(R (R Z4150 u84 84) u106 106),(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5670 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1499 u125 125),Z7788,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2963 121),(R Z4678 u117 117)⟩,⟨⟨(R u65 Z427 65),Z6758,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u44 Z1835 44),Z3509,Z4853⟩,⟨⟨(R u7 Z716 7),(R (R Z7072 u28 28) u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u44 (R u43 Z2194 43) 44),Z3861,(R Z5119 u84 84)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z7377,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,(R (R Z2612 u118 118) u122 122),(R Z4215 u106 106),(R (R (R Z5378 u90 90) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5777 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1606,(R (R Z3093 u28 28) u64 64),(R Z4741 u106 106)⟩,⟨⟨Z493,(R Z6830 u24 24),Z493,Z493⟩,Z1893,Z3589,Z4924⟩,⟨⟨Z783,Z7181,Z783,Z783⟩,(R u44 Z2255 44),Z3886,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7458 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u56 Z2667 56),(R Z4296 u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5586 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7613,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2740 u54 54) u55 55),(R Z4431 u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z5862 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1723,Z3335,(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R Z596 u108 108),(R Z6931 u55 55),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u71 Z2007 71),Z3670,(R Z5014 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7273,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2453 u107 107) u127 127),(R Z4107 u117 117),Z5296⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5626,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1427 91),(R Z7716 u24 24),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2941 57),Z4548⟩,⟨⟨(R u71 Z364 71),Z6714,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1813 u107 107),Z3425,Z4830⟩,⟨⟨Z663,Z7016,Z663,Z663⟩,Z2061,Z3806,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z1038,Z7326,Z1038,Z1038⟩,Z2576,(R Z4166 u84 84),(R (R Z5353 u90 90) u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z5704 u117 117) u127 127),Z162,Z162⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7825,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4695 u117 117)⟩,⟨⟨Z446,(R (R Z6782 u24 24) u80 80),Z446,Z446⟩,Z1845,Z3524,(R (R Z4864 u106 106) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z7081 u55 55) u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u44 (R u43 Z2243 43) 44),Z3868,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨Z1108,(R Z7411 u80 80),Z1108,Z1108⟩,Z2646,Z4247,(R Z5392 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5784 u106 106) u117 117),Z247,Z247⟩,(R u94 Z1633 94),(R (R Z3121 u108 108) u122 122),Z4749⟩,⟨⟨(R Z541 u107 107),(R Z6841 u28 28),(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1922 u117 117),Z3595,(R Z4944 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z7197 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2318 u46 46),(R Z3986 u90 90),(R Z5196 u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z7490 u24 24),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u56 Z2673 56),(R (R Z4311 u90 90) u127 127),Z5519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5544 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1232 u120 120),(R (R Z7521 u24 24) u55 55),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2682,Z4376⟩,⟨⟨Z294,Z5821,Z294,Z294⟩,(R u1 Z1666 1),(R u62 (R u57 Z3131 57) 62),(R Z4756 u84 84)⟩,⟨⟨Z551,(R Z6883 u55 55),Z551,Z551⟩,Z1931,Z3615,(R Z4981 u106 106)⟩,⟨⟨(R u65 Z853 65),(R Z7241 u24 24),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2345 u110 110) u125 125),(R Z4010 u106 106),Z5233⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5597 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1376 91),(R Z7646 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R (R Z2874 u117 117) u120 120),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z330 71),Z6049,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1736,Z3372,(R Z4797 u90 90)⟩,⟨⟨Z605,(R Z6961 u28 28),Z605,Z605⟩,(R u71 Z2019 71),Z3756,Z5030⟩,⟨⟨(R u91 Z961 91),(R (R Z7297 u28 28) u80 80),(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R (R (R Z2503 u80 80) u108 108) u110 110) u128 128),(R Z4124 u84 84),(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,(R Z7749 u28 28),Z1461,Z1461⟩,(R u57 Z2946 57),(R Z4583 u106 106)⟩,⟨⟨(R u1 Z389 1),Z6741,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u44 Z1820 44),Z3454,Z4841⟩,⟨⟨(R u94 Z686 94),(R Z7042 u24 24),(R u94 Z686 94),(R u94 Z686 94)⟩,(R u57 (R u43 Z2086 43) 57),Z3829,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R Z1073 u117 117),Z7338,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z2586 u54 54),(R Z4184 u84 84),(R (R Z5363 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5752 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1555,(R u57 Z3029 57),(R Z4715 u117 117)⟩,⟨⟨Z460,(R Z6795 u24 24),Z460,Z460⟩,Z1860,Z3534,Z4883⟩,⟨⟨Z770,Z7156,Z770,Z770⟩,(R u44 (R u43 Z2248 43) 44),Z3877,(R (R (R Z5156 u84 84) u106 106) u127 127)⟩,⟨⟨Z1129,(R (R Z7433 u55 55) u80 80),Z1129,Z1129⟩,Z2656,(R Z4264 u90 90),(R Z5401 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5565 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z7567 u24 24),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2690,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z317 7),(R Z5837 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1694 65),(R Z3234 u64 64),(R (R Z4767 u84 84) u127 127)⟩,⟨⟨(R u44 Z559 44),(R Z6907 u28 28),(R u44 Z559 44),(R u44 Z559 44)⟩,(R (R Z1971 u110 110) u118 118),Z3619,Z4989⟩,⟨⟨Z875,(R Z7246 u24 24),Z875,Z875⟩,(R u43 Z2407 43),(R Z4051 u84 84),Z5266⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1388 91),(R (R Z7691 u24 24) u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R Z4467 u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z6341 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1760 u106 106),Z3380,Z4819⟩,⟨⟨Z646,(R Z6971 u24 24),Z646,Z646⟩,Z2030,Z3780,Z5040⟩,⟨⟨Z980,Z7307,Z980,Z980⟩,(R u57 Z2509 57),(R Z4138 u84 84),(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1472 u30 30),(R Z7766 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2957 121),Z4666⟩,⟨⟨(R u65 Z421 65),(R Z6754 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1828,Z3470,Z4847⟩,⟨⟨(R u7 Z710 7),(R Z7058 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2131 u106 106) u107 107),Z3858,(R Z5108 u84 84)⟩,⟨⟨Z1082,(R (R Z7352 u24 24) u55 55),Z1082,Z1082⟩,(R (R Z2607 u118 118) u122 122),(R Z4191 u90 90),(R (R Z5375 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5770 u106 106) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1563,(R u121 (R u91 Z3048 91) 121),(R Z4735 u90 90)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6809,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1869 u108 108),Z3568,(R Z4897 u127 127)⟩,⟨⟨Z777,(R Z7177 u24 24),Z777,Z777⟩,(R u44 (R u43 Z2252 43) 44),Z3881,(R Z5176 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7451 u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2663,(R Z4284 u90 90),(R (R Z5407 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7586 u24 24),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2706,(R Z4420 u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z5856 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1701 65),Z3323,Z4778⟩,⟨⟨Z586,(R Z6922 u28 28),Z586,Z586⟩,(R u7 Z1986 7),Z3644,(R Z5002 u106 106)⟩,⟨⟨Z897,(R Z7254 u28 28),Z897,Z897⟩,(R (R Z2450 u107 107) u127 127),Z4067,Z5285⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5615 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1392 91),(R Z7705 u24 24),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 Z2935 57),(R Z4498 u117 117)⟩,⟨⟨(R u7 Z343 7),(R (R Z6565 u28 28) u55 55),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u43 Z1773 43),Z3386,Z4826⟩,⟨⟨Z653,(R (R Z6991 u24 24) u55 55),Z653,Z653⟩,(R u56 Z2046 56),Z3799,(R Z5056 u127 127)⟩,⟨⟨(R Z993 u24 24),(R Z7322 u28 28),(R Z993 u24 24),(R Z993 u24 24)⟩,(R u121 Z2541 121),(R (R Z4151 u84 84) u106 106),(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5671 u106 106) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7809,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4686⟩,⟨⟨(R u65 Z428 65),Z6759,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u44 Z1836 44),Z3512,(R Z4860 u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z7075 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u44 (R u43 Z2196 43) 44),Z3862,(R Z5125 u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7378,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2613,Z4227,(R (R Z5380 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5778 u106 106) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z3118 u108 108) u122 122) u128 128),Z4743⟩,⟨⟨Z494,(R Z6832 u24 24),Z494,Z494⟩,Z1899,Z3591,Z4929⟩,⟨⟨Z784,(R (R Z7191 u24 24) u80 80),Z784,Z784⟩,(R u44 Z2256 44),Z3974,(R Z5185 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z7463 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2670,(R Z4306 u90 90),(R (R Z5417 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7632 u55 55),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2741 u54 54) u55 55),Z4443⟩,⟨⟨(R u71 Z326 71),(R Z5864 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1724,Z3341,(R Z4791 u90 90)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z6936 u28 28) u80 80),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,(R u71 Z2012 71),Z3689,(R Z5015 u106 106)⟩,⟨⟨(R Z915 u90 90),(R Z7277 u55 55),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2454,Z4113,Z5301⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5627,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1430 91),(R (R Z7717 u24 24) u55 55),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2942 57),(R Z4562 u106 106)⟩,⟨⟨(R u71 Z366 71),Z6731,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1816 u107 107),Z3427,Z4832⟩,⟨⟨(R Z673 u30 30),Z7017,(R Z673 u30 30),(R Z673 u30 30)⟩,Z2067,Z3809,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨Z1041,Z7327,Z1041,Z1041⟩,(R Z2581 u54 54),(R Z4168 u84 84),(R Z5356 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5707 u127 127),Z163,Z163⟩,(R u126 (R u94 Z1542 94) 126),(R u62 (R u57 Z2972 57) 62),Z4704⟩,⟨⟨Z452,(R (R Z6783 u28 28) u80 80),Z452,Z452⟩,Z1848,Z3527,(R Z4866 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z7084 u24 24),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u44 (R u43 Z2244 43) 44),Z3873,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u94 Z1110 94),(R (R Z7412 u24 24) u80 80),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2649,Z4248,(R Z5395 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5785 u106 106) u117 117) u127 127),Z267,Z267⟩,Z1637,(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z4751 u84 84)⟩,⟨⟨Z546,(R Z6843 u28 28),Z546,Z546⟩,(R Z1923 u117 117),Z3596,(R Z4945 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7227 u24 24),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2334,Z3995,(R Z5201 u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z7500 u55 55),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2675,(R (R Z4312 u90 90) u127 127),(R Z5522 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5549 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7529 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u56 Z2683 56),(R Z4383 u106 106)⟩,⟨⟨Z295,Z5826,Z295,Z295⟩,(R u1 Z1672 1),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z4758 u84 84) u106 106)⟩,⟨⟨(R u44 Z553 44),(R Z6891 u28 28),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1937,Z3616,Z4983⟩,⟨⟨(R u65 Z854 65),(R Z7242 u24 24),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2346 u110 110) u125 125),Z4022,Z5239⟩⟩,⟨⟨⟨Z35,(R Z5598 u106 106),Z35,Z35⟩,⟨(R u91 Z1381 91),(R Z7649 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4462⟩,⟨⟨(R u71 Z331 71),(R Z6111 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1741,Z3373,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨Z609,Z6962,Z609,Z609⟩,(R u71 Z2021 71),Z3763,Z5031⟩,⟨⟨(R Z966 u84 84),(R Z7298 u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z4128 u84 84) u90 90),(R Z5328 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5648 u117 117),Z88,Z88⟩,⟨(R Z1469 u30 30),(R Z7752 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2947 57),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨(R u1 Z398 1),Z6748,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1821,Z3456,Z4843⟩,⟨⟨(R u94 Z695 94),(R Z7043 u28 28),(R u94 Z695 94),(R u94 Z695 94)⟩,(R u57 (R u43 Z2095 43) 57),Z3830,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨(R Z1074 u117 117),Z7340,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2590,(R (R Z4186 u84 84) u127 127),(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5763 u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1556,(R u57 (R u43 Z3030 43) 57),(R Z4716 u117 117)⟩,⟨⟨Z462,Z6797,Z462,Z462⟩,Z1863,Z3563,Z4889⟩,⟨⟨Z771,Z7164,Z771,Z771⟩,(R u44 (R u43 Z2249 43) 44),Z3878,(R Z5165 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7437 u24 24) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2657,(R Z4266 u90 90),(R (R Z5402 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1244 57),(R Z7568 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2694,Z4413⟩,⟨⟨(R u71 Z318 71),Z5845,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1695 65),(R (R Z3235 u55 55) u64 64),(R Z4768 u90 90)⟩,⟨⟨(R u44 Z561 44),Z6912,(R u44 Z561 44),(R u44 Z561 44)⟩,(R (R Z1976 u110 110) u118 118),Z3620,Z4991⟩,⟨⟨Z877,(R (R Z7247 u24 24) u55 55),Z877,Z877⟩,(R u43 Z2413 43),Z4055,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5610 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1389 91),(R (R Z7695 u24 24) u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),Z4486⟩,⟨⟨(R u7 Z336 7),(R Z6359 u24 24),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1761,Z3382,Z4820⟩,⟨⟨Z647,Z6976,Z647,Z647⟩,(R u56 Z2033 56),Z3783,Z5045⟩,⟨⟨Z986,Z7313,Z986,Z986⟩,(R u57 Z2512 57),(R Z4140 u84 84),(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5666 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1476 94),(R (R Z7768 u28 28) u55 55),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2961 121),(R Z4671 u127 127)⟩,⟨⟨(R u65 Z422 65),Z6756,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1831,Z3471,(R Z4848 u127 127)⟩,⟨⟨(R u7 Z713 7),Z7061,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u44 Z2151 44),Z3859,(R Z5113 u84 84)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z7356 u28 28),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,(R (R Z2608 u118 118) u122 122),Z4199,(R (R Z5376 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5772 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1579 u27 27),(R u121 (R u91 Z3059 91) 121),Z4738⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z6817 u55 55),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1871,Z3569,(R Z4903 u127 127)⟩,⟨⟨Z779,(R Z7178 u28 28),Z779,Z779⟩,(R u44 Z2253 44),Z3882,(R Z5178 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z7455 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2664,(R Z4286 u90 90),(R Z5410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7590 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2717 u84 84) u120 120),Z4422⟩,⟨⟨(R u71 Z322 71),(R Z5858 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1704 65),Z3325,(R Z4783 u127 127)⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z6925,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,(R u7 Z1990 7),Z3645,Z5010⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7255 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2451 u127 127),(R Z4082 u106 106),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5616 u106 106) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1393 91),(R Z7713 u24 24),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2938 57),Z4506⟩,⟨⟨(R u71 Z361 71),(R Z6597 u55 55),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1788,Z3415,Z4827⟩,⟨⟨Z654,(R Z6994 u28 28),Z654,Z654⟩,(R u56 Z2047 56),Z3801,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z1023,Z7324,Z1023,Z1023⟩,(R u121 Z2542 121),(R (R Z4152 u84 84) u106 106),(R Z5350 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5686 u127 127),Z141,Z141⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7821,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u62 (R u57 Z2966 57) 62),Z4688⟩,⟨⟨(R u65 Z431 65),Z6761,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1837,Z3515,(R Z4861 u106 106)⟩,⟨⟨(R u7 Z720 7),(R Z7077 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u44 (R u43 Z2198 43) 44),Z3864,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z7381,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,Z2623,Z4232,(R (R (R Z5381 u90 90) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5779 u106 106) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3119 u122 122) u128 128),Z4744⟩,⟨⟨(R Z514 u27 27),(R Z6837 u24 24),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1919,Z3593,Z4935⟩,⟨⟨(R u1 Z814 1),(R (R Z7192 u28 28) u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u44 Z2257 44),(R Z3979 u84 84),(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z7465 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u56 Z2671 56),(R Z4307 u90 90),Z5513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5588 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1369 91),(R Z7634 u24 24),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2743 u54 54) u55 55),Z4448⟩,⟨⟨(R u71 Z327 71),(R Z5868 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1726,Z3351,(R Z4792 u90 90)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z6939 u80 80),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,(R u71 Z2013 71),Z3710,(R Z5019 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7278,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u44 Z2459 44),Z4115,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5630,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1439,(R (R Z7732 u24 24) u55 55),Z1439,Z1439⟩,(R u57 Z2943 57),(R Z4566 u106 106)⟩,⟨⟨(R u71 Z367 71),(R Z6733 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1817 u107 107),Z3428,Z4836⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7020,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z2079 u120 120),Z3823,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z1044,(R Z7331 u55 55),Z1044,Z1044⟩,(R Z2582 u54 54),(R Z4172 u84 84),(R Z5358 u90 90)⟩⟩,⟨⟨⟨Z185,(R Z5711 u106 106),Z185,Z185⟩,(R u126 (R u94 Z1546 94) 126),(R u57 Z3019 57),(R Z4707 u127 127)⟩,⟨⟨Z453,(R Z6786 u80 80),Z453,Z453⟩,Z1851,Z3528,(R (R Z4867 u106 106) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z7096 u24 24),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u44 (R u43 Z2245 43) 44),Z3874,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u94 Z1113 94),(R Z7416 u80 80),(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2651,(R Z4251 u127 127),(R (R Z5396 u90 90) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5788 u106 106) u127 127),Z268,Z268⟩,(R u94 Z1643 94),(R u62 (R u57 Z3125 57) 62),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z547,Z6866,Z547,Z547⟩,Z1924,Z3606,(R Z4950 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z7238 u24 24) u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2336,Z3999,(R Z5206 u90 90)⟩,⟨⟨(R Z1229 u84 84),(R (R Z7512 u24 24) u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u56 Z2677 56),Z4371,Z5525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7547,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u56 Z2684 56),Z4400⟩,⟨⟨Z296,(R Z5827 u127 127),Z296,Z296⟩,(R u65 Z1689 65),(R (R Z3232 u55 55) u64 64),(R Z4762 u84 84)⟩,⟨⟨(R u44 Z555 44),Z6894,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1954,Z3617,Z4985⟩,⟨⟨(R u65 Z856 65),(R Z7243 u24 24),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2401,Z4042,Z5245⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1384 91),Z7668,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2876 u120 120) u127 127),Z4464⟩,⟨⟨(R u71 Z332 71),(R Z6127 u24 24),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1750,Z3375,Z4814⟩,⟨⟨Z621,Z6964,Z621,Z621⟩,(R u71 Z2022 71),Z3776,Z5034⟩,⟨⟨Z973,(R Z7300 u80 80),Z973,Z973⟩,(R (R (R (R Z2506 u80 80) u108 108) u110 110) u128 128),(R Z4135 u84 84),(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5652 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1470 u30 30),(R (R Z7753 u28 28) u55 55),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2955 121),Z4644⟩,⟨⟨(R u65 Z415 65),(R Z6749 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u44 Z1823 44),Z3458,Z4844⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z7046,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,(R u121 Z2126 121),Z3832,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R Z1075 u117 117),(R Z7342 u55 55),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2596,(R (R Z4187 u84 84) u127 127),(R Z5371 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5766 u106 106),Z194,Z194⟩,Z1557,(R u57 (R u43 Z3032 43) 57),(R Z4732 u127 127)⟩,⟨⟨(R Z487 u90 90),(R Z6805 u55 55),(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1866 u108 108),Z3564,Z4892⟩,⟨⟨Z772,(R Z7173 u80 80),Z772,Z772⟩,(R u44 (R u43 Z2250 43) 44),Z3879,(R Z5170 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7442 u24 24) u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2660,(R (R Z4274 u90 90) u106 106),(R Z5403 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5567,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1245 57),(R (R Z7578 u24 24) u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2695,Z4416⟩,⟨⟨(R u71 Z319 71),(R Z5852 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1698 65),Z3319,Z4772⟩,⟨⟨(R u44 Z564 44),Z6919,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u7 Z1981 7),Z3632,(R Z4992 u106 106)⟩,⟨⟨Z879,(R Z7250 u28 28),Z879,Z879⟩,(R u43 Z2418 43),(R Z4058 u90 90),(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5611 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1390 91),(R (R (R Z7696 u24 24) u28 28) u55 55),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z4490⟩,⟨⟨(R u7 Z338 7),(R Z6525 u24 24),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1762 u106 106),Z3384,Z4821⟩,⟨⟨Z651,(R Z6981 u55 55),Z651,Z651⟩,(R u56 Z2042 56),Z3786,Z5049⟩,⟨⟨(R (R Z991 u24 24) u28 28),Z7320,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,(R u57 Z2518 57),(R Z4142 u84 84),(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5667 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1481 94),Z7780,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u121 Z2962 121),Z4676⟩,⟨⟨(R u65 Z424 65),Z6757,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u44 Z1833 44),Z3508,(R Z4849 u106 106)⟩,⟨⟨(R u7 Z714 7),(R (R Z7071 u24 24) u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2161 u46 46),Z3860,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z7370,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,(R (R Z2611 u118 118) u122 122),Z4203,(R (R Z5377 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5773 u106 106) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1603 u127 127),Z3071,Z4739⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z6829 u24 24) u28 28),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1879,Z3570,(R Z4919 u84 84)⟩,⟨⟨Z780,Z7179,Z780,Z780⟩,(R u44 Z2254 44),Z3884,(R Z5181 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z7456 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2666,(R Z4292 u90 90),(R (R Z5413 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5582 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7591 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2718 u84 84) u120 120),(R Z4430 u106 106)⟩,⟨⟨(R u71 Z324 71),(R (R Z5859 u117 117) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1712,Z3333,(R Z4787 u90 90)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z6926,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,(R u7 Z1995 7),Z3665,(R Z5013 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7258,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2452 u107 107) u127 127),(R Z4083 u106 106),Z5290⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5625,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1426 91),(R Z7715 u24 24),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2939 57),Z4545⟩,⟨⟨(R u71 Z363 71),(R Z6705 u55 55),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1797,Z3422,(R Z4828 u106 106)⟩,⟨⟨Z657,(R Z6999 u28 28),Z657,Z657⟩,Z2052,Z3803,(R Z5071 u84 84)⟩,⟨⟨Z1032,Z7325,Z1032,Z1032⟩,Z2560,(R Z4162 u84 84),(R Z5352 u90 90)⟩⟩,⟨⟨⟨Z161,Z5696,Z161,Z161⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7824,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4692 u127 127)⟩,⟨⟨Z440,Z6765,Z440,Z440⟩,(R u44 Z1838 44),Z3521,(R Z4862 u106 106)⟩,⟨⟨(R u7 Z722 7),(R Z7079 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u43 Z2207 43),Z3866,(R Z5136 u84 84)⟩,⟨⟨Z1105,(R (R Z7400 u24 24) u80 80),Z1105,Z1105⟩,(R Z2634 u55 55),Z4236,(R Z5391 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5781 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z3120 u108 108) u122 122) u128 128),Z4745⟩,⟨⟨(R u91 Z522 91),(R (R Z6838 u24 24) u55 55),(R u91 Z522 91),(R u91 Z522 91)⟩,(R Z1920 u117 117),Z3594,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z7193 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2310,Z3983,(R (R Z5192 u84 84) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7472 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u56 Z2672 56),(R Z4308 u90 90),Z5516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5594 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1372 91),(R Z7636 u24 24),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4450⟩,⟨⟨(R u71 Z328 71),(R (R Z5871 u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1729,Z3352,(R Z4793 u90 90)⟩,⟨⟨Z599,Z6959,Z599,Z599⟩,(R u71 Z2016 71),Z3713,(R (R Z5020 u106 106) u127 127)⟩,⟨⟨Z917,Z7284,Z917,Z917⟩,(R u44 Z2461 44),Z4116,Z5305⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7735 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u57 Z2944 57),(R Z4571 u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z6737 u24 24),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1818,Z3446,Z4838⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7025,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z2080 u120 120),Z3827,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1070,(R Z7333 u28 28),Z1070,Z1070⟩,Z2584,(R Z4182 u84 84),(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5715 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u94 (R Z1547 u90 90) 94),(R u57 Z3020 57),(R Z4708 u127 127)⟩,⟨⟨Z456,Z6793,Z456,Z456⟩,Z1854,Z3530,Z4876⟩,⟨⟨(R u71 Z746 71),(R Z7126 u24 24),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u44 (R u43 Z2246 43) 44),Z3875,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨Z1114,(R Z7417 u80 80),Z1114,Z1114⟩,Z2652,(R Z4259 u90 90),(R Z5397 u90 90)⟩⟩,⟨⟨⟨Z269,Z5817,Z269,Z269⟩,(R (R Z1657 u80 80) u128 128),(R u62 (R u57 Z3129 57) 62),(R Z4754 u84 84)⟩,⟨⟨Z548,(R Z6868 u55 55),Z548,Z548⟩,Z1925,Z3613,Z4971⟩,⟨⟨(R u65 Z849 65),(R Z7239 u24 24),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2339,Z4002,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R Z7515 u24 24),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u56 Z2679 56),Z4374,Z5530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14299 ok14299)
