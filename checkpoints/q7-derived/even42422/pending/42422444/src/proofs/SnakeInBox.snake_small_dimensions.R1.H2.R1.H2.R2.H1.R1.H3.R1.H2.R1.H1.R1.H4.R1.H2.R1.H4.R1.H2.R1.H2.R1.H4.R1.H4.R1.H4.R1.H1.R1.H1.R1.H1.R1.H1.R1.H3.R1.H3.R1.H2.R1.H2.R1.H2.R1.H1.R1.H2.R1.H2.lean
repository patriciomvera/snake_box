import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s20526 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136352327729216) (lf 90117) (lf 90117)) (node (lf 11215908654132681342992) (lf 8191102041038283653128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564360392) (lf 7453376415266868084784) (lf 14564360392) (lf 14564360392)) (lf 3359067)) (node (node (lf 221195) (lf 8043645207327418089526) (lf 221195) (lf 221195)) (node (lf 855787295844221098) (lf 909828289194442764) (lf 855787295844221098) (lf 855787295844221098)) (lf 57731273482311) (lf 100064886702104)) (node (node (lf 30238247673875) (lf 109958277021768) (lf 30238247673875) (lf 30238247673875)) (node (lf 13490495621) (lf 855771900197453846) (lf 13490495621) (lf 13490495621)) (lf 206716307161192) (lf 100061329932299)) (node (node (lf 125905692565637) (lf 1103490771497566246) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 891820489096872004) (lf 5436465227) (lf 5436465227)) (lf 3211559) (lf 704536))) (node (node (node (lf 1335431) (lf 835670) (lf 1335431) (lf 1335431)) (node (lf 12282388643) (lf 8560181037701221892104) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 7969885260326791331908) (lf 121510733373595) (lf 121510733373595)) (lf 3457381)) (node (node (lf 385041) (lf 1116992771199909942) (lf 385041) (lf 385041)) (node (lf 11732417495893667069982) (lf 7453178241490100633620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 59930564976683) (lf 119856096296984)) (node (node (lf 1261056275853246472) (lf 116555346919508) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 109964519030918) (lf 101165136740374) (lf 109964519030918) (lf 109964519030918)) (lf 16376365244) (lf 102260353220619)) (node (node (lf 12215181446) (lf 5460866824533992112136) (lf 12215181446) (lf 12215181446)) (node (lf 14698569923) (lf 828755800930730020) (lf 14698569923) (lf 14698569923)) (lf 3211569) (lf 954873077803057176))) (node (node (node (lf 9463472261) (lf 819749697295401004) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957927) (lf 7453151215494289850380) (lf 101717107957927) (lf 101717107957927)) (lf 12913148743045081579550) (lf 3506547)) (node (node (lf 11879456909) (lf 1116994970223034426) (lf 11879456909) (lf 11879456909)) (node (lf 106115691323553) (lf 7969732111551181389844) (lf 106115691323553) (lf 106115691323553)) (lf 1007699) (lf 12886007872)) (node (node (lf 2080595991) (lf 134700912934920) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 972865490777735194) (lf 44535120437257) (lf 44535120437257)) (lf 3178761) (lf 1026930672914726919)) (node (node (lf 26941055131685) (lf 6124994647185017716744) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 882795692287361060) (lf 52232775721031) (lf 52232775721031)) (lf 3473723) (lf 102266124582956))) (node (node (node (lf 1237127) (lf 954857685848326188) (lf 1237127) (lf 1237127)) (node (lf 16644513974) (lf 6272631652368769122316) (lf 16644513974) (lf 16644513974)) (lf 59930162520101) (lf 3473789)) (node (node (lf 14161207443) (lf 1026926274868330560) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 7969849205141493235732) (lf 14161584323) (lf 14161584323)) (lf 1108019663920054450) (lf 954857684640038923)) (node (node (lf 6644097059) (lf 747680009770287126) (lf 6644097059) (lf 6644097059)) (node (lf 972888033719779464) (lf 101166211137574) (lf 972888033719779464) (lf 972888033719779464)) (lf 3162391) (lf 9329000534)) (node (node (lf 103915728511141) (lf 87970057682952) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973401673) (lf 7969885243834116915238) (lf 5973401673) (lf 5973401673)) (lf 3211591) (lf 136351656640566)))) (node (node (node (node (lf 155659) (lf 125357748158536) (lf 155659) (lf 155659)) (node (lf 106114751766673) (lf 891813890416492552) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006204616) (lf 891820490707484740) (lf 136354006204616) (lf 136354006204616)) (lf 3211615)) (node (node (lf 1269899) (lf 8412670160794827784246) (lf 1269899) (lf 1269899)) (node (lf 855786745484361882) (lf 7453367388276404027404) (lf 855786745484361882) (lf 855786745484361882)) (lf 13208400238713586335814) (lf 105562176487448)) (node (node (lf 47832447000599) (lf 1026930673049174088) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369543813) (lf 999887088273571862) (lf 15369543813) (lf 15369543813)) (lf 136904835801273) (lf 981884783653765174)) (node (node (lf 125355399856260) (lf 134701986218032) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 972886381901316166) (lf 6375989323) (lf 6375989323)) (lf 3326247) (lf 868376))) (node (node (node (lf 1597579) (lf 14630568026) (lf 1597579) (lf 1597579)) (node (lf 837769598262853778) (lf 8560262102494514708488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999920078253867210) (lf 8560262135479863541828) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424615)) (node (node (lf 1187979) (lf 8412580091001303466042) (lf 1187979) (lf 1187979)) (node (lf 12953575607) (lf 101165808386068) (lf 12953575607) (lf 12953575607)) (lf 13355992207350703931434) (lf 9060532248)) (node (node (lf 6107389979) (lf 1117012562409111638) (lf 6107389979) (lf 6107389979)) (node (lf 44535120453701) (lf 882787995705966614) (lf 44535120453701) (lf 44535120453701)) (lf 16510599358) (lf 1116994970222805003)) (node (node (lf 32438613270563) (lf 7453115184498247565320) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531272257522516036) (lf 828759099465662500) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375413) (lf 116554004594712))) (node (node (node (lf 10000375941) (lf 8412580083304722071596) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 8559955859918876213260) (lf 135802102669479) (lf 135802102669479)) (lf 23623090264) (lf 3408249)) (node (node (lf 792721505079361672) (lf 1026922976736215098) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106115288670369) (lf 747678907372978196) (lf 106115288670369) (lf 106115288670369)) (lf 679987) (lf 704523)) (node (node (lf 6375596055) (lf 1103500665089097736) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 828755800259641370) (lf 57730333810761) (lf 57730333810761)) (lf 3326217) (lf 116557292945492)) (node (node (lf 59926403964941) (lf 675614716265152520) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 8560181053094384680996) (lf 47834326425623) (lf 47834326425623)) (lf 3211583) (lf 119858310889516))) (node (node (node (lf 40133852209157) (lf 94565114232876) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638576050203) (lf 8560027917512914272268) (lf 34638576050203) (lf 34638576050203)) (lf 13134568226422340206660) (lf 1105931)) (node (node (lf 1677893651) (lf 981890278997311552) (lf 1677893651) (lf 1677893651)) (node (lf 15235342531) (lf 8560181044298291658772) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 1116987274648551468)) (node (node (lf 15235063971) (lf 134701181567012) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 909820593955225642) (lf 1663051) (lf 1663051)) (lf 3408153) (lf 119855827959898)) (node (node (lf 846773498580123812) (lf 6125057697579801018376) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106505241) (lf 7969786166841337839658) (lf 48934106505241) (lf 48934106505241)) (lf 3195211) (lf 119859250413626)))) (node (node (node (node (lf 548899) (lf 14227783764) (lf 548899) (lf 548899)) (node (lf 105564995944592) (lf 7453340364479616499720) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 999907981276201030) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408225)) (node (node (lf 3020038157) (lf 100062403936310) (lf 3020038157) (lf 3020038157)) (node (lf 105565801365676) (lf 6272568606372032331796) (lf 105565801365676) (lf 105565801365676)) (lf 57731273498697) (lf 116557292929048)) (node (node (lf 100065692762246) (lf 116555078352980) (lf 100065692762246) (lf 100065692762246)) (node (lf 56630687899719) (lf 828753600967917590) (lf 56630687899719) (lf 56630687899719)) (lf 1007723) (lf 1116992772206690358)) (node (node (lf 56628540203047) (lf 1103500668712976446) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513254010252492816) (lf 999910178688843850) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260715) (lf 954863182198259736))) (node (node (node (lf 7158066364012550996100) (lf 15301689444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 169328146415636) (lf 6051198665889813790732) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853205) (lf 8560262136579375169606) (lf 14832853205) (lf 14832853205)) (lf 3441003)) (node (node (lf 1140957193) (lf 954865381355978810) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 87970862989332) (lf 175926223028272) (lf 175926223028272)) (lf 1639370194860933164) (lf 136347495104523)) (node (node (lf 119857170497674) (lf 136347495776342) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933703852103) (lf 972859988790345750) (lf 48933703852103) (lf 48933703852103)) (lf 3227907) (lf 954868679756480523)) (node (node (lf 90068884532267570048622602) (lf 7010429355525432049672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531272257522401300) (lf 855785095276511268) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506485) (lf 1117009263874179096))) (node (node (node (lf 13221666949) (lf 8043681230626878980140) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 7453178237092054122508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859683) (lf 3506553)) (node (node (lf 3422740499) (lf 8043681241621995257920) (lf 3422740499) (lf 3422740499)) (node (lf 869299194036617376) (lf 7969759133148945661972) (lf 869299194036617376) (lf 869299194036617376)) (lf 2007251) (lf 15301959780)) (node (node (lf 1573025) (lf 134700913033236) (lf 1573025) (lf 1573025)) (node (lf 119310502125765) (lf 909828290133966874) (lf 119310502125765) (lf 119310502125765)) (lf 3293453) (lf 116557293076564)) (node (node (lf 11068262641749675245580) (lf 6125012661583527231496) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511432038939215151174) (lf 828759099599880230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935) (lf 136350985551916))) (node (node (node (lf 9740205143287027277830) (lf 1026915279886385196) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105016045559987) (lf 7453250294686092181516) (lf 105016045559987) (lf 105016045559987)) (lf 128108474425541) (lf 136348502523915)) (node (node (lf 5704458261) (lf 105560230641728) (lf 5704458261) (lf 5704458261)) (node (lf 55531042054213) (lf 8560262109091584475156) (lf 55531042054213) (lf 55531042054213)) (lf 7986798679) (lf 837769590141796363)) (node (node (lf 12013887651) (lf 1103475378200330276) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 108864000491590) (lf 13624713357) (lf 13624713357)) (lf 3293467) (lf 125353654567012)) (node (node (lf 846773498580074636) (lf 738665111048454152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5973385241) (lf 7453367404769078444074) (lf 5973385241) (lf 5973385241)) (lf 3375445) (lf 136351925076026)))) (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7969876220142187741192) (lf 417827) (lf 417827)) (node (lf 122610379350227) (lf 1044953873154637912) (lf 122610379350227) (lf 122610379350227)) (lf 3539297)) (node (node (lf 11611021453) (lf 9150566945342316298294) (lf 11611021453) (lf 11611021453)) (node (lf 34638576148511) (lf 675621313334919188) (lf 34638576148511) (lf 34638576148511)) (lf 15638241481) (lf 5771558923)) (node (node (lf 48929945346069) (lf 981901274113589332) (lf 48929945346069) (lf 48929945346069)) (node (lf 98530627489893313900199942) (lf 7453250300183650320406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 25502367852) (lf 900822189115768890)) (node (node (lf 10847144912193109417990) (lf 1103500669518282826) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107619411) (lf 1044953871544025176) (lf 6107619411) (lf 6107619411)) (lf 3457325) (lf 954865381221548056))) (node (node (node (lf 4630585349) (lf 16643981418) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 828743704692031500) (lf 34638307581975) (lf 34638307581975)) (lf 6376087639) (lf 3482023)) (node (node (lf 5435957257) (lf 981886979388653626) (lf 5435957257) (lf 5435957257)) (node (lf 106115691421873) (lf 828752501322055700) (lf 106115691421873) (lf 106115691421873)) (lf 974947) (lf 12214255627)) (node (node (lf 19059130388) (lf 1117018059967348836) (lf 19059130388) (lf 19059130388)) (node (lf 48933166964745) (lf 101165808435226) (lf 48933166964745) (lf 48933166964745)) (lf 3449251) (lf 1116998269764829248)) (node (node (lf 94569476931722) (lf 666607517010395144) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 972878685588357156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522871) (lf 1026940568519524376))) (node (node (node (lf 188423) (lf 9150485875051465343020) (lf 188423) (lf 188423)) (node (lf 136902151184567) (lf 891800696545394700) (lf 136902151184567) (lf 136902151184567)) (lf 15369789635) (lf 3375485)) (node (node (lf 12013707411) (lf 954868680964603968) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 909828289731313684) (lf 5033746499) (lf 5033746499)) (lf 2023603) (lf 16643981323)) (node (node (lf 2617548835) (lf 1103500665894404116) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 7453376403172240179226) (lf 128107668906181) (lf 128107668906181)) (lf 3244303) (lf 1117009264881107028)) (node (node (lf 103915728511147) (lf 101165808287752) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973401685) (lf 909828290939273254) (lf 5973401685) (lf 5973401685)) (lf 3506497) (lf 12214517814))) (node (node (node (lf 109960357789828) (lf 1116987273641803820) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015911276715) (lf 7453277316283856453644) (lf 105015911276715) (lf 105015911276715)) (lf 1099005867797004484) (lf 94560952975371)) (node (node (lf 14228299922) (lf 954873079011115080) (lf 14228299922) (lf 14228299922)) (node (lf 15369543875) (lf 747685509140365334) (lf 15369543875) (lf 15369543875)) (lf 16712130743) (lf 954863185621057590)) (node (node (lf 6778298403) (lf 1103489671851704356) (lf 6778298403) (lf 6778298403)) (node (lf 13557596300) (lf 122058140024926) (lf 13557596300) (lf 13557596300)) (lf 3490077) (lf 12482723864)) (node (node (lf 3154468903) (lf 7010510420318724866056) (lf 3154468903) (lf 3154468903)) (node (lf 5973286937) (lf 8191264189316566958122) (lf 5973286937) (lf 5973286937)) (lf 3490133) (lf 119859653066816))))) (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (node (lf 1369121227842879504) (lf 7453250292487068925960) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16644776148) (lf 909831590682116158) (lf 16644776148) (lf 16644776148)) (lf 3391835)) (node (node (lf 352267) (lf 8412580088802280210486) (lf 352267) (lf 352267)) (node (lf 855787295844221082) (lf 101164465651724) (lf 855787295844221082) (lf 855787295844221082)) (lf 57731273252903) (lf 102263641554968)) (node (node (lf 47830433718291) (lf 1117002666804428872) (lf 47830433718291) (lf 47830433718291)) (node (lf 125908377215173) (lf 891800697216483350) (lf 125908377215173) (lf 125908377215173)) (lf 206716307161176) (lf 100064886964278)) (node (node (lf 94569074278532) (lf 1103500667102363686) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 999906880153960516) (lf 5436465223) (lf 5436465223)) (lf 3227943) (lf 14630469656))) (node (node (node (lf 1597575) (lf 868438) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 972852292208951304) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 8560181070686570725444) (lf 122610245066955) (lf 122610245066955)) (lf 3539301)) (node (node (lf 253963) (lf 1116992771199942710) (lf 253963) (lf 253963)) (node (lf 11732412989545260630046) (lf 738678309751390228) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13355992207901063921738) (lf 125353386082328)) (node (node (lf 1269787) (lf 1117009263874326612) (lf 1269787) (lf 1269787)) (node (lf 13423403142) (lf 972878684648833046) (lf 13423403142) (lf 13423403142)) (lf 2023647) (lf 981886982408585274)) (node (node (lf 100066766635142) (lf 720652915320127496) (lf 100066766635142) (lf 100066766635142)) (node (lf 14698569875) (lf 7453250307880231714852) (lf 14698569875) (lf 14698569875)) (lf 3244337) (lf 109956934729752))) (node (node (node (lf 10000343173) (lf 9150404810258172526636) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091751) (lf 666609716033650700) (lf 105015777091751) (lf 105015777091751)) (lf 1827034) (lf 3539315)) (node (node (lf 10805715081) (lf 8412697184591615311930) (lf 10805715081) (lf 10805715081)) (node (lf 106115557171377) (lf 8191093040436098662420) (lf 106115557171377) (lf 106115557171377)) (lf 1007667) (lf 13422878792)) (node (node (lf 4228112411) (lf 1103472077786349576) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 828752501724708890) (lf 57730333745221) (lf 57730333745221)) (lf 3211529) (lf 1026930672914726923)) (node (node (lf 26941055131661) (lf 828744803935240200) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 7453376408669798318116) (lf 52232775720983) (lf 52232775720983)) (lf 3506491) (lf 105564659515436))) (node (node (node (lf 1368199) (lf 954857686116761644) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 828752500785184780) (lf 136352328261814) (lf 136352328261814)) (lf 59930430971941) (lf 3506557)) (node (node (lf 12013756563) (lf 105560230510656) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 7305793440084505690132) (lf 15235326147) (lf 15235326147)) (lf 2040053) (lf 954857688331354156)) (node (node (lf 11208532131) (lf 855766400827375638) (lf 11208532131) (lf 11208532131)) (node (lf 1044945627757707400) (lf 891803996422455334) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3227927) (lf 136348502523990)) (node (node (lf 97318390243469) (lf 972865489569775624) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901719) (lf 909818389563260966) (lf 8120901719) (lf 8120901719)) (lf 3227975) (lf 105565599039546)))) (node (node (node (node (lf 286731) (lf 13422608456) (lf 286731) (lf 286731)) (node (lf 12953460909) (lf 909828288926007304) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 107764488208452) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 1400971) (lf 954863183406465078) (lf 1400971) (lf 1400971)) (node (lf 12953559227) (lf 7453376395475658784780) (lf 12953559227) (lf 12953559227)) (lf 13208400238713586335782) (lf 109960223064088)) (node (node (lf 84022336846697872777953286) (lf 1026930673317609544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670170696942895236) (lf 1044923084547358742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1121531563521933528) (lf 1026920779659116598)) (node (node (lf 1026915284114751620) (lf 1103500667773452336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 999907979665588294) (lf 6375989319) (lf 6375989319)) (lf 3162411) (lf 16643981336))) (node (node (node (lf 1335443) (lf 14630600794) (lf 1335443) (lf 1335443)) (node (lf 3422855189) (lf 5534689831825006821388) (lf 3422855189) (lf 3422855189)) (node (lf 999920078253867162) (lf 972886377069412422) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457383)) (node (node (lf 1187975) (lf 864793390150582330) (lf 1187975) (lf 1187975)) (node (lf 12819325111) (lf 855771900063236116) (lf 12819325111) (lf 12819325111)) (lf 7315742821) (lf 9328967704)) (node (node (lf 85232590957989897410068490) (lf 125351171489878) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 891795194960723990) (lf 48933166964805) (lf 48933166964805)) (lf 3162371) (lf 1116994971498381370)) (node (node (lf 58827831877675) (lf 720657313366704136) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 792723699739787300) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391797) (lf 1026937269984591896))) (node (node (node (lf 11074117765) (lf 864785693569187884) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 720658413146783756) (lf 135802505322663) (lf 135802505322663)) (lf 23623090256) (lf 3424633)) (node (node (lf 1204243) (lf 1116994970223165498) (lf 1204243) (lf 1204243)) (node (lf 869299194305118384) (lf 7969741118750436147220) (lf 869299194305118384) (lf 869299194305118384)) (lf 13651140118577370775602) (lf 1138774)) (node (node (lf 6375858207) (lf 1103503963624030216) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 7453250302382673575962) (lf 48933703852041) (lf 48933703852041)) (lf 3178765) (lf 116557561380948)) (node (node (lf 26941055082509) (lf 7969669054559328321544) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907527) (lf 972867685371740196) (lf 65427317907527) (lf 65427317907527)) (lf 3244351) (lf 125355869110316))) (node (node (node (lf 9739988966106397196292) (lf 1116987273641639980) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11585104751532957909034) (lf 828753600296828940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134568226422340206628) (lf 100064618266635)) (node (node (lf 204821) (lf 9150566950839874437184) (lf 204821) (lf 204821)) (node (lf 14161633475) (lf 909808493958610964) (lf 14161633475) (lf 14161633475)) (lf 8121147495) (lf 1116987273641295883)) (node (node (lf 11476983971) (lf 16443179168) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 909823892490108976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3424537) (lf 119853881704459)) (node (node (lf 792728653582860428) (lf 828752500516749320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882073) (lf 8560081977201117233194) (lf 66526426882073) (lf 66526426882073)) (lf 3178833) (lf 125356808634426)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119860995244116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 7969849198544423469064) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 111063023091786) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440993)) (node (node (lf 3020005381) (lf 100062672371766) (lf 3020005381) (lf 3020005381)) (node (lf 1564735) (lf 828744804740546580) (lf 1564735) (lf 1564735)) (lf 66527500755017) (lf 116553869885451)) (node (node (lf 10134634630) (lf 116555346788436) (lf 10134634630) (lf 10134634630)) (node (lf 56630151012419) (lf 7453232285785140805654) (lf 56630151012419) (lf 56630151012419)) (lf 1007707) (lf 1116992772475125814)) (node (node (lf 10846928735012479320070) (lf 134703462613062) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 118757993939024) (lf 1728595) (lf 1728595)) (lf 3309867) (lf 100061329932312))) (node (node (node (lf 872488965) (lf 136354743648356) (lf 872488965) (lf 872488965)) (node (lf 20669825044) (lf 6124985642184786214924) (lf 20669825044) (lf 20669825044)) (node (lf 1810651) (lf 1044953867785797712) (lf 1810651) (lf 1810651)) (lf 3457387)) (node (node (lf 3288473613) (lf 8043735281518988918842) (lf 3288473613) (lf 3288473613)) (node (lf 21475369022) (lf 972865490375082004) (lf 21475369022) (lf 21475369022)) (lf 1908913) (lf 11543085067)) (node (node (lf 119859250946186) (lf 1026940568922259546) (lf 119859250946186) (lf 119859250946186)) (node (lf 57729796874311) (lf 1044917583902015510) (lf 57729796874311) (lf 57729796874311)) (lf 3293443) (lf 105558888153099)) (node (node (lf 90068884532267569981440010) (lf 7231790284410349322248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237829) (lf 891813892295540772) (lf 121510599237829) (lf 121510599237829)) (lf 3522869) (lf 125351037157400))) (node (node (node (lf 13221798021) (lf 8412616112101741101100) (lf 13221798021) (lf 13221798021)) (node (lf 9076626847213796245654) (lf 738678309214519308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6913040483) (lf 3539321)) (node (node (lf 5570224147) (lf 8412616123096857378880) (lf 5570224147) (lf 5570224147)) (node (lf 869298094524989600) (lf 792714903646765076) (lf 869298094524989600) (lf 869298094524989600)) (lf 2007219) (lf 1106022)) (node (node (lf 12886220944) (lf 1103472078591655956) (lf 12886220944) (lf 12886220944)) (node (lf 128106595147973) (lf 101165405175834) (lf 128106595147973) (lf 128106595147973)) (lf 3326221) (lf 116557561512020)) (node (node (lf 11068532859376786292772) (lf 828747002958528520) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151126) (lf 7453277330577507614758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375425) (lf 102266795671606))) (node (node (node (lf 79174032212100) (lf 1026915280154820652) (lf 79174032212100) (lf 79174032212100)) (node (lf 105016045559963) (lf 7969759128750899150860) (lf 105016045559963) (lf 105016045559963)) (lf 128108474425509) (lf 1105944)) (node (node (lf 696341) (lf 954873077937373256) (lf 696341) (lf 696341)) (node (lf 55531042021381) (lf 828747003898052630) (lf 55531042021381) (lf 55531042021381)) (lf 7986798647) (lf 837769595577647158)) (node (node (lf 15235113123) (lf 1103478676735262756) (lf 15235113123) (lf 15235113123)) (node (lf 14832672909) (lf 111063023747146) (lf 14832672909) (lf 14832672909)) (lf 3375389) (lf 1117018059967332363)) (node (node (lf 3288719403) (lf 7969732104954111623176) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865737) (lf 7453376411968333201450) (lf 66526426865737) (lf 66526426865737)) (lf 3391829) (lf 109964048269376)))) (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (node (lf 417811) (lf 8560172030501967134728) (lf 417811) (lf 417811)) (node (lf 122610379350219) (lf 7453376422963449479230) (lf 122610379350219) (lf 122610379350219)) (lf 3375461)) (node (node (lf 11610988677) (lf 1026920777444524086) (lf 11610988677) (lf 11610988677)) (node (lf 96111964126363120197550110) (lf 7969669061156398088212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136904835899593) (lf 9328836632)) (node (node (lf 48929945346057) (lf 9150566961834990714964) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217785703672605851654) (lf 7453277321781414592534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007261) (lf 954865381221548043)) (node (node (lf 88859811120685952352403462) (lf 134704670638160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 1044957170078908510) (lf 14698586323) (lf 14698586323)) (lf 3506477) (lf 102261695397912))) (node (node (node (lf 2483134469) (lf 7379517379178834346028) (lf 2483134469) (lf 2483134469)) (node (lf 65425170161703) (lf 7010429357724455305228) (lf 65425170161703) (lf 65425170161703)) (lf 6376054863) (lf 3359091)) (node (node (lf 5436219409) (lf 1026922976333447226) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421857) (lf 7231862348601457147924) (lf 106115691421857) (lf 106115691421857)) (lf 974931) (lf 12214951990)) (node (node (lf 19059130380) (lf 1117018059967381604) (lf 19059130380) (lf 19059130380)) (node (lf 57729259986953) (lf 891800697484918810) (lf 57729259986953) (lf 57729259986953)) (lf 3514795) (lf 1116998270033264704)) (node (node (lf 102266125508746) (lf 7969660047360073564168) (lf 102266125508746) (lf 102266125508746)) (node (lf 9002984002601856041108) (lf 7453340379872779288612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359035) (lf 119853881704472))) (node (node (node (lf 319495) (lf 954857684774584364) (lf 319495) (lf 319495)) (node (lf 12886417590) (lf 909815095054909452) (lf 12886417590) (lf 12886417590)) (lf 15369789603) (lf 3391869)) (node (node (lf 14161191059) (lf 954868681233039424) (lf 14161191059) (lf 14161191059)) (node (lf 6644359235) (lf 101165002522644) (lf 6644359235) (lf 6644359235)) (lf 1859795) (lf 16644137080)) (node (node (lf 2885984291) (lf 972858891627593748) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 909811792493494298) (lf 119310502109321) (lf 119310502109321)) (lf 3260687) (lf 1117009263874179083)) (node (node (lf 103915460059301) (lf 882793497022201864) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 101166210482214) (lf 48934106603593) (lf 48934106603593)) (lf 3522881) (lf 125356540198966))) (node (node (node (lf 109960827576454) (lf 8412553067204515938358) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015911276699) (lf 7969786150348663422988) (lf 105015911276699) (lf 105015911276699)) (lf 1099005867797004452) (lf 94567328481304)) (node (node (lf 116558232961156) (lf 954873079279550536) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182403) (lf 765699907649880086) (lf 125908377182403) (lf 125908377182403)) (lf 2023607) (lf 954863182198259723)) (node (node (lf 6778363941) (lf 1103490771363348516) (lf 6778363941) (lf 6778363941)) (node (lf 14765605004) (lf 127555698163816) (lf 14765605004) (lf 14765605004)) (lf 3522845) (lf 12885426200)) (node (node (lf 4228243499) (lf 7453232278088559411208) (lf 4228243499) (lf 4228243499)) (node (lf 8120901657) (lf 8560199070791429079082) (lf 8120901657) (lf 8120901657)) (lf 3539285) (lf 125357211287616))))) (node (node (node (node (node (lf 286725) (lf 13422477384) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 7453277314084833198088) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354006204616) (lf 972881985465417790) (lf 136354006204616) (lf 136354006204616)) (lf 3440987)) (node (node (lf 614411) (lf 8043681236124437119030) (lf 614411) (lf 614411)) (node (lf 855787295844155546) (lf 972878683977744396) (lf 855787295844155546) (lf 855787295844155546)) (lf 56631493189671) (lf 102258473893899)) (node (node (lf 30238650343447) (lf 981894677043822664) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369674949) (lf 909815095725998102) (lf 15369674949) (lf 15369674949)) (lf 206716307046488) (lf 981884783385329718)) (node (node (lf 125355869642914) (lf 1103503965637296166) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1044942876427747396) (lf 6376005711) (lf 6376005711)) (lf 3260711) (lf 15301640216))) (node (node (node (lf 1204363) (lf 16643981398) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 1044909887320621064) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 972885277557784644) (lf 122610245066907) (lf 122610245066907)) (lf 3359079)) (node (node (lf 385035) (lf 7822284280641524072506) (lf 385035) (lf 385035)) (node (lf 106115691405495) (lf 747685509006147604) (lf 106115691405495) (lf 106115691405495)) (lf 13355992207901063921706) (lf 125351036649483)) (node (node (lf 3959676955) (lf 1117009263874359380) (lf 3959676955) (lf 3959676955)) (node (lf 13356253318) (lf 999900282413105174) (lf 13356253318) (lf 13356253318)) (lf 2023615) (lf 981886979388424203)) (node (node (lf 1400875) (lf 6124949611188743929864) (lf 1400875) (lf 1400875)) (node (lf 981901281160872082) (lf 7969759141945038684196) (lf 981901281160872082) (lf 981901281160872082)) (lf 3309873) (lf 1026930672914726936))) (node (node (node (lf 11074084997) (lf 8043618180232095678508) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091735) (lf 7969660049559096819724) (lf 105015777091735) (lf 105015777091735)) (lf 6376071249) (lf 3252619)) (node (node (lf 11879456905) (lf 981886980462428218) (lf 11879456905) (lf 11879456905)) (node (lf 106115557171361) (lf 828753600833699860) (lf 106115557171361) (lf 106115557171361)) (lf 811091) (lf 14228185172)) (node (node (lf 6375596059) (lf 1103478674856214536) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 7453223280784909303834) (lf 48933166948361) (lf 48933166948361)) (lf 3227913) (lf 109960223342664)) (node (node (lf 24741897609229) (lf 7305586267904576503816) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 891802891542118436) (lf 48934106488855) (lf 48934106488855)) (lf 3522875) (lf 116559775957036))) (node (node (node (lf 1630343) (lf 9150539918246993887276) (lf 1630343) (lf 1630343)) (node (lf 16644571321) (lf 7453223273088327909388) (lf 16644571321) (lf 16644571321)) (lf 57731139018789) (lf 3539325)) (node (node (lf 14161240211) (lf 8412697187890150195264) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 891794095449096212) (lf 13624729795) (lf 13624729795)) (lf 2007269) (lf 94567328825388)) (node (node (lf 11476967587) (lf 1103500666028621846) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258696) (lf 909818394931970086) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3277079) (lf 136347495612427)) (node (node (lf 103915728511117) (lf 999887087334047752) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401625) (lf 828759099868315690) (lf 5973401625) (lf 5973401625)) (lf 3293511) (lf 109963645616186)))) (node (node (node (node (lf 548875) (lf 13422641224) (lf 548875) (lf 548875)) (node (lf 11879686289) (lf 101164197216264) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 108863999836230) (lf 52232909840411) (lf 52232909840411)) (lf 3342687)) (node (node (lf 1663115) (lf 954863183674900534) (lf 1663115) (lf 1663115)) (node (lf 12685107373) (lf 5682272796012252938260) (lf 12685107373) (lf 12685107373)) (lf 1908841) (lf 109955994812427)) (node (node (lf 84023517438318590189256710) (lf 9150611991234194735176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 47834058006599) (lf 828752501456273430) (lf 47834058006599) (lf 47834058006599)) (lf 1121531563521933496) (lf 100064618659894)) (node (node (lf 125355869642884) (lf 1103503966308384816) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465225) (lf 1044943975939375174) (lf 5436465225) (lf 5436465225)) (lf 3195179) (lf 900814488306286616))) (node (node (node (lf 1597587) (lf 136354072559706) (lf 1597587) (lf 1597587)) (node (lf 20669939748) (lf 5682263784414951669772) (lf 20669939748) (lf 20669939748)) (node (lf 999920078253801626) (lf 1044943972181082182) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359083)) (node (node (lf 9664807046) (lf 8412616119798322495546) (lf 9664807046) (lf 9664807046)) (node (lf 105565935583414) (lf 891800697082265620) (lf 105565935583414) (lf 105565935583414)) (lf 7315742765) (lf 9329000472)) (node (node (lf 120409073868947) (lf 125351439925334) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259987013) (lf 7969885235038023893014) (lf 57729259987013) (lf 57729259987013)) (lf 3187075) (lf 900825487650652224)) (node (node (lf 90067113590792198824411146) (lf 6124985639985762959368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544182333624451366932) (lf 7969786163542802956324) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3424565) (lf 116555078336536))) (node (node (node (lf 13221601413) (lf 7822320301741961707564) (lf 13221601413) (lf 13221601413)) (node (lf 7010591510958326464662) (lf 7453160222693544607756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520355442768) (lf 3449251)) (node (node (lf 1812111379) (lf 1116994970223198266) (lf 1812111379) (lf 1812111379)) (node (lf 869299194305118368) (lf 828755799856988180) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023669) (lf 14630838362)) (node (node (lf 12886220944) (lf 1103463281961631756) (lf 12886220944) (lf 12886220944)) (node (lf 57729796874249) (lf 7453277323980437848090) (lf 57729796874249) (lf 57729796874249)) (lf 3195149) (lf 981901276328181844)) (node (node (lf 59926672416781) (lf 8559964864919107715080) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 828755801064947750) (lf 52232641372183) (lf 52232641372183)) (lf 3277119) (lf 11543560236))) (node (node (node (lf 79791760533807327459983364) (lf 8412697176895033917484) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957909018) (lf 7453232280287582666764) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134568224772871192612) (lf 105562176487435)) (node (node (lf 5704458261) (lf 1026926275002662976) (lf 5704458261) (lf 5704458261)) (node (lf 15235375299) (lf 972858889278717972) (lf 15235375299) (lf 15235375299)) (lf 8121147479) (lf 1116987274916986924)) (node (node (lf 12013854883) (lf 134703731703882) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 104465953980478) (lf 14698504387) (lf 14698504387)) (lf 3490073) (lf 119856096428122)) (node (node (lf 846773498580123788) (lf 7231862342004387381256) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5973385289) (lf 909828291207708714) (lf 5973385289) (lf 5973385289)) (lf 3244369) (lf 12483084346)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (node (lf 450611) (lf 7305793433487435923464) (lf 450611) (lf 450611)) (node (lf 12765696389844702937114) (lf 118759604551760) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490145)) (node (node (lf 9887652990688889487364) (lf 1116992771199778870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738356244535) (lf 7010438369321756573716) (lf 35738356244535) (lf 35738356244535)) (lf 66527500738633) (lf 116557561364504)) (node (node (lf 12215050374) (lf 1117009263874195540) (lf 12215050374) (lf 12215050374)) (node (lf 56630687883331) (lf 8560036930209727168534) (lf 56630687883331) (lf 56630687883331)) (lf 1007675) (lf 864793392096739386)) (node (node (lf 10847144907794593103878) (lf 1103500669249847366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 127554087092304) (lf 5839167571) (lf 5839167571)) (lf 3375405) (lf 1026920777309929496))) (node (node (node (lf 1409359877) (lf 868454) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3342701)) (node (node (lf 5435957261) (lf 8412670162993851039802) (lf 5435957261) (lf 5435957261)) (node (lf 21475369008) (lf 999887088139354132) (lf 21475369008) (lf 21475369008)) (lf 1900720) (lf 11543863340)) (node (node (lf 981886983751221386) (lf 9150612001129799385178) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535120453641) (lf 738678310154043418) (lf 44535120453641) (lf 44535120453641)) (lf 3318163) (lf 981890280943468608)) (node (node (lf 102815948431523) (lf 7305577260705321746440) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 909828290805055524) (lf 119311307415701) (lf 119311307415701)) (lf 3359031) (lf 7114244120))) (node (node (node (lf 1105927) (lf 900814490319781932) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 765699906978791436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181475939) (lf 3187075)) (node (node (lf 10134659219) (lf 954868679890862144) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 7969786154746709934100) (lf 1597507) (lf 1597507)) (lf 2023651) (lf 1138790)) (node (node (lf 12886220944) (lf 134702523645972) (lf 12886220944) (lf 12886220944)) (node (lf 128107668906183) (lf 999900282681540634) (lf 128107668906183) (lf 128107668906183)) (lf 3162383) (lf 116555346771979)) (node (node (lf 11068532857727317475340) (lf 7453178234893030866952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511405016791359471638) (lf 882806693175001126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408193) (lf 109963377180726))) (node (node (node (lf 900799099506311300) (lf 9150611975841031946284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916399648939) (lf 8560054939110678544396) (lf 103916399648939) (lf 103916399648939)) (lf 125909316706469) (lf 196619)) (node (node (lf 10000416900) (lf 8043735289215570313288) (lf 10000416900) (lf 10000416900)) (node (lf 117111478853827) (lf 7453178242589612261398) (lf 117111478853827) (lf 117111478853827)) (lf 7986667575) (lf 864791193073483830)) (node (node (lf 8338730055520019054755) (lf 134702523777060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14765605060) (lf 12349341776) (lf 14765605060) (lf 14765605060)) (lf 3391773) (lf 11543085080)) (node (node (lf 3288719399) (lf 6272640657369000624136) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 909820588586516522) (lf 66526426865689) (lf 66526426865689)) (lf 3424597) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 14630469718) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 891787498379329544) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 7969885257028256448574) (lf 122610379350171) (lf 122610379350171)) (lf 3391845)) (node (node (lf 774698310208405636) (lf 1026920777712959542) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11732417495893935570974) (lf 720660612706942996) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 16712016073) (lf 119855827861528)) (node (node (lf 48929945329673) (lf 1026937270118940756) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768159698950) (lf 891813891356016662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007229) (lf 954865384912748602)) (node (node (lf 11208507526) (lf 134705073340496) (lf 11208507526) (lf 11208507526)) (node (lf 14295916739) (lf 828753601907441700) (lf 14295916739) (lf 14295916739)) (lf 3522861) (lf 900825483422728216))) (node (node (node (lf 4630618117) (lf 7822239236948668891180) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 7231790286609372577804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6376054815) (lf 3391859)) (node (node (lf 9731940489) (lf 102261427191866) (lf 9731940489) (lf 9731940489)) (node (lf 106115691389105) (lf 7305649324896429572116) (lf 106115691389105) (lf 106115691389105)) (lf 974899) (lf 12483354682)) (node (node (lf 156132396138508) (lf 136347495776358) (lf 156132396138508) (lf 156132396138508)) (node (lf 48933703852101) (lf 909815095994433562) (lf 48933703852101) (lf 48933703852101)) (lf 3547567) (lf 954873081225707592)) (node (node (lf 102266058326154) (lf 8559955857719852957704) (lf 102266058326154) (lf 102266058326154)) (node (lf 9003002017000365523092) (lf 7305793448880598712356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391803) (lf 7114375192))) (node (node (node (lf 581639) (lf 8043735273822407524396) (lf 581639) (lf 581639)) (node (lf 136352328261814) (lf 87970326118412) (lf 136352328261814) (lf 136352328261814)) (lf 125359560868002) (lf 3416479)) (node (node (lf 10403111059) (lf 9150539929242110165056) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 972878684514615316) (lf 13356277955) (lf 13356277955)) (lf 1859763) (lf 819749699509993516)) (node (node (lf 2886000675) (lf 87970997559318) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 909817295420342308) (lf 128106595131529) (lf 128106595131529)) (lf 3293455) (lf 119852807929867)) (node (node (lf 95119232770189) (lf 891800696276959240) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 972878685722574886) (lf 66526426882133) (lf 66526426882133)) (lf 3547567) (lf 12214648886))) (node (node (node (lf 1138699) (lf 9150422830154240180278) (lf 1138699) (lf 1138699)) (node (lf 105015911211163) (lf 8560081960708442816524) (lf 105015911211163) (lf 105015911211163)) (lf 1099004218327990436) (lf 100064618266648)) (node (node (lf 116558232961156) (lf 9150539933640156676168) (lf 116558232961156) (lf 116558232961156)) (node (lf 14295834821) (lf 792721505414152214) (lf 14295834821) (lf 14295834821)) (lf 2039929) (lf 954863185889493046)) (node (node (lf 10773348923200854310916) (lf 134701180911652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120959836651660) (lf 909831589071503422) (lf 120959836651660) (lf 120959836651660)) (lf 3309861) (lf 13422362648)) (node (node (lf 4228243495) (lf 747672310303211528) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 909828291610361904) (lf 136903762026697) (lf 136903762026697)) (lf 3359063) (lf 12885737536))))) (node (node (node (node (node (lf 548869) (lf 119860189937736) (lf 548869) (lf 548869)) (node (lf 1369129474381430800) (lf 882806691161735176) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16644776136) (lf 1044939579503476798) (lf 16644776136) (lf 16644776136)) (lf 3539291)) (node (node (lf 1155211) (lf 8412616117599299239990) (lf 1155211) (lf 1155211)) (node (lf 846779546229620890) (lf 7453340366678639755276) (lf 846779546229620890) (lf 846779546229620890)) (lf 65427854647335) (lf 102263909990424)) (node (node (lf 47830836387863) (lf 9150566955237920948296) (lf 47830836387863) (lf 47830836387863)) (node (lf 14295801989) (lf 972865490509299734) (lf 14295801989) (lf 14295801989)) (lf 136905775456473) (lf 981884780365135883)) (node (node (lf 1026915284114751620) (lf 1103490772168654896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 108862389223494) (lf 5302214727) (lf 5302214727)) (lf 3309863) (lf 835608))) (node (node (node (lf 1335435) (lf 125358956118106) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 8191327221019652587528) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1044942872669454404) (lf 122610245001371) (lf 122610245001371)) (lf 3408231)) (node (node (lf 81605370723245044590002182) (lf 8043645209526441345082) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575611) (lf 765699907515662356) (lf 12953575611) (lf 12953575611)) (lf 109412288167125515646877738) (lf 125353654517784)) (node (node (lf 3959644179) (lf 1026940568519524438) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 7453340372176197894166) (lf 1646665) (lf 1646665)) (lf 1827007) (lf 1116994971229945914)) (node (node (lf 32438747504683) (lf 828739306377019400) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 8560054952304818077732) (lf 1744981) (lf 1744981)) (lf 3326257) (lf 1117002666804314136))) (node (node (node (lf 13221568645) (lf 9150422824656682041388) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 8191020978444014092300) (lf 101717107859607) (lf 101717107859607)) (lf 193520355442768) (lf 3375481)) (node (node (lf 11879587985) (lf 9150566947541339553850) (lf 11879587985) (lf 11879587985)) (node (lf 106115557105825) (lf 7453232284685629177876) (lf 106115557105825) (lf 106115557105825)) (lf 811059) (lf 1106006)) (node (node (lf 4228112407) (lf 1103489669972656136) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 7453232287984164061210) (lf 57729259970569) (lf 57729259970569)) (lf 3293449) (lf 1117002667811340360)) (node (node (lf 59926403964965) (lf 7453160220494521352200) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641470535) (lf 7969885242734605287460) (lf 52232641470535) (lf 52232641470535)) (lf 3162431) (lf 11543429164))) (node (node (node (lf 1122313) (lf 1026915279752052780) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 7969732107153134878732) (lf 1531963) (lf 1531963)) (lf 59930162274341) (lf 3383707)) (node (node (lf 1220629) (lf 981890278728876096) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 7969885233938512265236) (lf 14161600707) (lf 14161600707)) (lf 2007253) (lf 981879286095626284)) (node (node (lf 12013838499) (lf 1103500666297057306) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296242312) (lf 999890387479543846) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3293463) (lf 136348770959446)) (node (node (lf 103915460010125) (lf 1044923083607834632) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 7453277332776530870314) (lf 66526426882121) (lf 66526426882121)) (lf 3342663) (lf 116560715481146)))) (node (node (node (node (lf 286739) (lf 136352864600136) (lf 286739) (lf 286739)) (node (lf 12953460881) (lf 972878683709308936) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 972886383511928902) (lf 50033349713947) (lf 50033349713947)) (lf 3375457)) (node (node (lf 1155085) (lf 1026920777310191670) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 720658413683654676) (lf 12953559213) (lf 12953559213)) (lf 66527500755045) (lf 109960491499544)) (node (node (lf 84023517546408279781031942) (lf 1117002666804592712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630151028807) (lf 7453223278585886048278) (lf 56630151028807) (lf 56630151028807)) (lf 1121531563521802424) (lf 100064887128118)) (node (node (lf 56628540137507) (lf 134704671424600) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416017) (lf 111061412479050) (lf 5436416017) (lf 5436416017)) (lf 3244331) (lf 954857684640038936))) (node (node (node (lf 1597603) (lf 15301656676) (lf 1597603) (lf 1597603)) (node (lf 20669939732) (lf 720657313635139596) (lf 20669939732) (lf 20669939732)) (node (lf 990912328639266970) (lf 8191327255104513048646) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391851)) (node (node (lf 1187857) (lf 9150485882748046737466) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 909815095591780372) (lf 1581121) (lf 1581121)) (lf 7315693613) (lf 136348502523928)) (node (node (lf 102264984453258) (lf 1117018059967332438) (lf 102264984453258) (lf 102264984453258)) (node (lf 40136939708425) (lf 8560181045397803286550) (lf 40136939708425) (lf 40136939708425)) (lf 3195139) (lf 954868683179196480)) (node (node (lf 90068884478223274941366282) (lf 828743704423596040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 8560081973902582349860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473717) (lf 116555346771992))) (node (node (node (lf 11074183301) (lf 900814489246040108) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925158) (lf 6051225687487578062860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 23623041104) (lf 3473785)) (node (node (lf 1812127763) (lf 900825484362317888) (lf 1812127763) (lf 1812127763)) (node (lf 869299194305052832) (lf 7453250299084138692628) (lf 869299194305052832) (lf 869299194305052832)) (lf 2007267) (lf 15301640203)) (node (node (lf 1319056) (lf 1103500665357533196) (lf 1319056) (lf 1319056)) (node (lf 57730333745161) (lf 891813891624452122) (lf 57730333745161) (lf 57730333745161)) (lf 3244301) (lf 1026937272601968724)) (node (node (lf 59926403915789) (lf 720660611901636616) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426780905495) (lf 7453250308979743342630) (lf 65426780905495) (lf 65426780905495)) (lf 3309887) (lf 11543593004))) (node (node (node (lf 9740205138888510980100) (lf 9150566939844758159404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104749883086422042) (lf 828755799320117260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 13134568226422339960868) (lf 119856096296967)) (node (node (lf 1677893637) (lf 1026926275271098432) (lf 1677893637) (lf 1677893637)) (node (lf 1613893) (lf 1044916484390387732) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 837769595309211702)) (node (node (lf 15235080355) (lf 134704671227992) (lf 15235080355) (lf 15235080355)) (node (lf 119860392116362) (lf 107764488863812) (lf 119860392116362) (lf 119860392116362)) (lf 3277083) (lf 1117012562409111563)) (node (node (lf 846771849111306380) (lf 7305649318299359805448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120901717) (lf 7453340383171314171946) (lf 8120901717) (lf 8120901717)) (lf 3342673) (lf 12483117114)))) (node (node (node (node (lf 1138821) (lf 14227914836) (lf 1138821) (lf 1138821)) (node (lf 483379) (lf 882780299124572168) (lf 483379) (lf 483379)) (node (lf 12765696388194831515674) (lf 999917876880851032) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 9731940485) (lf 8412697182392592056374) (lf 9731940485) (lf 9731940485)) (node (lf 34638576148527) (lf 7305586274501646270484) (lf 34638576148527) (lf 34638576148527)) (lf 16712016101) (lf 9060401176)) (node (node (lf 13745439023113) (lf 8412697198885266473044) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687948871) (lf 828755799991205910) (lf 56630687948871) (lf 56630687948871)) (lf 1007725) (lf 864793387331960843)) (node (node (lf 10847144912192639614982) (lf 1103503967784779846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 999917875270238296) (lf 6107603027) (lf 6107603027)) (lf 3440941) (lf 100062672109592))) (node (node (node (lf 2483101701) (lf 16643981414) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 6493920523659648335884) (lf 34638307680295) (lf 34638307680295)) (lf 1826911) (lf 3285391)) (node (node (lf 3288473609) (lf 954865382698156090) (lf 3288473609) (lf 3288473609)) (node (lf 106115691421881) (lf 1044923084413141012) (lf 106115691421881) (lf 106115691421881)) (lf 1007735) (lf 12214919222)) (node (node (lf 1812111373) (lf 1117012562409242714) (lf 1812111373) (lf 1812111373)) (node (lf 57730333745223) (lf 765699907918315546) (lf 57730333745223) (lf 57730333745223)) (lf 3326211) (lf 1026926277217255488)) (node (node (lf 837764100167843978) (lf 7453151213295266594824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002018649834406084) (lf 101166076264484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408183) (lf 136347495612440))) (node (node (node (lf 73735) (lf 900814490588217388) (lf 73735) (lf 73735)) (node (lf 9076653868811560468630) (lf 101165808320524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181492323) (lf 3219847)) (node (node (lf 10403094675) (lf 8043735284817523802176) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 891813891221798932) (lf 4765294659) (lf 4765294659)) (lf 2023635) (lf 16644104312)) (node (node (lf 1335331) (lf 81372115501076) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 7453340374375221149722) (lf 119310502125705) (lf 119310502125705)) (lf 3211535) (lf 116557561544788)) (node (node (lf 11068532859376786243596) (lf 747685508200841224) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 891813892429758502) (lf 1777753) (lf 1777753)) (lf 3440961) (lf 116560447045686))) (node (node (node (lf 900799099506311300) (lf 94565114363948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916399583387) (lf 828759097855049740) (lf 103916399583387) (lf 103916399583387)) (lf 128108474179749) (lf 1138712)) (node (node (lf 116558232961156) (lf 8412670170690432434248) (lf 116558232961156) (lf 116558232961156)) (node (lf 14295802051) (lf 738678309885607958) (lf 14295802051) (lf 14295802051)) (lf 2040055) (lf 900819990092513334)) (node (node (lf 1351717) (lf 1103486373316771876) (lf 1351717) (lf 1351717)) (node (lf 120959836651660) (lf 118759605141592) (lf 120959836651660) (lf 120959836651660)) (lf 3440925) (lf 12214255640)) (node (node (lf 4228259887) (lf 828753600028393480) (lf 4228259887) (lf 4228259887)) (node (lf 8120901705) (lf 7969903260431649685546) (lf 8120901705) (lf 8120901705)) (lf 3473749) (lf 12885606464)))) (node (node (node (node (lf 1204359) (lf 15301640278) (lf 1204359) (lf 1204359)) (node (lf 12550856883) (lf 7969885227341442498568) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439131) (lf 891820483728162884) (lf 121510733439131) (lf 121510733439131)) (lf 3424613)) (node (node (lf 139275) (lf 9150611981338590085174) (lf 139275) (lf 139275)) (node (lf 11732417495893935505438) (lf 6125012668180596998164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 136355080077512) (lf 119852807421963)) (node (node (lf 1261056275853262868) (lf 1026937270387376212) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 109964519030918) (lf 909828289865531414) (lf 109964519030918) (lf 109964519030918)) (lf 1810621) (lf 102263641784378)) (node (node (lf 100066766635142) (lf 1044953869060997208) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916691) (lf 7453232293481722200100) (lf 14295916691) (lf 14295916691)) (lf 3178801) (lf 981890277923356696))) (node (node (node (lf 4630814725) (lf 8412535047308448284716) (lf 4630814725) (lf 4630814725)) (node (lf 11437512780695877238806) (lf 7305577262904345001996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 52232909938767) (lf 3424627)) (node (node (lf 10805715085) (lf 102261695627322) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389089) (lf 738671708118220820) (lf 106115691389089) (lf 106115691389089)) (lf 1007715) (lf 12483387450)) (node (node (lf 19059081228) (lf 675614719150833672) (lf 19059081228) (lf 19059081228)) (node (lf 57729796874309) (lf 87971265642522) (lf 57729796874309) (lf 57729796874309)) (lf 3383707) (lf 109960223178824)) (node (node (lf 1417261) (lf 720658412878348296) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 7453367401470543560740) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3440955) (lf 100067101294636))) (node (node (node (lf 1122439) (lf 8412670155297269645356) (lf 1122439) (lf 1122439)) (node (lf 136352328261814) (lf 972865489838211084) (lf 136352328261814) (lf 136352328261814)) (lf 1876069) (lf 3441021)) (node (node (lf 12013723795) (lf 981890277923536960) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 7453340371076686266388) (lf 13624713411) (lf 13624713411)) (lf 1728691) (lf 837764092583575563)) (node (node (lf 3422871587) (lf 1103472078725873686) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906121) (lf 972867690203643940) (lf 128107668906121) (lf 128107668906121)) (lf 3326223) (lf 119856096297046)) (node (node (lf 103915460059277) (lf 909815094786473992) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106603545) (lf 7453340380972290916390) (lf 48934106603545) (lf 48934106603545)) (lf 3162439) (lf 12214681654))) (node (node (node (lf 106507) (lf 7379562420672666271798) (lf 106507) (lf 106507)) (node (lf 102816351084699) (lf 891813890684928012) (lf 102816351084699) (lf 102816351084699)) (lf 1099005867796758692) (lf 100059182202891)) (node (node (lf 14228299908) (lf 1026930672914841672) (lf 14228299908) (lf 14228299908)) (node (lf 15369576645) (lf 101165808402454) (lf 15369576645) (lf 15369576645)) (lf 1693419988264484952) (lf 100064618528822)) (node (node (lf 125905692565667) (lf 1103503965503078436) (lf 125905692565667) (lf 125905692565667)) (node (lf 14765555852) (lf 1044939577892864062) (lf 14765555852) (lf 14765555852)) (lf 3162407) (lf 14227767320)) (node (node (lf 1450033) (lf 7969741112153366380552) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 7453340386469849055280) (lf 136354006204616) (lf 136354006204616)) (lf 3490135) (lf 12885770304))))))
set_option maxRecDepth 524288 in
private def p20526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70c688456f9a5202040a18b13028602040fe857117ce2c6c134815d019e04ac2b781b28ae307f40a18571055e33dc05b82a11a8a171a67bc1430102280c4e3826919ca033c69e812a8ae333dc067857102a22da22b8c1fd00b6050c04082690ae133de0fe805b01022c645268269197e070c67b81b09a5334a45a3823915e934a604081431ade2c4e5e98bcf162629b40fb8269019e070c09581b10adf34a42b74d6f810207f411c8b1b138e2c6452680b704d205740e18ceb036535b630585ce8b0f07f402d814319ca35ac65f4571997e04ac2b885869ad7160c32285ca9ad32f646b3c239163d330e0628cc29a17342c0d941bb811606ea207c40f1881359605f814c8ab7156c0534c518082314266ac04100be33526b1c04518a131c60228c708a97152c04a45df8bbe1502632c05718c93586043808d06f506660cc80a69abf07e465f45e98cae17a26aec0c70159356e0638ce69ab303040564d57841a02b26aacd1d06f5339e164814c821b029c673810c9aa7018c0564d518472159a6a7c0330129329e2a2858e98cb319465f4555814e329c2aa45598ab2029a1b7c08d00460dba663ccc7014d15662ac854500dd157e2af80a69a9b0ed42044d4b8a8a17b26a4c555014d06360c6819498cb31941034d478a12097a31ec65d0c7a132a31bc0570c6d33be10582ce99cb09a414d4ccf8a8a168a31bc03700d5159e02b85670c16161c0c9800f000a333a2b3c0570a8e159c677419999ca06622e6c6370b99351632a859f040d335e00980a719ae14ba2c9c60b0b2533660458cd89a87013c635411380c203540894d41830a06240b281ec998303546604d3f80c2044a2f3c5d10bcd34f62e785718c1615c22a5c54b014d34ee2ab80a69a73346c15a4d378182084269ac20b03d934ce27e8260822301840884d318a8a153a697c0cf021506b613481ac9a5b0e6421c84129a57020c0d645bd8cba16f2694c6370b21349e02f8cb1808632c2692c217195531be02f804318dd348e2f785d10aa5348602780f49a3f03040f182109a3b021c06081e319a5346e32585d69a3303ac07987ae9a2f140468ac5190c92197432d4cd180c2334229dc53b0bf1180e30984488b771974301453f8a7e16ea325c64d0c95344e2ae80a68be719742f94c63842e08ba2c5c58b18c60802688c15d19f333e465f4d0f842e08b2686c0bf196d14d605e8534998301846604d0b814e335c2c64d098caa162a1afc04506bd341e32285829a0b0afc62a4d03848a04522a2c6450a890456030811499f7016c67d4d0180b2029c673810e99ff199c2dd4cfd99521402675c58d19d6080a67dc03500d5153632b854c997732ec1014c4189961464620863a99f306bc67bc58119eb195c2c64ce599ca160a678c05b19e1152e2aa86550a95338e059857f8396080a29ac08700820272296c57f0b0e14b429a85410bca338a679c559014d338e671806e8bc719142f14cf182ba0652677c06b0006042a676c54d19d7195c2d04073808601ca674c6450ac5339e2b18ce58c8a15622d2c5350b49338e003831a996f021c65b45618caa158265cc06b014e32e42a04ce18c6e15ba66fc2bf0299332e665857e99bb05040854cdb8caa15fa66cc1650379177e32a85de99af195c2ab4cc7998e157266ac0bd00e5334e025809c99a3035408845658aca18dc2c24ccf821601ac666c561199719542a04cc9811a0dba663c193198b14d42c34cc3808201ca317c65d0c5d33061228110831b161c05385350ab906160c2801b031904ce0448132997f05740c94cbd840232ee053859f197319542aa4cb78092027203cc05f00f132d61da80fa8643019416e83209967007401781828cb3196428c4cb1818601ca09ac089026916e627382fd086a0eda29ec53d0b71327e64f85ba82df05b40b784e0995f0eac2fc85030a7714ec3284cad825204e2655c22f195319242d5c65d0b55329e29685eb07213296278831107a1328e27c84e304b2143a650c169006114fe29f85d3056516d633385b48b5b17cc32e86108a7316b415985390bad327e33385a8993b08bc62cc51918b216b264dc4330a413266084823c8c7f18fc2654c978aee17d632685f48c03180433385728adb14ec2b64c958be2324e33386009923031c1084c8f89c612742854c8d8be217f633385fc99170a0c14282250371322664084e0990f15dc642c64d0b59320e10780ac990300ac016845c98ff05cc0dc4c7d89ea0f9408483d298f710d418283748c27192c326861288f3139423c4c7987b631de1ca83a898eb059c0b2828698e70a9c1414c7180be31be062807286bf017c1af807898db0234172836e98d7035407a4c6998d2288c1998a1e98d3317c51283371439319e1018c658afe318e32a859e98c30a3c2904c5f86920cc45104c5d8c6e159262dc5190c3e3166326865e82d3059c0b484e0863f019418f4c578a12102262ac0c30299314e061814e98a3030c1adc05f00e501d6061805f06b601d2627c0ab02a5313627184f70a1d312e02f80c500ed312602f835d00ed311e28c82b10cb619742ea4c4589de0fec2814c438a321804620c6670cb130fe0b581b6987b140423586490c3b197430e4c3b89da0fac2814c3981ca04c261bc4ef0a050e7e1ce839f006130d628184bd0459068e0b581a28823144c21c83990821) (ReplayFast.packedGroup 6 0x57412ac1f304a917fe2ff86348b47099c15782ac8a6714cc5b24585809203fc07a802b18f6062a2bfc15b006e06bc653806a8abb091412d4533814e2f64298c2bf02a10b8e28c85db05650b8617182e109c1111e15f8d6484ab33ac0d740a7814e195412a8b4d17ce2ffc0ae81fb04d208d4331430d80860d6a12ac2550cc22da2150c615088d095605386550cc22d2c12a8a71054214c418680b319b6167c0fa857e8a6307d411a819302b20c365d181371a862b3a150cbef049a2c6411a80b303ea050c04080cf0a62280c2b38117159e00cc18681591746013c08d8bf702ae28141508033016608042d185450cbe0542186c05b032616146628c5d0a8e344c087806f0a660c9c18682d50ab914c60fa8d630a622e8a330c65502ba07d412a80a7046a198452881c3035e163c6838c3e8cc305740fa8661036606bc13481c3150d095632a80a7046a09545ff8b4d17ce07ec134815d0cc706cc330c58f1a0e064a12ac2550409197e03782590cbb0c9c203455d863e2fca12ac655014e09542ae8b7c8caf06cc2e4ccf50b9115760ae81f5046a30fc2c08cf5036609a459e425582ba07d411a80bf04aa30fc2c08cf50aba06ba12ac235017e05740fa8c3f0b0233d40d981af04d206fc0e08b4500960272126c24d09b2095232acb4717be2f3c5e9826903f6195453681c3016633ac0d8465597be2f3c053823516ca2d1c0a18269017e07ec0a68571055e16442e6829a8b1707cc2c5454b80fe152a0c6c05b0319066602d81988c9b07d4632452d80ba14b20d6c0830359190e2468c688c7f01fc6a74639809e060a319c34b18bd01be02b806e80d7015c035406d80ae01b2038c05700e112a628884a8894f144425344a58a221292251c5110945105628984148327016c0c9409580fe02520d7c083035d04ae040812a8637017418d431980ba0c6218ec05d0639065e02d8196832b016c0ca410f80b2043a085c05902150dae042836a8367020c0d9426b8a2a09aa20bc513082d104e289841284df1454137426d8a2a09b20d8c083036101ce03080728c5b193431f46298c9a18a22b5c64d0ad5187e326861e8c2f197432145758cba15d22eec6551a9114ae32a852a8bb717742ed45c58bba17122d9c5dd0b6516762ee859c8af717742bd46158c2e18522ffc6170bfd17e630b85f88af3185c2bc462b8c7218ca312c6390c55188631c86208a6f199c29b460d8cce18b22e8c6670c4912c62e884b08c17174430645ef8ba217ba2bec60b0af914be32b852e8a33199428c465b8cc61462321c65b0a31190633085188c77197c28c44cb8c86132a31ac641099514de31d84ca896318d425840138a6e004a299c533002514be29780128a5714ac0094c6784d2050c0fd829a987f016c6af4c39819e016466e4c018a2634b258fc08b18fd11ee272847a833f018c0cf419d80c606720d0c063034106f604581bc836f022c0db41b9811606e258dc08b187d142e271850a8773139c1dc407b80be01ea04ec087013911fe272847e88fb139423e43bf89ce0efa1ddc4e707750ede27383b6877b139c1de407780be01da286c4e30a19143e271850e9627022461c4131811204c2097c089025d0c8e032832295eb0b9418f4ac7808a312a03ac04700e9068e03181a294f3334456f4a05837e060a4dbc9b7026e26a2322ca6d026e2b1a2ccc6390b31173e05b8cfa8b430a3c0f440a7822a029a2c6c0d50b07296c09b8aae887f070c0e08a64814f029c21f8bdf17fe2d5c5f78b7d18a22a1c0fa808102ba070c0d7858d0cae16840598202887f10fc5a68bd317ce2c6c040814304d207f40ae82390366163432b85c919ca0abc62a8b6a887f07dc66a8583087e2c6453882390a622e8c6b18b688a6302cc02d81590396319c0c9443f83ee020c0ae843f15ea293413481b30b1a195c2d08b1f038602cc29882008b17162c0d745c784b62dca21fc23902ba020c02d81f7087e29440e18cf8887f08e40ae808300b607dc134843e8b07017c5a38a6d026e2d946588ac68aaf050c02d82391a5d029e053855703362df22aec087037e07046698bba8aaf029c2ab855c8ae3020c04381b30362056c0df8cd3173d15760cd8b648aaf029c0fe855704722bd458c808104d205740d9858d0cae17245828143017e15742b7c2af029915760fe829e8aaf07f402d855713aa2d345a58af5016e020c0ae8147197e159c59e8583022e1914550858f1a1a06fc0d7455783fa016c040855d040914c6157825a840b2da40cdc0bf029d029e2e380a703362f4c5e789fb168e29b40fb808304d202dc0e181b10b1a195c2d08b65040a0a861578150840b07dc102419b847235bc57a40a78b8e15c42e3856f0102050c0538bd3179e29b40fb8269038606c42c686570b923394157815116c9029e0a1808100b607f41508a0517ce2c6c53c826902ba033c05880330366163c2c686450cae14c42c185570026066c05382d5062630042b1c06506490a860fe805b01020a842aec26902ba10fe0d9858f0c8a160c65f42a188162c6450180b70542110c5f6852909ee097a150c40b055e0a842218bf88543033c0fe805b0286020415085cb0b9e191430585630aba043c21f80a68b8f2f7c5ff8b5717de284454381f50102057405b81c319d606ba2b7cd290ade15c65a38b4d14a22d2c02d81fd00fe)) (q (ReplayFast.packedGroup 6 0x28442c2c2690cae2b3a223c0a71ab6282c0538d5b16a2029c6ad8cd50cc10ba62238b6485cf0ba417384e0888f2f646ad80a6819b020c0fd82691a1501ce0668073088e280c05c8bf4888f01cc2238b688acb132c135444780e603346288a71016a2fd2039c0cd00e602e45c780cd00e602e405780a719ce304a0f1c235022106c6063814c819b03345f680cd014e356c5b441af9996064a066c1b1014e01cc06681af03c62944019806b0a822d440fc82bd0b9d078e0d78b51057a347c5a281f917a618da0d7c1af028a28140f184470ac9078e22381e303f218dc2a085cf05822dca223c1af028207e415e85cf0a8218dc0358033006a16142238a4c8b0b0af468f8d03161d0c4e1a9831e835f06bc2c2831316e516160d783130acb07e416085cf0a821952189c15d03f20c4c0d98267057a2a042e782ad0a8208d40358565006629322bfc0c1196d078e68e8bb4835f030404386730159033603981b103f2057405380cd03c62cf4063857f0a8234240d781bf16a20b24108457f94a215c6019806a864b00ac07a41e396ae0c942b885410c6e078a2b8c1f902ba336c6848c3f053206ca192c0c103f2020c02d8d1d168a15fc31b81bf0a8202742ee801d064a2d6a2abc2c30a410c961c1856316b1078e68e8b44819b01cc0d881f902ba029c066814303c62a1c019832483c7050c58c81f902ba078c6868adf006a0c9603585411a1204940d940cd814e06c4039855703f205740668313036609a4543803300d6150466d8c3f046a04dc53c431383f2020c02d858f19ea15146838d3b00d601c4678803900660c9c1878a8906422a2a066c0a7036201cc2ab857103f2078c5be806103f20574041805b1a1a2b7c066803500d6150466d85dd0a5633c416a8313064a306a2b8c1f902ba020c02d82690366163c67a8d1d0a8a341c69d863700d601c46788039064e0c3c5df83211785155e0fc815d0aae2c9c13481b30b1e151431b806b161e00cc2b8455783f22d1c2b38239180608d412d82af0aae2c9c2c38d6705922c122b8cd1d1499155e0fc85670472300c1648b7c83c706fc0f1857f177501ce05380730aae275459e8d0516a1155e2ab85711416277c15e814c8ae315c42c2808f136d16166828d270b0915c62b889c695030af412282ac938f33544dbc30d0b0526a60a08b048b8f07e40ae808300b633cc6898d070b26171a2b8cd051502017c04380ac80e7029c0398557818a031c4ef4073814e01cc4ea8b3d18aa08161648b5080e706c405382050ae2023c0fc815d0b06277c5be82690366163c674855700e62c122b8c08f03f2057409b8571142226dc13481b30b221734567814c8ae315c46938ade8ae307e40ae8269036616442e68c5505922b3c56c4205814e06c40fc815d138e26a40fc815d040a15c454349c7836207e40ae8b4b135328444d48269010e06cc2c78ce90aae271c03080ac9697029c02f8c51150e09a462a80ad0d0e0b1c1424b47828605045934b1982862df22b8c58304d201cc0d98a4d0b1e33a42ab41b1814e15c40d84a6d88a611b22b8cb650abb031c32241b1968e2f7c5e7826903f615744fd857114da02c40538b65018e2d2c10881bf163206c25a5c0a716ca0b245ec4b198b26154431f4acf855e0b24633823519a235a22b8cb65014e03045a38bcf0aba15c45ef8645858205322b8c9fb1a3a2e7c01b80c103f609a42b8858f0a8a01ac05c8be283cb0794290455d968e15745b28d270c89157610280a68a630b5c18c420580be330a053c0a717fa029c1028bec887f0b841854205814e10fc5a840a7814e08142988b6a8a67085c13544479982290212ac435077108162998205088e2d2c528815d038602cc12a44478a6607d402d8205014e10fc5388b6901663414501855d088e340c58c44478102050408b811b159e2fdc538803317ea111c2ee854100de0c9c1a0834d17e22fec1da8c568abb341450182bf016607d45f7855d16312fbe019806b0a82020402d81410bba2fd4223c3850a4e2fe2102c0a7040a111c5b5496d845a16ac2ea82b0840b25b41024ba383ce14824b6c96d017e2e8a5f3ccff0cb12f4e2e7854096bb17742af85410bce2d725d1c43f16792d760378007800e0c6252dc4e30a4125b6053843f19be2cf2087c3cd021d132e2e284ca8cc70b742b146619502161609b8ad8887f14cc0ae843f016e1614331866114b5198e2c2843f0a66029c05b815d0a62198a32ac06b00662a022e7c15d19b634242e3c193036608d413382ac8b0b10fc05b8533014e066c2e385cf155e19540df81c10b0a2d722e7c117160a340c5b945c7833610fc2e785c716ba25b4025858501fe079c5a6c4350a41173e0cd843f016e14cc0ae805b03e6020c0538aaf0b9e150468481b3024a17745c78385140b149c5c846678a8a01ba2e3c0b703e607042bf458b8a6e16a221fc53302ba07cc04180a70cce10fc52d81c30166171a21fc58b016626a421f8a808cbf179c18d443f82ba07cc15f8d63087e06bc2c78d071409162e0ae81f30106197c4d481c30b15199e33380a719aa111c5054a05832608d412d458b835e162c2c782af1a0e064c11a825b1415199e66a89de8ccb0afc12d45c7835e162c2c782af1a0e064c11a85c68cbf358c32f4663950219860e182548cbf057421f82548acb30fc2b28c388cab) (q (ReplayFast.packedGroup 6 0x1d7c372808b011206ac0948b48812313dc3688443074e09b463780a90052022428780f707fa0c7c0a7874d0d4204245798145011a021c03e808b0252049c373866f08762bec5258b051606069c0d4809101260b6466b46a188721a823a6c08916aa1d3409486a08e9b0424592470982522d5207bc26d0da21c2407b850d011a021c0148017092e0c2c1bc470f804e067a384c44301121b9c094843916a91b4613686f306ef13dc286850f08660dda07bc50d004a005c013849b030e03dc34a86d115710dde04680870e120d641bb4709811a021c0148017092e0c2c1be4703893a143236ec22909c10e9e28a86dd0e1e0e9c38486f30dfa196c2fc87030d0303cc07f467b9776112231ac49d08010e9e09486dd0e1e14543818c4318010a6631a85f907510a5e2fc8634843b19ec28a83a7043a1c3c37e86590de6324c384812918021c0a10ecc6f04da19ec1d38515052e12bc32c8c93043a13bc14c86f3094a1db462e8c010ec1129628a84af0cb218340d5844b88aa129214cc515095e196404680890eae06ac22a8be70a6e04a41c9858d0e990a5e2778515011a021c03e808b01121a0432d86170c2a1924622850307c61d8410e81ab18262d2458b8a6f17da0a6414b809117ea0e041c4844a8d03023404384ad0ee21d5c21a830506f90e9e33d826d07de1a042fc83a70a2a021c012801701e603f41d584bb0a0628e40e786488d031454328865b186e1c3a33dcc6f0dba1a0436e826d18de1bcc37380890cf604a457981090dc91b8e0a78b388d0319ec10e8025002e022c04486e301f603c411785a90b6a1a043724cbf845e329e2d986530a05326604380170116009c0c481ee98bf11ac59bc6210b5d2b2e1478c5e953f0854075822e952b08541174a91990a343a546cc591a1d295627285208da305ec36849b181162cdc4d88137154d26c6043808b14a91d2e1f88687872e0eaa136c26d01d619da340c21d136109b613686f3004a005c07a8027033e31bc35d8681197e1a1a379c08d011210c465346818d7e1aec012801701ea31bc04580890e960424365426d8d2a09b437986810dfa085c11785b10bf20f7c381474b951a2a3c15f8a948d2b03ac079869484db09b4012801701ea31bc04580890d2a1c7410e822f0b5216d43a589b189ea0424546823c84db09b435f469b9362046c11c8aca84db009400b80f5004e067c637869b04da32fa4d8c9b102362b82136c21d0116022411785a904da2a3408482390ebe04a454f4a8d952209a4546426d843a16d467f826d02521d7c27a8c98997f087404486a1045e04a42d48a8d153e33fc11c826c8d3702340448433085e0e4c10e822f0b6217e407f83ab07e21a6a1efc39507be0eaa65bc3ab196308bc657c5b30bf5329e1cd842e98ff005c013818298df00940884be78a2a2f9c1374c698c561702632c6410c4211a259bc08b01122cda4eac9d50949317e043808b1a693176094876c98ab145430b4c138a2a304a29ec4ef047a140c29e86528e1f12b43874c51806601b4698863e989314ec1d54a7994f218ea61cc51f05a5297e09b8a5e986b05ac0ce4c1b897213141e841cf8b56185c0e78232982712b40d58659180733fc1354bff82e205cc2704bfd88220f8c21c8bfb8b762fe6308844897ef058c0ce452b80b60564295431385ba0c4a5fac0cf02192fce04283890bb92eae05b80b917552fc613e812e836f05940db4bef8baa175c2d5864b186911b622a846c97c7345461b4bdf948a046c5154bd384b6143a5e7c0bf14852f0e02780fa977f352c1c84bbb8c2a196a5dac08b0159150e2978542821b01640864b9f80a600c2104c209051e2e4604c81ec971f09f41564b7d990a175a5b9c45308d503fe1ca83d9075503e607f801901f12dae303857b14092da617e83be96cb136c23c4b5b873616e25acc39b076d2d5e30f863096a308542d9822c969717e432d4b4788620e6c1dc4b2787360ef258cc49908f12c3e1cd83050779129e320862b094d1656306859495bf114456cc30508f92b3e264822e95170f746574a898af2196a543c30308f12a0622d80308c0b02040428417072e181453cc5f5075529c6324850294a3116c22c8030949b0e6c2144a11851a1482505cd1b05652816079813c940709cc29049df87ba19124eac62b0c81271e14982b2936f33fc2b949a99a2a13fa330c21704dd195e1fe8c8e8cab05940dc46459a2a140a2efc08100fe04ea2e7c64b0a05105e1cb84168b8f016c2f285e3198a33cc00581948b2300640c1458f8a3e0dd22c6c433085d161e16e858586a20c7a151c269054515362a685e0888f0c6c2ef806e884b13940c442e9884a2c4a15ec0c50367011c62440e589c205a40188459031500f605a803d0129029e097813301ca10a2039c0a700e606cc5b442058a8201ba0d9cd5b17d901ce0538073088e02e45c78d5b182501ce1028b3d040a111c1748073014e06cc2c2858d022626a42c38b73057a171a2c6c527036716140898b7d163205740fc8269036616442e68b0504720a8a2c3cb8f070a2e422c2c58500c234fc0128d590b1916165828117155d08160538585040a06c22c2c0a705d2161c0638645036207e40ae82c90b0a300a2c3cd5b03361982223c44713be029c6378b3d19aa160a223c0a7018e0ba40fc815d088e349c4ea814d0582) (ReplayFast.packedGroup 6 0x27fc4e7865d137504061968a1681a71154255846a81a307d402a8d3b1a261dc42978cc5090e121406880d3032614dc080864709fe1aba150c635142612341c6838f06720a82537c1fd1aa10e3e1e9838f071a2ba2513c32f184d284e509832700ca289c537834f068e2bcc4e48b8895e70f4c0328d4d13922e02574c065185529be19383d3071e01941e984071861289e19383d3065e0cec19c8a27080e30a2513c33907a60c9c5098d4d06760e346194a13871a284c513833b15dd29662d58232944f284c1e9806515d21b4c24986d694270e34509806515c9284e1c68339091a0a861e986d70a0a0a8432849ff87a60e3a4ebc32f1815272e59d813714b10e36055814f071a0d2c19383d3080e304a283c37303c90e361e9838d071f0fdc1f08762871b01941c6805f0c6a287a1c6c3d3071a017c199833506621974514438d86520cd4198832700be0e342838a18871b0c9c1e989d707fe008c00a832713ae0c2c23b833506620e341c7805f144e27cc293806300be27fc0ac8061139601545098147047207f43348cc693af0cc431a8a2708862d1c4e7c01f002a03d24d9c5ab0459268e69285048d87139c29080ab00be007c00a84bb058a0a3c04e812f13561aa64d18137139d11be0bd84af08dd18d6193850787a6101a223c0ab02aa2eea1e9c0ab00be0f4c5968635088e142428383270d8605544d983350652281c1da8bbb0d5126ce2848b388d870c9c032805f004600543618a6f14111b0e193805f0046005419a8329136514b64e68a088a0f111c24e868b165a111c28385090c6a02ac0318061003e00540aa8bbb01ce14b4126825301f60a4c10f83fd0e321cb429c8c628a5b111c24e86350156055459684470a12018c03086f716c22bfc5bc82390a4e2db2223cb2d15e6111c1fe86c2888f111c339852d13ae045c59683d700ca017c200836305de1b141ca83ad0be62fe2296c9d70ce6111c08b8af3165a0f5c032805f0e7e0ff41b1874905de11242d683b0888f275c5798635015605541e980b900ca018c0308b0916162c0c57c8383090614b42238b010329111e0088005088d2c060fe85271601275e31a80ab02aa017c4f3806513ba018c4eb84830da52bce31a80ab02aa0f4c5798065069a2c5e19a8b8c95e7019402f89e706662772049c215095a024a169c28f04160b4a537c3350682125c1858c088c6b18d433949b397ce281a35bc0650d6e0cd41a08ae28d6f019402f89b5065226ca31acb2d0d6e14245798b2d0d6e14241e9863514de2c5c19a834100ca018458e8c09022e0ed456b4b17965a18d41fe86b70a121bdc39f8109015601840a78afe94df2cb431a83fd0d6e2c5c37b8a6f0e7d2c5e59686b70a12019402f86c714de1c341888a0894df0424596850900c2017c4e146358d6e18d45964101820a040466b49cd866a0d0460446b7965a2c144e683fd0d6e1b1c53786c4960b13e412c850c939b0f4c030805f0d862f84582833506662c5c4e64b05965e017c0328061160a2712597c06500c20d345aa8b2e97c313dc2864b3181e20ec2596cb3100be2fb41e98061189a30bc6518b2d162e272a596cca300ca018c030833518262cb45f082bf183a08e435b4c2f8156055460980ab02aa017c4f14a2780ca017c5138335185d304e032833517112fd631b854103221772598c06500be2cc4361496d842a25b25f3c49706152cc624e83648d832cdc11643d38ce62cc45f3825b0156055427b83d300be2fb4511806300c21b042268b070c22186408b85ab0bb608bc15982130526095a5f6c4f7191e2fd2598cb3117da1b1a5facbf507ca0fe439f4bf58d160f8434b4b3197ce0f4c0308b5516612fb61f2867297cf0f4c6264bbb80c22ccc02f89d896672aa408b8afe9657007c00a80fa9643017c4f249c98156053a35ec4f90a190f4e590850907ae019403083d30d7a096436189c9162e2cac19d8b329393018402f8b17139126b624189ac96ab096458b46bd889a18442d5867309ee096c5a486bd01d6318a1e9cb210a120f5c1fe83d28cdf03ac3374b4980c60184155821f04ad0f4e032805f06c60f4c12c801f002a03ec05581550ce61b140788ab087a70bbc36386c50d6e2c5c27a839507a632341d44b3980ca2dc2590c0ab164205545ba46a98d521a2c1888696964301845908af3162f19cc582c6c702121ada57dc021031117fe27885ff19492bce031806105520932537c39501ee323463e477183ea06320bac4db09be05d2333c28d050517b616b832b063101de33385ec8083010403b43bb803a008c014802f073e0eea3b0c40d02551d7e05f809c8e9b0bb4270470f803603d2384c0e1022101de05e80768dcf282c28246e58bea175a371c6410c56128a368cd3f04ad1a8607580f30f5519be07986908c03018c0ce80270159143e324861d08d1104e2098601027512ee14585208087010c03c43df87fa16e21d3c45508d10dde25d84bd196d09b627d82a90a51087630d860d094506a622b84a2834f2b2c039412787ee1912039c0730d7d03de07683de812713cc22b8c4080e7087403986da8123072c537407380e6024413680930de603da049c073012209b404980f781121d7c2218708812709b41bb4073811a022421b8073086610b2039c09104da024c3af870f011a02240458073081a02a404486e28127)))) (q (q (ReplayFast.packedGroup 6 0x26de6ab8b9101591dae57289b70bbd1d564db8ae4882f020403f876b0eaa2dac20b4c95992e03fa646c6490b76104263ccc63045e085443d4c73892620ba62ec2790a052fb6654850495d7023401880f515d52db61fd87a496ab0a3c52d4b498c62187c1d340d781ae03d2599c43505fa24ac06b83bc94b310d42738a108e8f003c3a3472d801e1cb23a2c00f0e8924ae21a892185fa03d41de48e1825a06d421a80ad00620264183837e91bb03cc30948d989da2cca2a5c54b0569232e073822e917b07fc15a48bb9a72140a45ac02d003a03ea0edc2ed1991008e0ed8023114922c666482ed05be11e2452c1bd005e33222c5c2150b162a52372c0dd0261198628186338c9216ac2f98ace8c5b32bc1d546138822325407f44878c2e18ec3248c85090e14022e7cc85046516fe1f88bec84f32964324416182c218ca011c1db011a33240118d5704f1132e5be82b484f316fc0ed8cc905da0bac26584e504f213642928666899706d40ed8cc9003a0624265427989c209e429444cb83b63324011828d03e2023426545bf83b6332429fc02d026114ce00e81888997026405644a98c261412135c661193e343a0edc43316da10ac1c984d109ae136c62e826b08660da463081a50a4214a40ed829309522d242df847b092e173c26587e70a7e14ca2fbc5d50565132e28888a511ba236410b853309da132a2e7c5111162245448882170a6613ac265c457099516fe28888b5117631cc48e44a9916e244c4908515042e14cc27885bf0b9e18b4229891f0753125c23d426b96da09ac62e84330856136c26b84d107260da463081a50a4214a40ed82930dca11f423d82ef091a125c45e83d9075217dc2f885f90c5633fc32884a90a6612e422b84ff119522f645e80f3075d22f62fb85f10c5633fc254853308ae22f2372cb4911c21b9445dc8bb125614cc22b8b5491c3144447088a911da31ce10b853308ae13c42654c6f85e231e2601c49d096909ae5b68c5d086609ac21546c387b203cc36180fe84d7136c26b84d1072610cc63081a50a4214a40ed829304d611f423d849705de208c0798a8b075e23342f88217180515961888ae684d71594372892d117e03cc28a821704d616fc2e28c850bea14641188467075d159645588e311de23c428a821709e2114c2b24c6985fe11f262ec433085613445084a8b89da2a2a46dc30106fd173e46d892512260acc27683e30b9e175a372c0f305661b9407f438f871e30da62bc5fb188b16cc54a4c4389320bfc1b14c41898e08ba617cc85045d307631686309837321454a44a78a22129a60ac3b1195e08ca39ec00f0e792db65b68c0a982705ac0de4c0b837a00ac0974c0989ee14a25fcc0d701f90fb61f683ef07b2240a5f6c3ed07b21e8a5f3c3e30f512db6219828d04fa2cee59d852096ab31a42544b498a2212ac5a44acf959e0eaa5a4c455094d2d0668a8504967713342944b3387c61912066c1430199143e247850e965b030c03d42a383f60a8a326c0b70c992b2626e8ac8812b00ec04a4101867604023b0c1450ec106b60fd81ac88db12ac2364b2981ba34fa31fc0b10c7d2bbe1458c7295d70b7c1de4ae98856137c1434ae58102020c3304ae382f6075229dc53b18752b6e10f824e95a700ac00c818895930a0c144828d163d2a660b1819e94bf297c5a049cf96662762321c335054105860b086428c67058451286331451153e07988f682c3153c0b049c982b207f40c949bd873610aa4dcc16b03710a7628a829c813b013404e450f89d6114c28785008e930fbc1f1874892af10d41de46c38be6184422746b7884e04c231ac18308f9178e11a8b8e8a9718542ec438d89ae137c12b430f897604ba007c00f01d619ca150c2a106820d1c61642a1983e0d3461141e588660dea0c7c01f04e604ba0c3c4790043136c1de400f8042003c4e7818682030ccc080418780be1adc4dc40d181ea2ab2010c0d10682008403289cf15c902560e5809481a300840078065139e2b8a010c335065e0a840078061165a2ca2007c38d003e005465a86c30c6a0a84030800f079a2a62007c6c3054218d41c58b3b064e2ba41c683d700c601844de833b15de142454c8ac912ae05240108a4306e60dc457582d9030e2b4c04281f5016e0cec02a800319e601a42f180d1063a003c0c78d00830f02ac2ab81e50421008601084b315a50086058803300c62b2402a8015004207d4187854b157e06fc23b8186937b017c4dc46c38c6a2cec1c6832700be0cd419989bd0d860c1462b46c3871a008c00a832706160ecc59d863500be0cd405589ab0d86055231ac0650c6a272455646358c6a0e3256bc9af15ae0cd456d4b3b871a2cec31a8ada96772cec02f838d066a18d44d74b3b871a019431a8ad6965f13b428149b599561402001c0b703ea17740868541000601aa1c6c9cf00ca0e344da8ae706962b924dac339066a2bb21c6c06500be0e344da4b2d879a1b1a595c33518292c761a58c0c8a9f0ce419a833b18650c3e0fa81590396152c04a830f0a9e2c06683819495e713dc2854ae98046005427384e50615284e27d8b4893ff306c2444771994e318a32ecb75066a2dc231ac3b51655121e25e822e871f19242d58a9482c305841a5834d18610586615834f1859057e0b0815f0a6d0e364dd833113710a8602f82a107a6) (q (ReplayFast.packedGroup 6 0x139c1cd8431085613dc31644c582f62d42093c4c5024d062e0bd87d0824f008c52c8127031614441b483f3126a21d4256865919261044497482b93720a02374c4e7086a12ea327c17b0f91049e262818b0046139c21a8a11024d0cde1a48343066e307a093c02318da0da41f9864f086a144431d864b024e0bf41bf853506c60d8424683d70a09049e28886410c56128c25c8457024e2422327c4ad10da2ff4433418b80460e6c218842b0b2a0db4327818b16760234374874710551ba6218830507360ef4073836d0856048c59d851109ce023409c85770af6321428c8a95095a210c374821f06fe0124018845b107b13ec270482b851a2384574473d8c8a18ec25e8c2e8c9f008c1cd84310856062c18283bd01ce0edc1eb84e7035218b65018528835313542748ad90a0605dc13c418b898a062c316836910ea12b428886590c1a06a449c462d8316008c1cd843108561654316442189561082316c3690c5a1b8c288863b0c960e6c218842b0246193c07383b907ae191461b84eb16d6226a327c5110c63196c2bc81388c5b12ac256885304e321c422b84eb04e2219a2cac2fd16660ef4024837e83172964011409381ce0f5c1dc40238046062c40c40238126008c1f9818b06d233722c5c4e3043e13e42704417895a185a16ac21f051108661f189108317024c316859516d6024c6368369199200bc016801d05aa0b7c0118417031603f4318882b0a260e5c07982190b1518c649988dd125918b601183f28c5305ec3e14625991a13fa309cc5b074d17b607883aa8bc3014c18542f3895a196a10dc2150c7a29c210cc4af02f618ec55f8abd15762b0c64285f5070a017417982310992086c10c83ab0a5e0f042f085ec8b2b008c04983f30046024c07983690dc614441b48595095a18ec32c8c850c1a3104251459590da184c43344c586d21b8a253c17b17211086256884887e70bb466441d799620ec2072c4f904b2093a049c08d00460db42198b3b0842024c0eb80e510321fd45b587d70a222bd4046873d07e612b425384c5092e302454084b5052605dc0ff896c898b23e449184ef024d129e256873d011a0da422b84f3094618c46428629196e05dc540848d0912200c188881087e71cf4272852110c2216c426845709e60c441388865092e302454084b504e635745e18d1d05e3272c55642718622124c1f3827083af024c011881908662dac1b4851105e2302452d827308560e4c1f98215098a12b40eb891d08ae129a262c51110be21842558455094f13cc44143f386d220f40eb888885e30da417884ad03ae24742888cb485e3217c43288610956115466b8c44812710cc59d8023011a024c07282f116d60fcc0798ca51146243c49883db0c5909c6138850285e310cc5b5836907e60bc425680f30a22146431d86410b6617d43158a950946131422b83ab11220f7445043f381e61394290849718122bcc13983d70856136c23d847902ee0bbc60a42f181e60bc454a85b10b6617e432983f3072a2a2c1d583db10b10fce4358cc7109d0bc6079884310760fcc33042718c9e1894244409380460da4210809301e610cc5b58271094e13f46048a5b04e610ac1c982f119a2238c0bd887685e3302414980f30b2a21a40bd889f152a25b447881ff05e2300c406489f912621de2fb823290d303cc4208c5710d117de2d885f901fd165628b84af0b1721dc420845309e6162a253c0f30866129c257817b194a24f44518a950b5e16c42d988f10c4217e428c82ef05e22dcc260890f091a0eac1eb8594894f325c43c427181e62dac65288ef113a24ec54a8c090b560a4c2fb409388662dac44f8c0914b609c4139842b0726129c0494883983a128a049c5110dc6212447680931105129e5b580f30dc6129c2888cc110e220fc2d4845718b308542798536913f1b8c28880f3194a21d462c889e99cb14642ed82b4950311fc23d83091501075e25681d6843b123425a41d782f6115410e81d699bb1b8c40a4cd78c9218bc25140e58866039262bcc5701fd18b61ca862d152922f62fd84b50bb622f2669c49709f2100428540e585fe12641bf84790a6a1374621806501c916561bf853506cd039627282ff09320dfc23c847f09b6135402580e483af1154255846d08d60bbc246837f096a023c0ff84a30b2a075a668c8791956212a665ccb101ed129e28884ad0a3215ec31d8c8501e608cc11784c7094e06940e281c1140a311c09182930511316654a84ad18b1331e1f98c36998713cc2478d1699832a5441f442185161082622c4eb188932de10a822c8e9b0bac3a64cb58c8218ac0d44cab8516296a176c02f003a0bb2654c4d10a412d465a88518994f07fc25a46358516087c152828285db0bb416f8634994b0fbc64fc0f30cc1325e1f7866186ee198259dc3a3025a10aa210c2a7167614a42108c4f89b22bba622c48f0a0123c62d885b30bf2146426083ae8a1f143c4784bf981e631125b5c2ab169713ec29449b796960ec24a8c39514f1008e011895106de02344db4afb8956185a4a8c43312a213945084ae99aae2dac0bf81e892a3008c219828d15d22bec64b801517f2313c290866f12a1325e0468023136f0a344db4b918a2211542558c5b08d52dae6ab8031013607b257dc28d011a082c10481e903da026c57d80ac8dc7144422a84ab0dc5) (ReplayFast.packedGroup 6 0x39c1da8515039e2c244f28b6717162e0c63180b70792040c1e7803905ae16a40af854289030f94599420585ae0812227c0ab00c205545908ab5022e2c221e1c23504c10f061e183c11605111e0328061164a305c1e28c10832316e43a3403589ee00d40c880350ec60a761f286ae806b13dc01a86d6829701940308c0f079a2c8a01ac03502961a2427e84e909f61bd412f821510a6111a0a5c29d09d2140c32985db056a194430a844f0176015415981f702960e1432485750bbe003c2aa444d8ca6176c3288615089a02ec15a443d85262d421eac2fd080d00d66608191006a0a7218dc43308550c3e0948c00853b13a4301850283230f8c0c8421b919604c4219829c806b330410d8034853f03cc54a429d899a12ea0c8c00f0e7e135c0c8421b84360f8c1fd8696843713ec27484d70a0619242d585f304360a7414f867d0d0207f214fc015003e0424007868b152a24ac337429d8dfe1a5c10a81fc843713ec27484d9003e04c4577821b042e0a740fe8696853b10e4382823f8872042434e421b8e3e10e439141fd87f63232009c5ab042e343c631863d006e03a424282db0cbe004a0c8c3d70b721d2201ac6c709f610dc66084e907c610f421c843b006a1c343b48215165e14f432486470b5616d411f8191072a0c3c3a84191855e06440fe85fd001e0f540af853705b60c6c2f28cc5032906460fe8515045a0a7c0ac8b010b9500d621c843d19820f8c15784e900c2017c36285030c8e19442da85fd0c2a0f54188829d042a08fc29e84850322086c28a893f197e0a7c01a85cb0a8a01bc05c844e853b13a41f184fb0a06191c2fe83d5062219242f985ab055e1c1437b8681090213a4292829c8903018c03089610a6e12042298b1509321c2a14ec061090a14dc4b1822d053a35ac4e4468189f6133410b86ef0516148421886810df11b1621c8437072a1b34362830f899a135c1874cc189ee1b5a187c431061e10aa65ac6af0156018400f801501ea053c0758a8e861f007c1874cb1822e279a295c515042e14da102c0370a560812624c3590779150e2a1806e97eb312427f4b59889605dc0d281e89677082c25a4021804211f2151c14305452bae2558b3a889712ac22543a7886a2baa059c4ab074d025605980948d8310c45ac469b80b62fd2207c513081d165608b869a80db0d0401c806c8997011465041cd839a16520e7c4cb18c5073628b81cd039e1b022cac6170c7617546428595056925b607b821712d9325e6568c8718c5282e5058500991b03ac65f4c6d9aba0b2a451c28b1145316e56e8a0f022e2c8a620c087011a0df25f4c089011a10ba17dc45905f611e25f2c4dd09aa09425d6c2950a712e9622d817f08f52e860f7847d08b606f20e9c1ab03a529ee17d839d077902465f28091174129ce0468c4094cf299c5f48a7b038a2eb2533ca670382072c5394a6794ce070c5d24c4f81520842622c04700f124f61f788f082cf13740b3893c84d706ac135459180561642620c2df006130f655f8ab2986f082c0f84c2f822e278a60ec227022114e629c822c982b0db41ba465d8cba27625fec0e109c12fee1108223006124d61f783fb0f41000e02d800281b716fc49a40d981b2036c2704bc381c2095a5bec223049d2d46132824c96930fbc48983eb0f5d2cee22a84a2872f0e5c1ca88de966f096c2864b1f87c62c7a599c60318752c7e1fd87b284f309e42354aeb85fa0dd2433c2ef10cd0bde17b83bc90570aac27d882a90f312bc255887895d32d24225421b89de086a431c4af0956218a561c5fd0c8d2afe4f18117160d20ae10f882b15b52af62218c08957710045794aad84b62f82545c3fd0a15173e1f28bfb082107560bd85cf03a9184e288861294e30acc5be822e8ad316ac2b44a038e9a33224efc0650159272e2488b72938f10dc4e38c08936712d4638836292db03c4658493d88f2014c0c14935926a23cc1f287a085e71444179493986d20bbc1ba493587c20fe43d4474b81e232c43a5493384860a02497c02b005e0e92496c0f11995220e15388829247085464e491d89da277a488c4370a5123e607887a691e3205c249880291db089414043ed87da1e8c3d883e51229238e0788adc849b34fc12648e185060a14045822491bb022404582848f470fec1f183f70f45089611282270061220e142808b1105232e627887091470a9c16648a1852614a244fc5130a2224da441c2a7191521de1408b1f09c121c6153852890db0f5c1df484987261324424464589da0f9c322486b842608b2434c1230505219e1c983b690a7039c65f484991960ef2421c1690305173e2e785968e8b087c15582828e7b087c15582808d83175415a462d8a6a0d8a2cac1cb0465143e39e84b7098632fa25ecc3d0c92131c4d94279897a1b02093c2790a09008e011836f1086049a0d4c5770af6321428c84c3045d049e0118431073610ac09384e7011a1ba42ca874516d618b450884e9015a06a41cd84310856165443382ef10a621242874853927621e4487893d114605ec2578491196e2cdc5b9450f8a06194c2ed885311de212c257850e90a70ad40ff885290cf0dfc0608853893e12d20d4c305077a0edc07383d7035220e2424c3e307ee2402262c4af0989049e011812706df0dbc21a8cc9005e00b400e82eb15d5049e09388438046))) (q (ReplayFast.packedGroup 6 0x2d424685510152005c0458027011208442be81a705720a1c0c184dd08f515462a881a7054e15aa2a8c6db09ee123459b436b80e60ab205ac0b505b302a400b835a82b7022c04480cf85560b5205ac0b50aa21b5436d8483046a021c00b808b004e02242468be1033a06244f489f513a226940ad81c5019e27e415185c90359033e122852713820b6450040b58aa202d424186d4816b0094013819f016a04444e040b5804e067c04689fb070e021c4d2808913a2022c4fa805d00fa033c0a082d91402149c4fc81fb04d2110c205812b19c2156c05a89fc85b302244e88141011a27ec16c8387079a1034220836b0c1116061da830a8afb069c2acc08b011215622b5c08b01120a34142455985160a122a8c48d0db60094365855102221aec4e281090ced15460548b0502aa27722a1c3fd16d108a6017802d0451008621a8305004114f601683a10a5f04bc2c644f587ae08f417e87a2898f34c431f44bd81e61e42242c33513291206213844288cf02e405b8988889f333c103444d89de33f465b4447898e08b2102c4af040910f604c81f087a7114c63243cf82ca057a1e5c8f911f90f262558612878f03cc3d4436b8bd20daa1e1cbe908850f0610b81ab04dd0c66153828b063109fe13f82e910ed0c6663688a285d70bac2118cc8862b039c63183d717d90b6e15382ca840b05ec10242d793e20ce45e2429d886a0c141db4033806603ba0c6c18d0c6d09e627384310a4108fe28f81ec847b10d41df422b8afa1542100c1a1033a09240b740d981b203d20c6cccf040100461728562801b0034008818c840b081425c8278840b12f428041fd887211220e7c3810721065e21a837e83231154310862b16b211aa0bcc28f19dd057e0298a7282972bcc1eb810f8c2e19ec2ea89c681df015c2ac40e98116021c0f586b4814302ec10183910bde169a04fc38705b20c6201ac0dd0d6d00560a4810e802710c44de400f8d8e00d40328061001e004c1e98c4d086e14a400a83c1002a119c1e940158156337a009c015002603bc00782350156018e0aa80a0802b004c077801502121abc007806301d2027c15383c3022f2f7411c8c0481df0f8c14e4015801e004c11a806104c22c8a007c013002a003c084803507a610dc294829309ea085411e85b70b562a7a007c00f0d160ff407741038bee318a077c6910cde315a00ac0150ce503a60098b2f0ca2185411f844881a30a4c48840a5816e01ba00ac013002a042465a4055886e112200ac013042a100c084840707ae00d461d853d0c92191c14985ab0bfa14a421b844318fa10c417e88488027003c055806300c2017c009843708860f4c02a8155002a0f5c20180a501a219ac12f86f50e222eec59c8c3b09da039c1da8aff13b22d842268c5d16de040c10240d1814a004c221843707a601540558155002a100c1cd8431080e284c068873907921c52068c063003e0344393821705fa0ef4073843d14e1034661d86530bb610f415940a58026110c21b83d300aa02ac0aa8015080610c433e8a13079e1a0a00ac0150cfa284c04f401580c2017c00f801507ca2afc61e80fb07360284509819107ca003c24285b90e31028612f8b7680ab004c21b83d30886003c02a80a10dee19f43888c3b0c9217cc07b8b5b0df102861e98a13013e00d403180610552095c10980a10e4e13b40fe40a19426027c4b680a10e8e2d6c3ac40a187ca02ac030805f090a053c55f409f8d5e113c34140558026110c21b83d308060e6c2188407003e00544904013801e00d40e78439088e052c009887104da1bdc38286ef00aa0ff44b686f880ab003c37b84030e2210c41e44013839e111c0a580ab02aa027c39686f514261c5402a801307fa25b4397405580ca018402f89bf079a2772009c5150e5a19b421c87350156055424083e50876003c032806100aa100c39c8431187613b424282d70c92045c18185ab16061cdc68783c702f2004a04fc1cf01560554223806500be007c00a809f079a277408b80d0813f073c055815500ca018458183c70796017c4df895d088e12041f2800f00aa16d415985d70ba615ac0af811f01de03a404f806f0a82336c0c98197014a0c542a1409f80c225740af805f137e019458180550142027c05b80b103262bf452585811a3e14bc57b82db045614da2dac03511411206032806300c22be41e68b628297052c01a848110e209b4377448187ca02ac030805f003e00540aa80f51879119e03280610b69052e1f2814b006a02ac032806108ce12040aa85b5960e0f345c4448589da1dc2240c06100be09b42948711057e13b455f877088cf003c01a8c090526119c2408ca3191e1bda240cc8f0e59119e10b80ab00c2017c1578a7102aa2afa223c1cf0872003c01a867d0d161a745098683088e113c64786ae889f085c28a83e309da2cbc3b8864901ce16ac2f98b471a1e1a440bb8395123a31dc31e846705de114423e86a2888f19f45098683039e10e434e8447080610c41e7444794261a0c1368689001e1a2c60483fd05260acc2ea85ab0cde318a1e7c00f0d161abc20183c989da0bf416bc3d709fa1dc420180e7164d073e1e981cf0d5e0f8c3018b2e839f00d405583e5039e111c5cb8155057e14a20e7c3d3001e02ac032806300c2017c02a840309021c44338826d14261ce40aa844f0e4e) (q (ReplayFast.packedGroup 6 0x16c51940b98172009c24180cd93be28fa05cc6d30171032e0b7819c8173009c056409f85ba0b9451e8a41067e073a02dc5a31aa500d60fa80b7001a1514683807101ba078c5ef401f9a7e003634b8a3f0b6e290c517810d0172032c3488a330d2e28fc02d8a2b00b21a2c00f802518a6357403a89a1146e2d7400685e50bce33142a480dd020a01c2006c697147e01d40068a4718a6268402d8a2b0d16016406580b9021a2d7404f80351481032e05c805b1456003452380cb028e149c51d40cb819628ec006814481971a5c51f805b14560f145228691146601643458239021a33cc2a28d070256120c1888a49139203340658a3082571a2c34881991465032e1af89a0801b00ac0068a330ce20034519820700b628ac0a48697147e0f340958a2d0d16032c05c8d01010628d413e8c12840f28ec34b8a3f0196016c5158207002a33a40068a330292016405c862b0ce5081e0068a33046a1a52006c00d146e016c51581490d2e28fc1e6868b019602e40868d01047228bc2ae8a3a821b04ac516802d0056081a006c67d016e016c51581490d2e28fc1e6812b145a1a2c016802b001a120c524810d040f020c0428a35148206f40968cc8821b016c515868b029228e434b8a3f079a032c0868d0117be08d411c8a2f14760afc6a3400d8b8e003418e412b8d1204aa0d6c2bf145d04ae34b8a3f00b628ac51b812b0d2228cc11c8a3b0a4e291c1e680b702821a2c0408059035a157c305802d0882102c2068cc9148106b602d8a2b0d2228cc095823914761a5c51f838b028904ae34b8a3f0b6e28dc0958a3b016e016c515814101021a5c51f868b019634041e681458a4e291a095c0b7005606b40a2812b146a099c0de41ad8d2e1a9a095c05b145602040a0868b00b2344c6b6812b0535051602d8a2b0102050434580591a2635b4633812b855e054451740df86262922066c0cd00dd037605280cd800a064a02dc025003e02b405780cd14761724519805b01ba28b404080e10d16032c016802b0a4e291c0a2831b14820e245f9855b1a26167c6708cc50ec2099c0de8a35187e08d415682af1906081c51b40cd8d46338406e8a2d02860a4c06f80cb005a00ac0668a410d3a332451a840b0cd5033601686ab0172037451680810d16050c2e48a3300b6037c07086a91a26164c35185cd19c20a4c065802b129a1a7451a852302ba09a415181ad09c20334095823b046e1144256840e8d570374516802d01be03843518ce10526032c0158a47063629043b082690d3a28d218dc31b19911aa62b186a78b6e28fa351c0b901ba28b40a185c91466016c040868b0ab618a63148a42817302e4521469d837a199c0dc45c98b921a5234bc02d0ac51a56015819e8d171a2c348c02b03391a3e33389b905111a2e51981f5146e1a26012801f1aba28ba301c1471456050c30140b9817219f2341cc53145d14c619485308d032ffc0de40b7816e19f65178c53134119ce61a8a348347068c0418a348ce308d40cf466f8b4628da336c3350bad19ae134812a8cc3037c5fe45a3818e28ba0c6c1f3038206342d18d2a8b7316e40d1465f8966292231ec05f018a02b2315c08303f633ca314c38307030e0451f80111481184e1708b9e8c1334fc5154603965228b22fbc0c3179e268403a80370bad17a60888a2a8baf02e40374075866a0cc419489a1148a01d451e45cb8382080a2e4c247147116e61218a38806b149c51d8143028e28b401a8a2a8b6f0e0c52145b58b6a286419a8c248b6b0ca41978a228aa714442a945a787ee24d22cbcb7713b2046c57f458382360474547457d81d603cc3c745538a2614544624077817201dc0e74485890a266a2a5c4e309ce100a27ac0b118a112c610584e304ca08340a6896a894303cc3bf43919a460e42231c16703090fd6071812e87bb18a43fd43af8a9611221adc3350652286a0e4c33f185501ee062807a81f70e541ee83aa816b03cc64e402994be2aca013c029011a03ec0138551074e1a9c24a868e804f03ac01480fb002e009407a80b5075e26c4054808707ea143c51781c9004e12c42a9863f06b626aa013c017004e117c231818915450fd6075859700510ebe27a802881f703ec01485a70afa123c35583f50ea503ee2d38029016a005c01280fb0d2a12341d7875707ea1ab21d7c58313621444250865b193a18ec2fc84c9042e0854642823302ee11fc17783af0e3a056c37e45a7805202d434a85a70cc21d5a2d3c017004a03ec34a85978b0626c4250850e8b07023404380890b062a822bec6a707ea1d3a2a8c435060a310205ac0a9029d00a605a80290ac50e1e046808705fe0de2150c51f06f501ce147828b00e50496246833b054102d605a81250db508765298b35026e2a8a0fcc0eb154504962a8812502b61afa092c21d0aa215f424686bd048619dc11a80a9011a021c03e8025002e022407a814d01d60bc44d88a9d145e2abc5528387024a02c424181f9033115f610e85510112022c16a86bf004a005c07a86770152022c04480eb029a2a745538269155515ae37984428aa3154410e825a8aa312345f0421d891a2c140d382a70ab1074e25681d31522165a0c1c51519c902d610e80b5004a005c24686db160a0b640d880f503061aac07589aa8307005c01280f5004e067404380890d5226b417840b5843a) (ReplayFast.packedGroup 6 0xcac50b4035806a0a8c1a2833d14390a8e60f834b142900d601a8c20853714b4606429789aa137405c426987f612a4224426787be135c32b4249892e2c12120c20b1a8230da11dc3670cc60d9211ccb3b0a120b4a07dc0ed0a7603ea01ac0351855016e147805a846f03cc1d8423181e604e210cc4ab095e212a103c2ff1631080e6ae84b483c710d41db411f876a047a0d7c0510b0106b608480c683470a5c07f4199876a03e20cac0cb04a5064e2778d16831f0a9c095418d85160b6a0b5c6410a3218842d9844708d505765ce8bb104722c320abc02d08ba3204387414585fe11fa0a0c4f10bfa17444ff412b98da0b3208fc051116a0c2a086c08f03860242085c0f301d61eb2083c04d087d04161bf843319920de2077c2ad0a51037e31d84bf08d103761478278819b2a2465640c781d6047c2b48a9481730b9c18f40b782a22dda055c04500f1029621a8a5a81470c1c4ab409f83d607c428f828d114a0dea03ac37f06f60b7c664407189da2072016c02d003a03d2034c3fb00d101b61f7821880d710e42e74005800a29f453481c114e9017602c805d152d01a61f283f11229018603087b107b21eda032cc5b00ca2a4c08e89c280cb046c08c89ae80c30fbc5f3405b84160b2a01ac5b50682287a00fc28b025d005627c800d96520942005c217095605ec1e081ab15c604dc1184009842a3232003c2fd047900160028beb038a2eba002c1cb03862e9a001c43306fd00065178035018e28dc00081f7147607cc51a81f50b7228ca000c629000628cc0008a39145e090c3324003800228e40d686831342000c5188159006a02bc00080050a82336c0c98235000e34240328a37031a28d40ca801f145600545c7869b028228b2003c00314620564002854119b6064c51c8001006a02bc34189a100ae041451785dd057e002a002c00314621a0c4d08037003e00d4057806b17be28bc5e7810d0cda002451e4003806a02ac34189a1001a000c5178bcf00c215040868a3d000a162468385e7000e020c0428a35079e2902003c683134200d400f8a2f179e043451e8bdf015e015c67980b90b0e28fc19a80070cd9001601a801f14561a0c4d08003145e2f3c0308541021a28f402980050bd6000451c82bf17be02bc0c98235020a04246a3805b149228fc04f8584800b1a0c4d0810d147a00d405580a9001a055c00280310cda0b7451f406180021a0c4d0801f1456000c51c8a2f057e00d40578057001a336c00585dd020a050461f8a2d17e228d2005c0830102002c51a8a2d0bc6064a001c035015e019451b8003055e113c03040038002007c5158015000605240a24061806a28bc5e780af0d0626840368071147a01d405b400380ca28dc00f8a2b006a02bc34189a100ae17746798cb900061504683800500e206541938311064628fa00ac01f145600d405786831342020c04080a3146a28b42f185668013161c51f4001806a19bc01a80af0d06268402b801f145628ec0a3800919e6341c2ee8541002a28f40008a33047229bc06e8a4300d219b43318a3e8003000434189a100c200dc54c8a3080c3000400f8a2b1476051c34189a100ae00d405780090bba150400a8a3d145e2f3c54c81071461005601a86831342043406f40098002007c5158a3b001228cc11c86b88013068c000ca3b00c228cc05280cd147a290c0068083146a05ac0428a41006a02ac0af8a31010228b40048001046a007c5158147015e1a0c4d08065019203bc5ef81070a8215842c38a3f002a120452341078d06268401a80af00de17dc05b40ef8216333431b40cd806a033406fcbcf145d033601a80af0d0626841a08bbf0d0604344d040a5803e28ac0a38035015e1a0c4d080570bba150452180a5021a28f2052c01f1456051c34189a100ae00d405785dd0a8202ac054800d129a01940648a39048209240528a31006e17dc07780b7947e0d3406f40a582c6184a032c5a30069018600f8a2b1476051c01a80af0d0626845378235003e28ac51d8147006a02bc34189a117be28bc5e780c7146e018451e8587147e0cd40958001001606bc0524061807204341a080ef0a82002c66d819280b700d405786831342015c521833516ba00043364035806a018451f80650c0228cc02d8683134228bc5da8a35016e04142b7864c816f018451f805b0c0228cc0328bb5146a07d405b80cd0a8e169410185cb037e28c46598562819b290c0308a3f0d06268402d80b7021a01c451e8327064100d601a8a350116018406640359486041c0308a3f00b6180451981f50d06268405b8057010633cc2a2810d147a0b7418f86831342016c3008a33148615140868a3d00c228fc19383510069043601c83410bad041e52180610701041611a800d020a17a205cc00d020e1822030ca4300b6180451981f50d06268405b8335070602e451a808b015a0184515810d0cd204ae02b85dd19e603bc5ae85411a0e00140388109032504360a3812b147502e600680b914760434304812b801a25340a08149145a291c04480ad031e148420e8130821b1804519815d01060e0c34189a1066a016c0fa80b700ae00342ee8cf316ba150468380710326042430440b98c0228cc0ae808307061a0c4d0805b03ea02dc02b800d0c0633cc68381930472182202dc05b146d01de01c834100ed016e32f80270172))))) (q (q (q (ReplayFast.packedGroup 6 0x1482165c48d05f61394013847909b61354165453b9886012c298c01106f1133e13280b6815702ac622847e898b1df42498786853b0c145b2829c82c7058c0ce4495804e1234247c47f05f217220abc4c5092a2dac21b843b02ae20c43e58511095a19ea0abc48f02ae20d4288867a898b120c24a84c5091a1fec41784eb194e22ea262c48f106a12ac24684b503fe123c3f681830ff9125658f848f07f61e1a0c8cc3517ee07a2072c51501c901b6036819101f7207c3c280fb102906462478495102e06443c34157891e12bc3e640d982ae036224ac48f104101b6036848f163d0b4e16985a105a62022241c027091a11ae2d684b488cb083c25a444b89ce0e6c270443b804e12341ecc5b709690f2e1f783e310210ef60618b76875b33541b143078a360dd2006c21f15b60034347410786ea041c1bd42cb85960ef2100c369074d06461ca80f109da2cbc32485f3075a119462e418f9652095a087cbef0561039628888c880d312ac0c8400b80d2139c00584f7021e068c12c82a904da2c140c7856b09660b44221819b07360e2c08283070b9a032c07241a38faa1df40d68804821f002c03481a3021e087c15584f709ce2af41cd858b190234fc12b820104a109063728256821f002c27b80690796139c0d1843114222f4c21d83d70a620904257859d0efa20141f2810e87970f6400584f717a60f5c21d85a5079510ee44387a5035a23fa1ecc1a314b201a2120c24110fd0f2e2ce8807100a10e433d41a380d2002c27b84e703460f2c1cd840b002610dc2ce877d100a20341f284ab0cf50f2e3f2880709061df2120c8cf035a1e720d1c00b09ee234c45688ff0f4a03ac1f283ca80170f6403486e904822434457844b10b212bc0d1890f08aa002c2b7846a84830f64120828b0875090612084950896169224ac3d90b3a125413684370cb618542678448892b1f94120859d08961254661859d098a215224ac59d0a7620ea225c06907b210fe1478540848322b447f84ed042e1e941208c8c8877150403443d982a2133c203843e8797125463141ad87ca06b21c9c2ef01ce21b21b5c61b0c1a112a18dc2a906d602b218cc4430a5109065b6890c8463185c06840b9845202e20d1c17b10b101a6401806903460a2c15385590b6a302427b831904b2138c118818505b609fc2d682cf033616fc2008a670a6108c614582a702f2066c1728241003a014c08241f7888621c206dc2e90262089c43b406990061fcc06d83cb09c6068c0fb8231086628442d28068846308c42558901120a03cc1c980fe846303cc18d41f78e821d0c47f854f0d8603fc2fd85f30bb615ec30882b5056608c422480bb03ee050c21d855480d30f64402400f801e01a22a3c00f0a8d15160078544831f003c0c742cb801e0b2a18cc00f063104ae007812a8407003c101415f801e057a2e8c00f14a1173e00788ec8b9b003c5fd4225801e08922e5c00f11c117260078a808b8f003c5da45b9801e35722dbc00f1aad16b60078c82815b003c0564031801e00c21cfc00f073d0c6e2ce863b0c6232140918a9506350e4e2d681fc8637167432d8579027e023c2fc867b136e29e4343843705de0e4c5b58379110a0db418d41a39006068c40283d9095620321ecc59d07b216da0d1c8ff0fca242c484845709e20e542ce854f042e068a2dac3cb11ee23ec25585b8879716741f685b5194a240c487839509560f2c53c45b991fa167446c88f28b6f03cc4a840a7814e10b22dac3ed193e24322d2c4af0956215a2d1c3690b1d1686247880a8b3f10cc508452d88622c3a267c52d099d1676288880c807b0f3401e45958cc234fa260c4b709822fd22c9c3fb001313bc004458984c20b422c2c49d17c1160615482568ae310c45934447842a111a08bc1171645002e30d862319fe16742d9800a831f0a2c15388dd031d15be4078833092220da1adc35b144a289c616435b8c860d6c5104187860a10d40c3456989362a2a2b3c4d5150d058e22d816308f51586059855f96ae2baa2aeca5d026e2ac22adc1c114c5072619681c8871330a46188329186504d61c4813480d30e7c1de406180d201822a6c39911ad151e270854587460e84018454387d6268a1c4c131051100f61c4854d007909ee13d83f48a83139c5a6453d854e0a2c140435f80460d7a222cb95088a2e6229dc17b151914c6427878d035a20ea296c7a307ca1e9a28cc7e107de1f5a267c7a30f6e0fe4481409d86f602741ba44cb90f221d4256893a83c3078425a44bf853a136c56c44a987c20e6421c85fe892b16ac068448381d6325a227ccaf0d0d01d628f8074888f13bc4da444183ee02546768ce280ab14a430a805481a318442ea82b301a2112221fc26516ed01c603889b4816302c42b8440f81d603cc3d8440d956e32c4585440b87ea322409743df8f5612ac3d743d18a3e0f3e0208c4506fd0f1607980eb0f310f0660d8576876f09940ca43b589da0e6421c84ff15860f421d8c8dd19150d6e199835a87170db429e4297899e0a5a1c4c3830a610bde21a82f6870310d42a14365841616821afc4311499017e02f84ca80cf019c2ca4351895e2b8a0eac4af03a9046608c8c2e863b10cc60a42e5851e30da16fc4ab15d10b6e145888285a7125463942cd812e236a165c04f19410a8e2138cc8806b00d42da83390662) (ReplayFast.packedGroup 6 0x1dd2110c02b044217a2152c595190234fa00ac21f054a005431a402d805a0bda1edc5150a221e6a14cc3db053118b60cd81ec85330e5427882988c572ef45e083350651150e27d85428c530f8433d461b886a0dd2305c221005613ec0b78612801b13ec155800c8ac30da417785608a870aac56d42dd88120b72299c02f0a6512e629a83ac8327064c092439389fa127a0c9c06d032610d425c84ab0a220e4a28cc2ef05bd130e30582e4832712e42558511032612e4255851109fa14645a044b9898610fc25c44c3840a1f3a25ccd190fbe13bc54a85b30ca62d2427f405b84c2016a1c9cb4101be0e4c24344b781d6150a06fc0df097212dc6324487890e12dc26189b483c70c140f1456982e206f218bc4f1062d125624a856884ff09dc13f44a98a2612a2309c2a909050cae1958b408c170a9c0cd8178845308a43a6442d81120234216418f843e063c14146098a2a144445b4603873214aa263c0f90a2234644ad424d96fa0932095c2a902550dde07983770c6613fa115cbed053d05f60be822b0c7d02c626380b08c03147c0f842418482199a2ffcc35126517f624c847e8bef04041b1800a81d3021c074400581160012074ca6701d100160138087000a03a22f5c09901590eb61d6858e8a6f335463881ec86d70fec3c583e51049034e1b580d2835706ac2eb433796820cdc68b452d8a5a14da1fdc3fb07c61e02262c499098917a627d8d3f04a1153628a85111199076e0ed8374891700dc33643ef880615321c7c08d015202721c4c45309150cf61d68374866f13ac277838e832f0bf40cb432b83260fba0e4c1c9066e0cac6138331184507261c481c9184a0ccc610432b867a0cac61645678ace27622f2c5130a2a231a16ec2dd067d0d3e1908160869302fc1bc4345865e2f1216ec2dd06150d0e58b8b94867f0d1419f834f06860d2450b4345867e17941a2833d1449179650d834b184d0cfe2f285e9067e0d0451445e994460d1c61945e788b611f22c9c5930bd115462f389f683c7078c2a8839e82372f7408d8b108bd3303c5958a0e8bcf2f5c19a8bda8bcb30a4612834d143117764f98bcb066a2f1a2b7cbb3066a2eda2b3c56716e9157e0ab89a885bb0b740b0432993de27c419489ec86b7157c069410182020d6a14dc29b0ade275c50645a787f20f843db45938b2628341988a088b270ce458e456f939a0ca4503456786822dba129c19d04a514de21a8a7b199231ea20bc61d0c5e02cc49c8aea87ab2d1c1ea857087df0fbc44440df8a021924325861d01bd0fae2568b40857b010415e81f0875b00441b04397872e0eb21efc51108aa11a4433853684c7144420b425f8a222bea092c263024a097c3cb83eb1125097e092859304c60f8c3da4125824a097c13183e30f250efe17783c884bf0fec13141258b2613f412f84ef04c601b40a885010c9216ac09285a7053e14440368b7b032612641ef4125886a13bc28086490b5614441eb8a9501ce0efc3d1812506062c7a131c2630fbe098c0048788863b0be418e42638ace01b427e826302a22ddc2ee8b7a8acf159c036856f09561f6a2b7c5111681159e2b7806d09de13fc32485ab0ace2a7c14f877e8acf16ac65b85671529178e24c81448bbb1264203456f80da15bc27784ff0c9216ac54f87848adf12ac2888be2862f115c18b84888acf05dc0738020876b0c441da431b854e0c6a169c2d30add0ed61f183b485eb126417a44958936159a1cec45909290bde1ce82f684ff09f413f45d78a22275200ac2590029033628a80cc821b07fc08645cf8a2a2a322e4c8dd0b9d049625581248b7f03ac3ca454d80c230621d6c54d11a904965a08d1709da13bc1fd879280db01b4092848d086a0bf41d3837f00220eb217ac30308fd00f65bc8b7514ae2dbc5b8803d15fd03d607a803105ea003a2dac4ef09d6226a2b5c023085901b62468125098a01b2267c5150a221fba262c14509270bfc23ac207096a3474210c4590209055e2758156876f10d417e83a706fe0044316438f87de222a17dc2fb107e12ac42042fb895a12bc44e42198432108447742cb90c6217c256891e82af13b42778890824b055c26285930249055e0ab82d30926043c246829d030e0f5c073838f0fb9075e07981d682cf085405a4157994a23c2092c10f0fa904060928101142a0cfc50e410f821e055c0b38303091a11fc17d85631365059e08784fb02ae139427e8027091a15ac0b38ba503020bec2e68031073e13840ce8475076e03542b884ce82cf15ac0ab84fb021e164424681670596133e27e84070f46133c2d2c44304d91606182847e859710c42258475059515ae0878157060a15aa24ac2f908f1120e27d86d0821f055c24a82ff0906055c2c0810e892b055c24a8482821f009c0ab893d02ee13ec27284fd091a125423a805306420be42e684e10b4a0a4c25a81ff158e0ffc0b0810f0fe5169627d852905d616941d2802b033a2f0a2d2c027091a02b425a80c103c9160627d82a9004e123424a805305f22cec2e681630b221b4224ac48d08f211642d2448382ae12340a284fd07fe055c241848d127a23c423d84950b020354262826511c5160627e815708b6067426e84db09ca0ede27d8581076d169624684b51a3a04122d0c30508f115ae246847e8a9f135426e84db09ca044c0ca42b7856e)) (q (ReplayFast.packedGroup 6 0xcbc4f340cd87fa04b41eb813b019a24a40d680eb113213ec09581a911d604e4068812318aa190c46340cd87fa04b409d83d70a2618ec642865b0af2185c30880eb019a04e454f814d02460a343a281fd112905360fe88c08277053409d815d8522150209dc3fd025a053409d886f11d603ac0d4813f113e073209dc3fd07ae144c31d867b190a10dc21c8b6b0275053637483fd07ae179430b86590c22183441b814d126207f449b413b827622520a6c4570402128a09dca9f025904de2d281a682570a3c565812b09f60aa40c7811a825b0ff43c5811180da04b40888784825b126417a830308e904461fe83d7074e00b408383db19920f5407389a30f3612ac5a04107808e3322070c58b0556087c1c680e109050036132800c819f17fc0858311078d030e10f82408167193432f813715ad024e41b88250622203a026c0c31001011e0bc8433008e061452a804d004615ac2148273020d0136219804702f2061452a804d0b1e11dc6aa84b4809b10dc219804702f2061452a84e5097632cc15182eb009a11cc24b8093043e20f2026c6550a4e118a023c433008e139425d8a5502f20134059812d04e6033c0118429020f135c29440cf8112123c24b8433086e0ba4049c1250fc220e43e88511095a024a059c433008e01342b580b30866139425d81250ad6033c41b85e315b211f417787e11072203c40d851108ae085414c8824819f0ea4059c52715910136219804709ca12ec2f1804d01660c142a18cd304c902ce023831d086629540bc858f0bce008c15181b9019d01360238c35019e2dac27282e909f6032a023c107009a0db401182a305d605c402381a1036a0b52028c7bf02f61f6a023c433020e0134011836d054605c429084bb02f2011c0a68125031613dc008805117a604940c584f704b61c0c200405184ce002c0a883d104b61972023c107009a0db401182a3019e04ec2198107009a008c1b682a302e212ec1b4817901660dfc2938289044a089c1808051008e0444101821c8223044412e8b4314c604dc55c411186261234293800b02220b5c284815d0fbe0d6c3ed413b820e0134011836d0546053409d8527183a0a220a6c04d020e008c1b682a3019d04ee0bc81070a6a0134219802306da0a8c0b884bb0166149c11280970092053412d815d139e1dda026c179009a02ce219838e813b18bc3c2404d820e01340d0819d02da1cf415584fb169605bc144404d82f2041c219837b013a03041ba84b5091a0134177808f069e048c05988310f960bcc09d40b3827615dc30f846f016505c628e84d3050d041e0838171084e008a0b8c179020e06e40b9817100460bac293852305061474270410783ca10cc0bc809d038610cc29082770b1a0e6c0bc84d704ea12ec06080bf096a0dd4083848d093a0d640db806116bd070e0f284d10b1a05e413e8433013a030405f851d059e12d424684cd09c6139c4b481b783160f741e5805482f310cc1468521096205e40f881e90132171a0bcc17908660a342908a55036e07740f241b789620a3464c85eb03d906d612580ca82f306d41468433084e06dc290828d09a612c414385c7013205e20dbc1b5084e02341468227050e171c2db809903e210cc52a8ad2836b008c219828d195210a20c6c06115b905e614681ed03e20dfc0da815e81a705dc069414f89da01b4312836918f5015637385050526015432840d78092035a08ec49715e5046e105828f055205e4172862c82271f4441c87f1031609aa049c215016a248c33d80931035030e41c851105c502a62228b9a812b00441d3407796c2053c03b835714d501de0548b610b722f4406189f70aa201dc27a81bf0396070c5ce8655179901de06189f700ee2f7408d811d022501de061835714d62f6c03b8bd7015227dc5b085b9012a2d845ed83830aa202bc1c880a90b722f4431f81bf03862f340a8818d036d02565e88b9d091634c404a4357817e2d8203bc58717aa2f6c191835713ee01dc0088bd8891727dc2458b9c8aa3154419383228aa31544061c0c316c1044e0898ac48c6f32cc2c883a48bff03cc07587a08a8b03ac3bf434f8b1a05d60ba8544869b10cc52a434b81d618dc54f42e5837a06ec0b2817903360b921a1c6a10326103a19fc34f067d0cee3348af2864b006c192433386660d0a19cc33b0672278419889e286730cd419c8b9286772e1c4ee834b17110cce1a6833b066627821a6cb87069a2772029c05306f1062e0c588328bdb03c41f880d10b5617cc11784c90bd9063e10f85ff031d177624b84b485af177416b834b066227ba1a1c34313cd0896112828888c70a4423182888cc3142425a434786ba3112059c0b30f9d0cb6330832d068e2772312c3e30c4919b657a832106e919ae0bd8a6c817302e418f4669892e002a332c0bd06f1160e4978168823330f42c18665023226fa332c58313550b9e17385628cc32e0419d89da8cbf274c5a98335169d193653f89a7066a2a0a111c2231911192e27d82a9049900ce03f8032877331241dc455d8aba2cfa0f3c51f03ce0df22e8c43316a914ee4cf89a885e715e4179405f8932139417f85e3040e0e742c884db09aa174402f853a852f0a5c190847885f30be418485cc8c870a343a2416f8a3a0ba40b74637990e04fa31ac0f310c918ce04c80c88c630a3c095462f82f6) (q (ReplayFast.packedGroup 6 0x1f61fd8504802b005406886b2802b177c2bb8c85002a1ae454f8674802b01f40bb86d909f2034400a808300fe125c1d4847f0a16054422d81990372080c0758aa680ff01f40bd86ce80fb04f406881850db213e42718081010a01fc041807d14c2299452781bb04fe008a03ec0d1030a1b6427c80150102021403e816d168a035c6b281f90ce905b6068853502d901f636c80d1002a195c647849d044a05441eb807d03f21a4a0b6c07f01060dc457a81cb0d1a202407581d4827b04f436c81ff0bb904f603f808303a2166c2bc85de81a3034403f813d0bbe15cc67f8ae50e4a08f4383834b0d3d04f600a808100fe04f439984390732104a09ec6d9010202142ef85730af2324c2ec89c7082903463b58015010201fc068813d0e2e0a3413c8731140a03cc1e0413d8db203443b584e3002a020404285df0aee15ec2bc8c850c32176454a8cb7053e0ad415980e702ee07fc1498c09086e11241eb8b470e360a3450881f1083a106c6b28b3c81a31b6427b876b09c6005409e843114221c8438b85df0aea01a41f280d0827b1dac09e871b0bbe03cc2bb85f501fe1c8209ec6d909c60a3450881390df6177c07985770bea03fc38041398e8a10745b5407d80fa15dc64285f501e62b3a03ec08100fe281200ac07d002a1ac403e80150ede02140358764802b020400a816d02721a4c34c8c010c0e171457286e90d0904e604280810272105421b841100fe09b409e41398102181c2bd813882db01441eb80f30c0900563ae869f010200540b68724802b1a7c00a81ad0e0d04f61a5870080fb020403f807d04921ca457285c10b8616642bc8a05027a1d6c073857104aa139c2188c610dd5095603f808306a20c143b9424985161d94040807f04f21d6c0798c95140901f627b8081010a01f40df822f0492095407c826b002a21c4655824b083a106c550426b81061bc41e282590c962c6c566425589c60e6c21884bb0de20964325860b0339092603e822f010201fc0418ae50b82170c2cc857906a204e435282490cfd08be03f834b0ce901f6040807d08622d5465586790dbe05b63aa813880fb020403f816d027a01f42bb416d81d603cc349407d8bea321402883d700fa2a5411784c907561bec0b686e0840b064c087820484a710cc63041cd8b9214fc14241cb8c560ca41a083448243103c5544109866200a2078c8470c6a325c43740df83262c7a063c9550a41019e0988c7480a3019c03483e501be10fc06f806900ce328c02880f1021203ac06384950fba068c12985648213328c03380df00a203c4034810901d62a6a078c70904a901460348067035a328c06f83250c7212fc07387bf0fb6014425782330b5e188407887dd039a2dcc177848d06ce119418640f19946039c06f83250c7212fc02882330b5e18843df87db095e068c4e587dc81bf019c626806907ca037c07c8ca3035a1f5c07b896d125a17ec3e98213156615ec14582bf10d204e2063c18515362b04084805080cf313403481cb1022328c3ec80f9034203c454a85b10ada0fc455980c702420afc03341cb8396099c40241cb84d6207c65187d9104213cc03480eb152a16bc31085a9042a124421a81cb104509ae24b829c84a70c7c19083ba849703ac25e424587ee002a120c4ed141508f62218b6a80bf0e1c02f42258afe12d210ec3730a41061e1ce853282d7043c28040ed805a0c14083861a81bf03b42a240b58b2e01a6034878b04061e140c9810f040a1dd405a8779051a15043bf83cb06ed02d6034878b04061e140c9810f0a2a085c10e80df1682327417783d701ce08f4250406984061e1403487790a2a085c0c381670ef60b8c05a8c9d05261dfc0738c09070210dc0d186290f0101a610e80690a260902034c1670ef6080c3c2814b0c2e190424685d502d60ad404e81ff051a01a43c4421d8406061c3c2416784061e1433b821d0f1608943ba828f02da17442a087770f061dfc0c3851302cd089610e878b09ee08943bc84e3037e0a9c1458871008e036c1d8422584061e140bd84af0b9d0876101878503261e24255810f094e121c3ba843f0941080e101811d81560472101c36b0f16080c10e81770f16080c12286490b56089210ec21d097d0916281850509de043c3bb4241808e1e0a112c23301ce0c1411e821d8222101a101c78b194a1dfa0c3c4ab0f1104ee0a28cd28157051420083fd092e0a5c05581a3030e0c140a8832d0275061e0a28497080216040c38b3b0b22348209fc0f301fe17ec2ed857b0b660ad4159813f088208ca100c44f152907762768624839b12bc3354145893605120e5c4ab07bd036e06d813281d3021c2f5408b811603a20e1c35d057904e607581388347053c0e181cb029e09640d141cb8efa1fcc005814f03960cec24b83d708fe22f41778b310b02200a0e5c1770396068c0a782590efa1fcc07582330b6216ac30a85d505660a4c604843708920f5c19d41cb829e070e005849717c1053e407806d039610d40058305101613ac28086490c8e16ac42481c30fca011c403814f1009072e4078ca51005070e687852b02ee2b7a0dbc499167505b612c8630828b05b40a241b589aa081a0d4c56f13d5063e155821f10ee0ba43a2417989ca31820b9c40d048a2dfa0b8c4f90cad05be132854e82db125c249414d84ca094a09dcb8d170a) (ReplayFast.packedGroup 6 0x1d7c0dd8a670afa040a014c4fd0b11000607484fd017a0bfc20484e5193603e403084e100020aec13d858d06e200a2000c0e909fa02f417f840908662fa418484e509760e2c2e6811518c215a40308c9b07ea16341b8826100020b1c62580b4800303e41688a6718a615f40328001016226ea05ec4e5086603a427e80611936100c05e810501160452082c105011634ca082c47d08b603e427e8be5033e045c1258102817b318415482bb056e0c6c08a80b5017a0dfa074c43102f2013a05bc0b7103604fc41240b780ee013a055c40100a102a619981a280ef018c02d8125015205dc03b40a980b6018c042804108f61354077408588860d34020808508f6147c26d84b5041a0f0c056408580820782031c0630886010402d8121096a10ec106815316f6097405580a880c713942cf404180c6010423b84e5010a02dc074843307162e8c08240e980fa19242d5817710d613ec0748a0306f102de0908062810b018c0908497008220dc031847708e605fc0c08499091a139405b872b115e233422b84fb104a021418881190426151c46381fd087205043074119915e12a408c88c6816f125c031805b008211dc239817f030205dc68785a9192602dc2728825061e046447540b7892e01040bb8d0f0b62185410b806302fe060424c8539052602da08cc433071631042e684fb0a8d02de0428449086e2d2a042c3d703c60fb2031c49700b601040bb8063024a01de3f0821510022eb43f84063851a125c02d84e5024a2d34041404180b600d4020847d08b2041c24b849918f6099420483ed016d010601a828d060a11c424b805b007612640a98265010a10245bb403b841a10f201ac03500c6125c08c84bf093200d41f6805b04ba117c0df81a1150a00ec1de8499037e117c24b805b006a097408c84bf07da0684542803b0082147c0d9837e80772ee403b8159007605f45074063892e046425f849907da016c04c8062823312640d540358932125c2038499006a147c1e784990646125c02d81a304ca164a01ac499097e13ec19184e51936010406181e903de141c01a4041838601045d040f1959602b202dc4e504a610fc2728acb1676125c02d80ad054e14940618208812713ec0878054811704ac002408989563152025c05f034600140278327052e2aec1f683ff064e098460c8c0f00da024a002c005009e04ea002c1b5009e13ec272804b000a022423984e1196616441d28bf70c2606dc0454089809e017c0258089000a13ec19184e501e209b415485a501f200d423884e10b2a10641288a55058a04640b340f180be022419180f1006b00d40d140f1836e13940788291043903c6027805f07da13ec00281b7037612cc2468a67026e0c6414980f10f8e09043e1413789ca022e1488c9a8113022402f80410842022402f8041011611f2044c05f1889012e27d8005011211dc27284df1086012c045ccb302090226027805f07da06dc26f84dd038a02240468c7f0b1a022c09b8c4e838b0be423e4163867e068a002c05f000a0c8c02783ed04ca0fbc607810f012500162358163004a31fc002847a836f2dac0238442836b013c02f83fe800b1374309800483331f9c0b68818809f0c140cc86c1098a013c0d5c497080d013e27281990ae20e6c2d0847f09aa013c421419987e631ea0c8c85b10c221341da885c80fb043c03e414f8fe21fac10287c0802b00542aa414b802a32ea0a2c01519790016627800482430a3452a81390479016e095805a813f01c404f878307d2207204fc071064e027c32788290646117c0c2814502422f1a0a2c09f08be05140c2864f00e20c9c41483230a1204845d94145813e193c03888290922117c0c2832706462f24090c31110390446257817b18be32da07bc0510cc20b4204fc09f08be021c046802719321db428f83bf06f9027e22f8071064e027a079c5090535027e07985b7015a18cc04c809f00ea01146a040f38b6e066c03a854103e214cc2f0810481871a0449781bc80e301c4061800b01e6127441640f380e2030c005882d09ee195c07981f7103a204c3c1896d0fd103ce27b8657022203cc25588e50f7217b448b40f389ee195c08885110296239c46f879f11ae0e5c22b80f712da17c44538c5902422202061c0c301e6167448388d1092e24144588145029612b442885410b020c140f3414589ee23d42f6806881e706d41c380f3028a23ac0a7806882db12b40d5414f893217b41db891a822323a448c85ed0f7503ce24c83d88187068c0db805e80e301c427e814e80e301c4262800b01e6064c27d82a902220a3c105811b0322030a088c2050f9103ce0368ca5122e150417e81970dd20a3c29a892711860eb425b811080e306640b6800b00da01c41d380f3038a230a079c3a700da03cc0e288a681e70e9c03680f3038b0fec66489a301ce0bda079c19309f622e41f1805480e31fa410b806d102603cc038419989fa0034092418d8326209a0b6c4c5034505ae6528918827b0aa412c813389ee08840ce824c821b024408681c51751040e201818c803f04c400f813281ff03cc08180ff10fa2fe42fd4133899a326a090c2ab15790346099813100320732042c20707d9020e13280f902a20482003c12d000d005600a80830c9202140b584ed0d91021611786b8810715d42ef408187f6015203fc2ed020d)))) (q (q (ReplayFast.packedGroup 6 0x18c03f80ed02d600fc092807d0c9232941318c7b10b9016601f812500fa19244628ca504c622cc42283050a5a01040b7847880af00fc092807d0c92011402b8553118a2bec4614057807e00da022c217008a05dc68785b10c2a015c29c807105260a5444c8b4b086e169c22440579a1e16cc329803f00fa0492022c045105900d602780350b010116022802100e501160c6809307ee01c2010c06d097e0c54010403f807e0004416403f827a0004416881d013e00fc08e87b8807f027c0d6811d112d00e60758068806f13f4006c00d0066064c3ed4033846a049200ac01509ca14740198045030a10940b28536806700cc05e84e309ce103a019c4e701f2020428e803303e202f427284e3011500ce66a8015807e149c00a808109c61474167808e802b146c00a819b06f5005601f80810072015c00a8037064e138c273808d0a4e02b4057805903360184201899b1292260c4c589951322253c4b381f50706050c0194059810200e404680ad006e138c27380c906e2100c1b04057807e1204183806f05de015c0d284e7091a01cc27284e310720b7c4194057807e149c02b851d09a60a04040851d03d2048c27284e309ce01cc08940578a3a134c14084e509a22b4c2978134802b00dc01c8327010214745fb81a1186a07a402c894312fa25cc4bd8bab12e225d402b838303e6091c121895f12ee051c00a405989ca138c2738073031500de01b894100b2146c0cd837e80df020425a4059807202041a984b4806f00e404084b506a60d54233832709ca138c2738563002214cc01b806f0a9217bc0308039064e266c0e78998807f016401f84cd0a96263c4b28d030a5100e601f84e309ce0c8c01c81a309c6139c202848480b300fc04084b5091a016427180b080b3020427280b50a66158c0c281bf17ee01644ce894b131a265c4c281f5066a0e0c050405980b205241e680811326261c4c08091070a07d40a540b5816a020425a848d0a361394271849f064e02ec05e883709e2114c41c84170c4e0e242448317079a26744c6897f03ea05ec05040bd89ce01ca05dc4e509c6139c0398832816b138c01f8081096a1234058c4e7104a0ddc40840918102119c05d8944807f138c2738060806f00dc4a3803f128500e62028948806f00e401b897881031334269809103620b241608081049e09443488d3e8123139c271840300c225ba047c26512d5020628d84e50a3a138c27380f90101022e0c5895281030d0c0634003800601cc41c40038116020402883d71a3204f43ef8201013e0a7c2d885f90756000c1ca87b4800708540eb82ef0696023c001408b810201cc49287af122604f40d6888c810320643ff813f104501ce652800100da007c04087f4803f007c27d80298002049200fc01f09ee206c412840f18ad007e27b84fb0fc1002e079810080130244086855b14ed0006004805b07f600040148553001201b4005801f00e631a423e82ef000a055c27f8b410c9217cc11b80b5032101ce00480010016007c014806d08a2017c65281990321007e56c8435060a076a005c0090b22002c690852c801700a4004800b09ca0004039801f08e6012a039c08b0011017668a807c803f16442c186370db9002e26c800b05b614f40dc802b003d002e274806d07f613fc32485bb0012013c27d84d50002154c19b8207194a064440884ad12320c3c45b400980da002c0008009064e01c4289807300fa09b408d8649086e185c6528269059604b402e4073800201b40058009064e01c40c985b500e60e9c1b481dd103d01ce0c984fd01be0d0c27f86490b5631e202ec0090a82065c17e84b88017002c014c2a70516000416d80d1026200ac0dc400b8002130c22181f715a6086a004c39309fa002400e800b005a01e416e400980160e4c27e831f0012311420381c88013002c1c9831f09fa101c0b0400784523322000c4fd0002001c00486f30b5a148c05684b5093e10c41cd84e707720b3406c4009817a147400384330002011c004838f0b5a0e2c1578523015a149c0dd80af0ac601b41fd80b109fa03e42018029054a2b4454d8ad515c22bb402e8ae703f6051c1c18145038201ca05ec001008e002403683fb016213f464d80f9080600a44ac4009851e3264056820919b200ea003c047000e10cc630842d09a210ac0568c0b0411001e2198007008e09b40c9800101ca01b4009842b07f602f403682fb04560b2a003c26d008e064c000812307f616d403684ff0c9216f406782fb089a0ddc223821500120b2c0738007101203a425681c704de2322074c27110e5033e03683fb01ca157a05ec39b065502d62568818816314443048d190981000607484fd080603a4000817709ca13f42198c6100c201b42638029024d01ce0368126805301b42be83eb1a31000607484e509fa01b42198c6100c203e405e82ff08120004578810b1a3215f427584ad0a75000605e830909ca326c2198c610002135c00280290ebe0aec294806588460792014c0e90866139464d84fd00c202f417f84090002137c1d1806500520adc5bb406585860ae42f480730b59000605e847101d213f417f8409061203e403084e519360c8400084fb022a019416182c71896165c08180cf181d019627e84e501d2326c2198061017a0bfc20484710002149427d8309097603e46308029058a) (q (ReplayFast.packedGroup 6 0x1c27d84b5002600dc05680c10006019403640038022001c27d84b503fe00b40028013006e18f402f83d7015a03042d68527086e01bc12b8213009217dc1778003075e0f72001c005045a16c42fc8003102a31dc59887b2800708b42d7862108da000a024c6630a6100de25a8011000e13ec5a5802d000a0a4c13681ff006e142c1eb8069009208642f682ca809301a42678c4701d6019a01bc011000e2d2c149826d0146003405f402f8a1a053c01480af03a60122016c0550969004e043808d03c90046008803507b10046008801f09ee013c04f8013005a02e4203402d8022007c291835e8027017c031801109ee007c02780130c7a12d2008c063002212d40168d370096089c023813100ea01341d8402d896a0a9c107855901590046040802f037214f425a8211018a34dc02585f7005a041c22e8011054200da017c063009600bc4388529009b0a4c12d850d013e0132017c52700d600bc00d828100b2172a035c4b5005e041c28f828b1a6e0dea031c4fb16d6022c28f84b500c6056c05680c1005e041c1bd406389f60aac10f819d0372095c59482d480bf08ec0b1403780560a1c20f81311626038c01b4057815e2e4201ac063051a3262009c027016200a400080730126115c0884007800e004c01a84f7055a0c62003c03509ee014402b86570346001c050850c800f00d427b80570cae0c8c08a81a700262af42d6800700be0aec052405f80a2142408e823918720dd40c281a3023e0d1c4e7809d0351015e01a8057093a02aa02bc1a708d500de6408010802710cc0098037006a13dc08e8d6100ae06840c28091015a01ac0cd809701ee05d4293805f085501ae02b803509ee10cc04884b500a21424035838b023a01fc0d1837f035e025402f842b0a4e03dc59680b2812b0e6c200409180260a440484057896600d421984f700ae1432035c433006a300c2c2805780ae096a009c03508662d5427b8037023a358402a80ad01de02641bd837f03d60bac569801302bd01562198d610b6d00de01a84f700d60e6c0dd81bd00360e8408e8433012207640ef8c0306160dfa01ac037006a02ec02a4037812a02f412e80b1086a003c33681a3006e0154188805d008a020c5b8829505a6127c0538c06812b00a4058845700ba05b40244083816e0112033c0950fe9014e52c808280630a340318c99008e2b4c2998067020e00c404d8052810702f404140bf988e0112053c0a7017a06c2053c4b50082000405e80c3096a123401481530a4e02fc05381eb0c02069428c837e814f05dc66c835b03da08fc1b480a700e9030e05e828d02a602fc0f681a50052018c00084550956175a05ec02900b60004147820b096a12340788209007606940694001800220ca041c001010502de00080b68177000407f40b98002033205ac00102250136000804c8163000441b40af8002062a051c0010a99027e00084ca81270004389408980021d9a03ec0010e7501de00086da80e70004376407180021caa02ec0010fe101560008824809300043e840458002200201bc0010fc100d6000881a806713ec1558b4b043e0a343338063008a0ba409c8071026100a60008838804300d403b804102fe06040c3852d09f61734635814c801b000400284ca8003000400680050051003601080630003008427e80010019008601b802101f6008401b80010ff600cc3ed800f048a024a010c3fb00e600a403e86490b56008400080930fc500866878177004100de039804914b200da024c0550092064c03e86490b5622fc63180eb0f6901560c9807d04be1922024c049032601f432485f3015e068c63783e700ba187408785170c12143c27d80e7013d012605781a307ce01740c9807d0c92043c04486170956012445584fb00a902260c9807d0c9202240c980af03460f9c02e804901261ffa024c433009200da02ec0af0346064c03e86490b56191c01f855300ba343c05880a308c21912058c05d032601f432485ab18c603ac04487b480bb154c3f784ab00ba064a057c00f00e500de0008036814713b4301409f87361bcc2b882f701460bbc2e6809f08d100de039815d08be00da050c3270a122ab41918509023a12d4161807b00560ecc2fb409f88a2112a04ac9510fed00562ae810905e1001e00a80068123005464d408f802a030a045c015031d020600a82e680ff005405c4071802a088a037c015054901b600a80ca80d700543404061802a036a02fc0150815016600a827e80af00542ab4049802a3182016c01505c1004e00a816880230054270400f84ce131400780110326004c000802d006616fa008c78b002200fc1d3836900d62092016c193006616d443d888f07c61dc2015c0150a41004e01680568023065c00882fd0ae2126400a804901ae004c29180d880230e6c17e8571086a065c66a83630022035c217400f802a0bf421a805f1882065c016805919aa0cf404a836307fa026c1ba804100560e7c00780f503120354030826509f60652030c01501ba12ec45283648057017c0cb8cd505fa10d419e812d07fa10fc192802b19aa09940a88d3f139d017e02f82fd0bfa01842b88197002a012427d80d880c30dbc1d3405f80be061202cc4df0b9a01244ab4057820e0e9a00ec01b003a1172022c015142100fe01f811d013e209a01fc03f0ff220b4022805700b2) (ReplayFast.packedGroup 4 0x4c008800f0006010400080770866000c24680ad01320dfc2b0837a801f004c00180410022000425580b10a22123400782ef07a5003e001804100661234008800100262e440bb84b3093e003c04786e30b4607a2008c033002601a4001849d0346010408d832307f205442888011002e0c443fb881f095608c200bc3f9105e144425582310ff9004e019811b000600a424e81a306460544009802907f220d400883111045004e01487bd0f6a0c441f0801196e214245c44003896a000c01f8011000e07fc009811d000a021402d80b1005208345a58457052602b403e807101120ac41cc84f10a56174a009c003007e004400384fb002e004c0108b050a160f5c012881500d21d2c2f682171151009628980250f9e1ffc2578230804b12ac2898069004a085c252874b0f89009611887e280430094009c1ff0022001c08d80270b6e000c00b8011000e13ec106811b0a1a055416c8abd0526004a00bc0210022001c08d81b103fe009c0b88016804f000401484ab008a060c02e4021804200960088003007e053c09480b4804300440038b0502e2324400bc32300f602a2001c011000e13ec00186f3015a005c25a81ff0b7218f42d6820d005e09940b883230151005e3798007023a001402d80208027005c01280fd004e05cc03440038022))) (q (ReplayFast.packedGroup 3 0xa2c0238541003e01844384005801e000c002800b001204f424f400980060024015800b001e0014148849f16d6087c15580030016003c00284fb0646004428485430d1e0ba4036400b80061274246800f000a000405780b1001a2dcc31185b300150026007800500061234004849d002700a402b8000801700e41194009801e13ec28f80130006001424f8509105606ec0c28323034612cc200813d02a204cc1d98527001601bc29a80090079004e191800f000a000c008c1a3093e01440a883390a6a01e4021801b003200740ce80e1025e0052007c00f09f613dc0298006801f003c003828d006a00c401d80ac801f) (q (ReplayFast.packedGroup 2 0x14d41bc400b800213dc002800917a50006006852700120014041800b05de000c2468001079200a2005c005000e008c0018011000212640058077034602b41a486650acd0046014845f001e000c2468056801b003c001848d088614a4604801f009e004a005c009000a047412e4009800a001c00782db054e) (ReplayFast.packedGroup 1 0x1400380470006000424e832300020014003800d0a4e008c001849d001e002400585090022068c0a88c450cb9004628481a30536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20526 : (runProg 6 (evenMask 217) (s20526,get4 s20526 0) p20526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h112 h119 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20526 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5125 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1203 u20 20),Z6815,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7712,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3733⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5435,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1495 u125 125),(R Z6995 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2616,(R Z3992 u76 76)⟩,⟨⟨Z496,(R (R Z5676 u107 107) u117 117),Z496,Z496⟩,⟨(R u102 Z1751 102),(R Z7193 u16 16),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4335 u107 107)⟩,⟨⟨Z909,Z6422,Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z7461 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3500,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),Z6867,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z7799,Z2330,Z2330⟩,Z3780⟩,⟨⟨(R u7 Z305 7),(R Z5501 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1578 u63 63),Z7062,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2729,(R Z4020 u76 76)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5779 u115 115) u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z7252 u28 28) u104 104),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z4387 u107 107)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z6713,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u121 Z2126 121),(R Z7502 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5218 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,Z6895,Z1369,Z1369⟩,(R Z2427 u63 63),Z3840⟩,⟨⟨(R u71 Z363 71),(R Z5557 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1640,Z7091,Z1640,Z1640⟩,(R u57 Z2943 57),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5970 u16 16),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z7303 u16 16),Z1831,Z1831⟩,Z3351,Z4489⟩,⟨⟨Z1077,Z6751,Z1077,Z1077⟩,⟨Z2194,(R Z7541 u104 104),Z2194,Z2194⟩,Z3594,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5272 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6947,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2567,Z3877⟩,⟨⟨(R u65 Z428 65),(R Z5619 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),Z7141,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u121 Z2964 121) u125 125),Z4215⟩,⟨⟨(R u1 Z827 1),Z6183,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u104 104),(R (R Z7413 u16 16) u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3422,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨Z1113,(R (R Z6788 u16 16) u104 104),Z1113,Z1113⟩,⟨(R u48 Z2247 48),Z7614,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3644,(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5132 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1222,(R Z6841 u28 28),Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7741 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3752⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5467,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1499 u125 125),Z7010,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2634 u55 55),(R Z3998 u76 76)⟩,⟨⟨Z503,(R Z5693 u115 115),Z503,Z503⟩,⟨(R u102 Z1757 102),(R Z7199 u16 16),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3117,Z4340⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6514 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7470 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3506,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5167 u20 20) u84 84) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1282 u90 90),Z6879,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2342 u125 125),Z7813,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3787⟩,⟨⟨(R u71 Z318 71),Z5515,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u127 Z1586 127),(R (R Z7072 u16 16) u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2745 u55 55),(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u14 Z609 14),(R Z5794 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1819,(R Z7267 u104 104),Z1819,Z1819⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4415⟩,⟨⟨Z1028,Z6725,Z1028,Z1028⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7512 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3563,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5241,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,Z6899,Z1376,Z1376⟩,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z3859⟩,⟨⟨(R Z386 u104 104),(R Z5573 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1649,(R Z7102 u104 104),Z1649,Z1649⟩,(R u57 Z2947 57),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z723 7),Z6014,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,(R Z7333 u28 28),Z1835,Z1835⟩,Z3359,(R Z4554 u107 107)⟩,⟨⟨Z1086,(R Z6759 u104 104),Z1086,Z1086⟩,⟨Z2204,Z7550,Z2204,Z2204⟩,Z3608,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z5281 u107 107) u117 117),Z156,Z156⟩,⟨Z1461,Z6957,Z1461,Z1461⟩,(R Z2581 u58 58),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u26 Z443 26),(R Z5628 u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1701 65),Z7156,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,Z4246⟩,⟨⟨(R u65 Z847 65),(R Z6294 u16 16),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z7428 u16 16),Z1871,Z1871⟩,Z3433,(R Z4630 u115 115)⟩,⟨⟨(R Z1124 u118 118),Z6793,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2251,Z7639,Z2251,Z2251⟩,Z3663,(R (R Z5107 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6850,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2316 u46 46),(R Z7751 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3759⟩,⟨⟨(R u14 Z261 14),(R (R Z5476 u107 107) u115 115),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1547 u78 78) u90 90),Z7041,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,Z2669,(R Z4010 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5756 u107 107) u115 115),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1773,(R Z7217 u28 28),Z1773,Z1773⟩,(R u62 (R u57 Z3129 57) 62),Z4362⟩,⟨⟨Z935,Z6586,Z935,Z935⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7476 u16 16),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3522,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6887,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2380 126),Z7828,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3805⟩,⟨⟨(R u7 Z335 7),(R Z5542 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7077 u16 16) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2795 u38 38) u56 56),(R Z4043 u76 76)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5812 u107 107) u117 117),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1823,(R Z7283 u104 104),Z1823,Z1823⟩,Z3321,Z4431⟩,⟨⟨Z1047,Z6739,Z1047,Z1047⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7522 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3569,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1390,Z6926,Z1390,Z1390⟩,Z2507,Z3863⟩,⟨⟨(R u1 Z401 1),Z5590,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1657 u128 128),Z7114,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2952 121),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),(R Z6110 u16 16),(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112)⟩,⟨Z1846,(R Z7356 u28 28),Z1846,Z1846⟩,Z3378,(R Z4570 u115 115)⟩,⟨⟨(R Z1097 u30 30),Z6766,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2210,(R Z7578 u28 28),Z2210,Z2210⟩,Z3613,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5298 u115 115),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1474,Z6976,Z1474,Z1474⟩,Z2589,Z3967⟩,⟨⟨(R u26 Z456 26),(R (R Z5643 u115 115) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1726,Z7168,Z1726,Z1726⟩,(R u57 Z3032 57),Z4315⟩,⟨⟨(R u65 Z854 65),Z6354,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),(R (R Z7446 u16 16) u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3447,(R Z4680 u117 117)⟩,⟨⟨(R Z1128 u118 118),(R Z6801 u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u48 Z2255 48),Z7661,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3707,(R (R Z5113 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6859,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2322,(R Z7764 u28 28),Z2322,Z2322⟩,Z3764⟩,⟨⟨(R u102 Z289 102),Z5486,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1565,(R Z7048 u104 104),Z1565,Z1565⟩,(R u120 Z2704 120),(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z550,(R Z5764 u117 117),Z550,Z550⟩,⟨Z1787,Z7232,Z1787,Z1787⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z4374⟩,⟨⟨(R Z942 u20 20),Z6658,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2095 57),(R Z7484 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3531,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z6891 u28 28),Z1358,Z1358⟩,(R u48 Z2402 48),Z3830⟩,⟨⟨(R u7 Z341 7),(R Z5551 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1634,(R Z7085 u28 28),Z1634,Z1634⟩,(R u57 Z2939 57),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z5855 u115 115),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1827,(R (R Z7297 u16 16) u28 28),Z1827,Z1827⟩,Z3333,Z4462⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z6743 u104 104),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2185,(R Z7527 u28 28),Z2185,Z2185⟩,Z3579,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5256,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1427,(R Z6939 u16 16),Z1427,Z1427⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨(R u65 Z421 65),(R Z5612 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R Z7131 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2957 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6154,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,Z7377,Z1858,Z1858⟩,Z3385,Z4582⟩,⟨⟨Z1104,(R (R Z6783 u16 16) u28 28),Z1104,Z1104⟩,⟨(R u48 Z2243 48),(R Z7591 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3618,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5308 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1484,Z6986,Z1484,Z1484⟩,(R Z2607 u118 118),(R Z3983 u76 76)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5667 u115 115),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1744 102),(R Z7189 u16 16),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z3048 121),Z4330⟩,⟨⟨(R u26 Z873 26),Z6370,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z7450 u16 16) u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3456,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6809,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2260 48),Z7675,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3713,(R (R Z5119 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5128 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6823,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7735 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3735⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5437,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1496 u125 125),(R (R Z6996 u28 28) u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2623,(R Z3994 u76 76)⟩,⟨⟨Z497,(R Z5678 u107 107),Z497,Z497⟩,⟨Z1752,(R Z7195 u16 16),Z1752,Z1752⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4336 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6434,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z7465 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3501,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),(R Z6874 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z7801,Z2332,Z2332⟩,Z3783⟩,⟨⟨(R u7 Z308 7),(R Z5504 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1579 u63 63),(R Z7068 u16 16),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2740 u55 55),(R Z4026 u76 76)⟩,⟨⟨Z599,(R Z5781 u115 115),Z599,Z599⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),(R Z7253 u28 28),(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,(R u127 (R u119 Z3254 119) 127),Z4390⟩,⟨⟨(R (R Z969 u87 87) u115 115),(R Z6716 u16 16),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u121 Z2128 121),Z7506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1372,(R Z6896 u104 104),Z1372,Z1372⟩,(R (R (R (R Z2449 u79 79) u103 103) u107 107) u112 112),Z3841⟩,⟨⟨(R u71 Z365 71),Z5560,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1643,Z7092,Z1643,Z1643⟩,(R u57 Z2944 57),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z5974,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,(R Z7310 u28 28),Z1832,Z1832⟩,Z3352,Z4491⟩,⟨⟨Z1079,(R Z6754 u28 28),Z1079,Z1079⟩,⟨Z2196,Z7546,Z2196,Z2196⟩,Z3595,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6949 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2573,Z3878⟩,⟨⟨(R u65 Z430 65),(R (R Z5621 u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z7145,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4216⟩,⟨⟨(R u65 Z840 65),Z6199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u104 104),(R Z7416 u16 16),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3425,(R Z4614 u107 107)⟩,⟨⟨Z1114,(R Z6789 u16 16),Z1114,Z1114⟩,⟨(R u48 Z2248 48),(R Z7618 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3645,(R (R Z5102 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5133 u20 20) u84 84) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u120 Z1223 120),(R Z6842 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,(R (R Z7743 u28 28) u104 104),Z2295,Z2295⟩,Z3756⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5468 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1530 126),Z7016,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2635 u55 55),(R Z4002 u76 76)⟩,⟨⟨Z514,(R Z5694 u117 117),Z514,Z514⟩,⟨Z1762,(R Z7200 u16 16),Z1762,Z1762⟩,(R Z3118 u128 128),Z4346⟩,⟨⟨(R Z915 u90 90),Z6518,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z7471 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3517,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1296 26),Z6884,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2344 u125 125),(R Z7823 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3789⟩,⟨⟨(R u71 Z319 71),(R Z5517 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u127 Z1592 127),(R Z7073 u16 16),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u62 Z2777 62),(R (R Z4032 u76 76) u115 115)⟩,⟨⟨Z625,(R (R Z5802 u107 107) u115 115),Z625,Z625⟩,⟨Z1820,(R Z7273 u104 104),Z1820,Z1820⟩,Z3317,Z4416⟩,⟨⟨Z1032,(R Z6733 u16 16),Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7517 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3564,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5243 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,(R Z6902 u16 16),Z1385,Z1385⟩,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z3860⟩,⟨⟨Z387,(R Z5579 u115 115),Z387,Z387⟩,⟨(R Z1654 u128 128),Z7103,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z7337,Z1836,Z1836⟩,Z3372,(R Z4556 u107 107)⟩,⟨⟨Z1088,Z6760,Z1088,Z1088⟩,⟨Z2206,(R Z7557 u104 104),Z2206,Z2206⟩,Z3609,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5283 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1469 u30 30),(R Z6961 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2582 u58 58),Z3915⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z5630,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u65 Z1703 65),(R Z7158 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3020 57),Z4247⟩,⟨⟨(R u65 Z849 65),(R (R Z6310 u16 16) u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),(R Z7438 u16 16),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3434,(R Z4635 u117 117)⟩,⟨⟨(R Z1125 u118 118),(R Z6796 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2252,Z7641,Z2252,Z2252⟩,Z3689,(R (R Z5109 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5149 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,Z6852,Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R (R Z7754 u28 28) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3760⟩,⟨⟨(R u14 Z264 14),(R (R Z5477 u107 107) u117 117),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1553,(R Z7043 u28 28),Z1553,Z1553⟩,Z2674,(R Z4011 u76 76)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5757 u107 107) u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1777,Z7221,Z1777,Z1777⟩,(R u62 (R u57 Z3130 57) 62),Z4364⟩,⟨⟨(R Z938 u20 20),(R Z6634 u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,(R (R Z7479 u16 16) u104 104),Z2083,Z2083⟩,Z3524,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5181 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6888,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7844 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3806⟩,⟨⟨(R u7 Z337 7),Z5543,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7078 u16 16),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u119 Z2911 119) 120),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5824 u117 117),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1824,(R Z7285 u104 104),Z1824,Z1824⟩,Z3325,(R Z4435 u107 107)⟩,⟨⟨Z1049,Z6740,Z1049,Z1049⟩,⟨Z2173,(R Z7524 u28 28),Z2173,Z2173⟩,Z3570,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1391,(R Z6932 u16 16),Z1391,Z1391⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u1 Z402 1),Z5592,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1658 u128 128),(R Z7123 u104 104),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2953 121),(R (R (R Z4170 u20 20) u84 84) u115 115)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),Z6114,(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨Z1847,(R (R Z7357 u28 28) u104 104),Z1847,Z1847⟩,Z3380,(R Z4572 u115 115)⟩,⟨⟨(R Z1098 u30 30),(R Z6769 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2212,Z7582,Z2212,Z2212⟩,Z3614,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5299 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1476,Z6978,Z1476,Z1476⟩,Z2590,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z5663 u107 107),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1732,(R Z7178 u28 28),Z1732,Z1732⟩,(R u57 Z3033 57),Z4316⟩,⟨⟨(R u65 Z856 65),Z6358,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1968 102),(R (R Z7447 u16 16) u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3451,Z4687⟩,⟨⟨(R u7 Z1132 7),Z6802,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2256,Z7667,Z2256,Z2256⟩,Z3708,(R (R Z5115 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5155 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6861,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2323,Z7776,Z2323,Z2323⟩,Z3775⟩,⟨⟨(R u102 Z292 102),(R Z5494 u115 115),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1574,Z7049,Z1574,Z1574⟩,Z2706,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z555,Z5766,Z555,Z555⟩,⟨Z1788,Z7242,Z1788,Z1788⟩,(R u126 Z3205 126),Z4383⟩,⟨⟨Z943,(R Z6674 u104 104),Z943,Z943⟩,⟨(R u121 Z2115 121),(R Z7486 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3533,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5210,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,Z6892,Z1359,Z1359⟩,(R u48 Z2406 48),Z3833⟩,⟨⟨(R u7 Z344 7),(R Z5553 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1635,Z7087,Z1635,Z1635⟩,(R u57 Z2940 57),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5858 u117 117),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1828,(R Z7300 u16 16),Z1828,Z1828⟩,Z3337,Z4464⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z6744,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2186,Z7533,Z2186,Z2186⟩,Z3589,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6940 u16 16),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨(R u65 Z422 65),(R Z5613 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1675 1),(R (R Z7132 u28 28) u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2961 121),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z6155,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R Z7383 u104 104),Z1859,Z1859⟩,Z3386,Z4583⟩,⟨⟨Z1107,(R Z6785 u16 16),Z1107,Z1107⟩,⟨Z2244,(R (R Z7592 u28 28) u104 104),Z2244,Z2244⟩,Z3619,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5425,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1485,Z6988,Z1485,Z1485⟩,(R Z2608 u118 118),(R Z3984 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5668 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1746,(R Z7190 u16 16),Z1746,Z1746⟩,(R u127 (R u121 Z3057 121) 127),Z4331⟩,⟨⟨(R u26 Z882 26),Z6374,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z7451 u16 16) u28 28),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,Z3458,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1143 7),Z6812,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2261 48),Z7676,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3715,(R (R Z5121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1206 u56 56),Z6833,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7737 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3737⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5446,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1497 u125 125),(R Z6997 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2629,(R Z3995 u76 76)⟩,⟨⟨Z499,(R Z5683 u117 117),Z499,Z499⟩,⟨(R u102 Z1755 102),(R Z7196 u16 16),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4338⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6438,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z7466 u16 16),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3503,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),(R Z6876 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z7808 u104 104),Z2334,Z2334⟩,Z3784⟩,⟨⟨(R u7 Z309 7),Z5511,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1580,(R Z7069 u16 16),Z1580,Z1580⟩,(R Z2741 u55 55),(R Z4027 u76 76)⟩,⟨⟨(R u14 Z602 14),(R Z5784 u117 117),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R Z7254 u28 28),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,(R u127 (R u119 Z3255 119) 127),Z4391⟩,⟨⟨Z1023,Z6718,Z1023,Z1023⟩,⟨(R Z2131 u107 107),Z7508,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3550,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5227,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1373,Z6897,Z1373,Z1373⟩,(R u48 Z2459 48),Z3854⟩,⟨⟨(R u71 Z366 71),(R Z5562 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1644,(R Z7097 u28 28),Z1644,Z1644⟩,(R u57 Z2945 57),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z5986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z7314,Z1833,Z1833⟩,Z3353,(R Z4498 u117 117)⟩,⟨⟨Z1082,Z6757,Z1082,Z1082⟩,⟨Z2198,(R Z7547 u104 104),Z2198,Z2198⟩,Z3596,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5275,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6953,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2576,Z3879⟩,⟨⟨(R u65 Z431 65),Z5626,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z7153 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4220 u107 107)⟩,⟨⟨(R u65 Z843 65),Z6218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u104 104),(R Z7417 u16 16),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3427,(R Z4615 u107 107)⟩,⟨⟨Z1116,(R Z6790 u16 16),Z1116,Z1116⟩,⟨(R u48 Z2249 48),(R Z7633 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3649,(R (R Z5103 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u120 Z1224 120),(R (R Z6843 u28 28) u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R (R Z7749 u28 28) u104 104),Z2310,Z2310⟩,Z3757⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5469 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1535 126),Z7037,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2666,(R Z4003 u76 76)⟩,⟨⟨Z515,Z5696,Z515,Z515⟩,⟨Z1770,(R Z7205 u28 28),Z1770,Z1770⟩,(R Z3119 u128 128),(R Z4350 u115 115)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6522,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u48 Z2035 48),(R Z7472 u16 16),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3519,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5170 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6885,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z7825 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3801⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),Z5526,(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z7075 u16 16),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u62 Z2781 62),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z644,(R (R Z5803 u107 107) u117 117),Z644,Z644⟩,⟨Z1821,Z7274,Z1821,Z1821⟩,Z3318,Z4422⟩,⟨⟨Z1044,Z6735,Z1044,Z1044⟩,⟨(R Z2160 u58 58),Z7518,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3566,(R (R Z4863 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1388,Z6911,Z1388,Z1388⟩,(R (R u48 (R Z2479 u16 16) 48) u64 64),Z3861⟩,⟨⟨(R u1 Z392 1),(R Z5582 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1655 u128 128),(R Z7108 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2949 121),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z6030,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1837,Z7347,Z1837,Z1837⟩,Z3373,Z4560⟩,⟨⟨Z1092,Z6762,Z1092,Z1092⟩,⟨Z2207,(R Z7568 u28 28),Z2207,Z2207⟩,Z3610,(R (R (R Z5068 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨Z163,Z5286,Z163,Z163⟩,⟨(R Z1470 u30 30),Z6965,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2585 u58 58),Z3923⟩,⟨⟨(R u14 Z453 14),(R Z5638 u115 115),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1704 65),(R Z7163 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3021 57),Z4248⟩,⟨⟨(R u65 Z851 65),(R Z6326 u16 16),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1902 102),(R (R Z7444 u16 16) u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3437,(R Z4636 u117 117)⟩,⟨⟨(R Z1126 u118 118),Z6798,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u48 Z2253 48),(R Z7646 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3691,(R (R (R Z5110 u20 20) u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5151 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6856,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2319 u46 46),(R (R Z7759 u28 28) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3762⟩,⟨⟨(R Z270 u38 38),(R Z5479 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1554,Z7044,Z1554,Z1554⟩,Z2680,(R Z4012 u76 76)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5759 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1779,Z7225,Z1779,Z1779⟩,(R u62 (R u57 Z3131 57) 62),Z4370⟩,⟨⟨(R Z940 u20 20),Z6638,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z7481 u16 16) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3527,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5183 u20 20) u84 84) u115 115) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,(R u126 (R u102 Z2391 102) 126),Z3817⟩,⟨⟨(R u7 Z338 7),Z5545,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7079 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z651 u79 79),Z5826,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1825,(R Z7293 u16 16),Z1825,Z1825⟩,Z3326,Z4438⟩,⟨⟨Z1054,Z6741,Z1054,Z1054⟩,⟨Z2177,(R Z7525 u28 28),Z2177,Z2177⟩,Z3572,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5253 u115 115),Z88,Z88⟩,⟨Z1392,(R Z6934 u16 16),Z1392,Z1392⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R u65 Z415 65),(R Z5608 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z7124,Z1659,Z1659⟩,(R u121 Z2955 121),(R (R (R Z4172 u20 20) u84 84) u115 115)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z6130 u28 28),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1852,(R Z7359 u28 28),Z1852,Z1852⟩,Z3382,(R Z4575 u117 117)⟩,⟨⟨(R Z1101 u30 30),Z6773,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2213,(R Z7589 u28 28),Z2213,Z2213⟩,Z3615,(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5301,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1478,Z6980,Z1478,Z1478⟩,Z2596,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5664,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1740,Z7182,Z1740,Z1740⟩,(R u57 Z3034 57),Z4318⟩,⟨⟨Z859,(R Z6362 u28 28),Z859,Z859⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R Z7448 u16 16) u28 28) u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,Z3452,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6806,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,(R Z7673 u104 104),Z2258,Z2258⟩,Z3710,(R (R Z5117 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R Z6864 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z7778,Z2325,Z2325⟩,Z3776⟩,⟨⟨(R Z294 u78 78),(R Z5495 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1576 u63 63),(R Z7053 u16 16),(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u120 Z2709 120),(R Z4018 u76 76)⟩,⟨⟨Z561,(R Z5774 u115 115),Z561,Z561⟩,⟨Z1791,(R Z7250 u28 28),Z1791,Z1791⟩,(R u126 Z3206 126),Z4384⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z6678 u104 104),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u121 Z2117 121),(R Z7491 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3534,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),Z6893,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u48 Z2408 48),Z3835⟩,⟨⟨(R u71 Z361 71),(R (R Z5554 u107 107) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1637,Z7088,Z1637,Z1637⟩,(R u57 Z2941 57),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5864 u115 115) u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1829,(R Z7301 u16 16),Z1829,Z1829⟩,Z3339,Z4474⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z6746,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2187,Z7539,Z2187,Z2187⟩,Z3591,(R (R (R Z4894 u76 76) u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5269,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6941 u16 16) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2556 u115 115) u117 117),Z3875⟩,⟨⟨(R u65 Z424 65),Z5615,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R Z7133 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2962 121),Z4196⟩,⟨⟨(R u1 Z823 1),(R Z6175 u16 16),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z7405 u16 16),Z1860,Z1860⟩,Z3388,(R Z4591 u107 107)⟩,⟨⟨Z1108,(R Z6786 u16 16),Z1108,Z1108⟩,⟨Z2245,(R Z7593 u28 28),Z2245,Z2245⟩,Z3620,(R (R (R Z5097 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨Z194,Z5429,Z194,Z194⟩,⟨Z1487,Z6990,Z1487,Z1487⟩,(R Z2611 u118 118),(R Z3990 u76 76)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5670,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u102 Z1749 102),(R Z7191 u16 16),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z3071,Z4332⟩,⟨⟨(R Z887 u20 20),(R Z6382 u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7455 u16 16),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3495,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6813 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,(R Z7691 u28 28),Z2282,Z2282⟩,Z3716,(R (R (R Z5122 u20 20) u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5130 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6840 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7739 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3741⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5448,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1498 u125 125),Z7003,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2633,(R Z3996 u76 76)⟩,⟨⟨Z500,Z5685,Z500,Z500⟩,⟨(R u102 Z1756 102),(R Z7198 u16 16),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3105,Z4339⟩,⟨⟨(R Z913 u84 84),Z6506,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z7469 u16 16) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3505,(R (R (R (R Z4763 u20 20) u76 76) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5166 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),Z6878,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z7810 u104 104),Z2336,Z2336⟩,Z3786⟩,⟨⟨(R u7 Z317 7),Z5513,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u127 Z1583 127),(R Z7070 u16 16),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2744,(R Z4028 u76 76)⟩,⟨⟨(R u14 Z605 14),(R Z5790 u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1818,Z7259,Z1818,Z1818⟩,(R u127 (R u119 Z3257 119) 127),Z4414⟩,⟨⟨Z1025,(R Z6721 u28 28),Z1025,Z1025⟩,⟨Z2136,Z7510,Z2136,Z2136⟩,Z3551,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5233,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,Z6898,Z1375,Z1375⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3858⟩,⟨⟨(R u71 Z368 71),Z5564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1646,Z7101,Z1646,Z1646⟩,(R u57 Z2946 57),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z722 7),Z5998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z7326,Z1834,Z1834⟩,Z3357,Z4506⟩,⟨⟨Z1083,Z6758,Z1083,Z1083⟩,⟨Z2200,Z7548,Z2200,Z2200⟩,Z3606,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5279 u107 107),Z141,Z141⟩,⟨Z1447,Z6955,Z1447,Z1447⟩,Z2579,Z3881⟩,⟨⟨Z440,(R Z5627 u115 115),Z440,Z440⟩,⟨(R u65 Z1700 65),Z7154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z2997 121) 126),Z4224⟩,⟨⟨(R u65 Z845 65),Z6278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u104 104),(R Z7420 u16 16),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3428,(R Z4616 u107 107)⟩,⟨⟨Z1119,(R Z6791 u16 16),Z1119,Z1119⟩,⟨Z2250,Z7637,Z2250,Z2250⟩,Z3651,(R (R Z5105 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5136 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1228 120),(R Z6844 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,(R Z7750 u28 28),Z2313,Z2313⟩,Z3758⟩,⟨⟨Z247,(R Z5475 u107 107),Z247,Z247⟩,⟨(R u126 Z1541 126),(R Z7038 u16 16),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2668,(R Z4004 u76 76)⟩,⟨⟨Z519,(R Z5703 u117 117),Z519,Z519⟩,⟨Z1771,Z7209,Z1771,Z1771⟩,(R Z3120 u128 128),(R Z4356 u117 117)⟩,⟨⟨Z932,(R Z6554 u28 28),Z932,Z932⟩,⟨(R u48 Z2048 48),(R (R Z7474 u16 16) u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3521,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6886 u16 16),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z7827,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3803⟩,⟨⟨Z334,Z5530,Z334,Z334⟩,⟨Z1606,(R Z7076 u16 16),Z1606,Z1606⟩,(R u62 Z2790 62),(R Z4042 u76 76)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5805 u107 107),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1822,Z7276,Z1822,Z1822⟩,Z3319,Z4430⟩,⟨⟨Z1046,(R Z6738 u28 28),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z7520,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3568,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5249 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1389,Z6918,Z1389,Z1389⟩,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z3862⟩,⟨⟨(R u1 Z398 1),(R Z5589 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1656 u128 128),Z7112,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2951 121),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),Z6086,(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112)⟩,⟨Z1838,(R Z7355 u28 28),Z1838,Z1838⟩,Z3375,Z4568⟩,⟨⟨Z1095,(R Z6764 u16 16),Z1095,Z1095⟩,⟨Z2209,Z7572,Z2209,Z2209⟩,Z3611,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5290,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1472 u30 30),(R Z6972 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2586 u58 58),Z3942⟩,⟨⟨(R u26 Z454 26),(R Z5639 u117 117),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1712,(R Z7165 u104 104),Z1712,Z1712⟩,(R u57 Z3022 57),Z4314⟩,⟨⟨(R u65 Z853 65),(R Z6334 u16 16),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z7445 u16 16) u28 28),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3446,Z4643⟩,⟨⟨(R Z1127 u118 118),Z6799,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u48 Z2254 48),Z7654,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3696,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5152 u20 20) u84 84) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6858 u104 104),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2320 u46 46),(R Z7763 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3763⟩,⟨⟨(R u102 Z286 102),Z5482,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1564,Z7046,Z1564,Z1564⟩,(R u120 Z2703 120),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z548,Z5762,Z548,Z548⟩,⟨Z1782,(R Z7228 u28 28),Z1782,Z1782⟩,(R u62 Z3181 62),Z4371⟩,⟨⟨(R Z941 u20 20),Z6642,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7483 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3530,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,Z6890,Z1352,Z1352⟩,Z2401,Z3823⟩,⟨⟨(R u7 Z340 7),(R Z5547 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1633,(R Z7080 u16 16),Z1633,Z1633⟩,(R u57 Z2938 57),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u14 Z657 14),(R Z5833 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1826,(R Z7295 u16 16),Z1826,Z1826⟩,Z3327,Z4446⟩,⟨⟨(R Z1070 u87 87),Z6742,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2183,(R (R Z7526 u28 28) u104 104),Z2183,Z2183⟩,Z3574,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1393,(R (R Z6936 u16 16) u28 28),Z1393,Z1393⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨(R u65 Z418 65),Z5609,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z7130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2956 121),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z811,(R Z6151 u104 104),Z811,Z811⟩,⟨Z1853,Z7364,Z1853,Z1853⟩,Z3384,(R Z4576 u117 117)⟩,⟨⟨(R Z1102 u30 30),(R Z6780 u16 16),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,(R Z7590 u28 28),Z2242,Z2242⟩,Z3616,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5303 u115 115) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1481,(R Z6982 u28 28),Z1481,Z1481⟩,Z2602,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5666,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u102 Z1743 102),(R Z7188 u16 16),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u127 (R u121 Z3045 121) 127),Z4322⟩,⟨⟨Z864,Z6366,Z864,Z864⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7449 u16 16) u28 28),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3454,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6808 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2259 48),Z7674,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3712,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1274 121),Z6865,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2328,(R Z7798 u104 104),Z2328,Z2328⟩,Z3778⟩,⟨⟨(R u7 Z302 7),Z5497,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1577 u63 63),Z7055,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2716 u84 84) u115 115),(R Z4019 u76 76)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5775 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7251 u28 28),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u126 Z3209 126),(R Z4386 u107 107)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6695,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u121 Z2119 121),Z7495,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3545,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1365 u28 28),Z6894,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2412,Z3837⟩,⟨⟨(R u71 Z362 71),(R (R Z5555 u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1638,(R Z7090 u104 104),Z1638,Z1638⟩,(R u57 Z2942 57),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z5963,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1830,(R (R Z7302 u16 16) u104 104),Z1830,Z1830⟩,Z3341,(R Z4478 u107 107)⟩,⟨⟨Z1076,(R Z6749 u16 16),Z1076,Z1076⟩,⟨Z2188,Z7540,Z2188,Z2188⟩,Z3593,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5271,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6942 u16 16),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2560,Z3876⟩,⟨⟨(R u65 Z427 65),(R Z5617 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),Z7139,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2963 121),Z4199⟩,⟨⟨(R u1 Z825 1),Z6178,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1864,(R Z7407 u16 16),Z1864,Z1864⟩,Z3390,(R Z4592 u107 107)⟩,⟨⟨Z1110,(R Z6787 u16 16),Z1110,Z1110⟩,⟨Z2246,Z7599,Z2246,Z2246⟩,Z3642,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1490,(R Z6994 u28 28),Z1490,Z1490⟩,(R Z2612 u118 118),(R Z3991 u76 76)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5674 u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1750 102),(R (R Z7192 u16 16) u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z3092 u58 58) u64 64),(R Z4334 u107 107)⟩,⟨⟨Z897,Z6390,Z897,Z897⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7459 u16 16),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3498,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z1182,Z6814,Z1182,Z1182⟩,⟨(R (R Z2289 u107 107) u112 112),Z7699,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3722,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20526 ok20526)
