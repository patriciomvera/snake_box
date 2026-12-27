import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31021 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 126456320278586) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 7010456379322219577356) (lf 16040902862) (lf 16040902862))) (node (node (lf 10537279629) (lf 1008922873824018516) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488486540) (lf 1053952272424058952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 6272640667264605274138) (lf 2056411) (lf 2056411))) (node (node (lf 954848892909928580) (lf 837755301054070812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592303) (lf 8634112174264247173210) (lf 4362592303) (lf 4362592303)) (node (lf 15101206689) (lf 1130517868967493702) (lf 15101206689) (lf 15101206689)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 1026915279752052780) (lf 2214846491) (lf 2214846491)) (node (lf 1035937878814244998) (lf 138002265882632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 936838887815544840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7674737351848366751806) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 981870490002604060) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 116561118134336) (lf 3288637449) (lf 3288637449)) (node (lf 1513262256791076880) (lf 1103478676466827296) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056419) (lf 1044936278015803404) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 1106006) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8634085149367948017748) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 1103509463463952426) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884832141422) (lf 891813892027105312) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 972878685320429716) (lf 85770363387932) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028256) (lf 9150639026026098540640) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 1130534363923857512) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 7305703380186586021930) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 8486529189186280128556) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1103473177566429196) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 93463052107784) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178845) (lf 8781623070961850581072) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630683653) (lf 1053936877918584843) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 8634112159970596012096) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839151171) (lf 1103475378200330276) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 7969786154746709934100) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 15033171979) (lf 10805715085) (lf 10805715085)) (node (lf 7986274327) (lf 1117009264277127252) (lf 7986274327) (lf 7986274327)) (node (lf 12765696388745191309338) (lf 1130534360165761072) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326211) (lf 7010528450110397169700) (lf 3326211) (lf 3326211))) (node (node (lf 120409073885339) (lf 9150638988642703196188) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595480224) (lf 15436071014) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134568226422339960868) (lf 891794094777597960) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522871) (lf 936845484885573680) (lf 3522871) (lf 3522871))) (node (node (lf 15100813457) (lf 8265006138411358617658) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874766045382) (lf 1130488178797658132) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076604459) (lf 127555697704968) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 1138699) (lf 1053944576446644282) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 1053952271081717832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51133264076821) (lf 1103512761596231716) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775456441) (lf 828759098526138390) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 15704612970) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 15435874390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15034171598) (lf 1103496270666399806) (lf 15034171598) (lf 15034171598)) (node (lf 3326221) (lf 7969849213937586257956) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 105564659515436) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55531042021381) (lf 137999715434504) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 891797393312530440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 108863999754308) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 1035930175722405946) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 1130494776001740822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 1071965570347876360) (lf 7315693613) (lf 7315693613)) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 843815) (lf 1053944575842664506) (lf 843815) (lf 843815)) (node (lf 16040730831) (lf 134702523695130) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7010501415318493364236) (lf 974931) (lf 974931))) (node (node (lf 11610988677) (lf 14228185172) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 1008922871206690900) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130534359494672422) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 936849887898239002) (lf 893021) (lf 893021))) (node (node (lf 10805764245) (lf 8486367050803601473564) (lf 10805764245) (lf 10805764245)) (node (lf 8523341883) (lf 9150639022727563657306) (lf 8523341883) (lf 8523341883)) (node (lf 141302345375905) (lf 1130531063107223622) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391773) (lf 7969849215037097885734) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1116987273641639980) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 134704670638088) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 792724797103849480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 972886377069330500) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (node (lf 1333122667527847972) (lf 12885606464) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 123709085573321) (lf 1130507970812559392) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 5682272796012252938260) (lf 1859763) (lf 1859763))) (node (node (lf 927828394321723526) (lf 8456421387) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105564995944592) (lf 8634103163766457532500) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 134702523875376) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529086) (lf 7305766425083811184672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 9150566931048665137180) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 8634112179761805312100) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 765688905285599240) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 936849888971980842) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225552) (lf 1026915281496997932) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333810761) (lf 1103478675124649996) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129425608) (lf 855780690384781320) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 94566456066059) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1053947874377547840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698586323) (lf 134702523777060) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 936830091722784788) (lf 974935) (lf 974935))) (node (node (lf 14027071633) (lf 1035953267949748324) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 14630469718) (lf 16711688377) (lf 16711688377)) (node (lf 14698504347) (lf 138001998348358) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 7822257251347178405932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 16644030584) (lf 5033730115) (lf 5033730115)) (node (lf 1099008067021611234) (lf 738672804676943880) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3473723) (lf 8560181059691454447664) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 134702523645972) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 909831583300042760) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441003))) (node (node (node (lf 614411) (lf 954868679756480523) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 119860189937736) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731860) (lf 1130500274633703462) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136904835801273) (lf 936849887629803542) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 128651317035094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034073246) (lf 1103509464806129726) (lf 15034073246) (lf 15034073246)) (node (lf 3260687) (lf 8560181053094384680996) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 109962706092076) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834058006599) (lf 138000118136840) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 792721498568917000) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 936857586492899398) (lf 3260743) (lf 3260743))) (node (node (lf 6778298403) (lf 8486484160886587736122) (lf 6778298403) (lf 6778298403)) (node (lf 15906513037) (lf 138001058545686) (lf 15906513037) (lf 15906513037)) (node (lf 15906726061) (lf 1044949469739221000) (lf 15906726061) (lf 15906726061)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 102263641554955) (lf 1138821) (lf 1138821)) (node (lf 15436406918) (lf 7822320312737077985344) (lf 15436406918) (lf 15436406918)) (node (lf 1695943) (lf 1130512368456482842) (lf 1695943) (lf 1695943)) (node (lf 2056437) (lf 828755799320117260) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 116556688949259) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 1117009263874195540) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1130507971483648042) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 6493992592248802672672) (lf 2056381) (lf 2056381))) (node (node (lf 14563942551) (lf 109961632350236) (lf 14563942551) (lf 14563942551)) (node (lf 105565935583390) (lf 8486529217773582450784) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 972868784883269670) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 119858310889516) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 134706147213320) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274597) (lf 891803990382395400) (lf 7047274597) (lf 7047274597)) (node (lf 3490135) (lf 1044949469739221060) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 85770362912779) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8412724209487914467392) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085524113) (lf 1130512368859136032) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 6272613642368306118676) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 1053962168901124186) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8634112170965712289876) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 1103490772168654896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 141303889002688) (lf 6272640672762163413028) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 8486529180390187106332) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744817) (lf 9150639028225121796196) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520133) (lf 936825693675814920) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 891813893100847152) (lf 3391797) (lf 3391797))) (node (node (lf 12953329823) (lf 9150638997438796218412) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877768) (lf 1103490769752735756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355080077512) (lf 972874282441244680) (lf 136355080077512) (lf 136355080077512)) (lf 3375461))) (node (node (node (lf 319495) (lf 954865381221548043) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 954873077937373256) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1103490771363348516) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 7305631311597431685142) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 1414197357364863018) (lf 15033172054) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 6241869909) (lf 118759604838488) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7969786163542802956324) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 134700106678280) (lf 13624729795) (lf 13624729795)) (node (lf 1099008067021611172) (lf 82467935666184) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375425) (lf 8781623053369664536624) (lf 3375425) (lf 3375425))) (node (node (lf 10699552938607316860963) (lf 8486403096093294919738) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 1071961172301299720) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3178861))) (node (node (node (lf 1663115) (lf 12886007872) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 9150593976835685220424) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070630109332) (lf 1130507971215212582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9187586568371679461560) (lf 7674737329858134196246) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182981046450943836164) (lf 7084324429206577840156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 8412724223781565628506) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 138001997414468) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195157) (lf 7305703377987562766374) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 8412670155297269645356) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 16845832200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 972865486348091400) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 936859785516154954) (lf 3195211) (lf 3195211))) (node (node (lf 827429) (lf 8412724206189379584058) (lf 827429) (lf 827429)) (node (lf 15839346828) (lf 1130512368188047382) (lf 15839346828) (lf 15839346828)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 864776894657298443) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 900825487046672448) (lf 7046750245) (lf 7046750245)) (node (lf 53331750412361) (lf 1130534358689366042) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 123154631229526) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987498056) (lf 1130512369530224682) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007277) (lf 7674593220167616217120) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 981870486714236956) (lf 14564139157) (lf 14564139157)) (node (lf 12819316894) (lf 8634112177562782056544) (lf 12819316894) (lf 12819316894)) (node (lf 15504023779) (lf 1130534362313244752) (lf 15504023779) (lf 15504023779)) (node (lf 3326241) (lf 7969930279830390702118) (lf 3326241) (lf 3326241))) (node (node (lf 1302683) (lf 8486511174787770613804) (lf 1302683) (lf 1302683)) (node (lf 48933166964745) (lf 1130488178260787212) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 1044926379994693640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 8560262136579375169606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 981879282806915083) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1008911878103760960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1103509462792863776) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 119856096591962) (lf 5435957257) (lf 5435957257)) (node (lf 20669825044) (lf 9150639019429028773972) (lf 20669825044) (lf 20669825044)) (node (lf 51133398212635) (lf 1130517867491098672) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 1026906485403975708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 1117018060370149476) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134568226422340206660) (lf 747678904554258440) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522869) (lf 1071957878195994672) (lf 3522869) (lf 3522869))) (node (node (lf 15100813469) (lf 1116987274044571692) (lf 15100813469) (lf 15100813469)) (node (lf 128107668971721) (lf 1103500665357533196) (lf 128107668971721) (lf 128107668971721)) (node (lf 59930565173291) (lf 12348588040) (lf 59930565173291) (lf 59930565173291)) (lf 3506533))) (node (node (node (lf 1630343) (lf 981886979388424203) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 8634031099575349706824) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1130517866685792292) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956300009) (lf 828752501456273430) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 15301640278) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241820701) (lf 138001460527166) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521691) (lf 8265006130714777223212) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 137999044263944) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 972859988789870600) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 8412670162993851039802) (lf 15235063971) (lf 15235063971)) (node (lf 15772246211) (lf 1130534358286712852) (lf 15772246211) (lf 15772246211)) (node (lf 9224444022773874507946) (lf 127550328700936) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3391859))) (node (node (node (lf 9887580933094851559428) (lf 13422878792) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 126457259802696) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587207) (lf 1130512369261789222) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007723) (lf 6272613645666841002010) (lf 1007723) (lf 1007723))) (node (node (lf 10537312389) (lf 7084387479601361141788) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 8634103167064992415834) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 134705744511044) (lf 15101272273) (lf 15101272273)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228684) (lf 9150539918246993887276) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007083520195) (lf 16844881928) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 101166075904008) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 1071971072872398928) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565637) (lf 125356808634426) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1103509462121775126) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 6125012663782550487052) (lf 131407411994831) (lf 131407411994831)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1035930177333149754) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 1130494776270176282) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877774) (lf 7453178237092054122508) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11611021453) (lf 1008922874092453972) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 136352864600136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 1130522264866586662) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 828753601236353050) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 7822284264148849655836) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 126458467762266) (lf 8523358271) (lf 8523358271)) (node (lf 17248821409) (lf 1103500669249847366) (lf 17248821409) (lf 17248821409)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1035922479141011500) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278150) (lf 134704133701640) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8781695141208057757862) (lf 972867685371379720) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 7969885257028256448574) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 9150539929242110165056) (lf 7046832165) (lf 7046832165)) (node (lf 12396644407632502259728) (lf 1130500274231050272) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 7674737324360576057356) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 704523) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 123159530176596) (lf 105564995944592) (lf 105564995944592)) (node (lf 136903762026697) (lf 1130531061228175402) (lf 136903762026697) (lf 136903762026697)) (node (lf 14093884496544902529086) (lf 936849888300892192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118759605059732) (lf 8265123215508996046876) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926222913568) (lf 1053965466563592288) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 693631310173929480) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 8634103141776224976940) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 1130494775330652172) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608659657) (lf 891806189405683720) (lf 128108608659657) (lf 128108608659657)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1053936880133685292) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 126456722931776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151123) (lf 1130496975964553252) (lf 5839151123) (lf 5839151123)) (node (lf 1040503) (lf 8560081965106489327636) (lf 1040503) (lf 1040503))) (node (node (lf 11879456909) (lf 15033524320) (lf 11879456909) (lf 11879456909)) (node (lf 170432221659174) (lf 1008926169741606998) (lf 170432221659174) (lf 170432221659174)) (node (lf 104576584816600607743361050) (lf 138001461477438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 136349911810076) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445602263833815416992) (lf 136355146301546) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307766132963) (lf 936830091722391560) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359035) (lf 972874282441408560) (lf 3359035) (lf 3359035))) (node (node (lf 15101075617) (lf 8412580091001303466042) (lf 15101075617) (lf 15101075617)) (node (lf 127557846040777) (lf 1130494775867523092) (lf 127557846040777) (lf 127557846040777)) (node (lf 58830516477995) (lf 130854232637448) (lf 58830516477995) (lf 58830516477995)) (lf 3539303))) (node (node (node (lf 106507) (lf 1053944576715079738) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 13422477384) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 1130534359360454692) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 8560081966206000955414) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 128652189614186) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 126452293746774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159933730974) (lf 1130517868430622782) (lf 123159933730974) (lf 123159933730974)) (node (lf 3162383) (lf 8560145024297365651492) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 9150449846254446313516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953868501719538221060) (lf 134701314785288) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 936833390257324040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 114361557975108) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 1053944574500323386) (lf 15235113123) (lf 15235113123)) (node (lf 15906513099) (lf 1130496975025029142) (lf 15906513099) (lf 15906513099)) (node (lf 1639370194860933164) (lf 936859778536783880) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 136351925076026) (lf 6912598055) (lf 6912598055)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7305649320498383061004) (lf 811091) (lf 811091))) (node (node (lf 11611119757) (lf 14227767307) (lf 11611119757) (lf 11611119757)) (node (lf 4228259887) (lf 1026937269984608340) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1103478677137915946) (lf 66526963769431) (lf 66526963769431)) (node (lf 208915397443676) (lf 891797393312874522) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12416376981) (lf 105563585773596) (lf 12416376981) (lf 12416376981)) (node (lf 8523341871) (lf 1053962168028708954) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214162190496) (lf 1130534361642156102) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473693) (lf 8560145025396877279270) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 94566456410156) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 138003205521416) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 101166210138120) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 1044943972181000260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 1597603) (lf 1597603)) (node (lf 1333122666856742920) (lf 105561572687936) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15101206729) (lf 134700912377888) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 9329164374) (lf 1187857) (lf 1187857)) (node (lf 12886352016) (lf 125358553464916) (lf 12886352016) (lf 12886352016)) (node (lf 15101272265) (lf 1103486374122078256) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 891800691847757856) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 8412724189696705167388) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389089) (lf 126459138850916) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 792710503452475400) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 972878685991010346) (lf 3522861) (lf 3522861))) (node (node (lf 10805829789) (lf 126455380754476) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852041) (lf 1130500272888872972) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093924) (lf 96761587040264) (lf 136355080093924) (lf 136355080093924)) (lf 3490145))) (node (node (node (lf 1105927) (lf 94567329153068) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 136352327729216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916739) (lf 101166076616740) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7674737328758622568468) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1053967666459263076) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 1117012562409111638) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 134704134553680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 792723698934480932) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 8412553061706957799468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570601027) (lf 16442679304) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 747680004065902600) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 7969930285327948841008) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 9150449853951027707962) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 138001058529300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176132714901618730) (lf 936853181466918920) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457387))) (node (node (node (lf 1155211) (lf 981890277923356683) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 981894678385999944) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 134702523793446) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445854497302812360920) (lf 936831191234412566) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1946329107) (lf 1106046) (lf 1946329107) (lf 1946329107)) (node (lf 12953559227) (lf 16643981398) (lf 12953559227) (lf 12953559227)) (node (lf 14631420062) (lf 1130531062570352702) (lf 14631420062) (lf 14631420062)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 954857684774584364) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 134701985955848) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 87965493886984) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 972886383511928902) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 8634058113476532584506) (lf 6778298403) (lf 6778298403)) (node (lf 15839396042) (lf 1130507970141470742) (lf 15839396042) (lf 15839396042)) (node (lf 1941733) (lf 1071971067906097160) (lf 1941733) (lf 1941733)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 105562176487435) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 900825484362317888) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 1130514567479771162) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 7305676342096147333132) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 119855827861590) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 116556688965716) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 134701583466538) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105589) (lf 6494001599448057430048) (lf 2105589) (lf 2105589))) (node (node (lf 14564139159) (lf 954848888681562140) (lf 14564139159) (lf 14564139159)) (node (lf 12886466746) (lf 125359358771296) (lf 12886466746) (lf 12886466746)) (node (lf 6778806339) (lf 1103500669920936016) (lf 6778806339) (lf 6778806339)) (node (lf 3211553) (lf 7674737338654227218470) (lf 3211553) (lf 3211553))) (node (node (lf 1319071) (lf 9150566939844758159404) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 138004682096648) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 909818389160312840) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 1044953867785797700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 837764092583575563) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 8486511185782886891584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322158224) (lf 1130514567882424352) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007253) (lf 7010483405318030360596) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 14630469643) (lf 5435957261) (lf 5435957261)) (node (lf 102266595197074) (lf 126458065109076) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 1130512369932877872) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 8634103132980131954716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 1053967665586847844) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971941) (lf 972854491231649800) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424565) (lf 936849889374634032) (lf 3424565) (lf 3424565))) (node (node (lf 15100813471) (lf 1053936879261270060) (lf 15100813471) (lf 15100813471)) (node (lf 119311039013063) (lf 1130512367516958732) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 1044931877552914440) (lf 1925227) (lf 1925227)) (lf 3391845))) (node (node (node (lf 581639) (lf 102263641784378) (lf 581639) (lf 581639)) (node (lf 59926672416811) (lf 8265096218100487585864) (lf 59926672416811) (lf 59926672416811)) (node (lf 981901281160872082) (lf 1130512369127571492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161192) (lf 6125057705276382412822) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5570207763) (lf 1053968765970890854) (lf 5570207763) (lf 5570207763)) (node (lf 1414197357364863002) (lf 1117015860944044118) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 6241869853) (lf 134705745166440) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 837764097147093036) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 134700240912392) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 891795194289242120) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 104465953226814) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 8633977048683239768122) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 1130517865612050452) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234498218) (lf 108856349327368) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3285391))) (node (node (node (lf 1155085) (lf 12885426187) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8486529204579442917448) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 134701315031078) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854496202495295672) (lf 7969885235038023893014) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537312403) (lf 8412490002516081475612) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 8634085152666482901082) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098144) (lf 134704133701700) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227925) (lf 7969786164642314584102) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 8486457131592242069548) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 134702925594632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 747687700647411720) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 972888582535184458) (lf 3244363) (lf 3244363))) (node (node (lf 6778363941) (lf 8634085135074296856634) (lf 6778363941) (lf 6778363941)) (node (lf 15839395980) (lf 1130514567211335702) (lf 15839395980) (lf 15839395980)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 954848891969896476) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 954868679890862144) (lf 3288653833) (lf 3288653833)) (node (lf 53331750363153) (lf 1130493677161185312) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 891813890684928012) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 125353654517846) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150566961834990714964) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987481672) (lf 1103492970789290026) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2007229) (lf 8560036935707285307424) (lf 2007229) (lf 2007229))) (node (node (lf 14564139169) (lf 1026906483659030556) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1103509466550960216) (lf 15772459235) (lf 15772459235)) (node (lf 3359011) (lf 8560262118987189125158) (lf 3359011) (lf 3359011))) (node (node (lf 12819095703) (lf 8634085127377715462188) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 1130491476795719692) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 1071947978161569800) (lf 8121032805) (lf 8121032805)) (node (lf 3440987) (lf 8781623065464292442182) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8486529200181396406336) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 1130534359092019232) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 7969741118750436147220) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1026943869671735392) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 1053958869493825620) (lf 20669825044) (lf 20669825044)) (node (lf 50033349713947) (lf 1103500667773452336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 7969741127546529169444) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197630113) (lf 128658296356966) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134568226422340206628) (lf 792714901499052040) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359031) (lf 7969849220534656024624) (lf 3359031) (lf 3359031))) (node (node (lf 106113677893777) (lf 7379562422871689527354) (lf 106113677893777) (lf 106113677893777)) (node (lf 118761216090310) (lf 1130534357749841932) (lf 118761216090310) (lf 118761216090310)) (node (lf 59930564976683) (lf 108863999754248) (lf 59930564976683) (lf 59930564976683)) (lf 3539301))) (node (node (node (lf 4899020805) (lf 981886982677020730) (lf 4899020805) (lf 4899020805)) (node (lf 26941055082509) (lf 116561655005256) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 1103500666968145956) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956299993) (lf 6494001593950499291158) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 1117018059967332438) (lf 105015911276715) (lf 105015911276715)) (node (lf 12839366271999406669852) (lf 1103490773108179006) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3244301) (lf 936849888569327652) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064261315) (lf 134700912082952) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 56631493189671) (lf 720660604922314760) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 972881985465417790) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 8634031091878768312378) (lf 11476983971) (lf 11476983971)) (node (lf 15772377291) (lf 1130488178931875862) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 936857579513495560) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 9887652990688889487364) (lf 13422911560) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 1035937873914544200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 14295474325) (lf 8412553052910864777244) (lf 14295474325) (lf 14295474325)) (node (lf 4362592315) (lf 125358956118106) (lf 4362592315) (lf 4362592315)) (node (lf 17248821465) (lf 138004682096708) (lf 17248821465) (lf 17248821465)) (node (lf 3227927) (lf 101166210383910) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 954857687458938924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486189767) (lf 134703462531080) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 855774093314916360) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 1071975470918910040) (lf 3244369) (lf 3244369))) (node (node (lf 94569074278532) (lf 9150611983537613340730) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (node (lf 16040935654) (lf 6272586616372495335436) (lf 16040935654) (lf 16040935654)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 128655343566906) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448519) (lf 1130496975293464602) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 6272613637970259607564) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 1053958870097805396) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 13422805064) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603593) (lf 1103509463195516966) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 6494019610548032061466) (lf 1007725) (lf 1007725))) (node (node (lf 10256777031044682629126) (lf 8265006121918684200988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341807) (lf 1035947769519194202) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441489) (lf 1130522267014070342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277083) (lf 1044936279760633894) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1053936877918928940) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 114357464334344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 1044925280483049480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7969930293024530235454) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 1053928084040663068) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 954868682575216704) (lf 7046733833) (lf 7046733833)) (node (lf 14027448521) (lf 134702523744288) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 7969885229540465754124) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 1138774) (lf 1695879) (lf 1695879)) (node (lf 12886352044) (lf 9150593983432754987092) (lf 12886352044) (lf 12886352044)) (node (lf 14564368585) (lf 1103512761998884906) (lf 14564368585) (lf 14564368585)) (node (lf 1720444884832141374) (lf 972878685319921696) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118759605141654) (lf 8412697168098940895260) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 720652908340805640) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 855785095679164458) (lf 3244331) (lf 3244331))) (node (node (lf 10625612834976808796176) (lf 125355869110316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 1103475376589717516) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 936842186350477320) (lf 136904835915977) (lf 136904835915977)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 1035933475868033088) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107586579) (lf 1103478676735262756) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 936849887495585812) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 170432221659158) (lf 1026940568519524438) (lf 170432221659158) (lf 170432221659158)) (node (lf 12765696388194831515674) (lf 16443179076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7969759141945038684196) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 10470015004) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 15704506474) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 972858889278226440) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803))) (node (node (lf 8265006124671624773776) (lf 8486367067296275890234) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 1103478675661520916) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 104458168549384) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083))) (node (node (node (lf 221195) (lf 12482723851) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 1117002666804428872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 1130496976098770982) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 855785094336987158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 15704342614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034171550) (lf 1103500668712976446) (lf 15034171550) (lf 15034171550)) (node (lf 3211535) (lf 7674737337554715590692) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875768844) (lf 900814489246040108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940559313576148996) (lf 137999849668616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 738678302235164680) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211591) (lf 118759604551748) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 12482953274) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027415693) (lf 1103478675795738646) (lf 14027415693) (lf 14027415693)) (node (lf 15906726117) (lf 972888576092618760) (lf 15906726117) (lf 15906726117)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208507526) (lf 12483280954) (lf 11208507526) (lf 11208507526)) (node (lf 1695947) (lf 1130507970409906202) (lf 1695947) (lf 1695947)) (node (lf 1666398940256026706) (lf 7969732107153134878732) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 6346382602072256233604) (lf 14228217940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1053958868151484500) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1130500274902138922) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 7969885237237047148570) (lf 2105595) (lf 2105595))) (node (node (lf 14563860629) (lf 864776898818342940) (lf 14563860629) (lf 14563860629)) (node (lf 8523341855) (lf 136354072559706) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 1130517869235929162) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 891803990382641190) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 8412697176895033917484) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 134705744510984) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 855775192826560520) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 1044946171204288580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122667527831560) (lf 119859653066816) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14027399313) (lf 137999447261216) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056518695862450) (lf 6272586620770541846548) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 1026940571136852058) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 9150611997831264501844) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130507971886301232) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 1044923081460056096) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 123155772080156) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197744825) (lf 1035953267077333092) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930430972003) (lf 76970377445384) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309873) (lf 1044936280029069354) (lf 3309873) (lf 3309873))) (node (node (lf 106113677910173) (lf 1035922480751755308) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 134702523580428) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 891809487940616200) (lf 128108541542600) (lf 128108541542600)) (lf 3514795))) (node (node (node (lf 73735) (lf 864793387331960843) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 12885934144) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130507971080994852) (lf 14295916691) (lf 14295916691)) (node (lf 16645021926) (lf 5903651740395191353366) (lf 16645021926) (lf 16645021926))) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 119855223881814) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 138002669437008) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 8633913990591875072044) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644342851) (lf 134699569741832) (lf 6644342851) (lf 6644342851)) (node (lf 1099005867797004452) (lf 792716001010696200) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 864793391492759610) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094792527882) (lf 1130507970007253012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245323) (lf 972881979022753800) (lf 131407546245323) (lf 131407546245323)) (lf 3506539))) (node (node (node (lf 1269899) (lf 1008911876090232843) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 8634085142770878251080) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200349672429617172) (lf 101166210834470) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445854497302812360888) (lf 972859988790247446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5704425491) (lf 1032203) (lf 5704425491) (lf 5704425491)) (node (lf 12685107373) (lf 1032278) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 8043735273822407524396) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687883331) (lf 138000520839176) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 891800691847462920) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 1044943977549987910) (lf 3457353) (lf 3457353))) (node (node (lf 368677) (lf 119859250413626) (lf 368677) (lf 368677)) (node (lf 13960298636) (lf 137998776172566) (lf 13960298636) (lf 13960298636)) (node (lf 15906676909) (lf 1044953867785797640) (lf 15906676909) (lf 15906676909)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 1105931) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 8265042170506912530496) (lf 3288653861) (lf 3288653861)) (node (lf 1958095) (lf 1130517866014703642) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 7969759128750899150860) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 119856096297046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8412697198885266473044) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 138000118349866) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 12416458901) (lf 8412670146501176623132) (lf 12416458901) (lf 12416458901)) (node (lf 105565935583390) (lf 9150612004428334268512) (lf 105565935583390) (lf 105565935583390)) (node (lf 6778806307) (lf 1103509466014089296) (lf 6778806307) (lf 6778806307)) (node (lf 3244321) (lf 7969885243834116915238) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 981879285223211052) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1130485979237498892) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 936839987327189000) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 7969930297422576746566) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 864785690750451723) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8634085138372831739968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1130517866417356832) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 14630871130) (lf 2214731785) (lf 2214731785)) (node (lf 2523172) (lf 1035944470984310868) (lf 2523172) (lf 2523172)) (node (lf 51133398278219) (lf 1130514568956166192) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 136354743648356) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 675621309442588680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 972878686393663536) (lf 3473717) (lf 3473717))) (node (node (lf 10805813393) (lf 136350985551916) (lf 10805813393) (lf 10805813393)) (node (lf 128107132035271) (lf 1130514566540247052) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030211084363) (lf 1071953475719790600) (lf 61030211084363) (lf 61030211084363)) (lf 3424613))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 8412670170690432434248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1103492970386636836) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 6272631657866327261206) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 123153758814294) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 134706147819630) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8781442902787499622436) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 137998775795720) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 909809593067159560) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 891817192172601406) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 15772278987) (lf 1103509461987557396) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 114354578554888) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 12886040640) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 125357748158536) (lf 103915728511117) (lf 103915728511117)) (node (lf 134154714497172) (lf 137999849914406) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056315) (lf 8560181045397803286550) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 8633850931400998748188) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 123159932829786) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323032608) (lf 134704670638148) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 8634031084182186917932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 138001460477960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 765702099425329160) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 972891881070067792) (lf 3342667) (lf 3342667))) (node (node (lf 6778298373) (lf 123157785346106) (lf 6778298373) (lf 6778298373)) (node (lf 1695823) (lf 1103496267982045206) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 5682272791614206427148) (lf 61030076833839) (lf 61030076833839)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 954848892238331932) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 8265096213702441074752) (lf 7046832167) (lf 7046832167)) (node (lf 12396644407632502259728) (lf 1130494776672829472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 128649974693899) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 981901275455766612) (lf 4362477613) (lf 4362477613)) (node (lf 123709622493385) (lf 1130514568553513002) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941693) (lf 828755800662294560) (lf 1941693) (lf 1941693))) (node (node (lf 101165808402580) (lf 10469687324) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738356162593) (lf 1035951068054077536) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1103512765085892696) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 8781623047872106397734) (lf 3408169) (lf 3408169))) (node (node (lf 1302679) (lf 123156845821996) (lf 1302679) (lf 1302679)) (node (lf 48933703852101) (lf 1103472078054785036) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 792726996127137800) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 8781623067663315697738) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 1035922481624170540) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 125357211287616) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933395) (lf 1103473179177041956) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 8560036929110215540756) (lf 991351) (lf 991351))) (node (node (lf 5436088337) (lf 1053965467436007520) (lf 5436088337) (lf 5436088337)) (node (lf 4228177943) (lf 136353669906516) (lf 4228177943) (lf 4228177943)) (node (lf 12765696388745191374922) (lf 1103509463866605616) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 1035913684658733084) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 1053968765098475622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134550210374361710628) (lf 101165002031112) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 8560145030894435418160) (lf 3408183) (lf 3408183))) (node (node (lf 123705863938193) (lf 7822284280641524072506) (lf 123705863938193) (lf 123705863938193)) (node (lf 127557309112518) (lf 1130485979774369812) (lf 127557309112518) (lf 127557309112518)) (node (lf 61030076801099) (lf 114361557975048) (lf 61030076801099) (lf 61030076801099)) (lf 3359079))) (node (node (node (lf 4899086345) (lf 1026922976333217803) (lf 4899086345) (lf 4899086345)) (node (lf 59926672416781) (lf 9150539933640156676168) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 1103509463061299236) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956299961) (lf 828753600967917590) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 126453166358630) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 125352782102614) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101288655) (lf 1130512370872401982) (lf 15101288655) (lf 15101288655)) (node (lf 3260685) (lf 1044936279626416164) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 137999446966280) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 765696601867108360) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 1044939579503476798) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 1130491477466808342) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742821) (lf 972886377069330440) (lf 7315742821) (lf 7315742821)) (lf 3473779))) (node (node (node (lf 95117487743109) (lf 116557292945492) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788998) (lf 1103496269055787046) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 6272631660065350516762) (lf 1007675) (lf 1007675))) (node (node (lf 14295408773) (lf 8633913981795782049820) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244527) (lf 9150612001129799385178) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272225) (lf 1130514570432561222) (lf 15101272225) (lf 15101272225)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413179532) (lf 981879282807259180) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 927851487757353094) (lf 108859906113544) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805189808295) (lf 90164517175304) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 891817184522174526) (lf 3342673) (lf 3342673))) (node (node (lf 125355869642914) (lf 1026922978078392378) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 1103469879971020826) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 6493947545257412608012) (lf 131407344877774) (lf 131407344877774)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9150639005135377612858) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 1130500273828397082) (lf 1712335) (lf 1712335)) (node (lf 974947) (lf 7010483400919983849484) (lf 974947) (lf 974947))) (node (node (lf 10537246853) (lf 1053958870366240852) (lf 10537246853) (lf 10537246853)) (node (lf 3288719403) (lf 981901273039814740) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103512761730449446) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 828755800259641370) (lf 1007709) (lf 1007709))) (node (node (lf 86871553228934) (lf 8412580074508629049372) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341791) (lf 128657491050586) (lf 4228341791) (lf 4228341791)) (node (lf 123709622460577) (lf 1103509465343000646) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 1071957877524906022) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 11543429164) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 138002668584968) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 765703198936973320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 936857579513495620) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 1008911876090413120) (lf 7046832137) (lf 7046832137)) (node (lf 15101206735) (lf 138001058627616) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 8560181039900245147660) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 136348502523990) (lf 1695903) (lf 1695903)) (node (lf 11879678096) (lf 8486529211176512684116) (lf 11879678096) (lf 11879678096)) (node (lf 16711885013) (lf 1130534359763107882) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884832075838) (lf 1044936279357980704) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 118759605141652) (lf 119857237147676) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115691421873) (lf 15033417824) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 738667307118723080) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 909828291207708714) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652048) (lf 9150611975841031946284) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259970569) (lf 1130496974353940492) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 101166881308680) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204810) (lf 128655746220096) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102157552558725185994768402) (lf 792723702625468452) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974951) (lf 891794094777991188) (lf 974951) (lf 974951))) (node (node (lf 11879587985) (lf 123153758814219) (lf 11879587985) (lf 11879587985)) (node (lf 170432221462550) (lf 1053962166686400598) (lf 170432221462550) (lf 170432221462550)) (node (lf 14698569931) (lf 134703463465030) (lf 14698569931) (lf 14698569931)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 7084387488397454164012) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1117021358905032810) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 1044916484389896200) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 7969885249331675054128) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 8633941019886220738618) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1130500273425743892) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 891817184522125320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851))) (node (node (node (lf 352267) (lf 12483387450) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 8634058121173113978952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429731908) (lf 1103478676869480486) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141303956054201) (lf 909828289865531414) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 1117021358502264918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123159933730974) (lf 1130522266477199422) (lf 123159933730974) (lf 123159933730974)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 8633977040986658373676) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 134701583253512) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 747685501624123400) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227975) (lf 127555697705028) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 102263037804602) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 1130500273559961622) (lf 15906463885) (lf 15906463885)) (node (lf 1941739) (lf 972891874627551240) (lf 1941739) (lf 1941739)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 1116994970625966138) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 137999044608026) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 828753600296828940) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 14227783764) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 138001058709546) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 6125057710773940551712) (lf 2056429) (lf 2056429))) (node (node (lf 12416458903) (lf 8043681221830785957916) (lf 12416458903) (lf 12416458903)) (node (lf 106115691405471) (lf 14630764634) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 1103500669518282826) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 936839987327434790) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 8634058105779951190060) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 138004279394312) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 91264028819464) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 972891874627551300) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 1116978478555529244) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 981890280339488832) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 1103490771094913056) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 7010456383720266088468) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 1053962166686400523) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1026937271729553492) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 134701986119728) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 7674737335355692335136) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 128658162139236) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264549) (lf 891789696731021320) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375413) (lf 855785096081817648) (lf 3375413) (lf 3375413))) (node (node (lf 123705863954589) (lf 128654404042796) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 1130507969470382092) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093896) (lf 936845484885409800) (lf 136355080093896) (lf 136355080093896)) (lf 3539297))) (node (node (node (lf 188423) (lf 900822184887795723) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1116998269160849472) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 134701180813348) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 828747003898052630) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1026943867054456918) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 134704671424600) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 7674638258362913259556) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 137998104625160) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 101165136265224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 8560262124484747264048) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 8043681238323460374586) (lf 6644097059) (lf 6644097059)) (node (lf 12175328519692063694858) (lf 1130512368053829652) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411765419) (lf 1044939574134423560) (lf 131407411765419) (lf 131407411765419)) (lf 3539307))) (node (node (node (lf 1400971) (lf 1035933476740448320) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154915848402) (lf 138001058676774) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812229816) (lf 1044917583901917206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5704491029) (lf 1138814) (lf 5704491029) (lf 5704491029)) (node (lf 12685107357) (lf 136347898544214) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 134703462531140) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 7010555472807673069606) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 8265096202707324796972) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687948871) (lf 16443179016) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 936836688792256520) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 1071965575314260038) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 981886981804605498) (lf 6778363941) (lf 6778363941)) (node (lf 129756332376204) (lf 1103490770423824406) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941677) (lf 6272559594774731063308) (lf 1941677) (lf 1941677)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 136348502523915) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 109964048269376) (lf 2617548809) (lf 2617548809)) (node (lf 1712209) (lf 1103509462390210586) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 123154362794070) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8634058127770183745620) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438565960) (lf 1103490771766001706) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105533) (lf 7305658338692754096160) (lf 2105533) (lf 2105533))) (node (node (lf 14563942549) (lf 116558702215196) (lf 14563942549) (lf 14563942549)) (node (lf 12886466718) (lf 1026943868799320160) (lf 12886466718) (lf 12886466718)) (node (lf 7181492323) (lf 1103512764549021776) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 8560181054193896308774) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 1103466580496564236) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274569) (lf 972868784883023880) (lf 7047274569) (lf 7047274569)) (node (lf 3359067) (lf 8560226107782356140102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 94563771711499) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 123158187999296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1103500666699710496) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 119855223881739) (lf 3288473609) (lf 3288473609)) (node (lf 2523156) (lf 128657088397396) (lf 2523156) (lf 2523156)) (node (lf 51133398278171) (lf 1103496269726875696) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 7010510435711887654948) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 9150611967044938924060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 15301853284) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162274341) (lf 720657306387382280) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 1044936280431722544) (lf 3506485) (lf 3506485))) (node (node (lf 12953329821) (lf 11543756844) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906183) (lf 1130517865075179532) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030211084331) (lf 104465953177608) (lf 61030211084331) (lf 61030211084331)) (lf 3457381))) (node (node (node (lf 1368199) (lf 981886982408585274) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 8486457146985404858440) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369429) (lf 1130514568150859812) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 6493992586751244533782) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 1414197357163397146) (lf 1053967664244621398) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6510321693) (lf 134702925643838) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 101166076166180) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 864785692227010604) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 134700509380616) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 936831191234035720) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 909831590682116158) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 900822188511789114) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1130531059751780372) (lf 14698504387) (lf 14698504387)) (node (lf 9224435015574619766954) (lf 118753161936904) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3359091))) (node (node (node (lf 80999653353768227677749252) (lf 1053952273296474184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 9150611991234194735176) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154915848340) (lf 1103490771497566246) (lf 134154915848340) (lf 134154915848340)) (node (lf 1040507) (lf 6125039693076896153626) (lf 1040507) (lf 1040507))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 9150593986731289870426) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12986944727638820388896) (lf 138003205521476) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162391) (lf 8781442903887011250214) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413228692) (lf 116559775957036) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 113812943986883) (lf 16442228744) (lf 113812943986883) (lf 113812943986883)) (node (lf 127008828350631) (lf 792723697592205320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 1044949475108126800) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 1008908579568877626) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1103500666028621846) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 6051225687487578062860) (lf 69826438324303) (lf 69826438324303)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 85770967367708) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 8412670166292385923136) (lf 7046750217) (lf 7046750217)) (node (lf 1513254010252492816) (lf 1130496975696117792) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023603) (lf 972878683977744396) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 128652189450326) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8412724220483030745172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 1130517867088445482) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058959936815292) (lf 7305703374689027883040) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 118757994446996) (lf 1116978477548617756) (lf 118757994446996) (lf 118757994446996)) (node (lf 175926223028272) (lf 128657893703776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1103512766159634536) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 8781695105466144456742) (lf 3457321) (lf 3457321))) (node (node (lf 1564831) (lf 9150593961442522431532) (lf 1564831) (lf 1564831)) (node (lf 57729796874309) (lf 1130493675819008012) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 855777391849848840) (lf 8121032777) (lf 8121032777)) (node (lf 3539291) (lf 8560262142076933308496) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 1053936877918584839) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1026926276613275712) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 1130494776941264932) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 8781397857995132813332) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 7986470935) (lf 14228111444) (lf 7986470935) (lf 7986470935)) (node (lf 12765696388745191374874) (lf 1103512762401538096) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 128653330300956) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 136354877866086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134568224772871192612) (lf 81368424022024) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424567) (lf 891809487940780080) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454621) (lf 8043645209526441345082) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557845983430) (lf 1103466581033435156) (lf 127557845983430) (lf 127557845983430)) (node (lf 61030076801067) (lf 118759604551688) (lf 61030076801067) (lf 61030076801067)) (lf 3408231))) (node (node (node (lf 9740205138888510980100) (lf 1035930178205564986) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 1026930672914841672) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076869) (lf 1044925281758674980) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456473) (lf 828755799991205910) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 15704342539) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 1053968763756265558) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101288607) (lf 1130514569895690302) (lf 15101288607) (lf 15101288607)) (node (lf 3293453) (lf 1071957877390688292) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521685) (lf 8633941012189639344172) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 134701180551176) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 84666958954504) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 1071961177267748926) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 954865384040333370) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 1130493676490096662) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 1044943972181000200) (lf 7315742765) (lf 7315742765)) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 116557561380948) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 9150639012831959007304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713788950) (lf 1130517866820010022) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056427) (lf 6493992588950267789338) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1026940570264436826) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821457) (lf 1103496271203270726) (lf 17248821457) (lf 17248821457)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1008900880974135340) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 138001997414408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 891802890870751240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277139) (lf 972881979022803006) (lf 3277139) (lf 3277139))) (node (node (lf 1026915284114751620) (lf 8634112156672061128762) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1130491477735243802) (lf 7449731147) (lf 7449731147)) (node (lf 16040935630) (lf 828747003226963980) (lf 16040935630) (lf 16040935630)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p31021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe434886810d1a218450382c9181643a419f48618d8a19fc34182bd1fae190c43088630d02330c87d89db01f603d44e9814f0e72300c3ac87f116b243fc8298225180143ee341867f090e278a661c6550e631f9c3fd873113a703a415b46c58d8a41cc87d8c0d0d021a0c33f8863020644140cc814d0c22188c4e98ce708e2276c66189f30372047a661c67f0d06120c4f149d38d02330c270867f0d0612b425582cb140e274c2cf9102a20b03640cc904ca20719fc3418fd70592281c880d0ff100b20143f250ff8c6e194a87ec18d036e053281ec8090e871fec3cc46c58d8a19d481c88090ff61d1487346c58cea19fc3a18b470c7a1b123a1c67f0e86292434182c9198643ac60547438cfe2d1433a82d30e8e1fac39f8743100e1cbc81e900d042a0ad23f4c7eb0fd11bae3758094a1f730341028bea97d32fa41028c0aa1f31e443d6880c8f071fec3c150f787c2337a87ac24b192143c618d90f106063f5a879c67f0d06271c878c67f05f60c24524503da1ce0c7c81e87428d4b190435250ef99be0ffc67650ed80da19fc3418246a1d7065c18c50e9831a03640a84fcf9f9e1a2a102c1950409439e18482d2a0f7030483d50e58cfe10242ff4805900e201482346f18de21fd436750e385a61d0c40387e50ca5438660285c11825437e21c8fc4a1bb102405450dba1a20c6286cc221187d435e33f85fea1ab074c0fd505d8136027c82e50d38cfe434605385fea19f05fc60f8181030630141028be28e431fcc39050cd8d0219fc64e90031931432e10a821b16c1432638a90c78fc61b42862c6810cfe2e048018b7ea18713b427050c18b8231ea85fc6810cfe0ffc2008c7b200631e285ec0bf012942ee15a81df05a542e64038742a16f1a0433f900317660f9468050b5856a42ce8228652a1631cc415a50af98f6157467e50ad8fea1b627e2c60d0d163f143eb46cb8d961a92855d0a71a0142a6023808ca14f104484b50a58302055c04a807921471b8c3f986d6a1430ffc2008cfc8d871dac04a86c30dd9427e3738094a13b02541b986e721371f8c3b3509980a2014c63c50978d0213aa84ac0270495424e340867f07fe100465a9003196508160368204a123064418c508f817e0fec14f46bf8d7e0fec5c3508d80e2422e20180a8a113067c18c50878fc61bea842c67f149a291c2f98a428e5b1bec3f186e68d7f0a3483f829f812a1bac14f86bf0e59420e2e08bf2a10301940338c04a0ff02fc05b8b86a0fb011c0fd507b80d605c482e46f78fe61bda83cc05704191c163e98704a0ef1a0c33f81db049533ee0e5806707ca33ec68880430692003283ac68306520c4a839c19f20cd41c63fa8700a0df0a140ea824aa0db103427547638fe61d8a835c1910d060cbc18a506980da05325eccbd902ae01ac5dd50678d060c62832c1972099418e3fa86f0a0c301bc123505f90121f1e3fd87c6840b1a0c340905e83fb07f400a8204a0bf037c0a84bd982a605540ab8bd917764176022808ca0b7342c8018d10a0b31a0c0518318a0af414c631505580ae414e0e9820ca0a33edc328504f802e00ac0fd46a38c7e1a8c365c8050d961fde3fb868aa09b1a0c340902b80da05427dcc41109d51d0631b8fb888df18cc23746c98d921d02362c2d30e861d1436586c50e5e1f9439e82b50ca6086416141dfa0561d0a0eec1dd03be18b280bc2f3202d412e31784a30b4a19aa824c08107e5411e31b902ca04b40943a150458fce410e3fd87308d8f1fa43638755063d410614d831e8d6b1ad43bb841ea0631a2c27a90310ff140fe0ec802ca07b1b2c3a8503b8f0a11a281cc6430d4940de19082c50ea240d6403873aa06713c43c190318ff61e9a817c0fb02ed40b633b86a4a057201c3974ff1856e1cce3458ff10e6540a610482c28fb71f6c30647858fd61e12813c79d0f5a1d2a3cbc8070f2d409640387e4a04706fc28550218d8e1cfc162501f8c1a1e6c3f587da8f17201c3c5501d8d060b8c17282af0489406e3f58732a03302040de8178a02f06ec80ac08102f1404e2f583eaa02313c43f487eb0f51403e318846ea01b190c18182c2a01710dc23341d783ae07548005009a002401e03781d5048940162088fe6a00701c4205835107c119ce355867285cf1a0c17682e6a0031a0c1734fff813602742714ffd833a138a7fdc2f10d3d3fe602c837c8dfb1f4c37e45698ad215c43164ff7833a041a7fac0a1014a00b27f9c5410f6b1a2c3da8ff18fd61ff20ecc1d703b218b27f7c05908160df27f6c40d07c13fae02c866b0c960e127f4c41501513f9e0c984e29fcb1ab43394fe38c9619c2210c3f708413f8604c80a303893f7e25486729fbb18bc3394fdb8a023f6620384329faf19fc3418a089fab031c19b82aa8a13142434f44e589fe1a7a270c4e5014e13827e9c1930a023f4620384e69f9f1ff4363873305693f3617a869e9f970bcc34f4fc9897a3f1e34587971f8b201c3fb4fc38ca614ec7e0c7e70f671fec3d94fbf8c4618547dec5ef0d3d3eee26784be885310a421880a89f73194c3518fb78fca3ed640388049f673ecc551848715a13ece2458491151d3ec62cf84950cad3ebe31e86549f5b112c226802c9f5719f417d82d09f53076c1094fa7899e3e9633d843f097928567d2848b091a28527d2ca13092a289a7d1c2090451) (ReplayFast.packedGroup 6 0x44748399111225244c4840817f21e244cc2db85c10b7e279c04a86e70fc61d9c63a821321e931d64f380a7013e0134340867f0be6064c619900307c230c41a28373071e30b24f3c19318e9084e16786830d0227bc88e819913c64444840817f009a19d404a86e50dce1fd43f187010ece44e40c7821301aa04cc26982bf087e279a89cd1110d221a3c3419053183609f412789528427278c1098bf2857f0afc7e251338326307a87bc9e3222232440cc9081014e027c02686810cfe00d40e5800d046a0d142e090f6a23b1a3434881a113c619fc839834122221a0c88e829d149a272452382310612324288ec9e32222029c33f85ff20e644a4346869103420d040cc817f009a44cc840867f0d060a7c52689c9148e17dc88e8ceca2670c744f18221226542868508d0b07fa344289bc19d17d544d63718094a267414c6265129a2520a2c6485121a2420a5c14c8c70a243322414a8cec97b717041e749e393c606745f0820913c606745f0821b17ce434c0cc8bdb033e2fac10b8bdf221e2f8c167912100ca0a540c98bdd016a05fc026913317f61a0431086190cfe1a0c11c89ff0e4616243fa90030dca2fcc1ff8094a26706744f18be104362f9c869819917b6067c5f5821717be443c5f182cf0d06280434086210c3219fc5fd85890b82400c5f95121813e19fc34181c7039a092c5f14c758d0219fc1ff84012241278e4f18c752263064c0cf8c288fb31fec3ec860c98eb0af463a512b849a08ca87ac19317fd42fe1d9843298eb278c0c98c1c987f1a0434182fb060627ba5e1c6810d0628bc18489be93c741cc0cc8c75016a01344f18c0318e243d45d1913102a605545e1905d225630fc0cc8c0318e23194148824d00ca05fc0268c6921a6322485f829ea2574464137912aa26343d45d18199180602d40bf809f0cfe1a0c66c82cf18ca092c88c81d52257436463450f58332300c0328c75016a05fc04f867f0d06055c0d28cd90e2e0b3c3e98c650dba091c126803100ed30fe032817f014e19fc88c8be918ca30fc14882cf039633640aa8bc320ba093411985ff0e4632243fa90bf2229336606a8065225e04ca4f1c1a1033202d40bf80a701460134348868d057a303487a806501aa33640a98179225606941a087150e2e44643f187d319221ae436886fb0dd20a3c082809513c6017c006838706d20d141be8cdc93c7026c01a89e31899336615e90f50206339c66c4c7582061a0c18d831318ea0af48958ce721ea336666c8031006a2ebc6268be904361e8a66cc199181a035403280b5014e027c02686810cfe017c36687f30d6600341a283e119be0d2466c50f5813e19fc34181c7039a43d2673c68119cd44ae3418313057a02d40bf868102a644c40d387150fc61b448958ce789c244cc67184f919ce0e9466c513387423362898c681218544ae34881a1033205e43418313020602d4026805f006a086c89587a2a25f1a0438087f50e26320e86181a698eb0c6c3418313016a06840cc817f009a1a446018c7100ca035417d830318de31d40a98177026603ec08c87030e02277c64187e30fea1bec38981050906069a63ac199180606843468683120205540d18bc313ee0464641850b085631d41d289d6a25b329c8878c62a257302c0cf82bd189944a614882871959449e2bd8602a247013401b83a700bd415e14c8ca6a0a7028c8294d098146415a5f6c57b2246314c1128d088427029c051809f009a1a0433f900307c22fc4015834504262fb42a9838f06e544962a9820ea247029c33f856f0c054486619900318611e8e65682bd17cd1c9e3d18726a23b447460c510f83aa443a88fc777084544761678ca68ebf1f8c3af511b83aa0a023b5c74f0ed54466035867f0d0609ac12350a3a146025288bc04704de07540fd51158dca0252889cc8d059e32b2888c06f20ed443e33f868300de09a4124510d859e04ca885c04d015a01dc02f9109a18e1b6a883c2cf04654416267843f097d440e0338232a1fb0a7419150fb80da1a44340868300260124023814f02a206340be50e985fe0c7a4f9c0e913e542c640487458ff61d12854c09b05553f5e06189e29987031c15546df8e4e1e8c36f4c0b818609cc1514be980d6030c13990a890c3070c28546c58fd21d520a6c6c510c205325e0c727001a1e8c35e49e384e60a9a4edc65311fb1a2c3f387fb0ff12186184867f16891e66114873b8e6a1c7e3ea871e88e3022c0be414d8d8a43c487982f90f3205345ed84710d221a340858109067d11c60a686c521e243cc3408bc109c21a0c33f86110c461cec4ed84a108e11cee348867f0d06070c0bb80ef11f9053633f868310c61a0439d819902991cee882867f0d063f5c32186110c461cec238886113c6281a430c681093e138239dc2050f3219fc3418fd70c861b1487890f30e762fa40db82c9140e21844f9c481023d218632a87e716aa1fec10b90b08e771a0c33f89db0f3219fc3418fd70c861b1487890f3058e2fa439d82c9100e281c3f290fb0ca91e6633f86831fae190c431868113d61b1487890f305f219d44308c0b0592281c4f189db0872134487d86550fce1fec3cc84be93c71a0433f868313d6184433a862308e2120425089e30caa27cc21f87e70e863eea605c6910d021a343418c0b21fa0cfa430c67f0d061b1443190f121e6)) (q (ReplayFast.packedGroup 6 0x1bee00190668003000402f45c38d1e0fba1bec01f0151084e341806f0cfe092c0158681081e0f82048c21718ad000e33f80a70332000c05680b901222e6460a83e50bfe4492095c507086502460c9809081272eec1f28d188123000c05b80b51846024483a8c268123000c05a80ad173602e461a83e5186602441a48c2c8123000c05a80ad173602e461a83e51866278c8888c1f21a630ec2e080b7184602440cc908118520b3c0ce8bdd01aa024c60d81d304e641f2049c04d006a072c5e082388007278c0cc80a70d0219fc09580031822400c1e491248007064c001812b0332278c888908102fe029c02686810cfe1a0c0cf819d0df6434c109809320060df42e187010fea1b9404a89e721de0b3c4f789eb19b217dc61d45c3826a04dc06a82cf17d50df605389e30256067c37d8199222242040bf804d0b860df404a4213a1a606740cf8003025606644f19111210205fc02686810cfe1a0c0a98b9504261b4480189e721de035416789ef13d604e42fb8703187607a43f1815707ee1ae45dd8d1919f63422368cd0b186242841fd8157216d084e0a98b9521a6029c4f1812b033e1bec0ce800304260664888908102fe026c02686810cfe025437186e50fe61fd436687010e461dc43688bab20062ef406a8139059e337c67383d1179b001402f4bbd97d62fcc00583d0975733741678bce972b434c05389e30256067c37d91110b862f9a3add075191d1bb68018bdb19bd1b4661d8ced17b20b3c1268139000e08ca11bc6ed0129000e0c9812b13c605fc05386810cfe067c0ce80030df61b443ad809320060f2487782cf13ce336411b49e797f60ffc5f94093833a067c095819913c64444840817f186244bc049475ba22232641e485c28df71bec148829319ba0f2467646fba222324464c83c920a51b46001819d033e04ac0cc89e3222242040bf80a7009a1a0433f80950dca1fd438087230126400c1e4837d0da204cc00380d50472420c5fd46d180060df437187f30e22067c0bf8681059e320c614437d8dc61fcc388819f13c644446489057183d024e5f88c9919ba035488640038006434c049823793ce30ea049c9e3222204ac2e18093025a04bc0a9821303324204053809b014601340aa8157046e0fec1ff90b717a22ed467e8be920ba315c1268035039608cc39287e30d721b44006805f068a0e1c1be423782ae024c096812f03d22f645dd83f7078e09341398d19046e318c67d87250fc61ae22e1d0cd07fe329a001c19f13c644445e680030b7f414c87b4003833e2f3409781530256084c0cc89e3222242040bf804d0d0219fc04a86e30dca1b9c3f987f50fc61b3438887010e461dc437d8be7179e400c0018c3b226230cc2ddc00b1755000e09684d3025e054c0ce819f0256084c0cc89e3222242040bf86810cea05540ab8b950eb610fc27084ed035216ec00185b70b7e170415f8cde800706644f191112102013411c90f10006339c02f45bb8cea33b40f490f10b8616ec15f4b95977a2e545f48bde979f054c618815502ae2f3c5d98be920ba2ffc6294be78332278c888908102fe013404a86e30fe61c4409582130146324464c90f517d2310c11282110ae6328a5e6c1530256084c4f180a70cfe180c1e48c3102ae2ecc5f48bec83d31a0433f905a825706644f19111210205fc02690d317ce04ac60c8c05181e0a4c04a412b8d0204ac34189ed025631d40f4817f179a067c8988cd917d52f36626812d179931360f48c4c825704ac0f48be721a606644f19111210205fc0268c95012a067c87bcc91052633b264ac1e902fe1a0437187f30e22320c8984c7583d2040c0cd9136825707a40958bcd189b06848984bcd833e054c0f48be721a6084c0cc89e3222242040bf804d192233b4614829302aa055c04a8bcd175e1b945f4905d0fea313412686b70e4643da607cbe721a6278c0cc80a70146027c340867f224a0f8463a8c0e97bf2f8c5ca8bdf20ba2ffe0e5912a8eb7013408241e98332278c888908117ce05fc02690d320a6025437187f30e222ffc8929139193a064c60f90f520ae0d3c37287f50ee21adc37187f30eb62f9c109819913c64444840804d02a62fa46218035192a0e3c1e58365025a07a40065139a1a62ffc892819913c644448408be702fe013482980950dca1fd439182cf227608cc1269138a277278c05181c7041944e6109913381360a9a893c553042144964f19111033244760a690e118310f462e083d0a0af06644f19111180a05fc82b50f593c6444460f8199180a05fc5d3815720af06745f18cd905f60692829c29120ad2ffe053809f0d0219fc1f0802b17fd31d637387e30ece0d14015804d071e44941b94bff93c6028c1064be7a1a60d9c4f19111033205fc20083f92142306465390731a320f946768193033a2eec1678c3b17f6055c66c4bc7a186108a4e6d0c70ef5084e10989cd033e32b25d5c5c107990f2633f912680170a441678009001604e41e48238939b06641098c0713c6444464682cf02fe1a443478193184606745f38cd902a605540ab8bc71756414c13e905c8427029c33f85ff223a44c410989e3222241cc894911d033242040bf804d0d221a3433f868321ea279c04a81930dce2ffc60f83410fc60b3c4e689c70ece170463a4213a23a084c87ac1931875084e026819913c6) (ReplayFast.packedGroup 6 0x101c2068c0f07a23432004cce700061a0c18c800887a30d3c1e8400980121d940c4841119b91d960048001222210542df809300ca0134340867f012a1b943fa87710eca3244376ccdd0dda2f023b2c00122220024373c0930d021a0c37382cf13d91b9e2088c988013000400180090312061c3b28bea8013000488884150b7e024c032804d012a1b943fa87710012103466f834f079500260009111082a16fc032804d012a1b9c3f187670dca1fd438080570126243c16781390012278a487c6e30fe61ddc62b476580ae0834013810680031bec00046d180061a0462643cf8d020fd400184e7012604a434890a11a020f947e984f9085605e467886d11a0a0e94487412d87ea435a000c00119ce024c34086210c32101c2088415181e2fb463f85890aba2c0a000c00107ea339a000c00118e2000c34084eb012601942088415081a33745e08cdf0aba0d3c096870281231d94005c7f50ee1000600083f507f20fec1fb90d703d100060018681000213aa002c06f015100060c48065009a104420a9121012a1b8c3f9877700022f1c63c400180ca062402680950dca1fd43b886e30fe61b5c20684110142024c33f868300020e546218cfd079e0f2c2e08005176500060328189009a025437287f50ee21c8c380841508221034049800119fa002c1e5400180ca062402680950dca1fd438086e30fe61b34049800100ca062402680950dce1f8c3b38c2d192a1574887870301210006167800102712ece64c9119048e2ecc126807a80170624032800b1932085c8878c528b7701345e6412d8eca1fd43b883ca8127000c049812d015602d405b80ad01722e8c833907d20d601ac61a84070b751cb604a872d020904b63408003025a13aa5d1c68119c63f4c6144b9f8d06060418c8c289737030c840475b8d023f4c8358ce28db31a0433f83e180e20f822ddd059015104b60498411025a41cc66e412d8126101c096907319c504c610d8c7e825b024c20a8bc1081a0fd4032804d0cfe1a0c1ca812d052641cc66f85c1140a04c435a412d812604b48889073192104b620a812d01262f04206841107ea188430c85890b761b640988bf10d06280236ccb9f051a0a5c63445bb991a086c632412d812604b4888875b192104b6049841517821034208840707ea019402686210c3216242dd86d9174604b488c8c9118ca41ac14b8c75219e1b0a096c093175e04b4835818117352e8e347807307dd1b663418c828b77024c1fa806500061a0c098812f0b7604b488c8c91062a0ca4647412d812610545e0840d07ea2e9c5d18297025916ee01880790db21fd43bc8bc68127000c34085bb016a02e404990ab1fa6429c6184bed880e104468040938b7602d405680b920fa01ac05b9067183e0b3c05580030d02188430c868306ce415c273908121ae2fb4049858907ca30d463f84fd0aba33dc1dd89d0a103015c0545057881a415a83ec681176e3f4c5cd4bed86ce1a0431086190cfe1a0c86b858917da3f4c6198c3b183a17044ff4bed9a1a34642e08beca0cf1a046118fd31971307e340905b1fa6307c88c8b9aa0b72edc88c8c9ea0af16ec05c80ad016e19fc3418407181e343465c8bb72232327c684c2cf0b8228125f6c3670c42186433f868317da31fa67bc399071e33da2ddc681000641b42dd4cfb8742107266cc0710d0219fc1f0801f0d1e2f3c0548bd981860fca2ddc0030d0216ec1fa84ea97770c744e345bb97760a440c480650006013434080950dca1fd438087230ee22f6467d85bb19b133ee5ec80030d0213ac621c411082a342a5ecc0030d0213ac5dd829100ca062402680950dca1fd438087230ee2310c2dd86e30fe61ddc2038bd91a1933b604e82a6990742bc50045bb831201942dd4c4397760a440328189009a025437187f30eee2f1c001868109d6303e20384151a312f1e3408bc697772eec340800320d92eee0018bff18862eec14c818900ca000c0268681012a1b8c3f98777181e44446418c57a2221a0462b8ce78006425a62bc407193e2f1e1ca8bc6981f2eec14c8189192a04b462b8c0e99b33ee467e4c0f981e32ce00186811f7231e2607c0030d023ee46074c57853206245cfcb9f18f6086c65a4b9f80ca2e7c634806f0cfe1a0c12581d521b12e7e02680950dce1f8c3b380030d02157438184eb080e086c65c412d80de01940268095000619fc341910f2232091c125824d038e04b485386e30fe61b5c0328bab176504b6032804d012a1b943fa86b70dc61fcc36b8b9f006a085c63d8ba3069e04b25cfc6e50fea1adc37187f30dae01940268c57173e0d3c018812d825a01da64ac29900ca062402680950dce1f8c3b380030d0232746328c7519073ee464c4c7580061a042ae8703193e313620384ea97772ffc5dd4c43a14e42825ddcca700de41dc6448bbb185b329c03790771912085c8964c2785160a546344c0f843632ca5ffc681000610542754bf18cfe1a0c50685f31409278e89389e297db16244ffc55d13fd2f9e2de8fc497bf19247e2412d825a00325edc04d012a1b8c3f9877717b30e5420f4bd184a22eaa5e7c0710d0219fc20180cb06fb0df41f04bc1a0e633b25decc891777086c66046b5812a1ad43714bab806201ea5ccc09d05552e56863872493cf103c86b470387ee01341a7870293c70134381c39506e5))) (q (q (ReplayFast.packedGroup 6 0x91c126826f211e085462c485b80de19fc341824704de215e10a8c628ee301bc348868f0cfe1a0c83782468ecf1a34348812d06822f1c36180010cfe1a0c5c98b6916ba17041678bba8d8719fc34186c32226282418189c68dd300045b640958dd202523b2c3f721791d6e348868d067a0f42096c001025a2dd2391c0af214904b61e7819d02591c0e255850a8ddb00045ba45c380022e4a096c00116b200045ba8683025a19fc037824b003a446437685c30deb032c20280a88ddb1a0c096867f00de092c00e910f2232091c12686f500ca062485090990dda1c0606586fb880e02a237ac12d22321a3c87283ee8ddb00045b28b8716c22d3c14a803b01661b9e851807a8dcb0c0c47c43cf80022d94098c2bd16a904b60048bc7223a000431086190cfe1a0c5b28b7517022e4c16785c1214e16244ff8b7e812700045ae80bd170d00260008b6880071f4c37a40018df600040968c0d0d021a0c036800302a2006c0138009041a31c2004c093001204b6001868120da2f1c0969111079e1a04341806d000605440139078825b2f1c0498131025916fe2df8bfa8d8732d464685c1198104c603682050d021a0c0018151004e19fc3418130825b000460380010436300a049c001029a000c340867f0d062f1c0498c0d178201b40a88029025a17047f68cde825b04b4049c09319cd0f3e000911c8127024c0508001029a000c340867f0d06101c607840d182a34340a885c1004e092c64f413184960f3a049c093014200040a680031886429c20681310b8233f21e7c001029a0f3c37285c10d851b965fd86d1857a32221e7cc65057a2f8a049cbc7079e024c05286810d06028400181e881271a0c33f80a10d02000c0a8802704960814000814d081a024c0c58bfb17e616fe2e08be28127414c000814d012616fc373855d057a2fea049c0b907ea024c361cc7b0bef0af45f945bf994e157463243cf8002053460c83cf222216fa1e7c0011832053460183cf0b7f103487043cf8002443c10b8c00846710542ff4139827202a20f4c151004e083209cc0c3018e05f209bc7630d9904b600080030d0219fc3418c0d192201b409641318002000c340867f0d06304464c812da12a0542049c04d00d21b0c3814001a0e6000404980b9016a2e8a049c0030126000405b80ad017204b40988139026e02ac3408683059e216c2039080827304dc0018093000202dc05680b9025a04c409c8baf178231c41f28cdf0b8207a409b812d1782000c0498001016e02b405c8131175e0f9466f85c10d0219fc02e821f14ce0ed467541e998e22f0434086210c3219fc2c48cdd0aba2c0209cc1370006024c00080b7015a02e40968131016a1a0433f8683059e27ac09c900303d217047e98c3283d304e409b82cf025a32240018093000202dc05680b9025a04c4340868300ba087c4e783b51a4104e63418681012604dc167812d0c4218642c489e9025a1a04049867f0d0627ac4f785f30412322209bc001016e02e405a9067000202b405c80b5183d04c6340867f0d0632e46718d1920b60b3c4f585c11a1a10343b2412da1ca000405c80ad016e02ac04980030d021a0c65c8ce3176e416c167806b10ae3fa2000d0730262000404986910d021a3433f8683046604b409b813903d20b3c4f589ef0bee3f4c1a08c3b063a26fa0f4c131025a07a4340867f21de2f048018401079d0f4661f8bc2846704c40f48001000604b409b82330802243a119cca700de41dc3b34139826207a4340867f1a3210041ff83cf2006343209bd093198104b609681318df616fc0f480010126019402686810cfe1b4409891112252025437287f50ee204dc09c83d104661bb21e8c139026e07a43688065009a16fc0008131222244a404a86e50fea1dc437187f30dae024c3808ce317820f4466f83e517a22eba380cb9f027108ce16789ec827304c488881e9193e324400080930d221a043468c3f17863f4c1a0413783d21b44032804d0b7e000409891112252025437287f50e461c0433f875b026e338c20486030ade089c675413783d2024c03286810d060b3c42d8139026e001c068815304660934128824f21ca2f4c5db8c5921ae012404e808c8eb7444433f8c9f0812180c2b7822719451b9e8608c88826304c4659821b0b7d04c609886190c420d9c2c4809313c600045de46d1831206045d14131a1ca16fc0f481308b7f00040f486d1197107a62df83f907f60fdc5ff81e88b7f41cc001868109d62f1c2df80931766444437386810cfe2f0466e8c9120061d6a373d1110b7e1b9a5d9c0930b7e2f1c20886210c322ecc6854bc7882a435a5d9c58913c52e7e1678b9e8b7f16fc6734767843632222dfc0930d0219fc3b39111082a41cc2df818917823244206875b99be170458345bf8ece444420a90730b7e1d6a5cfc09313db1a0434189ec8ecf0d9c04986210c3210542c4876703122f044f1c6810cfe2c3c58385f316051d9e20a875b20e644823adc06517b5002610d8cac8003000c000800907ea1d6c3b390d70006243e85383ce8ecf1d6c1fa836707fa1d945e790d721411d9666c8d0c8eb70fd41fc83fb07ee07a41e48cd919f9002600180090eca06243ad8b9e8ecb1d940048bed19cd1d9600186830632339c000911100ca013420a85bf012a1b943fa8771001200040498065121e) (ReplayFast.packedGroup 6 0x8e6149909e800f0b3c14881510e422f04003823897830b3c0c48132977b41c438981a497770c3c0544701833e1c025dbc6010bfe2ece29085d6975f0d1c1b84bab81ae041a5d1c19b00aa43725cfc079172742b43894b8f882a18025c5c4b31fa52e1e2088384970310441c14b7f8a36175a5bcc4111ff12dd636790ad00f12dc615a8b6d83be0b425b4c4051ff12d9615a90430ea60c7a13cc6fd0d7509de13c82770d3d2d8608286f70ddd2d7623180f096b3075c0fd4b5581e2000e00186ba969f00740fd4b0183b2080a533c0b70756200a4ffc6c10e5d27be1a3837284ff10141c2427b84fe1a7413d49ed8bce1a7a403c47d0f221dfa36fc5e9050108d603b86df0469200e1fd841e90030b0c81a872e8fff19a42d746e780c61b9a365c6770d951ff631e90e28ff7019c88347f9817233ea3fac06322151d0633b87408fe718bc7f546f580b21bd23f5c06317551f8e33e90ba8fc319f487347df809207ea3edc67720711f5e02a8ff68fab18bc7ef405f809a017a2e5c6790b95172633c85c88b8f19e42e345c58cf21712262c67b0989130633d84c0897b19ec25e413380ca04ca03dc06300f508d60338234826b019409a437580a60dd21b9c05306e501de0318076879b01a41e6437180a60dc2082c04f02090f2e03483ca80f3018c03c423980ce08e2350c6770d410b4633e82d0898719ec26144bf8cf612fa3e9c67b1f750b5e33e82d685ab19f416a42d38cfa0b4a354c6770d511a9e33b86a68f971fac3ed478f8fd61e3a39fc7eb0e7d1eb63fd87d68e131fec38446b98fc61ae2379c7e30de51dbe3f991348d671fcc35947598fe61dba3abc7590ead1d363ac874c8e731d6439c472b8eb21caa387c7590e1d1eae3d687aa8f3b1eb43ce47918f5a1e423c3c7ad0f0d1c363d6870c8f8b1f543e547c18faa1f023b6c7d50ed91ede3ea87b68d83201c36041d1900e07423dec8070f891df640387bc8e9f1d3c3be47618e9e1d82223c7d3088d1e563e987948e2f1f4c38b46b78fea1ada3aec7f50eb91a2e401868a8fbb200434547d78ff21a2a3e8c7ff0d151e863fe868a8c1b1f84306477f8fbe183238dc7dd0c191b063eb860c8bc71f442f144db8f42136a223c77f088d074638d81d0801b1b0400646bd8d7a003235dc6bb00191ae635c800c8d6f1adc00646b38d660032361c1810d8527a633d91048d4b19dc35249e38c96412a339c62f0ce5273e3178fe2938f18bc7f249bf81923f6a2a5c6310a95174e33f85d2841f015c107421180ae0842125c06f0495090e0378242848b01bc12242e38d060b8a335c62f0cd5175e33f85d6899b1a04266437f80b20dfa083c055020d0236035808c8a9318c42a445518c6215422a6c6310a99153e318854e88ef18cc23b44738c6611ca23ac63308e9175633f85d48bb319fc2ec45d18cfe1742336c62f0cd919c631786708cdf18bc33742e98d060ba2172c68305c90b8634182e0829701b40a5414980da05220a7c06d029d0e0602c8380870701641c1490f878a083247cc0012189216e1a88fee90af015c7d447a380022e2a3bbc001170d1dd60008b7e8ee300045bc476780022d923b2c00116b91d6e0008b548e5300045a746ff80022e3a371c5eb0d3d1b4628e835a8d870194068815502651afe293802c8ceb1cd42fbc7d50e5116fe2f7827c8b6b1abc1788fbc884317bc1f5438580b20e121e3c19309d1092677f82bd1ccd08360969075097107a63a7877482a31fcc37f414d88120fba096c3c700ae04b403686810d0605340c681e8829b0f1c096815119be04a402b91111922053410685c1004e2f04869904c848f0a0c06182aa82a304b4094814d078e4444096800117022da40a885c1172505460008b5d030a01a4888805700da1a0433f8683048e439421082490aa6180c10780a7004e054225cc00116e10f1e37683c702590f3e0f88fc2878f08141e7412d82621bb40969111178e00045c083c71725108633f856f0bf50f2604d809d09d509260008b6901262e1c5bf8b8f05220fdc029834f07264272123c413079104b6096813180022d62096c6ed00022e045e3812d0d02091c7e981930342309c0c480650cea09242e183ff0dd204c43ad84b90b7e43c46378ccd0b6a014405f87650d161b8c3fc87f30ff61ddc3d38421083e13b427984e70722104466445bf8d060f464e48309149904c60008b65048e0004087813084931a047e9818900ca0c6c2e183d10dd201bc000867f0d062d9402886bf049a09240ea90ca897712ec25c8fc487a3170c1e3c0010cfe1a0c6848b68853f10442c442478ece091c63d819d0bed091e3b3809f0d1a1a440968341178e19fc341819d0b7e091c3b8826f053e30744878c22853f09341e884b90976309c0c480650cea1b0c18e80bb21e60f1c36885bd0b6a0a7c15f8be0853f014414f46d190ae3222361c7a318d116fe346869106821b0c2df8c1d057a2f722dfc31d21e616fc36885c1057a31923b3c12d178e309c0c480650d021d9c63d8cb51a2230cc18e885b11f21dc242dccb518660c74346869106821a0c64e82cf13911d9e3468691025a0d045e387670dd21dc442d8c1d00de19fc341824704de243e10a8c1a90b7309c340831d10b613ac64486210c3210442c4908490b70c740c480650d02216c47cc4eb00a201bc33f8683080e)) (q (ReplayFast.packedGroup 6 0x219c0ba884684f70adc39c87f10ca905d613d802320f20ce41788175115b17b4318869e82eb0ca419b817505e201ac037802311a2306c716828282eb01ac0368175105a2efc6f982cf115938b631e85db0bd223846fdc1f10a22166c7e1427b85e201ac037828104f617b485b4df7893a11ba6fac7b70e6907fe0ff88669af70bcc035806d1d813576074817a8e830c243a04b978b362342456c06b00da37d46f941ff9c5609344568337172e35741188d7b03fe37da6aec02320f201bc0368e811d0a086c6ae41ff80e20044037802303fe2dfc4704b9786560cdc0119079049a01ac00881fb1bf60b3c0f68b969bf70934008802303f601bc0f68e54919718c437148ad859223a460f88ad119637ec4168bbf025e429c704ce29116937ee702823103da37ea702c07100de02842f38dfd976e17526fdd0af0c7a38a48508df98caa37be82987e69197093400880231bde232c6bd81fb1bed37be126809700d601bc0368dfb1bf239f412d82a71d0935ee035806d04aa093c6fe4b979c12094476448ad915a38ac1268011004607ec199832520f235ea456c6af183e3ac45cb88ad105a2efc11885e711c12ff6288853a977f01bc7168bbf02ae056c7184bbf9c5a01ac0378def02aa38125cbc071002201bc011806d0d3e185430990a3182a13342eb8bfd172e2efc4584bfd8022008c60a806f104a2efe0f6823118812e5e035806d025e2e5c5df815d17f93ac604f8071063204b2456c02320f2429c7148023049a1f7c35788ac9197093484248ad849a025c2f585e7054e0d0417c8eb1104622b446584d31c5d3ac603781ef1bee42bc1188ebf1aea086c75850afa15e2092760c1bf02f1307e050809f003201b40db8c1e9af701bc0f68df71caa0b3c75b8d7b04363b2272acec11caa0af475850bd887211a2714c07100da38a273fc4691cef0adc726c7390f1137de035806f00da37dc73e82511cfd38a622484cc9bf3004401181fa9beb37e415e8e291c9a05746fa4e2b813e008408345678ace18b26fcc06b00da39dc715815d1bf1315e33e8c569cf330541414e2d80d601bc0368dfb1cf2057471648b9861222e285dc281012e0aaa85bc01100460802857c12f1161420633e87ac9c6723842ef88469c5f19f48404e0791a217744704df380d601b46f98e2e858b18f41624df39be638cc0ad8e06a0431d1439e4e7ba042202a717ce2f1cf50b16162865521571b243f850a78042004408050a588660fba851c021002218cc08047eb8062017c88487eaa143221c24888bca13306dc19f509580d601b4849c1b902f1423e3e5880aa10b025c1534cd999b2119a717ce2f02ba38026f9c15502ae37ca841d0430f5a097c15d46a38cee177c2f986a2a103177c11887f721720b420f0c1e103c618b2375c067050e1baa83ec1d3041d1cb606a872ca0ef089c7825075832e0b740a4506f8c7e1aa2836c337054941ae0639067832602a282dc413070541660ea8242a0af0c843a99053a0860ad2825c59914f13fce2f08ff2a077164c2c68a74a0733f04329453f8a2214fa7fbc8fd1f5d3fbe81e84be83d307a40064fed830e03540994feb939a107a7f2c7ab0fb93f8e05c83f70e592d760208b5c9fbf179c2e946f1874a118c02f86f101e13f6e072902a8e5b013c3964fbb813a17fa7d4c2a105e217bc04182809eaf17ac2a74195832a037c0834ce78816339a7a1c19705ba0c52733c5c705f208bc1704755a0361d52690c3091f5e3edc81647018e020d0a671c1c319c51c06380850a9a33082477c4d118a1e14ea686c437090611a2684c4371a11342e27987ab1019342624186a508d21e144054d058d5a1a7a680c0d9029133f623786270a9133ee224846e99ef127c6644cf18d5a33ae164866e99cf0d441bf4ce38a160d0c380833e99bf1ce415a4cdd8c52153a66cc7870fb9333626784f2999311242394cc18bba30fa65cc44908e932d617f82d499671f443e285c8995b406c15b4ca7847e0b9a64ac487192a11a2651c51b0ba1327e0df833e99331e9c2784c958f0e32463f78654991f40ec3cd4c8d8c6e1952644c7e70ca9320e28f851d0059058626b816098ff124423480e902fa0fcc0d0841709ed31ee176869e986313446184c798d8a0c820d7c1bd035e02a263ac0ef02c531c6395826498d3121c32a4c65847e174a631c11902ed316634586050ca9315e3fb90b905ad314e47e8650988708fc1704c3f80d2019c6194c3b91fa19520b0c06500c6068c0b04c358fd21952619c5110b9130c621c84c2985b0b748754c2980d20ffc3b74c2780d603040544c23802607ea60fd01705e602a40358178983b15843e0871a972706945c980769837012410046fb8326032437d4c158c620802607c5210ba1303601b838f06e604dc02f4c0798023d1c1d28f3e98030e3c1cc8f4297ff10242fe4bfb8bde0fc25f9c5210bfd08d614781cd04692fb6059803d00f52dfe2f28b7e8fff0ee43ff46bf8a521afa271c4b309c52fae20384e88af300a406d80dd070a15d62ba85790c590d561aa83530c5909261248f56866b0ca45ee42ad855a0cec19a869e855b022c1564be3880a0dfa5f0c43909792f7606582aa97b701540cd80a897a70ccc34f4bc380620e845e14bd182ae01e25e7c5e70bad2f3628d8548978f0fec35a4bc396ea017a5e0c50f0a7d) (q (ReplayFast.packedGroup 6 0x8546d54203a12e0294051801b001e007410187df182a139417a810108de11242755097814a028c84b50e180ae0a241438d86a16742cc15b50d984a2096c6ba50c59cfa13e469a90c521b243841c481191b71439e04c82a6a1c7029400f86d90419438669a90c5023236f286cd0c51a6a016408c8dbaa17b134485e50c59cfa34d486c83a109f2016408c90c4a1b339f469a805909f204647928f629d8317ac2d84e4b842e3b6a724c7e720860ada69fc2bd1f0134f602c80571e2a3b047894d359a6a016469e8d3f1c9534f602a8d3d1a870e1c7084d359a6a0e1c6a18e11071e0e547244d439a6a0e3c1ca8e4900aa34f627c8d378a02047a69ac0551a6a34f486b90d91a6e046c6a2839108f6350c2808896a1b301540d0811f1cfa13e469f8d42a1af13b473e422b8e6a1c7c11550d3871a3752867c5110bba14ea727c5190a9536667278d98a19b16c42d785190a9d432e04c85b10bda0a9a391c0650e45161e82182ba8b07161c30d8582a18b3da4860c38f1ec542be07884550961429e31b86a0a1470f6c2e850a184ea0a8a81bc5ef01160fca6adc34f079534960f882b49a47348c692815b1ab5348e0ae81551a453fee1c48db89fcb3c946dd4fc389aa13ca723c1a10239390e1778e429a8300dc02f83650eba1b3a416c5e1105934fe02c8d3f072a0e847234d3f80b235041c48d3e9e4f133c3654f25872a0e847b04e5388f6394a606c34718193ae675c82211de13b0602c805707220eac6c84ebf93fe0ad2758c215042e36c274ecdf505693a1e3ae83629d0b169c1004e8188f6228273ec0a5014613a25f9c58517e6161a73cc3030fb6397e18f8e558eae203a727c2151b65080e007801d0bd617bc101447185ea11c2721c14102ed38ce04c82aa9a77390c69d821f1c6d38c610d82171d8d38be02c80570a321612716c21b1e6138a6007801d0401384605280990865382634d8e789c0f061c0c4903683cb189c31581e49bff0bb41714df38ebe1dca6f8c5f90a4215fa684c09d0c0531e60ee907898d3023460fc2ef0d3d307603380651b4a0b746b1435986b218b25dfc0e3020d2ece024854e938f31e432b48e185ea05e40be80d92055234602a88c38386047a45ec68305d61a7a45dc6af1ff509fe1df827f078522e6251846e8a73144429c48b58c1239fa458c191000922ae31b8650914b1354684489b87b60fc243bc51910ed223634a83d507dd219e26784bc8f330bd42f7808b050117f61818320849301c40378bb280430924433802102ea1e642fe47b19b163bec1c78efc8f331ab433e82f100e201bc46c82090c8e1e6446887b10a1e17a444d85d510fe19bc2f885ad09463074452843711191ec646888d91c0e22ac3d881f11a2122ae46c88e10a2e191c104877d0ac217cc477479980d601bc2f6828105060a6c0f38799056917f6011907902ea0284038806f115616ac5bf85fd11b223841048eeb1dfe170478348ab8492008c83c817511b2227e1048f04849309242c5817511b216542cb88e910f612bc4e3424990ce05d4715809f113e192c18c802320f20284038806f11d223bc124859b061223447928b7f11c217fc2e08f5e913f162c010817510fe23a42cd88d10bda226628c8548912b192c43fc6ad0cd9212e07482b890871ab4253866e8043219c0ba82590d5e008443f84ad0cde226c42185b30142027c325883d0c060c6442585f306123d7a43fc0a1013e21fc441c4b309d521fe0ba86af1132220c118889510fe226e050807100de186c3258304912b01c403688951161226635788b900e201b444ac4cd0c3a21fa441c09f00de0c64792487f895a19ba010c02111d121de2d18548908f191c28b8fc4905b07bc2a04825851e1dba40ec02320f10966050809f09d101d67f284f2804338ac0ba8847004201d440e882d1c1201ac037802300da134c097867d1d0e37fc72782590d161d3416982bd20f23a0a40ec847004205d403a882d103a223411885df00d601bc26c8c57104a38440ab81c31d3920962ef84d90cfa1eb43f3863d18d2226240ec847004201d4416867d00e201bc40e8883117a13645bf88bb10471784410c68b0e7213d240ec81d1c0a221a40ec02100ea20b433e84d91c0a18f471987ad0fce19543578481092621dc0e1872d8856142a12fc77f04af1e1c23340759af6230a010c06b00da008417980748043211c010825f04ad13d60f982b484bf38a441084cf0cfa097c3d687e70d161ce431e82b70caa03a4240847684bf01c403785df0bc220945bf882284af307c0ba863d0cfa01ac037881d09aa124432a87e720861eb415a825f04ae384203ac1b702f1008601084d7108e19f40ba8e2b00ea17843d687e709ea3ebc245887e89eb38ac0ba884709ae19f403a85e10f5a1f9c345874d1c5213d4169812f1f5e122c44a44f59c5213d409788b489eb38a445a83091c5605d442384d70cfa01d42f087f70f2e27a445543058c02176203ac63d09ae19f4038806b00c201bc0368bbf0fba1eb43d587e70caa122c03a889f16fe226a03ac4d7046238bc7438e5f1c223c9c183830500ea055c39683f709e92efe038806b0bb60fc2010c84702ea00820ffc5f10d51008626b849103fe1e1c22a81530cfa01ac010801101de040423486090caa37c484187e683ff1fbc7d741759d6238ac16488e903fe) (ReplayFast.packedGroup 6 0x1dc192839507320e3c7c74325864a3a0403b4325840603a402a811f00ee1bcc870412b864a04ac3b68c0082570c941c380a5013204ac10180e9039f01540914077839e01dc3b6c4fd1cf901de101805500ee03a4091435d84363c5a03bc1cf00ee0164379811b06b91bce1c380a50132140421943b187620e841d38f9687633e1c1d68f8a86bb0d741d583a51f0d0d767c483a11f290cd61d38cee839f01dc02c81cf1d420d7474f805900aa394402b8e97057a3aa419a8eab07423aba1aec077039e015c02c821b1d2d073e0e7835d00ee016402b876d00ee016402b83a121d6016479f435d864a0d7410180e901320ec4194847105450ec61c3807707620e841d681cf10360eac379882e903701643ba838700ae34f463b881b1e2d20be02c877500aa2fbc7398e75103719a45e946f380b20af47be43b1839e016402b80551ed23c4c73886f31c650d761ae820301d201541d8811e8de70ca469f43b18de639f21aec1cf00ee080c02c805702a605741ae8f131c46206c5f483b09037016402b876d9e26086c7a2435d80ee0e8402c80571e1a080c0a9807707420eb43b683ab02ba01643ba83871036386c7138bb11c4a19a45e9835c9037073c40d80a30036207e264814a90370264007842101191db60aa80591d151bce24084a1095a206c40f882f086e18ec23e879119210ec610b8ee486bb086c70b4325840603a402a811c85b3028c04c801b001e05bc699808c839f015410180e91a8613e408f40f1801e2d3a03bc0590eea080c04c805516f636ec6a980cf039e01dc6ee80f11ada060c08290870e2a39f41928ddb05b202bc05d8d2f1b5a425c1f4833921410b66276805900aa354c0c18b7b0eea069c16c815d212e34ba192c4ed00b201546a98183019e0414843871516f61dd404c800f017a069c16c815302ba34bc04685ef09f61a7a160c15d05810c4603381cd0d6d0b06057807881e3016403b811b1bb901de02c807708c6374a03bc05900aa120407480a300360c4403b8d2f01e235840a58169023d03c602c80e9062201dc6978b7b0eea029404c800f01e202342f782c1103e224c097885305da1a7c2818fe6858301544f940f180b201546a980cf030e041437c906302a603c40208dd280ef016402a8d53019e01dc6b0818716c20b0203bc03900b201546a980cf00ae3644051801b029640ac0a980f10dde1bcc37b86db057a04146e3808f03060b7403b8d6d1b460934128906d1b590c462408cc910f9073e02c83b11bb6073c8788ddc858300e40ad80f0839f120402c8e7d1b7612b408d81cf09f639f20e7c20300b236ec73e84ed1ada0ec46ed80bd05b22dec3ba8099001e1a7c879858b1ba6073c0a9815d1a5e17bc04641cf8406010402c83b11bb602f402a8d53030639f427680cf00ae36445be804b034e1c5437980f1086e0d74160847d0f1a1e443ec87ef039e195c40b86b885b3016402a8d530306015c6c880a30eda069c3899071057a371c1928311059a0b643618d608edb01640ae8d2f0146026402c801b001e054c0aa8d7101190ec673e820301d20ec43b684ad21e701646ef859f11c91db62808055023d0ec610180551cfa1404074811f0b16016420b8dbb090219a41d8876d0fda195c47250d38a9235be31384749ad701646b58d6f071235b26cac0591b2a374c6ed839f1bbd36567de8dd9071237a2698c3891b2934b669883891a5943166d583891b5d425e28283e90d3d354602a8d510712355a7dec39321a53e6612d807a97a7432c719833986722f4a78ac2311f553c4639c82ba9bcb37946dd83a51ec137961cc838b1b71301e31d8654872f0e5c1d18dd2980301646f28c0107320e547ba4c019ed60eac7b444ff89fe3e241d78f8a89ff0e941d38f9886670e3c1cd83991f25080e73e90c5040613fc6038395073230041998f751faa142a199c38f073213fc0008cf501320ccc7b24c01a18a080c6038399071e015c788821b18013b9e78d821b1e9d34d66fa8540980f34d473e90c5040613fc02c8c071dce0eac84b8f689dcf016484b8f6a980f080c86280591f7a39f469a8d0300ae3c547b584ff0002007410b8ee704361f7c60d8c070bda43d434f4fbd9cfa43142808055024a080c1d28e7d218a13fc000809900b233bc8798c0706672f741998fbd054d43ce02c805721d7086c7864f47842e3b3227fc6af21d643cc27f80591c663d141d58f46a1e71abc1ca839909fe38cc7a550eb80ae43ac1ca8399043613fc78c50eb80b243ac7b583ab09fe3da2875c6ab0d5e0b2a101d0c500b2080c8758ddd1bb643c61ce8dd2a1d74364870cde70712375a86cc3910716375284bc1150a15379602c8dbb1b7e0e446de42039cfa431402a8501040604926b8cd611a670bb40a446e79bbe0e2c6ec42039cfa34d4862820300b22e241f1cb7b07162dda101c2030a0213fc84b809900b20154025801d21d637746ac8d711b06375c0c1804321e21a7c1f185ef0bce0fa46f282a7048a34cc1fe8db121c202bc86c86e6a1e3360c02b8d9721ea08546d850eb840613fc84b805921d635fc87884e521e636b487ac33317b943ce02b8059042a3642878c0591afe015c6c880990bde0a9c877c2151b5943ae1c3809900ae0e2c1cb8d8f1afa3764877869f0bde0a9c87550ef9afa1a7486680571b1e026416482ab21d7))))) (q (q (q (ReplayFast.packedGroup 6 0x19e428885dd0f6b1ed429d4eab96c2233a754c40308de112c22483e098f71a0c63d4ea1880610ca74fc64b0b113a5e04e83e09d1718ec5744ac795e6122c5634e819a46195273ad0450cad39ce32086ca9ce30f8420183f29cdb029c18b4c358c6e30d2735c2f119213946240846e9c9343342a84e33804e092a6b5c0a71ad532663a18c989c4f04a416b4e23892231fc32b4e1b886e1f2a6cac42d0151007e00f8d949c2318bc355869e9c13122c5454c338bba30ca6f5c48315b5378e07484709b4b190c18186a89b4706ac0544da181d204a40bd4d95814a0f8263fc7e70fde1e0c3d58c7e9aa319e428b86390fb235426c7c4371591360633e8ff09ae30adc82290fe9adb103c6b541e383c607542a54d6b849600ac1f047e98fd2202a6b1c43f151d29b6248849314d93586243849314c5357e2498a6e9ab339342344d57819210ca6a8c7e70ca5350e3f386569a7f03bc49d48998b42226269ec64b0afd34de49f80ef156d34ce39782b49a6317cc53c4d2f8be62c6a696c5f315652946245849514a1348e2c387e69a4303bc0d182b70eaa0c8a686c5dd1bf50f3e2cd83ce8d8b0c8c3628652982710dc6094d058bba28c2680c2bb19df406c3cd4cb3802e0802651c6f3024932561508284992318bc6824c7185ae077c15a4c698a2e17cc2e54c3f85fe279260ec78f08f930660ea854e982703bc31d8c94982303bc602ce491f5d300e0fc854e8fd31fa487f4c01928603bc55e4bd3831a02a25e1c7ad0fce43fa3f1c2ff0fc52ec61da85890b552eae06c810094cb123c248848314c92e4e2ee8934970b17745894b7d8bba2aaa5b0c6790bba14446594b4f91fa195a53bc68318d129ce3218d2093e71a64704489f8b2a227a2bcc4130af11bae20b86ea83bb17a40ee403b80763e6227fc39b1f790cce19984fe8b1b163482540b3816601e2262c43f0989130626784c091a302cc5e147fb85221fea3fac0310fe9119e1fb846684eb066413a42c18332207a01cc039058114fe2ee853e90870b24421489786061f6a449c19f062d20be26a8d0c8fab1aac3ea421380ca19fc34080691826400c6088067180a444460182131832188430c882e829f1a04341814f005219fc83480a707c2065c09648818bca328a429c06500ce0b5a417c55d0b12235a40bc29b068120562f588cf0bb6018c03385ef0bce237c4228c3f03e631c43e748138c821a82408c59103de178468847fd804e004c100476d8a3617942a546f9868e0dd2379cbab024d1bbe02481008dd70e541d845cd81de2292282ca77207629ca27dc1991a01139e31b90510d41119e1a483ca86d30c6418b82eb20010c960ed824486233ae410d8f4685b315bc108428980860e7c29a836484eb103426484e684db179c29383d90ba1080e0cd831683bb08fc13e41cd83ba083a03bc0771102122c43e40778922121c44b4001839a000403b820300aa09b41cc838f1cd909b602a8d590722355c6a1805501d234da0e6c26d000201dc1c380a5013210cc0e6426d89f201dc00081cd80aa35441c783951cd506a6268843908cd04ae3508fb70ca903c60fd854e80030c9437980008097141434f4001800201dc27d804b00c6019469682d91ac60e246af404b89f601dc000876d04ea431414483250256046c6b580bb0306080c067804b105e0da40d48dd501e20d1c020831083530c94095811b000235ac13a8077218a02ec0c183f921ae07340d440f1809637546d2834700821adc0e48d8104da03c21b4c6f906d2445227dc07700021db413a90c505120c94095811b1ad602ec6ca86690306080c06783870096214c69684fb0b9a0e2486b81a9105e019c6d08ec1222e43322e6c76d0512046c6b580bb057a3654334811b1ad6060c7de80cf070e012c6e585cd065a16c42d785190dd606944178dcb170a019440b8c1d0ffa2042375c777170602640078153011a09dc7ab45cd8306033c0258813105e435c0d444fb800201dc19280a5039a10041fc83fd1bd62e0c3bb8de31cfa13ec2ff85cd0d3d0736000827500ee4314192812b023635ac18e831b10a634b43b682890176060c10180a30132012c00d800f0dde0e2486b8dc5102a069c0a98155011a357c126814920ea0b346d081cd22061c9c37548158306033c025882f00ce01946d08f431abd1bbe08d8d6b063a1db414480bb1b2a19a40c180cf070e012c6ea8dcb068e010440a882f222a0c446d28893034e13b437748938036054c0aa90751ac51bbe067876f0dde42ba429c07700021db413a90c505120c94095811b1ad602ec0c18203019e012c031815d105e435c0d3482f8e2a1c44843876f06d30da4082427580020c94095811b00ee080c1c382751ad636540c186692196439c71990cd049a0c6c1398d2d0072057440dc0af17251db602b8d311b1d09d61c3876d10360e1c08d80a5013210cc87385050bde09d240dcb8d071a2dda13ad0e30146026400d83390d3e0aa417a827505da052469188288edb438c05280990cd22f7486584330b620a9c31888ba8003000419286f3870e13e4708400180ee0e541c783250256015c787838f072a0e6c7c88387071e0e5467980010cd22f4c10d8f40864b080c03b80e900ae0c941cc83950de6206c78c88d11c661db240dc20301d2015408f85010de51db610d8f4a8de70e1c05280990866) (ReplayFast.packedGroup 6 0x46de07c808702f546d60a091b385de456e326915b0d4546c60a082ef099a0f4c54884e8a35f0f9c0bc519f89aa467a8d6c4d5099e2a528d5c67b0cf2263a8d4c1f3234f3a745fe51a59f8e27a28d1c2090ac136562128d9492cf20844b351a186be43ca8cec43f17bd114e34191312002009c015845303c1441633c91049f6f19547db86a8a3371e5c25f51998c3e03c2819d033035103c6164887e803f007c8cc80f0891f123c2418a62a1c345344b441e3a29a2642078c0f105de17ac870813b0a92078c314831705c1465e234915100e9461628c91838bd6152287bd18509992bde08a866e81e3007c2d382ef0bd603c40a08af721ee021c6af89bf02f11a8e18b82e281e3007c89486650cc6169c2f5919d0b42465c8c182ef19ba466c09486a30c520abc078519b99ba17ac1778af721ef2d642a746a38d461a24852916f22da177c8b989ab0f3a43da351c679234213543ee879d0d4613548b989908d470a943518a4d23362a12351c67909aa1fdc3de87dd0f3a1a8c8b98b02a343467c4bb8abf0cf21fdc3de86a31565467e2678a98a33b465c8c1801f2252199455b86630b4e0a944d78a4714fa466e14e848f1e69318e08d8c62a32f007c8cb91998d5a44a23dcc6770a2e1ee43e583c5086a13328cbd197164d43862f582ef21c1465e51b899d232b0a7473c5193813a13a28c8c7ad10121a828c5c3172039462633b8679168d399e0e586b90e4a440a2a6c5190a991a8e35185f30a2e399a099c1330e0a1aea808d0110ca9461e21c87d2a2a719e48a9517d99be31628b9c439097d429655b85df12ed357e2f5913499bb17ac00b80871ce1306631e82c295ef18a428f913095a713542688af694cb0a7418f401f85de007c0a08a910bd629942744a91813e456a532c40707a60faa52ec06b00e2025c05090a494a301b400c9180865b0cb45328a5114b9078e0f18244951345ec1704a53803a02a2196ca531abe0cb2538c4cf1535294e5448aa5091a294a326c06d004644c2196ca71090a2b4a00fd1292306461c35885eb231239c40438c192316456489482ef036e1934548917300aa007c1f5917d065a0b840fd8cdca2fb0bbc092811d077205ac2a4862922612a462f58e71231601ac043917322f92976548848914b9463e31b912ca31b10cc1f5518b85de189c31584530a9e04f480451878bd6461c8c4c02b002e14740785187a2521ac48c184b10bd60bbc738806b010e02048c483eb086602948c351898bd639c4043806b22520bbc00f83e1230f45f48bd80a7004e306408382e120020cb40b58122a30b10342745183a2aa44a435891290bd60bbc07d81b708ea05f40bb86270c56153c0ca811d222e0cb4170518185c60b94037917aa2ff01b403782e4a2fb0bbc8bd802d027a44c243cc00110f145ee15782b100593f8e0348fe2a2f306d408f51778cf619e45844c598fe23162738ce7107e145d60628432a2e718c434182af0a3e18b28b8c4a705923f728b7cb450bbe26da64ccc991f4d45b658385df132145ae5a185df136945a62d08670a2cf03ec8b2c4a508ed441e07d9106a2af10d48ab516382520b8a72fce5f0d5143862a490e10aa145862ef899ca2bf10d4237515d8b0a16042098ff8a2b7067c80e51598bd621da894c6310bd6307a304c4cf0cf21fdc3cb87d10f8a130443381290c1618242e486cb045e44a2273c48b09cd455e4e98474a0a7414c4045155894e44ea8a9c6770cf62c2a6aec7a10fa2406c2fb82b904ca01cc6ae515181d206840bb514f895e273a8a6c1ed056943ce33d90f2a2971d4c19151498f3a203444b4a9789aa133c54b514784b60aea745c6371d15451659785e1135d450e240913aa28318ec61d48fd9f5e178447e513f808a023289ecd230cad44ee07d8476a27326cc2f08b32a26f37d468849339266178447a499386061a92497c4f5132524a64948af709a624ba494c4cf09ae24a289ac08707e544c61229000a25f3c0410d8dbca25b18e431d8ae2a25704a4894c2f905c91b160d186c4a24f18a4170511da036447415c51259f821942890c48d159d23ce2ee85df11e544760748474a2330c0c88acfaf0fca444e7da87daa223012423a510f955e43c44bd4c1998320912886c96d099e25ba363c6c70ca5442e1818b64a073177481c8538a1430a6c8505045887e2a423dcd04520be43d212bc53904ae1ee2884c4371595441e0db817c9833147c60c4af395e62c2c4d9867b10452bce26884d515e5307e3418c1ea20b177c3ee50f7901a43d62f9863f0d4143ce21c8cd899131f6464450f183e63aba828c4d920a139de30786130afd11b673b846c9f7b3ef429f4d59890a10dc6ac50eb8c8e1b02820c2f92081439e7048a9ea1c719dc31b8c3aa1c318a480450d79cee20ba866c4371cfd432e28886790c860ad439a872f0f6e1b0422c853ea18b07cc6f7cdef1f5d37e60f98df8a15f19543f387b3208614fc23282baa1430684191506d88c614fa1acc35706b13c46788868aa0d30bac6485063890e12445675051a0762c5a825c1f30575411628b85f30b8940ee2488fe781de3e2a7decf110f753e662488f8b916a09ea7a3c2b7208a19427a1c6390b2a42ca78cd03505853c4e243891a9bd737ac58a4f0f9bde43fa786c5dd0f593b960c6819105c93b06170819702953ae6165811c9d5f)) (q (ReplayFast.packedGroup 6 0x44344c286a5186a202a886c01f12da43c631b8dfaa1970be431b90cb09aa2adc00f896d1bf5437e2458491150d25ae245849112d53a0682b91511d01432e2f086370d9541b60f98ebf086a07cc728c63d056a1ce43f88e510ca9405e29a8a93191245b480b8687132218f40f980fb20da144475f843508e942be74e853ea0db18f45638df8a02f18f480b91ab12fa122c61d5017977a2b1c6aec67910411f260f987c89527405c03a8a9302523572549c4cf0cf612cc7de8a93219641b2549cfbd0c1614445498ae6a0db133c33d906c9abb01d480b84cf0cf63ef41779001045e357428890af219707cc8ce89889abb3ef46ae89b0a15f133c33d807520db3ef47e7504b871a11f280bce9f00ea2c34644c449236126362ee898c95e7265454ec43915a914d674f901722a62a748258af30bba1a2c3e887390f6e14d46448994a0972a744bd8abb0b3643c280bce9f003e2afc26a8491202e26cc89c8b0aa02f3a7c55f849109aa0bbc0a09001045e19e42ee87a116c21e141e284cd086a465a74fc075003e3a7c59a4fc7a1963f3a74fc075164a01d44da8e9f00ea3ef426a918910413f0631591b09f7b17842ee89b09d3f01d455e4d43803e2c4a697c075166932262f081f3209641b48be4535892213548be87ad21e614d46a14bdf817e107a5dec5e1161707cc8be4af989a2437a56ac63d19112b361ff83ca952745dc5ef8511234a2c22529c4cf1f9d28ae857845f08c23ef22dec5bd099927fe2f085dd12e926363288fc117f921fe726846a8fa7466c39744bb8fa6267203ac075003e2c4c03a84bb163d210e320843f1fde40b225dc0750976210c4ce484795ea134455148438a2219e43e9caf515a21f2e0f9843f0f93192475f47b98c9227fa353c08702f918263158a4886fb01c41be45bd82820bbc1eb91b722f512ee0a085110bba19e403a82ef22b646c421a86270c56405c32682e3200244c417c830f045e0c9400e80a9082a104474f82670d4e171c56a8e1b0f91099e6978b2680eb1f4c356862f003e0bbc0a982cd04ce1ee403a84bb15f22b5c2678a9310fd12ee00f87d304ce1ee4166815300ea190c8a9905f0c5e1ab454982ef235a1f2c17786090f5a202435085bd09762b623e5c6ad131a177c8954075a2a60c6c56e8aff166626a421f84cf0bbe1fdc4238797165a27a4325807510862aba3dcc2670fa6007c1778141236210d4313862b089225b432682e3200244c480b82f9061e0c94529841508223a7c3e5910d0c8613548168aa9154e1ee440547cb96662abc596867909aa211a133c7d320be1f4c13387cb233e28aa558c4f5132128ae356862f14562a4e2ed8c1e945719dc35682ef0f5a20247e387da90ff19dc3d688090fb60be43fb879713d228ac094806f20391f2e13386770fa60bbc0a091b1086a189c31584490c9a0b8c800913105f20c3c192887f09aa2a4c80b8a8d14a61904352880b0f96143c20a84111d3e2ac2549c14105de4004192822f05c60c3c17c91310c9a18bc35688bd0bb6405c529841508221a9c74f8d2c90ff46c431587d304ce0bbc0a082e305f219dc31786ad117a176c3d688090fb5099e3e9801f10fe417c17782cd153a454c18d815312da1fdc3cb826716162ba455d807513d1099e54e87d10bee1fdc3cb87a10d5a0c6c0a98511159a0b240db834305362a4c8c3812900ea262c0f9826680eb1e843c287ad0f4e120c417807509e21b0c0c080bd17792a4e549843f1c3719243e54a9d89aa133c54e4acd959a2a743248e1a90ff1f4c00f91b1086a18742248141168a21fc26a8abe90ff19e431786ad117a176c17787a10f0a0b240db866f10fe05dc240858b01d211a4887512b8d963f1e17c8fc6a21b007c3e986430d5a0bbc0a091b1086a1874315844905c60be416481b70cde05dc24080e9205a20243c184691555342e685902ca0bf210c30e8a489f8f0b2484c46a78b8e417c35344bb899e1fdc3cb8641097627a2515c9e922561a923e9c01f0fa625b68a285df0bba26923e9c96d0252456c8a9801f0fa628ac51e8afb15b245244f44a2b95ba28ac57f47d392da04a48ad9153221a46e48df84cf1f8e133c4f491730fa62a3c21a8a48a37f47244c851b9945228ac516510d92da04a48ad91c722a61fdc3cb8b0f13d22bb2515c4cf234925b600f896d2382007c8ad896d166e28f432191c506061b2a4b6c01f2372456c51582ef22a625b417c82e305ca18ac1178a49060644326aec1f31ab944364b081f3233e35724b6d15b1456472c8e4915b0c5e44343158a4912da133c32186ca92db25f48df896ca21b0bbc35181ab02ee03ec22986350d96135488651c983e628be829889694570bbc8ad915314560be417182e50c5608bc51781f31aba13542678a9d149303ec2538472945f454c4c58995087e19242678fc50a2226ca515c2ef22a628ac5248753064206840bb80e9145d292682187ad056a133c0f9899484cf099c0398178945f28bc0f991c9132928be15d87390d1645548cf4a2ba2a628bc5158a490c92133c21f91cd8a223f128e5ca29145a190479351c9899e3fc28e3c4cf161d171e28885c6a38b133c57d51c383e2469a8adc14105de46c4315915aa38345142ef89a4a37f135473951bd89aa2aaa8ddc62b236946e62ee91448f7713544bb472b83e620b4132872b0f75) (ReplayFast.packedGroup 6 0x59e0b48609003e05a435585c52366050409d84eb084e142c0b384768b930f142e4477f81360c5a2e2c1690942007a29fc5110b890df6207837c879f163c59f4169879e05a486289ae879f1a0c00f83cf0d5e0bbc29f86170d3e18ac0df81690b7a144433c8faf0fce18f43ec877f1ac62a623bfc4391b1d14fe1e787030a2219e40b4877f218a2a744c8451385f2205a1e7c1690a7e21044b687b90a260f3c26887ca908321040b488850bba19e4862899109a23fda442c7b90a7d21060b489770bba1f760f9859b234d1f2e86289748a7f14fc4b681690c7a454c3bf88410f961f74583484193221f762688c3a8f97454c0f98a2b18751dfe31e8df912ed14fe4b6816905de050417182f90a7e1dfc88a89b7168a2bb40f9863b14551dfe8718b0b136d14fe5108abf12ee07cc31b8e8083df19dc33c8aba837b337c3c4416982d206f47de86170c56007c177868303de06fc357869f157a46242de877f13622b9c58481f3086e134429f835f0a2a29fa3bfd189003e06fc17785111692190c586813309a21b043bf87810f3a12fe23480e9097e05da2dec2ef028246bc26641ef9f7a46242de87b903de14445a141ef83de04cc26887a11f8a406c32184f513711ee6315801f05de050426684df0c9b01c48c545bd92f2288c8e48ac083df2b2c21b85bc837b06f400f82ef0d0638442ed87c9156e21048a98b0709a210e432641bd803e187c3dc801f05de1a0c70885db0f961f740de87c9110a13446ae41bd837a26440f981ef03e619e47e38a6a837b06f4587488588721344288867921e61e841af8e1b12c91f2e42089771532144433c87cb151d210600f87dd85de1a0c708862b028213341f390928fa307cc4da44bf825212fa326ccd906be259a0f7c35f215d05a60b481ee857f0bbc09d8a908553466c3fb41ef969246247de82ef157a07bc58684d10fba2baa0f7c01f09be19320b4c01f02d206fc38182be82d305a415484d1156e134455f8a2112ee2a3c320843f0fa2296c44b81ef17f91f4600f87c983721cb2154d1b502d22c1c8da86870a222a64564843715921f244c841bd837a17cc0d48b02837b1cb40c984eb0822105420683f5085612a41c384ed037a3e747d08f9b017e0d3c20e83cb00161de20dec4a90e5a064c0de84eb082a0aa47a841a98c9621020b4c01f035212cc0b481bf057f0afc09d87918d5612b423fc4eb08a7109c28542bf803e06fc35582ef0d0638440bc83e9095a142a0b4c1a912da0afc177801f08a605a423f91a1150111fe8d0867b0fba2982229c67b151a1f7455d42bf85de007c4b681a90fa2114c31a82bf11fa05a625982ef08561cb40c981690d450afe21c85110cf6293457689b7110e441439687ad0f2206843a9847f057e0c82229c2ef003e25b40d487d1096618bc229813b110a221c47ed1a10cf61f745314887a3422a12442c42b0e5a05a62758169081a0fb2420c6ab095220fe2d2866a8fa319ec1778abf0fba2a3a12bc641087e3fbc35041a9803e25b40d481bf0e061f44325872d160e2a645648b0314d210dc12b472d8d5612a439647d1803e1ee635584ad19d51c0e177814105c60c3c32641a992da46d48a981a88c9b0bbc326801f028244c480c801d09ba02a22dec7b9125d095e1af858f04ad14fe3e887b719b214fc55c451588561c0a0d4c68b0e722ac2099c439208901d621784270151007e0998d43026601d400f81a9166214542458ad68a2b007c03a813303522cc44d184bb83da37ba0d4c1a90266007c25d8c89238906a600f84bb12da06a40998515091612548b38a5e8a2b19e47fb44bb8266007c8de801f026606a425d867912da3fda25dd0631c1106a600f8d2f026701d425d862b026606a4590899b03e639440998b22835312ec0d48ac68a2743144c743cf98b21ce415a81f323563fda099c4bb026606a6315853482670f3c25d862b1d3e04cc24889ff110e2aec44289750cee20842de8a9682673a7c1e78e8b02a60b3447e8ebf22a625ec4c789b3108220fc4ba843915aa195428985150fce1f943c187431f6a06a42349173208e0d84076813292f7454c41148fd89aa37e44ba4133831204ca2dec1410b790f3e74e85dd097618ac8d8897b14a623f46fd85110bba19e41e7898b087e2b5247ec97d132a122c47e4a538cf218f461a497b897618ac8d88e9d0a22177433c8a5312d60f3c579897a94a7177433c81f314a618f486f8df89d7f3f0425d4e9d897618ac74f853581f611d225dc53509762c7a29dce9d0a753436313844b22b912ee28886791a1a322429a84ba97fb1774404880b0f661e3c5fe904b0a7d1f7621f87dd1ce61e7417c9163097d343629a8b23958e266c0f98e9f1646166c7874ac79d3e2a4e31e8d0c879f18dc1e74985a1f211fa29acebf15262b1c2458535099e19ec41189849d7f2a4c5638535099e3afc6fdc495091637ec4b54ebf8bba19ec4104dfba2ce25925dec0e908ed2b1e56385351526007c267867b177a26144b691408d6b02f435a4ac78a6a2a4c2ee84cf0cf63fda29aca93003e14d4644896d202e18dc47e8dfb158d23f631b90f111f930d6288906c91fb37e44c74535952614d461a90df0cee3afc54b88fd131d3afe2ee90f0986b2a4c29a86370cee0bbc0a091b105c610d461a848b092225ac54681f30a223afa61ac2f92196))) (q (q (ReplayFast.packedGroup 6 0x7c40f68996a28345048ad516384e607f28adc633151d4546318862f0b61452e318863303e22a7a09bc13706e1451e1da8cf899b302e466c49f193e22c5a8a2c17d1285450e56881b9228303bc48e51398b362b6209cc69b027110c634984310382142a752c0411d4944c611882d6a25b191c8d1512b8e76288a3bec647041245342b0877d0e5d131e26c8ff086af0d5c26383e09ceb03a415b84811ce913ee27d84cca15708ec173460783e2181a2a5c5ed0a953af620a906a9b330c2431e8595205242ac87f4ae783322b9a6c2cebd1b32361275ecebd0436085c7694ebd9d7a088477a4d53809a013c0298d52a21f00ac011801d002a0bbc544510d83a6306a4c2c641130a40b2884c1f11295441618482d0a1f317a411f82e505c218a407282c10bad43ce2f58550948b1a6c0bb49c5948a0c244e24237830a02f411b4e55880a0e0a2fece550bf943c626c87aca1c71aac24f866a987f28a461f8aeca1bf437c2ca859b1655437e59a8591167d432e2ce8b34a193207405450b181aa04120ecc1d9183542be1798178a1270784121508f83060692845c4b302951bce092819d0de5420e0a78130a0db2f6c0925065852a1dba24bc47b092d412e1a783fd06e54116018805ea05f128408f8473033a2efa0a4c1990291405e250850a9fdf17b42a44fc785ea17a47084fc18d56142a7dec5190b42152a0edc1db20f13ede205835107093e865cc86009d3f179474f4f9d809e01441634279858e3d1402782789f370f6c2664607a16a181c29d4f9987ee107a7afc69511313d4607484729e8b0b0c163818b02093d06847902c9e6f19fc2f38c9093e30c244f84f3589a61eb2254c6ab095219aa791c0552302037c0164e7b8c8639ec3ed4f0f831a01b4064908a9dcf06340a44ec582d6052a61ac03301a2055405a8135186a017a1b8c3fd069e0dc275fc0df05811bc601986f09d4b0d1c1c5846306c53a7e28d85d29d3b38643a94e8b8a422312740c4d51f31394617d82d28417082c2b04e319ebe15747aa4e2f8282386e17782e29c331d141694e15894a3322706c43708f93826252846e834b02d40d290c900bd381e1c78f909bf71d141684df99b4a24bc8064da3894a33ea6c7c67d0d8135b66c5855d1b75358e17d82c29abb1e0c8054c4385da310a632c8c5047e449a462c5e918c9223e03b888f090623126a1c57b041d34d60458bfa8a7f177429f45c78bba171a697c6ad22e1300e2f78c028a73173c6b641dd8bba14e2058c2ed03b900ee058803a9137179c44d4b0b8bda2c2a504c67714112a6e3418a9a99c706047034cdf8d5e338a156c0c5055933661d0803700bd097666c868504ba420c8a54cd98f5a1e843a9901b228e0c8a64ac2a101512a8607782b694db12842394a598346135c27948ab94da296424a8aa0900b2014455407f80fe325264cc06b00e20fc2529c3331bae294c6f64c8985fe415a528c2ef013e0c5c5284c598a3a152261ad0710d9d308e0ca811c97fb0bcc0df817c9647067c18a4b21862a06440cb81789617147c0fb854a960f04fc079817a94ff29fc5274b03805a04f48c046a383221a8a509c23104c5182630484870926284a504c67d0cf2282257cc4cf19312bce225847495cf067c1714acb95963c8c70c82551da12b2e565824f04b63852565ce0d04a23b12563c2ff05a52b06839812c89ef135427b40b3807a02ca55dc19720552ae61188c709563009c6114a9d819e041254dc02b004e1a048159065014e2a5e36c812c9523128423b4a8d9b7e3cd410d8f0295033b9c6f64a7f85f6283a53bc2ff064129ae1eb83ea94c336bc7a0838f1e89294e1c68ddc94570b2c09141338266442454d49a38606268a4b3c9671af238c475a4a2383da08a2508c393075a36ea4cac19d0249259e4ca896693973cf46e7821b1e1526f631b8fb6825718dc09549a38612272a16ac2ff205a42c416a4995844208546c5498f9b823cdc10d8f0493173eb401680f708e525f60be817b035640aa4bdc08b07dd25e67ad8f35063a3a924b3ceed1c62369a4b2c309137924be39f880a91fb036c06e862c836b06d46d147cb8f963bb410f8da691c30ad417f8b6c910f0824806488585f62832420c5d7081e1802410c07f02f1205e0d780a900fe23823f4c65321fe44b23eec0f302ed1f2e10e82271b151936326851b0bd208fc2eb807105ea022c601879907b20a0c0fb82ab0132031c016813d02f11ee63f490a68c9b18c4381823f0a3617a42eb85d3081e16f4326861f00e2022c60183d922f6180471785a308660fca3c8c13b05c91c0e2f4867f1175193617a82e122520cc43cc45bd85ea01fc150828088ff059c240847f003e1abc0df82bf0a16109c21782ef09d6050438181790c2e021c1f48a7688ff059c8a1847f12da19342de89af0cf214444bb87910c6e2be44c84791932a18f457c464d88fe25b42de87dd156e454c4b68b0709a22082304ca11091a286a23fc47f136a2d248e48a4a8b7b0bbc0a085bd0d4618ac32685c48b7b0bbc548447f803e0bbc3418e1103720afc3c891bb0b790aa621c84d1055105a669a82b482cf007c0b4816709421a0c00f863305de1abc34f81bf057e11bc224847e8b9308bc2e445c58282133223fc69508fd059e0b485c502ce0b2c30487b9032a03ec09047b985de40ba304c1b9003d) (ReplayFast.packedGroup 6 0x1ac5cd4fc78cfe3f1a528c0ad208910c62558430804b00945284bcd8bca2f3286cc585082617fa5d8cbb10b612c0e1778b0299bf128466f50b18bbe46a2395c5e10e5529460088a50a07f13448b94f8989b240ea7c3c049207d02be05791ae830f061c8584327864e0cc434f4ddd8b9e401a693cddd1a4e0e6486c4ddd9bba3e1c1d2839d1bb53e1e7c383ab1ba537766ee8f889fcb3f947b451ed8bd647728f5c4f1097a105c1e283eaa3d3479400f51e78412158a8f2c5ef183d478e29585aaa053191c81451e18b4a22528efc1a306d1327e24f84728e031abc1798701193d477621583ea897f10e425f51db8a323d5a675c64b19d547662f78c7aa3af143c8964f9584123c1a6eecddd1f29453e2d2914ea3ab2cfc2f98b42a3a717ac8e8c3d707e1473e20484328ac3145c2f98560900b06144024a25944a03bc48651cb8c0217428e4cab10ddd0d561598354a38f179c60f51c58c7a276a6cfc5e51b3d470e0f88fcea38319f43ec51bf87f2107a8decad30c4e3e6a603c48b180d428e0c181a68c1b143c322860c9d270d547fc4e918d5e22f250cc2fb06122862068c0d10de13a3e0bc804502ed1666024804702f5164e2f48e6a8a0b03640a543cf8a0a0f3c2cc859316550f3e1e78b349ad3179c8514d6783e246e415d4c538922314a6b2cd651ace35a410b8e929acf088410a8d669acb3a446b2821b1d1d46ee2f4823f05da0a0a8dccdf50a79419e038840d20cd46de21583f2993f1abc1798c9e9bbb349c1d08ddca36b1364077846c84c3098433a82b4a36717b42a747338e6645328d8c3092201469e25e83c51a6946961189104a333067c27451718bd208fc2eb4ad387b62f3a552c5e70bde007a538cad314e22a928a5c0c50119437604383f0a1930bbc34190958c661a7a154c67b055125ee2f7897a9d8b03647624dc9817637222c6c2f306811416282858d1505210642085faa04f0f547e6c5e7181d3ace1658669023d286e2458491143538ae27c8fd89bc3076c82a82829ba3154c1084dc9851a427a4f7c3f9071227ba6cfc51b0a9d367606590dc9b371324275457d8aee15f43164d9387f60a6484f4d87816e017a6c2c0b500bd16d62da843283c307841254d738766216a6a3c269054d066e0cd81069a870fdc1a483cc9a770614145876e9a57102427c84e89a53138c2334357881a0d5a2b5c4c92005159e2b5856694cb29943aa914c9a4f349c6eb83951f1d349e1c4838f1bcd27ae33c89ea938b271417d8a02991f28fc17d89fc93870c0c18489c294ff0c0c4e249a3934629fa5f9c3091381234e17688d293d719ec33e89ea8af7104c6a1857b00560e125cbc17114bd1fae05687ea94bf011408049df948a263e318862f131e452c24381f11629263e318862f0c66120c245917091c7121c52f48dd8c5e0b2c66948db91b63b7478282171b81236e46d821f043235e246dceb5044a362a46cc4ad0cd5234e173819705c11f2e3e5898e90df10e464784bc90c7096405442e99a760ba46a3821b1c790ba6174821d1a7120766c2886f103a218c6c2886f103a35da464c9df05f62892437cd850446089410c8d8890c708746b9483d872a0e246ec4019803220f45cb452f8a5e3f1242fc2ef212a007a41ec83d22b200642ca88d8907b21ec2cf80188bfb079c78844c7886e121c23444a981de131a1d8cfaf204a3eaa1b4c5fd112d0ba610f82271c6d006612c8019014200944748ff903520e12124c5e9049105d62f78fcc81e3409c26140218b160e6c1d8401981e223a4010809f044e006405080972192162c8d382e902ea2fcc46e8e7910dd05d62c58597234e0ba4050809f09d212a443d40218b160da40ba889500410da604f858b00de01b48d5919906d1207610f8227044a3aca182c5eb193103c6078858b103a0c12301cd290c06349c1278d2a8c07094412a8d76860b2364078918b0142180c011820f1bc21564182481d812e006404f80a12192462c2ff858285d301c4036861d099903c640e91a5013e162c17483050ab2232446d88dd11c6218c469885f107a03c418b483d9b3a46ac41e91c910dd217e04f831910bd218e038806f10c5355618486ca91c70284300430581421804011820f0609218e2f385d4860b366c2aa88d885d3186c30f8023041e027c037806d06d20ba442f8863014201c4037830490c7234c47188630ab20c246c6485f9c56008c10780a100de16cc3018d551b26361c2ac88dd0612217a6c3cd870b82366a6c9cd9f0b8237426aac023041e01c46e48d55057a364a5f9c0a117e546be0ab81a6903b23a42c5864b014220745f951ab80de01b46ba4d9d80de01b417682e49aeb0bac1724d299a5235d412d8d9ca34f028404f84eaa34b008c83c8d91002246926f0cde10aae36428d2c219040235fa115c22b0571468e251847699cf339c5f183ee856700ac01482b29adf35bc7ab51a18bba470a892c029089e05242664903943a135c48141dda24a07728cec2ed04d640040cb80a88c0f1a242cd8606a337135c26a8914a32f06dc07d8470a31701bc0388b7ea2fb147c0fb8f5681d703ac15b516389ae1eb28adc63122c5450e5c68d15072a341a522d15b148a18bc5754a45948a12448a15177817202dc65b517183e22ab28b6c40d082a17428a0c63d2169291624080e9023e45040ca8a44932f)) (q (ReplayFast.packedGroup 6 0x464148638002218a09cc00102712a260008a88992b000464a4d6580023af2581c001160506d600081b4977700045dd498b8002262a03ac00100e9205e00088169a7300046ca4d33800245ea671c001230122c600088b099bf0004835400580020012668c00119bd309e0008c26835f00040d746fb80021bea054c001015110a60008428805b00040164c0780023eb25d9c5dd14f924362f0896891d747648e3847e89b700040458471206e34d4787817a858b0c7c117829b0f31056672882fb058a338c19080d502b204d40a884da91cb17bc73548d583e2143c8758d32917f12b40dc8fc0914f0bcc79b48a18bde022c141488f85da381a444c23f224e45c243ecbb308e921e633b8a8485bb21e416e8f9a90f3179c1ed8ad30baa14845c74871882a13a2414c51b1ad11afe00086be897f17a434f44998cf63f221e0c00100d6297c7d6846e84bb0d1c1b141cf81d242ca000c00110f1041621b91c082030fe460640a581de435a051c21516c5026632183091a1500060008e7c80ef135425f40598bd2174a000c00100af1abc0e1851480ab085c72d401da1c6127c30e8472801f3bdc10b8db4800321e40008889001e01dc00e8054801f38a4007405580b212941df401d8b4e0b2a007c09905560074007807710e2015c165872d117e35940d18828803b01dc08a801d023611da00ec0011111006e17a80a480030004007c00f037239f2007c01b053601dc438805700aa003c00e80a3039e16942d38eb3040203a446a82b71aca191c104872f063a3c62052c08b0bde0a12051c05901460f042158e7c814701dc25782ca8037228403b809900b2015c02a82ab059612bc73e81a9003623541048e5b08f63bc200dc057001e00746d88ef3042e087c7688e851e9d000605284550146026402a801b001e097447284af0202047c0e284ed000204140778828820b1154007801b020202641558057003a08241748d390b4e08841008e348003003c00d810101320aac0008057020a082471b410590fa015c02a82091cb6362477980cf006612643c987950dee1b4c082808f811e017a43ec05900ae01541048e5b1de211ec779425d91aa21f412e81a911c9097622a80550036003c7f0825c90fb12bc472425d8202047a0e7c2cb00ed02968fd807784ba21c447580a5039e22fc43e8c070fce410c02a807713a6047203bc1a1117e21f460387f10eae01dc02b83230536229c6f741cf90f2028c04c8055094a073c09280fb0389029602a8879095604940dc890d014a028c6d184ea8f5f134425f425d90f221c402a825d01d2223c45f8123023a12040d087ae91d723ac47247af80ae3f0c3d387af20861d5c191829b056a229e0f38966911f03a425581ce84bb115443c88eb2486097474088bf00aa490212ec87111d621e49218455070e015400d88a7024a048c48681a1172e054c0dc88bf111e13546df8cd11c3e09743fa5241a4820492921c48124863e2c26a84ab117d490e45384ab21ae22fa920c1b9121923ae47588789a33192c33748eba482169443880a3062e015c47588d506063462920c8790faa39f276fced91d6a157476f50938442365a410c1bb10413e5e12090009c0f08fc44982e4907b18b416f90928dd71bac6f48e071f2d1bae375883d1bbd48fe76386691da1434e2f590d2a47b079c879500f8b4e128c335869519f925fe30e84a3201d25be4b5897f090e25ba5e9c06d17a5432e865859b0b3e29d2865d0cb1505380e03180691c0548ee0978842a47326dc14e8a4ca46f121c570523585da0b82919c29d136948c624e8476a45f3eb423a509d868e014c200909ca45b46a4239522b88a2113c01652298bde46da798cf3108f63982913c3fb084548962d38bcca447064c28552218dde153a90fd171081e231290ec0470401283e33b867d141d486e7d98b2515d6120c55e52198bd214a411e85d28dbf0bb411f86de9fd313640778f1084cf099c58f490580de3fa220fc387083d240604d80a708651b9637289051201485e17582e0a13f1004606428780ce0a1c84f5215819610ca8ead1d5169102466ad809106e11cee39d822ca42708fc74f46d98332103482680290db1484630f86290b01483e04585ef1ce144de0f88d250b2244da906ce930b11482e23786271ead3a760948e9c83bf0adc0ef8e5093af0c0c4eb46398c72165432952098b46393a74ece9d0641481e28b912ca40b0b2c090520383420da2900c029002e04028ffc1e71c9d2436007801b121947f631e90b28fa704bc3e982b6a3f7193c16546e5920a1b92486c1010245241617d83091219240e48184d909aa2412682cabf09aa2c9a51acd05146923fe4ee80ef11fd27664ec8aa111f547e65a285dd166d47de51e91f58bba291a148c29505223baa3f1c1e70fc541460aa8a769c9b393415c4fe7926a2aac7f38b34991f2abc82889389387270c64751f38c3e185c312862b03c147c6070819aa3df0c2435251e986121f6a8d7c4a516f146a607a80fd005940768bf901c815f060405745618c7e15828b9d1c723d130d60c08c349a57067c695486f89a221ba41ec393107944961eb9124a1f30bb487c4a138bbe284a83bc1c3205d2f7e1fd8bde80ff0bcc03f447f8a5611fa0b3c52b02cd31d626c8c74a08b086c83b4d5b87fa356a675c6ad19d5164e33f85929737) (q (ReplayFast.packedGroup 6 0x29348d289c88e4f17747d787e50cf218f47148c3a8d7b13d425a44b7943e13d44aa44b58086330428886790c7a0adc0f58ad51f3a0d2c06986bd0d761c9c22384b5096e14fc6198e510526440a2fac5dd0be93c5621b8d508beb263428881e70b91082e28b85f5041527964c38f1513c947ae1c0835308dd3c663278f1890430bc4410519b817e489a811c6af204545fe357923a91130bb444451398a3a460a701c0651c050b6e16d91f29e83133c8f54e2389aa388a6c4c6771e81314e26a8c5291b31aac46c4d3b80d6362205dc0bb1a753c8e8bf8f229d0b19f47e74a89a2fe2a222e4c8a10b9234d24a6c2fb1299195e32b87e7208619e42888e84a17b04bc7284fc38c7a3d1a72dc61d1cb53a0642d83ea9993005c9164a87a1ce33247d98a869c53144481c84590d81332600f90e698ff2aac8788934950f496c26a8a21156e25dc92b89dc9227244c2698a86924b133c26b8924953f46b454f4a418b3627e2430d0bd199a1b0c81f4533947a3a04555427b9f8609ec8cd8cc910c214cc33c8a410bb61a244b6859b22ce0bd40458aab245e3ebc63f84372271290631e916710c248bc5208e28a337466c66451cf8d2a1a5c13e519b895610ac920515781f641da8a9cfb5112e2cda7e1c27b1992459c66491590b16484491e8dee9ce7237c66088ce9c53166c5554cfd824a466c0cd48618b362c4a299c59b165d131e255886084f7162c2638533199209ec24e83c2898f493c6649159098d21863578860898f131c34486870b36499a263c59b155624d40778aa10e6e1e1c2638ad88a6733f4299852f19fa14cc91b8cc89c2b402c48e4cfd9992439c92292648a6733247e1926922ae33242998ff7180a454c0748e14926717ac67e452f8bd639ca13dc52f0b16460c28f90f30bd638a4499827aa18b42947c491608a5f49ac71491cf12da3324215852f22ae4314922c48119f6498a862d0c524c226728abd24524c914be31e868b0e7249b415a91570a5d49b69228ff6a4d733242158fc2a4cf2aac25489349c5333242158cc924ce17b47148cc9246e499e93392698b364912933cfc31992499660284a517793f0e2cd8fc2a4c7498c49684d315e9498e24584d71239498626784d7124e32e492fc0e918094916589848b15b109ee664842b04f648de8ac924e84f709ec873d0e7122e135c55150e789aa1364496427ba45e439c13d52118b2a48dc55949659556121c56c427b9fee19e413d8ab69193277446482ff12c9466e09380d70249439e3278fe70a6714cc6f75063832e0c5a62cc62b0c3e31e490841058a2e041253fc1450c562b9a0a2c1450999271653f89c493ff418c87348f391e630444ff493398b207ea479c8f3126527fe4ff89710bbe2aa27e4d19b1f922a7a8e7c59b1665332666491ce88b7116c6024a4189aa30ea4aeca410bbe257281dcab31636491481d893a9c33193c70c51858916298a664c59f0b16193c8c28e1889f713ec664525d8fee376e7da88969ba717bc84a44ff965e26944fc92571479008601084ff1ba60e7c6ed4a11942236f41cd8f68a26304bc8984dfb9bf6202292dc01f163e28dc4ce925713e909ee31e8ff704f619e4077893ea4b329f42ef89689c6b1cbc81a900c828738d40a184cc951712342498a8aa4af08c41d84e818c7a3ebc6088def04f61fc449a81e701d23a0222dc45b15a9409681291a4a4ab410c8a65253822e046419f525181060fba927c59515c22acc609893aa49b1654559524b808e01240be45518bd615427e5c6af1f9549262f688baa48f19dc33c8b44a48b2acc26a8b1aa4872cec2ef89aaa39f167c2ca8a78a2f73eec8e74c59802615442c58c590c6200642a486270c42186c8bd52418b160f0a714c4a51c51286e50d8a27090e2872714c58b18b200642a486270a3e38a22a8c58b0aa139ce00c858b18b2434c2a4851f1c0d391e04e80a70389342e17f8e72930b10dc26a8985114a342c07481031c8d441e1799106a477128443044fb889213ea8c9c09b232548be917859b21cd48be2cd9062a45b0224738522b8b3626a2906c46f0a4b112c70384768a47149429151fb89d2066426651a9889611ba291c6270a4638a28cec27d243a0a028c0c637099e40428bdce1f08e9449e2028e92a143067c054508d887e1f4e26987d2a0d7134c91d4c1389b2304a833c4d909a224927f0c2b50eaa43a2599c6770cf22cca726c43701de39342344fc395563f247e18b129f93466c26c892a9f87193c2488fe698cb0bb46324e19a19637c43f390431a4a29d252ac3090fb604bc70c880891c7238c52a4fc185ea3eb604581789f0f14bc7e74f199e322a0a740c7571d013c6686589d523622a12787c12f09a61fdc85c87e08e0306fc6bd87009be318f43294a19921a29d24ebc5f9015126ee4eb8a191375102e2fc8df10816303a4ebc2fb13ad3bde21a8f509cc304ec64a4e599cc239641108d4e9d7b00dc0d242359c4200c405682349d670ad415b81e701d23a02742d15715a93a0623890a1003539f617a808b12f9228617a88a0848f091c13e4e6b85663a4a72dc6270c56483271bc0fb152118ee31d89da800300049174905800224125e9c00117a538d6000922a9c5300049164e1f80023e1a703c00123511c0600087009b6b00048334d9d800242326cac0011b393626000919c9907) (ReplayFast.packedGroup 6 0x57e54f91ad09a22bc2069ccc10a7e30cc1498e66801b2bc4269892a8007034c24080030c7a09ec32987e72086450415b81e7001a482c0af80eb1542124c488415f8c7a194c3f28481241617ac3f687c10cf245642a7850d0d82115c5478ab308f2479a006c63d001a09ec32987e720860adc074914103ce034c24080030fe21d5c33c864f24163acc0af84b701d61184249925913b5057e240920b229a25ba075ca8f091a296a069c0d3000603ac31e800d04f6194c3f3904302be07ac60883b1a29a23da0f5c27b0c7a194c3f3904324750736255915923da10ac2fa415fa282079c0af8c11039a077628c91b2839b247478a893a82bf18f432987e5206a1f9c82181dd157d034e0e681b901d6003413d80d302be134431e86530fce410c3f887571d66078c31e86530fce410c15b80e90fe21d5c75987e5206a390c8d281dd86061b1a0afc63d04f6194c3f39043056e03a43f887571d661d0c3c186791876057c2ef82ef1c861ebc4c840d38c9e073431e800d04f6194c3f39043056e03a43f887571d6606e407586570c7a194c3f39043229a034a0e6c1dd01d6000c31e800d04f6073454386791876177c86288f6839b450431e86530fce410c15b81e70fca40d432782cb0d8e0bec47f81670d060adc074863d0c62456481d91b30412189c30d82c7039a040c4b38cc302390776075863d001a09ec32987f10eae1f9c8218eb3003e2a1c0afc63d04f6194c3f387450cf230ec2ef90a513ca253c21b83b10b722b52069c0d3129103ae001863d04f6194c3f390432282490415b40d38c7a194c3f390430fca40d4481400384f6034c075863d0ca61f9c821864f00060adc4ff80e902b212dc0af8aa11e25057e31e86530fce19e45be8c7e82b32a2c47140eb81a600342e484ff09da09ec32780eb02b21a247f341598cf209ec276926701d718f432987e720860adc8a0803f0fca40d47ce87f10eae1f1c3a286790bba14440ee8cc1088642c40f5872718762b5407584d302be12d42208159138e1ae418087250ee6440c2e38acd186513fe0a980d3001a09ec22184ff0a6625b227fc5c90c7a003413d86530fce410c15b80e902a6110c0dc80d30fe21d5c33c8c3b1d662aac26884ff1c862bea32bc2ef02ee18260ca8eb88b931724069863d0cf22a4c7e48c3b0a6623ca2e4c00d0c7a09ec32987f10eae1f9c8218eb3003e1822221c63d131a077402186530fce1f1c66085110bba1f9481a8745208619e415b81eb18762b543938f9d0d7a11042218b5481a7034c32b863d04f6194c3f39043056e03a456c91650b91195e13d800301a7034c006863d04f6194c8a987e489ef03ec27b40d38cae128431e827b0ca61f9c82186790a22034a32bc27b0cf21b144b68657120e195c362801f09fd195e13d86568d8b09ec00686570c7a194c3f887570fce410c33c864f22820adc07482cb1d6645942d88907170a2e4c36282211b81241e58992111269182631e86530fca40d43f3904322821824481c2fb0d8d18268a6910881a70adc77b8ad4801b034c13d800d0c111ece182917d24191d8607491fc8e63128423745f59f6e0eea082c2ed020900362fa800c8d7719e4288915f0d8117d613d84a1177a47f2006c5f501a609ec00686090c7a28540e7c6510fce410c15b92410569003606985f504f618f450a86510fce00340e745f581a609ec2fa86098c7a194c3f3904312162a8451045f581a617d432784a519f617ac8b2846f060a112c29282cb1ce245f482e907b194517d631e827b0ca61f9c0e7863d04f6194c3f3904313a645920e7c903039e19e478641cf9462287c7c48906820b0abc11d900111a61412069c27b01a6041471b81b90c7a073c30486510fce1d142fa84f71c5247cc31e86791c86276c2688a2c8beb18f43988650820b38dc0e78609020a12ec4aa410585ea041451041cf8c7a193c0e784b68b93123470c44f7837211c225bc1b9095648140ca81770d2e14520b3c5eb1c9104160dc80fb094205dc0ca811e81a7034c50d863d04f6193c32887e7208604142588167096e45344ac44b78c9e0bd4045925f02f60654515416784f618f406986791442314c51485db086e47cc17a85f4820b059c13d863d01a6286c32887e50cf2041450e8a27086e4564519851721d504160b3827b0c7a034c50d86510fde1eac3f3867922b2497c5108c53096e177c4ae801f12ae04144a344b7a06e11c420b81a109ed059e06984b704f618f450d86510fce1f1c3d98a1d144e28c451a84370a22433c8e081e7138217240b344b781a6286c25b45f58116388a25bc27b0c7a19e425b8a1f23ee314a25bc63d0ca21f9c3e390430cf217742fa8c53096d034e06991671429034e06980fb1ade111e0f38dee81a709ec006c6571479000e31e86530fce410c15b9141007e1f9481a8f9d0f8e19e42ee8511198240e40f5800321e247143ec80eb09a60d2c35d800d088e1d842468362800700fc32987e70f8e19e42888cc1207207ac3ec80d30696000c5ae494d84f61b1c8a6894ca483079c0748d6e983323040b0882a8d8f18f415a86c7042a306291ec29d130d48ee8a68976a46f11c4917ccc3003548b61dc85b08507092c14140f781fe03dc64152279ade3d5c07f80f7060a320a797c21b1e5d484626b8b4ea3e7177c4b051a5941a495c4db4e2992c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc3da4eb9808e452a758c85b07e107960f2846e942328441f84d699ad22b4c7cd919303322412750c6771ccd27a60aa89e89ccf07cc7884e6193ae1602728c06f00d60a02726c23b221d12fe33f84be9c9302249144e4392aa0f6413783f09c53179c1f785d1179e02044824e239a0e33e41c78b8c942b28542e84e0587b200b26fac08b0bce006c5ee83f290e30bbc2e2862710e137ae08d811908e110b62169048947316241db85808fbb148451c413d827a1f7255dc2f302fa42bc0798aba95ab179c1ea8ad486330c6419f43798806355a1bbc37906ed1a9e07f86a69bd332cc70f4bf397e61b7a6f2c1fd103928e64eb8a3881f303e43534dd587aa2eea2e2c3db0b8928e62f38a390ba121c61ed8d6914fe21c2659c02b196516f62de8bba9b5736ac58144fb87b613ea292c4a50a4a382269bc9f71ad21d342f88d36810b0bb411f80b12376255403580891a662a2473680849b9f143c8754dab84822a220a1c5210bce0b746aa83db224a3f34569823d005a050c4eb8d3924a1166e2cd84569b07015c78c4d75885612746fb92310a160d5c83d83ec9ac319fc2f78e051176185c3098d3a88f311e47e14d5b93a632e26aac08911350b761ed91711112189c16e4d3b847e310c90f8fa917752bd657a84cf09a624b257acaf509ae249a4f6c23f13d9219e1e288669a6f203c6d24d31894233ea696cff10c0a42ca68cc59123ad082e323820a8287004c0a144db85ea136a4aac52712a925fe4bf900e930b19044c243c18c823552022c045078120f6876883c8287027c0a14d0d89b23932042c0c31a7501fe2f480b1237601fc035808517e62eec90f86290d7e04f46534c7f9f122aaa629cae709d12fce11f88891aea31942078e6091a717a411f88c511a6275c4204bbd8b362cda5c9c59b134920b66fa882c970b36644a54b7d84222072159c2b306b12d760f68ec695d319dc33c8ae896ab0c445308d7e81ef189c07b8474968f23f491045a38b46153245ac0ef116a3d1a43fc0ef10fe2a82584c977154223da4ddcc3f13760dac4e24af183da4502093c1270246063c0834ad588120faa566c69f02fa2b1e0dc86b0953f1abc4ac4a958b161db413d41b38366067408f4a93843e3bca265cbdd099625ea3ddc7bb13392a1e69c83f292d7251c4a4896b09222aaa530c31121de3642529d233149528e61ea80a883d30d3c0f48d5a946b08bc519c3c516fd23ce2d188f2946303a42dc4a2b8852142a513cdeb1559287e31385d08b7332e42dc49258b162f3413d400d924a00324a4c9e516251bae53089490dd5141611f8504943b2d0c2ee8b34943700540464979a33225e2075cd6101d5285620a91ca9423452c1f5496b93ca17844b5494f93f217844a749f79ca227dc7d549dd93ea13544ee4847a33e211a503c9610bc228f24bac97506062fca4fbc22f025246f2282d001032e14124f6c2e1062f0c5c0cbc2e1032e40024a3c947136927ae239861d1a1927962f0899c92af27ac4f289569233134426c891893d73df46e283991efd27961d2838b1b8d271e29090590bad27067238d5693373a841f8499187b24772133c98d09aa099a4c6cabf1a5a2ada4bac9f705f628e24b7c67723210dde1a883772395090e1218bce92bf179c1f9495d8cfe27b24acc6810d3d255e6e6838f1f0525561ec8bce929b0cec85749478bc22cd2471c5e710811d6e34783f2874716c41d146e787b22dfa098c181030604c4102875a8747432c37f4397928e238c1d783a307523752199ca5306660e5c373494987420e5479f494791c6251c1d2839d1bd1251e6ec83ab1f212506202843291c7238c4a0839f074237b24a0cde7074e3e7a48acee31e16085c6e7490790b6416c440490393d62d1c4a08a071e1e2c2247ac8f51b151b163628a7c8b931ab468c45599bca17222aac5550aae15647b745559dfa155478348f59dfa0e5478048419082174a479c85b0ada2202471cf931f1e0eb46eb485f90be3ac46c1821b1da1217e77990931d751ebe75a8e0f04aa3baa2b8c5711d251bae6d583891b59008601086ea8dcf0ccc37347758eee1dc41c487748e4f284439346bd9fca1af48608dbc8ee717ac84a47279b823ddc1ca8f6c8b9317247b246c78b422252362cd3115091af67928ffa8caf10dc57645f580e20fb22e4cdbf071e3daa2e3c343067e44cc18c45b99ade0c142f58af31ce2011c000917d011a027406283e1202514fe8338a9509a62452299cac720a20ada25bc42b206d11861828d6f1eae03d407e8c82839f09ec8e2400388c2000c31e827b039e450485981e701d235bc69b447991ea03bc4ba41cf8006073c23c84610c7a09ec25b86530fce1f948219035129a18f413d90b301d245040f385eb0372217c17781770d4e04f427fcc830a9d12de4af863d04f6194c25ad2550fcd11e623c8003039e18f413d86530fce410c3f29035129a45344af44798006073c230863d04f6194c85980e90fce410c15a81e7003e45344cd88f51f1235bc4ba444380de01ac85d41cf8886000c31e827b08c2073c69b90b2839f18f413d87b30902073a230c00308c22cba22bc63d08ad118631e827b08af194c3f390431a491116305846a888718f413d84430ca61f9c3f890430eae3aca221c003148d11066b7917d03f200020f5c5170be644b2069c44501a5) (ReplayFast.packedGroup 6 0xdf462e46e7a49607ea1bec1f103da269a106c4b90d0219fc341820d21b643447dd837d0259083637384470d02188430c867f0ece0834487900311f216243ba8771071a1bfa3b3c6e7088e1ba456087670d02188430c867f078a400c47c85890eea1dc410e86ff87161bfc3ff87a28dcf00ac83c41678c9e059a2e6c19f0009156e3259168888f156c541844701d617344888e3710f1111e373858b0ab62a0c70c827b088e1db243cc6e714de156c2c58a831c3209ec3b681e7230a37ba373ca850ab62a0c70c855b150643fc3f390430dce1d460f382b48dcf156c54190ff0fca3ed47ab85190a361b1485346cb80ea40da2e6c6cb0ab62a0c13d85cd14b613643a845cd8ab62a0c13d85cd14ea054c2dc80e90dcd203e5b682b68dcf1b9c2ad8a831a5a134c26b8a691a6229ba373c5cd14ea054c2ad8a8310f61b2c92c827b0dce16e48be80e91aea11bc240913d03ce059a3a8c0eb11691b9e2ad8a830d12296c07780eb1f151b2e2e68a750a36156c5418f572306079c2c591408d83146c60182ed047e1b9c6998d3b13d917362ad859b1505156e54286c10ea229bc53186a510121734488855b14ea18bc3658a170d5a417c45388eb14b62ecc4ea84d521011b2e54286c114c61a9440787571012410c2e689110ab629d427a8eb312d117360a9875114de1b042e6875114de135c54286430d96477c50b46cb894e2a14360855b14ea1ab46788ceb1a5e186453c858b0a1e1b2c48685db05e242523a8c55b0ea2285c25682c919d616b43394751895a2a14321875112221aac360855b0c5e21e44ea91d914321b2c26c84d314b633ec53448798ea2244454288970a6714cc40747518d561b042ad8a75150a18bc47589d50c861d445318701142e1b2c71b8a5b086e13446c48a690a1a144469b8a7c8e030b2425687008ea32ecc7e38a188d83156c53a8a850c5e0c0c1848a1713aa1ab447588bd14fa156c53a8a850606285c3a8896903e60c244ea82eb0c8621ec488898514de1b0452d82c919a11b06288887901de0ae439786c1086e298a4c2c55b14ea1d444b481f3143221e426b8fce917b2a141818a17061227541758f368ea31d444888a850606285c2ad8a7503e20c244ea868305d61ab443c88bd17663fa46e98a5a917b2a141818593142d1d465428303142e156c53a86ad0612275431788ea8b9b173452d455b94c63c9454288bd13aa0c244c28a170ea2156c53c85a11e2628bc34a91fe8ea322f44ea8985142e2a141848f2522261cbc3a882b714ee03a40d08121020639ea4c2ca85117a27541848f250d5a3c4c5318a791de21b24779455b950a190c24084a714b610dc352892f1b12202c2ad8c1c917b3c9454288bd0536397c50b83031e76192c8b48481094e12b45318a5b130a29ba79dc29b1cbe285c53c88871509397e7928a850d5a0bac19e8f1305f229e46efc209125d22f6792862f1cbe1ab47898ddf1e761b142f288bc9bbf377c4b48f251cbe1ab47898a7903da08241088eb49e77298c54281e7056a1cbc7da88129bbf3c9472f86ad1e263d1c82a8f3b1bbe17ec300851b243d3c4e3258f129bbf3c946ef8f3f1e0d3d1e2f68f251f7a29e479d8d9f0bf608447ca4e5f950a190c50b83032216397c18f81e70be21d4c82190e10bda484c7de86c49e7f082453c492f8c860b0c49787da9e7717c490986c49e4b3c9453c8a850592285c443c8870d92203c44b4f258b42153444c85ed209e3c8628c85a10c9641548ae4f158412453414e912a9de30c248144a13853a284a777c27b2281377e2f68898942707b433aca130cea45326d6c77f055536a67878a3c9b23113409345338eae1ce43a685329b1b07e40fb802c86bb36341ae8ddf043a36421aec22706b936367a48dad043e3bc24e5c9cb1b1a089c10f8eee9b1b36a410e8d8c9e13019c149909c8db70e2436d875f21360d1c4f783650aa6478a721c69507e529863a78a6092b707c40f6895a8b1b1ab42c64be39e763c2410d8dcc8a9716842a5497183da25c25e1c27b17850cce1cb8be3066538a6653862922e129fe0fb85eb1c86381c22045c5a26a0802272c2ef0d02179c1ed85c514fe185431384e51c513a6682c8b7e95ab146c8ac85eb23962b544404e6b83da3c4272bc85b1caa0faa5e0c1f31781394e7358ff89aff164428785629a9715b482d4d4987ee1fe2530c389237d20960338824862300dc02f8cd9016a3a6202ac0550622352410a8a6108f6352a6a4cd7f08f63522188c3110442086c7294d4d92ee0a7451040559e2a11ec72b80551a993c6691e8a2893771a0c189812d078a1bb44dd88f89bff08746d846a38d4637fa78aca611d991bd637a8588853f105414f4f138b4219b2787c29d13493a065ee87989cfb00a404591d31cf935d63138c03180d239634088e486ef10ac24e8d7524460ddc27546eb9d021baa6fdcdfb0d513c3633f85e51f9520a60f38d9e8a3f20a428f9182905344e470390d284cf17c441482669e1709547904aff8cee19ec57f4ef7a3e6291a49cc93901de2aba535cbeb14d53bce40786a49dc72c9426a8abc9d4317847504eaf83e23aba34eca3709aa2882213c6950d3a0d0a1bbc5e707aa109c1f5435b8bce0ddc1ec835a93170f6469a40ffa352262c07f84769d770bcc0db80f88b9b298c54285cd1221243643c8969121a)) (q (ReplayFast.packedGroup 6 0x2ac6c582db10063c1c300807500e631ac637857506ae0fb216dc2db0ef50d5e4af835685f70edc2b88b8085b7099c8638a50851b099477f42679df601d478080c58742362a03dc5cf05b60d5c2b38d0880eb02ac0628e0f1b1600c403d805f0f6201d478380cb1dda362c0628e0f00f6411401880ab00be0e1c6a5407b80ea3c1c03d8d8b0f620e1c77d8d4b074e3c1203dc6cf215a01d47838d8b018a383c0658eed04b201ea132c15302ae3a0c06c881e84c70b0474142598fd600ec12682511d6a3774775407b81963bfc03d8efd088e0ed43e5407b8d9a1d8c03a8f072096154c5c7407580ea3c0c27c919280eb02ac0628e0f01923a5477d8d8b00620e946c286cf215a01d45e88e8280eb1b3c85686cd01963bb41468d8b009a0314707803100c6032474a80ab00ea02ec3b78ef90306397406f807b00f209440a990751dd501d604d809707fe3bfc26480751ffd0786126807a8377065472e415f97ae2f5434f414d82be05340dd415fa1ce057c126814d003e27720a6c25902be09348738847041a07844ee869d029a27dc3a3901b09e9096628d81e102be1a240f6914d0e6a17dc4238ad3045e098c14e869c837706ec0f0815f14261a720f0c84704b2439c0af824d041a078432782670d2a0bec1ed89c70c7a09948ac8551065a19443f39043229a057a17dc1e104f6166c12c815f029a456417d88ab09750bee873884702be093410681e113ba341481290fe84cf07842cd90e7108e1a0417988cb0299096612c826583c2181c0a642599a0a07840af82591636165425a90fe84b3211c682826703c2135492684e7151d07860f08ee321ce211c340863105e61ab437141e1829a439c42382f30d0207846488ee283c33b8c0af81f3108e0934873820d0bce27740dd823103c20be45b841e182be08c487381f30d12096414d858d03c206b439a85f70f8a09946198073078a2fac1f6425982be07cc33a41e189ea057a0ddcab709aa2c7a0afc7bb21ce057c12c808b1135057e0f090e70f7606ec17d8a710b36057a12cc2fb04b2166c77143599b6a1bec4bd425983c2439c3dd81bb05f6096413d82fb03c2439c3dd81bb04b206dc3b0847085f71eec0f088e5108d0b7e0bd822f1c4d0a4e0a0888e84b32ab426a8b1484970bec16241e183c21eea09fc13f08a23e6a106c871003d078642390e704b2078407382f502823eb491786a31966166469941f7a1b216020f4c19d17d5078687382f50d3a27740f084d505a62c9a0f0c2f505a62afa0a6caab09aa2c4a098c1fd054a3b4a096c64b0cd503ce029806903d1024e1ea814d1101002633f86830012024c0fb824a8127189431086190c46229a004c6211eae1a442f68c9901e600241408bfb07e6100c06580a880131a040498fd30bda0fac10686810cfe17b41f59003078a039c5f490730ee2420c00486e90dda1dd447c907f059e06240f040938262039c2f6812d20e60fac049820d93ce170a049c6810cfe0fac80183c50ee2420c00486ed0eea024c47c82cf03c32fc4784413182621d92096c3e5158103ce05380f30052067c54b40f38bda326407386911b1a03cc5f48193025a07840cf8340825b0f940cf812c83c32fa40c9814f04260fac1e2835103c21a0427041e18d0613b40ce8b2311f21ba43768d530eea1ddc3b2809307f202ec88f40f38d22039c2f6828117f60fcc87283c50b861ca447c8771210600240298401007a0a4c39187651faa12e2073c63105ea022c0dd80e708e23eb406c896901e647940ba8a9b0eb6092c74040f3837603cc106868d01ce11c417a8fad01b225a4036808b0c6207846c691d31a6a0d6416f8d6b1fb50786073847105ea3eb406c896900da078466e8c832365078600d82f501ce3eb423880d9041a1a344b481bb0c62050426581e0841b186c8d9820d01ce11c417a8fad01b225a4036808b1b1a474c69a84b71ad640aa25bc0e708e20bd47d680d900da363489c8659037604ec36586b0841b06ec079c79917ba40da073c4b701ce03cc4b440e7896e193473e82f5096e0834318895d0376039c358420d896e462c31882f512ba19fc04585ed0a1222340d740e785ea022c0bd84b7231619fc318895d0a36083406f80e701ca18b432e84fe896f12dc81b44ff8cb6048a25bc1bb060a12dc917808b05ea3634583920e896f06e40dd808b05ea18c4014913923a634d420184ff0dc612dc56344ff8d0625f408a84b8896f169c6ab9036841b06ec6c6922e837706dc04584ff130a11c417a8fad01b236348e981bb1a6a18c42f6820d096e09d2106cd3505ea3eb423880d9206e100c106879913163f2c13a498b8d0635ac826420d854208342da44ff930a0bd42f681b708e23eb406c8ebb09fd26160388d3483770bd40dd84711f5a03644b4cd9f2316262c6c641bb837606b469a8d9d206d1f8e550872f0f2e42e46188a3505ad0b163f180e9056e1cbc82190b90ea60b1416847e381160bd4238817b03423a72169c2ff01161f8c3a990430e8a0adc6d082d28fc729dc87481a105363eb400d81290fc5244669c9036908317a4621823f0c522102487c7391a49243632183091e4d11163c3844491d718c478648bd845e28cc26148a78c62153c347862c90f7268c2cd89c290f315bc83e405580aa217a11cc06704711ffe25984e08ecf06ec05446ff83fa) (ReplayFast.packedGroup 6 0x3c04215807301223c0c77d838b01aa362c77f83f1015a0ff42f38c0d0aa6097206ac0911e063bec01e8d8b1d7e0352062cefb07f201e46c540af826a397203dc0911e060eac52886d50e9e1b4c38b86cf215a02b401e803b09da10741fd83f71e0e3bfc160807104b23a0c77680af00f63a52048cefb007604dc04880c4826f13e478041178956216a048c4ab007501e601d84ed02ad00f677d80791e0200f470781711d2a05ac7418181007613b40a980bd034e045c38a40799df600f470781711d2a05ac741818102e600ec0a984ed18d631bc6c58037016a069c38a90c700be0e9484b8f02807b3bec01e80ad1b1500f601d80791e06024472e803d02a613b46c588d11e02141c74a8b9f214502460c6807980f239740488d8b01ab3a0c01d84ed074a29443698717015e042474a4091837601e601d803d02a613b403c86dd0e2e428c0dc8e9480770c741c380d51df6024401d815307ca383c01e8d8b018329440568b748077024406a83e51b160c7470780d50122100c01d831d070e03043f5824d239100ee1c38e0f14a21b3c85680751d6a1fac01d824d0f5e3bb489980048123024409b818d821a3c0a09bc091033a04dc06a8481063a0efc20284e882a3035c52f41378122362c77d8eff0692035418e8387076a3bf41fe81371c1e294436687590796101c0ce84e2826f035403a809100d6101c0ce80a881233bfc77d80d5063a0e1c72e815107720ed47818efd1b1611ec01b813706e2383c3b4876b0dfa1b540c38d8501223a0c74a84b3031a3b120a8ce5d1dfe05441468f0282a3035418e83b31dfa0ff46c58f0500d23bec1c3830102a60d5c027c407006e3bf400c804f00ea02d40c1908f22463034366855502a21dbc6958ef901520bf40cc8fed1d050c0606a831d07663bf41fe8efb1e0a0d241c382750d9a1d8c3ac904b0aa615545ff85b307990a3606a8481080e0a261e3812484eb362c52887cb11b62fa470740d581aa3bea0abccd90daa1d3c3fc41179b16431c66c40d5851a3c0418e83870902045c0868e951b1639741b18efd076e3bec7828cd90d9a1d640ab8e8301aa1f2a0abc41104ea06646948efe81ab3364367875d0d9a1bdc00c80371dfa060c02680bd18d631b4637806501aa061c32481570ede0fec1fb8f071dfe15e41a883010d6e071c016804905123ad2180c34b069a201a0abc03700ea055c77c84112141055e03a83010522423c0a981571c1e09ac89f4363822e3a547808d8b017a0c741c38efb19b21b543a791be86af045c74a431d9df60c7478080c5818a111a18ec0751fb10c4671a82b6851b3c04133c4e10966362c66c86cd0eb2119c77f840d078e2654274425d8d8a17ec78340c19b160304780825d1e060a341888efd1df633ec133826599b21b543a78d4904c90c4612e8f0301823c041c88447051b097478180c11e020a3477d8cfb0776362c66c86d50e9e099c16dcd491dfe3edc2b68f0707f61fe2146c25d01820f0a133c4ef200a3a5212ec4a501823c0477d80c508aa362c01b8cd90d9e1d7412e83631dfa0d24132c85b1dfd052e66c83491d0e1b3a09bc13714a103060a5811701823a520a5cf0323523bec67d814b084a3ff47e9812482972da477e838b14c611ec72e819d1fa104d623d8a628183115403a8d8b1df602d4060813512821ec209ac0b5018200dc02f86cf0eba09741b18efd068a2da2060c037070e0ecc02f8efd01771b3c3ae825c816742dc6f440ab875a111a03dc3fb1aca3c1a03ac0bb04ce01d478080ab01823a541ab8efb1b160c4401b86cd0d9e1b4c0a890ad0e2e052c741807b016606940d38e0f09da030c7ff8eed09660c7409a8ef901aa0b6a03dc3c904ca383c0608e9502963a0c0aa8e390176036c77d807b04ce01d46c583110d9a1d641ea8f010966119c77f835114be46bc67d414b9df6099c03a80c11b160c44366875907aa02ec780809b01ca052c160828c84cb3bec13380750182362c18886cd0eb20f5474a80bb1e02026c0ab82651d063bfc072814b0966119a1eac1531df601d47808d8b11a202047074357830a060c77c82dba3e23972132c15d04c9030677d8097013a337c776809b184e383c6c580bb0c3e18ac13380751e0202ac6358c6f01823a0c46887eb02b6093412d8e391d6a036c0248e1f16020d142958d408183026c04e8c271c1e025c66f8eed1b16099c06087ea851b12cc14640c1817618a430f862b18d6093412880c0851b119c77f40c1907a3baa05dcefb01763c0c6c5828d1c1e030474a80751e0213bc0618eed04ce01ec18886d50e9e466c6a48f071dfe0d4442d8b870ada0f0a146cefb012e02741468e9519be3bb46c580bb1e06099c03a8f0114a21fac36686d5049a096c12887590e9e3ad47758a67200e3c1c2d985cf1a863bfa146cd8b006202ec781826700ea3c042778d850d9e1b54856874f04ce01d478080ab013600e403c841d1c720fdc146426584ca38e205dc0bb1c1e0b6c77e8d8b00ea3c041fc826701563fac52840bb85b63bec03dcd8b1dfa099c055803706ae017c36686d5218e1d3c03a8f0101823a540618eed07f2014c13380ab18d631bc7cc84231dfe13b413a8e8300ca060405d8dc9050e3be4783807b1dd50d5e03a826705f70ef422342db813a31ac63782fb05b6383c06187ca85b7027413380751e02))) (q (q (ReplayFast.packedGroup 6 0x11162228af5090233ec0a64457a242111a222c48122760532220ce4b1b79109e14e899c884728bc1818e79042a24ba20ecb05087e2b8a203d13919650ffe4aa906315110fde40082b687c3192c41f416d893e18bc355895d19ee11240b684fa87ab27a466643cb85ea12fa1e4c4d906ef03bc1b8c1f10576359c222873686df30fc4ab8a6286c7308c0bb42c18c2a0b02049c5e501250d5e340898a86a7014441243518bc22f0209ec2ef02790d3e31988ba869b13445f040db81b61bba1a5c5190a950d263419068863b13944384301860a110217ec3050a3d0b862fc90268327053c348868d15361b9c87d819304010b7e50e890285b7326454342c18c46396a156c4d910fd0a461458aa0851b0adc145cddb0e5d09de25686f284eb362440485311ab9099e164826680131a340044271855e4672078c12f01e232d2047c743011d09ae17689ec84cf1ab484c42658612210a09bc42b1bee04dc7218449079244fa131c1ed0e76453212ecda70cd236ca12ccf211c9d09165a482ff1495079635e84468377349c67d8fb8825b1684096416d82da3e6a0d3c1db20aa09f20cec4ab0de5064e13880091159063e28e854e831b04bc3f141819e5e36da0b9c95113720bfc4b1417183e207b44d4415d8d3e185c170415789b222d20a8cb5116be277c5c4414b93ae3a2a07bd183060a03da09bc49d19f60dda09ac64506de3832090c27b0f71045e31892488213015c22340dd8b7217ac25080fd23521ecc06ace71011a3a5c50840c5a2fa35d439840c18412001a048c15900ae27fa047c439234d01ee17a808b05be228203ccdc304363ce203acd6d1b85013e09787e0807709ec31d4039807600e40278af11349013e01d8457007100ee01c81fd17260b2c2cd82a51b522d7201cc2a514a607f41be82cb1d8d00ce8b08b1e80330a9c21340179b2e37fc6f640079df6013c7818039070e00ec71c8d8b0066006400b8e95000e3bfc6358c6f08c6052c78083b500f21b3c52882751c1e01d43e54079807638e40278f0308c6362c0038eff069200e401983871d0d013e01c83871b1600640038eff07663c040278efa8073005c74a8039137e3c0201cc0071dfe3bec6c58cd900f61b3c276803880eb0fa41564019802e3a5400c80751e023f4c00b8e95031e001c5df8195099901d677e80791e06362c1cc80751df501e600b8e950222006601d8e391b1639740038eff1dfa0ff400b8e951df61ec400c847b03263c0c27e807517d63c0203ac0071dfe013e66c80b900f100660208baf0ed21dac37e86d5011e2a7200bc01703421bca00bc017009e23d400c80751c55013e03a804f080e00640488432809f001c77f80171dfa0ff41a78091009e1de478080bd1f31024677d80071dfe13b427c8f0100f6362a027c00b000e3bfc3ff83ca8073002c3ff846680330e1c0038eff002e3bf41fe8069007638e403a8efb0072101c1dc8d8b1e0a00640548199033a3a0c72e8155009d00e677d80171dfa3c0405e8d8b19b2298436a4017800e3bfc03a8efb00723c0405e8017070e362c66c80798daa1d3c7cc403da3f6138200bcb8108223fe403a803b0072001c6358c6f15e60244258864b07da10447fc801707d6108434a808d22e6394a01cc41109f242fa003c03b1c7200f401c8e95000e383c0ae80d51ae6001c70780391d2a00ec71c815d1df601046c587b10181001e0628efd00723a541f28f01017a00ec71c885b00f20e1c7418d8b186a12cc861800680f3066403c40c580723a541f28f011df60314741806503020374084840d00e201d4054819f1df20a64148828b1e0e3bb42e7826b14360912084c03b00723a540628e830302019420683e51e023bec0388075206e05dc17780dd0152067c77c829905223c1c2e7906081bb0e241fc80530d69031620681991b3502be25983e0807b00ec71c80af1c1e3c0c1f28f011df6362c66c86cf0eba3a9477e803d04cd02ee00982b1194e0232057c0391d2a00ec71c815d01aa3c0c05d819d018900e603a8db4800f10441a883e10b6600ec71c885b070e13ac05781990326067c38987110e323a0c74a8ef920e242b43a781550d8600e400382cd1e023bac29c841d07f63c1a06bc3a5088d03567808efb11a2362a01cc03b1c720f9401c8e0e818b01d46ce40bb834200ec2408120815f00ec71c819d0326066472e8e951d0605548514091807a3bec2768f011b1601ec08b8efe80f733644e68d4880f310446cd403d9df63c042768d8b19b2099436a83c30e9e0b6a01dc03d012202bc77e80791cba035c01d8f01018a362c03d80ba818b33ec0ce8fb8807702bc77e840500763fe40578efd012200f41a9846f240100ee215803a80f302bc77e803b018a00a403c8f0108562de203ccd8b018a02bc77e8efb18d631bc03c83fb0af23c1a062c103018a024409240c59df6024401e803b00ea31ac6378503032614047808d8b00f601e470783fb227e3c1c13b8905172e079402240bb94be383a057cefb01223c0c01e803b09da0e2c057845508de037405d8e5d08f6125c3c987630dee0dc40c382631dfd02ee057809108aa3bec781838b02123a546c58037016a02ec02f40af807a02bc70780c502a23972062c03b01223c0c77d838b06ce11ec531842b077502be0488f031df60e2c01d80c51e0210ac057803b018a) (ReplayFast.packedGroup 6 0x134c109834b041a32d4078874b086a1c340b180e9193e222a106c8e70d5618bc10684be8697053c032806900c60b76618879f0e1e31d2109c06500d24524262420d85da21520a3c8e70d5605b4030806900ce08343e787cd0e9a1e74109814705ba134c75542dd80c2239c317834900ca019c4358cb523b221620a3c5ed11ce1aac10687cf0e9a18bc1a48c7b028d084e0328069115e131444e420d9ce6237c473806900ce31a446b81df8c96168446c416182da0194034814502c21c1c3cb84c1029f22cc030c8ed069221cc0328067029e05b40b08707217232d403082dd10c905b60b7882a829f01842f488e70c5e05bc1a4806500c6053c40c886d0d5631ec42688530e961c3463a816d10d1053e03082dd10ca01940338cb50e961c34473816f00ca018c41588c118ea222c67b80e903bd018603088de828f01940338865196a21ca030c14700c2214c432414780c201a403387490f8a330463488d710ca233c473806500ce17b47de81e718e105161a4887280c30d2443988e702de053c17685ef1c220514228844f00c105160a288e702de053c17685ef1c220ac40a38ae721ed0516473816f029e0bb42f78e1100c20f5c0a28a6a80c3239c0b7806100d2019c41588c111be306426b870b16c21f144678c691b1a0d2a0b7c8e7069205bc4398357041a231c8ca883a841b0d5c439820d0ae220e41098a648ae323b4181806500d2130481e87da84270c0c45b420d84260d5c106421380ca019c109435789c2022c03083570282380c17a814102f20f4c0da435781160bd4032806310e60d5c5908e0111da0bfc43243898712111a1a5c34b11ad0d5e03280670282084e43988ed10ca32d417f88a30e9a3bca0b7c62f0d5605bc7e3817500d2018c03386830426022c5d38357176905be034806702de084c87686d9193905be1a487c9095a05bc40a8e1085ab04b46d4416f8d56018c03382ef1c6e0b542b88851109e2154242816f0c9604b4335885d0b160d7c39542d580ca019c41a88371066192416a884882df0bbc427885500ca018c46b8b8106d638940b78e8c8ae3019403381ed18e10d261a488e70acf12b40f743579c660d5a0a7c14f0425155690f85e9047e16f21a4c4e111ce155440a83488aab155443288530e8e406c2c98559a29a21122aac55500ca019c460882b10ca237c26b8c570bbe239442245558d5a18bc179881512b1154644490631c51152e3278038810f179c1f583f3010e141a2a3c06f00e202846fe45398116266c81b4531a2360a1228fcb1515fa2ce448689fa8a3b00b469990aa8a0f01c470245059c9a007a27fca1d01ce45aa27ecbc917961a7a27dc6430c922bba0f7c2c903dd13be0e9921c872f0e5c22344e789ce2de2275cbbb05c50cce199844689cf10445c385a50fe5139642d8b6907d9138e0f681f11349125e41684f488e7014483244578a8e16b220ec1f108ad07be24b81ee867b121422342778c3a11ba0ffc2f1067a09a490b41ef8b9209dc58d86ad1fba17240ff85a703de2e042ac41ef8d5a3f742e481ef03fe169c5a0866f0c36187c30e8a6308e60be4184841d13a111ce452846f14ad10761759217067a0cfc06382a71a8e46ca0ffc6ad0cde187413b841d03de17240ff824d03fa11cc59681710bc2312c7f844738cee186c30e8ea10e66177c2708d6916511076237814c83ff09dc0f786ad1fba162c33786350c36172427181f10b0e0aec40487350e5e1edc85c90cf083a2c744cc8b1908e627d418482d1045e07fc02c4473a43e1804462441d89c61ab47ee858b03e207bc15d87350f6e433c39b87870b0e2024337861f0c3a1724272882f09ce26b459e8ab505e229242398cfb127a107458285050fa6280a273c4e303e21ab47ee858b03de161c40482bb0e6e1e1c39a87b7219e139441782770b921a948f782f909ce132c4b944e78d5a3f742c581f1219e19bc2e48b3b0c3e310c50044e58d5a19bc30f85c915c6260c56f87db05f20c2462189e089c7172459544cb99f6138225bcae3156a24f453d843709b2121473f434f927a03bc55a41ef83de125c2e48d3f0b92125c1a78ab284ef070c13b44978b92123610484878422001a1a7c6ad0cde18747a841ef85e6099c0db8cfc839f1c9c22341c18b1e111a01dc481096e00ec00181c1091a07bc243830f039e17bc1a74487a416360a187c62308dd07be01d84b7000618cc1758e9103de066418785ef203907be24084b70076000c8bf8cfb1899073e07581fc8383166c25b803b0902000c13d907701d2125c075c7b31c6e035206ec5dd15b102460e0842f202d00ee0488487156e03ac048848703de03742ee803a81d7024424381ef01d6037455484cb0075024607580910b362b5a048c00301d6024457480dd039d02462ee8090899717744b240eb84f603ac31e91590ca61f947da84cb15ca2bb487a8ae08997121c55f8ab721ea2aca25bc4b71f6503568d485b90bd603f467d80d4896f166c240827b23fa450407481e72416459422244979ae22b7222bc1ed13011116223849508ad037624b84451c6e0372259c48d15b1125e24b80ea81bb166c2598445096e132c27180dd1235138e26584d301ba2b12265c919122512de2598445090e12dc2698a9909a6037457d44b7922e037449a44b38902125c67d80ea892f1114233c0570005)) (q (ReplayFast.packedGroup 6 0x7fc11b83b9171233d461b8d030fd602d46068bb907fa0f946874237870e0eec089823718fa338415e8bf4846f08dc5ad8c2b185e0a5605c8100846f354c11b8bef18ee0af466d4237817a0fe414a823718e630345b1429596e6303466b423787f202f414a8473046e1b343b589ef06e616ec5bb4139826618c40ff82a10272166c1678c95029d0b3e309860f082a162209cc1ff02720a860998061076e0dec64a86dc827304cc31886130c1e18bc2c4813906fa105464a41398c26183c2c481ff0dd218cc09983290d361a4c317869915d62af468683bb07d6250c929840f027107fe3178633243506964ff8a26833330dc6898d1d030a16f20a2c6310c661b12099c2ab0862464a054ccc3066e2dbc0db832f066e0e1c31886170d361a4c3198699015231248ad81fd0ffa07fc3778bad049a3b9c27e87f502b63022054c1c3066e01840348ccf076e0ee46628cc719960fe405c8217181a374400340698c6218bc319898f03e227fc56d406180c202a4034407b8b0a437a034c2a70332184c0d2814500c218c430786170c5e437c2c288d320aa076c034862f0c662af409988a1059e03bc03d4199834a1bd40a280610dda1b9c68386130c1e185c64a88d30542161482a81db18ba32841de840b033233a2205c32919a50ef6318862f03e227ea150c62f167e08443008c850aba347a0d2c14500c20a841de81a50e0d0ef603083bd0422105473b43bd828a0184309860f0b0a1b8a150c0610c6218bc86f8e77054210241de42a180c218bc31890df034b17fc73b4145828a01840d2805705550696318859b162618cc31e86310b3627fc0a683bd082e40420a2c0610153032c1de406180c242a45cc80a901861a6416d406180ae018203dc62f14160b3c3e98b0c80c3018434c807b0c62183c31781a521be102c2b58145226613a20a2c62f0c26185c15088d3141e282c31784fb0c662af40a686130c2a35a40998f870a5a486c0a2456b80c218bc3188b34834b01842b5831b070e18c431786330b022b6c5568cd3171a33e41948337006e33a461c8185014a06922c0c0610d3618bc3198aeb24362af40f88cd31a363174686833702323f5c8a2456b8c5e2c92030c0610c6212ae2cd8b1280c30c6c1c384ab00c2334c194833719d230e40c28b8d1d7a33e2030c631177a18cc31e86310b3627fc32a87ef0f56053480884f30256445405e8299030a233403044ab8b3618cc3188c7e82ab055460b407b870e1a6c34986990c2a01ec01d827b19a6346c08d84ab0232044c61c8b8d19f2057c5fc80370306237418d81a502aa305c208856b007901ee37b858100ae01ea2c0c6310c5e0dec379407b8dfe01ea167c62f128501ee318862f0c662af438382a70152053450e86130c1e185c34d85ff2312160482a81db032e282c6c084a901d2250c31791890c6605343188a1d0d161d3403d4199859e066460b47078c6218bc37946ff8196030c34c83f28def1a6437a80cb17b11bd65cc90a901511bce86f86e28ddb184c34c916c8dd3184c3078d950de91b9e318862f0dfd1b8e31785fb23aa347a36ec63103fa316c640821717111b462f7808b23a1181e34186068d9f450492091fc81ef16bc07b42d385ea0b4a365cf8901de3d0c58845498bca146c32785af0a911b164ff86908d6f05342cd89ff0d6d1b0e1578f968d7b03e410645c98926172235cc977130e304c47b46b78c9e3f9a35ac34d1f4a2a3a359c43715b1196e46a8685226d173e2a285ce806700cc24890a488f3196c0f684788d4719ec79a469d829a09ec4b691c48d2324d40ab8aaa8cbb05348e2465b8bbe2c2232cc1bd201518ee1768e4717a61a8a310c461096112de8a6875521f90d3e1a784b68c3319943338dec8c0f0bbc708420d85de36aa00bc20d002d18161cc84468ab3112c36841178ab2349a004c009022d17e60df82f31f9605dc54d86e68bef3f3c30290b48b9f18c45a345c9892a2a8a030c061178d11ce03084728b8701846e445bd80c2364a11bc061046d09e603082788b1f0184359409580c202522c6c0610edd15e603086b88aeb10548cc457196e227d22acc1190d79155626990b90f2e04bc45e82d68a6f07b455c44c58b56096c2d644c38e9a44121e0ce6d233109d61848643086e1a942418275078113061ec8ad4897f169c8c1861b0ce112ee25381ee89173c4c34a8fbc87232a840778d588717001c3348f1686af24948a0434b81de47f21a4c59b15f50b7604e881684c31414581425f81de0fda12dc4af03dd0956128825b1d85084e109825504b6322a109cc4104a23112106c20d0436089c78d420d95263d3a0b7c391088d05b61c5844682c701bc458906c82c3349c1dd8446829f2c4c56c89a5091612ea0a3c23f0a42052c2aa8790828b19f46c7825f1f8a1cbc29b82b481e303a403d40698a422b4a032c5e722d9018e074830080c30184032806100c618f4492865280c7018c03080658b36233a031c7e720861c242ac806500c60ad415b81e701d2039c6b7882b18ea222a033c6c10bf501861a4887300ce0184422406780c6019c14e81ed04c10186030816f00ca01a403180f1116e20c40a282dd112105160b080f1118e05bc4188061116e134c032806900c622a421f84c30f3e1c3c0b180e9152103c60b088c1028a239c0a3816d00ca01a40318067029e) (q (ReplayFast.packedGroup 6 0x18c434d869903a604ca01ac63100d207f401a84e316bd00d6318807b00d207f402980350aa6008c035856f0152018467f40a98022008c8bb85530152088463040a987f608846288c0d189d01ee02980350ae62e34110814518b901ae8a182fa80d3004434d8699034d018600891771a2e427c67940538022008c2a9803516d632f42b98cb1196e0a546574035802218c434d869902720044029803516d5014e11380110c621a6c34c822302722d7a01ac2251889008e02980231712004465d82270069008e011862f0c6610ac90d4023804600d2029c0350c6218bc865806100221a6c34c83b300a601a40ed827c80d30ecc02981db00d210242f8848100c21a645db807b07ca01aa03dc0350c621a6c30886930d3201ec91589bd01520be40ae40a98c6226f42cd8309129501ee31789b480d700441098ba9173a093c5d24069876600d42c586310c26183c317857f21bd014e01a858b0c62184c307862f00f500d608180350772049201ac035084a040a01ac061006a066462d403580d2018401a801100a6037c622405380220884021c21718cd00d60308103006a01a405480b90086076c1c3806b0d9a014c1c38d8500221a641108c210322309c16d406b870e1d8c03580cd1926325c1a3904b06e6326c0cf840100e210a42ba8ca480d70e1c6288c4f068e412c1b98c55080201c437d806b18c103363b1804d070e00440e58221196232bc1a386f90b1e11ec066819b17c902a608180a900c2055462e40a98aa602a2034c103085601845af80691711040e03080110c6218bc08f85b10205047e318862f0b622e3201ac035023e2e341dc9150823f00d4008811f02a20ee40ce4151823e4544008819c823f00d403086310c5e48b462e4035823e154c03080110172057c1c38035188a2d7c62e8c510086313c1a380530d9a1d8c1b9840118c215bc06fc21b1879014e0088d87188900d60af83870172047c2a98011033200d45b58b8d16e62dec0298b77068e08545b1856f172210041b9909b00222dac06f85c316b6140403440df80c218cc34c8185031606245ad8b5316ae3f4c28080df099205445cb83f0806b02e40088035030d06761108cbc806b047c05c815f033200441df8035044232ba01ac035070e154c00883470442085c6548c670ade32fc20083730ed61b546c28c21022a2f1428089de833300445c482211975057e05c80610c6218bc223815f033216c468d4199888e0f8c22380110732061e1108cb082bf2d7c628839918b502e603080b90c6218bc1da85b081732e3462e8d1b017205562158068817302e4223411f80c2004408f80a98c6218bc2d5404381522ddc0218b5e824b0184008811f971a040e65e80cf84423172030c0110c621a6c34c813900c101be00880ce80c30184008806f019f087c10e8b6a80df0044633822716c501ae349819f145615d2030c06b002218c434d86930d3201bc1da8b8d197a01840af910d016b086c642406180d601bc0308011076a0ecc68d914701d22e3465e80b7080a02d437880cf023e14041e340cf821e06540aa8c38816b033c05a8bf880df01bc0818124828b0044318869b0d3204e60e981db026746740fe4125824a04cc83e8c848267004410d8cbc824b184c30790550b09040e03586310c5e0ee42d581250c6207f403080110d361a64099810303a6076c8ce41038206047c309860f0c5e162420482cb118606c427441338c621ff40fe80110c6604ca092c63103fa1ff40088633024a04ce60d86ef03aa1e62092c62f00c201ac1dc8633016a2fdc08f8501243502d631887fd021e004434d86930c5e0b2c0cd834080df01ac1c386310c5e2dec5bb8b8d068e0ee43fe85ab1712154c03787d716a501be31887fd03fa004434d86330d3211ec522837516a21da460d86ef0dfa14c40c3816b16ad01ae223915100de18c42028cb31ff1018666280110c6218bc6548b6f00c2334c2d885ab076a154c663806b0436001a035c011195202dc43c909f19a901860088227195100460358061002218c431790cb17190186008806122a218bc31984470172049405a40618022018442d869907d5018600884470c6218bc030813319fe0eb42d88d068267018400884470c6218bc1ca839b0b623452030c011088e18bc319915100c2341c1cc8d1b024b13e425840b9875e0e9467c40b599ea0e9c68d40a9806e00d4627406f9c4601bc19a8b7a80df0e341cd8b7680d700448a840618022008e318862f21950046030801100de008c03589f32109018603080a9040e162c309869903b60b642e980b501720a6c317863315d62af45a181f10c9210dc33c851104521c7c38d40b98c5e18c459a80b58d32184c03080a905b2076c2e990550266162c318859b00ae02d44b688a1028902d603080a90c6618f434c861305b2076c2e9803b0266015c0a686310b362ccc61d40a9815204cc0308631098902a634c80b917b202e405480b5033a1a6c0998693067e154c0928bdb07ea0dec6128b6f198a332c66380bd1819049634d8693067e184c30781250aea28e205cc0a90d3604cc34980b5067e018431886130c1e18bc06583b917622e8c09240b58266015c099832900c202a43178633016a0ed42b683b724362e2467a8d1319ca013405c8cd9218e066205ac061027244cc126817f02660ca42a980a9070e) (ReplayFast.packedGroup 6 0x12942378627086a03a40298da300c203547ab8aeb03ce250c15d872f0f2e15547d389f4820b3264292917d094a11bc21a916501d2014c8b380451b460414092803b18090496030867b09f624a416f8a1d239a147a082c0531b4645f48b284a508de189c21a80e922ce08f490c8bcf0be20f14030810509f624a425e879d101a1a845a4410580c2166c0068103897a32b43cd4053a2ce1274918842b020604148be8052820b0114215849d22ce13b422a8387098e0c4c165887b1eb23d4c7ad803709361e543698cd91b6d01168b38da3022e127491880531bee48a4082844d0089047e2cd803b04f600345a741179b461382081d1a901ea381c02285f48203462c53f40f3804214bc31e86530fce410c02781e71096013c0f38477090237ba06ac7b301a903b6758840522e9037e223901310b6045a06ec9750ae103364798906812b42943d6403fa31e19443f687c10fce1f1c9238157127e24ec4a28827228247f428b820b0be615846a8803f01da116c2af8741039210ec21c8579169e03cc39285df2206172a027c1670043166c00cc019147a00642a58019006e00840279119166d013e27b8444804300642238037009e288451f84930042270c88a402189263ebc3f38a3f0cee000c010831d00c2134450387ac809f152c00185e905ea013c4e18a8b1f5e1f9c3f287f120861d147da8757056a0c7c0f3829b04fa08bc168889713f9013e5458faf0fce1f947da8021112e2aba010c00305260184268808e8033013c00c8d31004100662cd81590c7a166c00c86550fce410c03bcaab154224d2027c4470b36013c00c8077191e18dc2e480cd00c2460432a8a73222a106420d87e70fca1fbc185830d0f061d0c81a87ab1f3a02543828861155501de00880190b36013c29f8aff0c7a056460289391fee19542ed87e70fca3a448218fb523d22762027c447009e1abc0e19017189a033c0748076819f12840d940778b3612cc602404f8b36006402784450b3618f40068aff00c230147fb865512921f9c3f787430f5624d41ea8ad8803300648ab80218b36013c0a74019809e193c22390cb0b620e8c008859b019e43fc3f2878b1f6a1f9c3a286370cee06dc179914123fa25c407480ed092605dc0be812901021f8403b86af1f9625742ed801907d20f9c5e190230042119408983671f1a37647c88e6f1d5a1ee48168e0d03060a647f1407792e243fc3f387430f0619dc32e869d132e253c03b831d00c1033e0b89140819b166c4958c111545013e2cd8b37088e037c02780cd019e03740308447092a32343f390431ab5037624a8c8d0fde1eac3f28fb50fce1d0c82186370cee09342cd8ccd2302429c81680bd08320a640c28935119a458c15b858d07aa03742f140df809e12aa067c59b0b3e1b12066c04f0b36111c0668b171f621f9c82181b713a611c2066c011088e013c0a9824d0636193c2f7808b036e465c2e490cb0b620e8c06683391bd61e640ed8a80819b37047108ea70062201440d404f809e01a600881bf0e061abc17885ef00d605d40458fc1153e332454d82010505013e35782f10b36033413d804f0c7a42cc07480691271013e00880cd04f61abc178859b019e17bc0358fbf153e018487f91fd0fce410c3a2804f01d229b44ec40cf84f6166c87f87e51f6a1abc03591e911f503360088702817f14c401640a99eda087c6dd4061817e02a40308701019a02a403086ad05e606dc164826706c62aec2e3816b1f810336008806101521ab48b940bf945a108c58740b98cee4972054cb0d0b362c3457d80a9016b367c0f3835681532c34587827b21fe1f9c8218afb03c6039c03040a384120c4203dc35f088d01be54a920b1cea35ba030cb0f00c2108c516406b80224762034cfbf14d90186030806906922c32034c061161a249c49286cf06962a62030c1ef095a01840348ac9014a249a034c4bb1531018625d814d04b6111c4918aa307222b0a029c1372461010e294802704820abc3618ad31d8100de01b859b147900de2cd8b370006166c01b8e79112e202c39f8da9112643e431e821d1ac6290201bc303220100d61ce8446805f2aac011c0ef1269004601780530aa600d401186310c2618bc31986990086079c008803716962d8c5b78b6700a201bc5c685b116ee01845bd856d076e174c5c4803b157a2874231845f1e2101865c180bf06ce0fe44f783bb2136044c08d828716a6060c5ad40378c6218bc113821b18fa32142d88387190a154c6398cd90d9a1b543b1874f13de31dc2b68bdf190d0046017869900221a6c3188035008607f48ce81c700a6008c3178cb716d6322c6338ca922ee01bc65e85b1195e154c008803700c204046584061870e0a3c31881fd049a1ff4008862f0ada32fc1fd805f0d9a1c841a9910302fe0c1c0838cab05962f941958183184100be01180110c6201840fe9117049a00bc65b8b6b175201a4657402f80c218c40fe824d222e00d4011802f043631f45d08c7300d30e843f5402f8046018488b81d5182a00bc31881fd049a014c01a862f17062d8c5a68b7700de2fb45c686e10db616c43a78b7b070e2f7c2b68b9080c300d4021c04300c2037c5af40618442028a021c01116d6010c6224053806a0044318862f0b56437c5c680b5197900d600886310c5e00d42d590df10ae2e3465e80cf0022))))) (q (q (q (ReplayFast.packedGroup 6 0x437c59b821f13f100ee00180190b362cac01d84b50c7100ee00180210032166c4d48b851341000e05a8002804300dc00180210076367c01f864d041623ac2f282ef085646dc6af911707fd00fe00180210076193c01b918b0a3617940ae84c100ca10b43588bbb1d76083201dc019007600fc152908519da180401b82ef00060574136833106761af201fc0190422193c2d58de50077000c11f803702a6006432790df0b561fa43f6871f007601fc3cc81e7047e09342d9829b04e608a41168841065208d4796403b8c9e006486f859b0fd21f947da85ab04220b2c44f81c88043008400c8549000500de00180b5007600dc001867f033e03cc35b403b8032166c327803b009e00fc2ca83cf12622a9c01b80570d9500fe03781ed009e00ec0fe80190b36193c2d58039126a00fc555869118be015c4b58fe880df1ae4027c03b001a00fe0fe804e8077249457880030a3600643278d9f135623dc01d81e70c72066c691403b801a16bc8c1403393560a7452140198066166c01f80330b36006401d864f00ae00e201fc14f007700cc2cd80190006193c124803b05da3a2c11f85f1001a00fc6b08fa9034a051c0958c8e807f000c01d82ed006619fc04289ed0ffa18ac30f80b309b600da01dc03b000619fc0cf80330b360064006864f034a3ebc3f28fb5166e411c18489f8807700ec019859b0006006433f864f006e04bc35882f501160b8412485e91c9206bc4c880ff08e23f0415580d9017d00ee00182490066166c00c852115a6355409f81428067456400185e50066111c2cf8df10fce410c3a8400381e6000a008ce15122d000e03b8011000617b401981e71ddd00ce904804e800701dc008800322b2013c0f3814d04f6081c2fb40118006053413d8033141200ec008924323890046001807704f6004201dc033000601dc13d803b0023039c008403b84f61fa43f687e50f8240d401f89af00763bc44db403f9412463c0a6827b007e28144ed8d9922dd00fe0a685df238900ee0f58952806701dc01980e704f6000c008c7e90fce410c008827b007e12440e14033800609ec3f487e72086007c0a6827b00761eb40198479040d00ee82186770129004613d87e90fda1f044c68ab7240e2aca001c46700ee00442f5803b19ba1a040b380028077004410a80770bd600ec001804f02ce051417981fb03721e8c54d8c62802303cc008821522de01bc04787e720861eb404ac679229a26ca047c27b1be101be13d806f0fce37c2037c68722de25148788abe80230854008827b21fe1f9c821867700ee023c8a6806f1ae2025407788f6811f004410a827b21fe1f9c82180770242018404784d9229a0adc518897682431a2413d90ff0fce410c26886a30241085603b80090005048603789168023054c03b80e7011e0184079801123da45641e28120802301dc07385eb04f643fc3f390430006013c00881e71095048613d90ff0fce1d0c090834d1319023e03b868104f643fc3f390430bd6000c0b383b080ef0854047859b003209ec87f87e70b36410c0068076843f43fc3f382178e8a410c078408f8006166c00c808f037e1abc28a408f8b360064599808f001a1a72047c59b165e166c13d821521fe1f947da87ed0f82023c03091b103d627e4595821705f2411a10bc1411c5e141430f862920f20a7c1e38fc0811f166c589859b003209ec10a90ff0fce166c047800d155508562cd8b3680df0ad40f3806e81e7003407942138b5e0bf2105c2ef0b322d62103c0331bdd07fe07481e3997201820bfc0e902fd03fe04d82dc8197032c00d404b87e20fcc2018ea900964852065c5ef05da1a0c450823b01fe40dc02580cb0a71000664c800083b304ec488413f8da208f409f802c83970a6c298408f899e023a0bac2f302e9072651d88971659070e550892c8327064c17981b701161a3c33f868305062a6c0bc419385e606dc0c9868d036e1a0434182f30682022c55d419384e6064c0bc41bb81ce01a20dcc1b90d5e171a0d9c67709322f9c4b74109890a04220d8cc65047e17a42ea8fa91ba9069e21f881304ae2024094874310ce38a20cfc5ef0209067622386ab095a488c0dd419b81de25da078c2b5056e079c07840f7801a03da008c0110bf1066600882b2832300441aa418980220f2a0c3c011224d02ce00880b28307004454f417f80222b320bec0110ad105d6008895c82d7004462c416780223f2a0afc0111c3d057600891c682b300448b94157802247920aac011064d05460088e92828b00447484139802215f209bc0110b6904ce00881d8825f00440ba4125802223f208fc011183d012e008804a822f004419c4105802222ea081c01118f10356008850880a7004434f4045802218b2006c117001a128c45c861d23461aac57b872c801b014c8b380451b460184252916501d200342ed85eb0bde179c06a89290cf61fdc85c81031cce04143248988820b1fdc73386bb1361040e598893713f644c44d340d580c219ec08f400da2ca03a40299167008a368c06a81030c7a003449290b2801b27d42cd8061001a2b3c495812f162e27c44214103a2ce459407e810514220f14252846f086a03a46d18061099e040a06ac0d51b46459c029892922ca03f40828a11078a1294237843501d201841be8d01097903568b3916501fa041450883c5008a) (ReplayFast.packedGroup 6 0x2d490d851b0d12176c2589183019a16bc10287a509e2105c0b040db81ce462c2ed806f044203fc06d808e8297096c8e540db8a36300c550818d0e5e096c85c85d7045e08f416b8129047601840ec802c818f17ac28d825b1b3e090c1f8826f16fd013e0ae804e81730bec39740b190b603b41f5409b81360a4c1508dbc81370b646e0407d80fa36e414c8f6080fb0e2414a8dba803f1a0c0cf4019803e02e411f85e90a8e0064058804712aa34cc1354019803e006405c8be90109007e00f877f013602e200fc019003e02e402c823f05da48d4172807d23761b7c06d809b018e182204dc2ab0dbd01f611f9235055e0ac444480890a0d016611f85e90a8e0bb413586290562175c02c82e50296063c04d807d2116095c699414b855e18ac8dd91110401016611f826b0c52016490f85e90bae1dfc300814b031e42a436f418f8bd200061ec80008173007c0a18019043e048405c8094803f007c0c7806e803f0bb4341822101e6007c3588772831f025422a801903860a3409041798bbe06ca0b3c25b07d5056e7a9829f1ea904f670e8e8902b6391209dc027055e075c0ea8197211503de76780d584fa35da038cacb0c06181403840c39562476a040cf631b7a0a7c7b440258cee025200fc5b301d5003e0e1880e800b1a0c00f8167004a04a4007806f000a072c8a68cef207d007e09081cb232a0252007c0870032003c34180c302ce009400f813b01ee1f7404091068187432471b86b0810f021c050caa50ffe0012043c0530d06059c116406588a6220a029c6950032179c0274037a09e00da002c141000900961778025036e3a3c00c801f001e04f435f8064804b0bbc00c800f003e06b40bc802507ca020417786c3048a0ac4043402585de006400781ad1d1e00941779014804b0064007801f048a18ac69982352319003e341802502ce151c00f40058d06001404b809f014200940b38862800b1a0c177805304920014177823b0d86140c747813d0059001612482510d060bbc0298019000a0184281862b02f20b8c80090090b9a030c1198019064a1a0c0b380390d06059c00c80d5031e06940078ed4800b0924128868305de014c00c82bf0a063a3c002900104aa34ca002c2ef20320012124c68305de014c00c801f049209640308415143d092600c801f04760bbc36182491d1e2c0c699900123261732124c6b1035b06b43b3423b8492095c030422d803200e20e5c03b0033072c0dd801883970bbc0e581410bde022c0ac86b1129a394411641cb8396056411d86b0839702d40ac86b101ce000c04a8129039603cc28891970cee01bc3218439203e461a11dc1b71f8108b60a08fc110420d620e5c23f0bd21a0c04581590f321ac40aa822c81ab0bbc0a0862b2002007c804832504a217fc2d182c0819700342f78a5d01960bd407380d504021714353837921b903560ab86ad05ea0abc11d8317221d006600c80948037023c10382c502410066073808b05ea17bc34182dd00361d4c82180188037039c0ab86b105ba1a0c04585ef024203540e5910b0536306c00d41cb85ea08ec2989041221d035604582f501ce17bc91b84710342035419181cb0b8908163cb8fb50a4204ac17883c50ba217c44098094828b05242ed814502ef03fc047908d025505260a481770ace070a0bbc0e917fa020407481bf05e605dc0a482a7040a04a418381670376176c6bd82a90d5e05d2154c30904a20aa4037430981e62eec01d8537011d0c1e36c8ac0840b081427c88be854f06ec0df86af05e60a9c1a0420597fa408c0df82f302ee230c1f4820502cd0526074907681cb0184072814885f71e5c178c0b51f4e04aa16fc00d21950b760f8800285b71dfc736843285b30a647bb424384b6090c030802702910b3e1368a5885670e1c1b2405f870e017a150c393088d0a7e1c7844685330e5422342958742111a02dc05b088d017602e844685270e6c223428f8752111a143c597088d0a0e2ce844684ff0e7c223427d8756111a13dc3af088d09c61b5844684db12242234061899a0182133c3d300c1096e1ed806084b30f74030425787be018212ac3d700c1094626e8060849f137c030414182820182124c44f00c10766228806080db01b40ec40cb801a032a122c2eb09d5052e124814a830711540c142418dd6111a11bc5a104b108d6293835a845b46ac5f9416b8c4a05aa110d18b0d81060e10f814d09a20bcc0c18060843f03fc2698061044234c410f422389424832038c0710446384c1278e1684470954785422180de136407f4213801a084a10fc0ff09ae02d206cc9f5132e3a1205dc27f066501c67618e0b04a23b32000c2ed008601c4044802d0002036405d421585da09c2075c4a101d5000e0018b348417000c27d4207800609120b9c00302e507ae0018b3e8393000c3e841c3800630020dcc003128d06be0018a0e834b000c529418f800647520bfc0031345053e0019188828f000c8b541438006287209fc00311d104ae0018aea8243000c52540ff8006250a079c003168502fe001899e816b000c59240b38006293a04ac0031691023e0018a0a80ff000c4c440778006247a037c0031579002600180091439013e001847f22522cd201fc00309fd00ee00189b4806f17ac0c740218892018200cc17f0575000e001803b004200dc00c859b0c9e)) (q (ReplayFast.packedGroup 6 0x26a000c005027e02d40018009018a0002002c0010006039c004800d09da000c0008009060a45f41808d7508de120431081011c0e037c20b8043078a095457c812a8003006c0048001004214d4000821f000617ac00480bd028e03cc33c802108ea03a423784a10012003400185fd0c41000604a80030012000401d85df01e6367c0f3851b001a1a242ed812b0016003c07f8019102617c42e883c51f4a1e6c3a1901b0f4e001200cc0090256202440690430f56001615d82cf01d22a4405a40018032001400f8009025610fc10f80030bd6003400091db034a0a941208eb907e20f1424c401f8012084c0014019812a00640478d0b0255006600080030012087c00c807f02e61904913902d03ce414a00cc01f011d000e00c80870006009410b88090002054c0bf8041058a1a9405940258032021c047401f85fe299200cc00300320b7c0044019804a00dc00f800100320024006821f012a16a407f8039007a050c0ff8d80807b008433f8521007e096c31a80e5008900e6835812a806f00940008206803f000400c801f011d00960008052803f006c00f82ff0129007e000801900020c4c1658f5c8037000409040038072000600080090006008439840038002052400181bb02ee000400f80038076000c00d81450001006e10f867b0002052473540038012455c000c12b012a00040128003003602d4267826d14aa026413281a102523f0407f401b8002000c00d8037017e47a492a8808806f10fc10584cf007605e407985e7040a1cbc8a640018002023a012c00d0011000e000801b0006009410f8009007a051c0d7868b0e72078c07482b903ce476c16e40258012008429a40038006009410f40038002006c0048003027e00dc01e8142806f002401080e7060245f4063804304aa381a001c001001206bc3458739006e000c03182b6807b0b8401e4037800206bc3d08009004207c488e4001801200dc006800123263f642104043801200342f78a5d0b7202c42ac8e068003002400d80a1006e0034000814f049a087c16683c510b6010c1a2844b23522bcc12a80e9021a354c02591db03ce013a025c0f30006050c03487f7093207d43de80d280870f14004801b014200dc00685ef14ba0004079821f05d61a0c021804b04ce01bc8ed800316c208bc54481550b7d01be00480a102763fd460380f508e901a60048143223a1e82025c009001a17bc52e8683008634cc62940438bde003404483f30096100c14280af00424442000c5ef001a1a0c290823f243e45c47d48001026e0fca01bc0370c361874050806900120bac00d85db0372051c43e91db008607ea034c0a1043e01da01bc0a1043e1a0c00d8009027e025401d86770e6645342ed81b9028e1cbc8ed80c3006e0814010815f03c5015e6df8f65053e3daa01ec02104b600f2027c0b90575006e004800d0b5e006c17e80088037025400d821f0cee07ac86f85ab0006143c004812b05ba3abc3da80f30bb6003433f8e5704e23ba47b6811720fa0d7200dc1eb21be006c012d1970011006e001850f09c606e429d400980de006c05a8009000a070c86b812a8013023c037802501fe19f400484a8804b023c33e801b029a002434587390e9a03c400d80250006023c0a6800903923a12012c009011e006c0a680e70cfa009200dc04f003601bc2f581830256052415b87370f0e10dc0848468809f006c037804f043e04ac001843702920adc39b878700ae01ec235404f80061abc0a4806905e6013c0df81750076072404780f3046219d4289880e80ef025433b80258e6600ea00dc0250036087c00481c31b02014e00c808e804b002400d806f01fe00940798679007607b47f440258072006c07f806f001220a40128fe88037006c002c0530009006e0bf801b0242299401d403f8bce096c2908fcd0bae17c41178dfa801300fc00480030bba03cc33f81b900ee067c196806f00f61a248da80ff08da06dc6f14077801206e400c801b01fe00fc001806f00f646d419e812a808328a41258076807f0024001806f037204ac04a8641086e04fc2ee80f30cfe1a2434285db007e096c0208105085600641f78121011e020c0668c0f0baa07ac11784c30c19033634285db0be2369440487d90a1a093c48285d68083096c04a812b016a09d40478019036215d4444403f812a19fc01f80b504ea023c00c81a70be206c201fc095020a00640bf801b011e41ac07f400f8bb60014047400b91c2094c7f040098012002c095803f00de02d40e190d68013002c07985df025600ec01f800901fe00640478095040e190402086a90b6e003a020c5330241002e34485db0a36036c037812b086e03342a78095001617c440988090e8612f41e283f107d6010474c400b81b6033428d86890bb617441e286b500de04ac00580950c821e74406902d0f361e1421b8689026a11a40e6833c826b176c0a48207011e00140e140cd8bb602f2005c0db0bb6002c05ec25b0a36175c2a7816707e24164020c0051d71002e90d80b500de04ac21b851b0b6614ac34485db019a45647ab81eb0c8a057409a847d06da002c80590330f02105c3cb84bd078a175c88b83ec801710dc00587a70f061d0c41784bd00820f346f982b2801713cc27880bd083e1dec3bc875f00160acc6a1804110dd057621b878d0f1e1d0c3d48f40819b) (ReplayFast.packedGroup 6 0x36d44bc41fb8baa176434a861b016107d68c980cb171e3dec3ff80c50be6031c12d85e70baa07be42b8a8c83d70c0c05641e383c600d413e8db883c73d9414a8dbe82df05bc14c8dbe82db05b46dd80d71ec105b60b686051b7107860f181e104fa05bc6e341e39b963e043028f8483c3373414c8f8281cb037c07780e483b3464c07b81d9085e142a06cc94901b106965aa885f0c0a05b46be407183b64154038405580aa06920efc0bf12cd0766015809d1ff203240b041d796f205820eac14300f60522012c4230199000e012800283a7009416d41cb804a091a019c0250065037601280dc8003181c00041c9804a18ea0e3c619000107160ef80008387122c00041bf804a0f420dec4bf000106ee1c580008373139c000412d825a00020dbc0250aa106ce1f08000836308dc00041af804a27020d6c025247106a646c8000834f097400041a5804a0dba0cfc0251b5106760128b98832f009478c4193804a42a20c7c55b0001063601289ba830b009477b4085804a02120c1c02504d505fe01291f482f300946fa4177804a28920bac025088505ce0128a0682e300947364167804a25d20afc0251c8d007600e800082bb25fc0004155a44a00020a9d23f0001053e01291f6829700943724149804a270a0a3c02513890516012895a82870094464413f804a3e8209ec025187d04ee012877e826f06a40004135a2aa0002098ce11000104ae0128202825300945ee412193c6000208bc673000104464e78000821b00946614109804a0bda082c4af00010406256800081ff19ac00040fb8cca000207bc6ab000103d6330800081e7197c00040f18c960002072c0251211037e0128a2081b7009443a40d3804a23c2068c0251215033e01281c4819b009451e40cb804a0aaa063c025148d03160128a428187168400040c18b4a000205fc025054902f62d38000817319a400040b58cda0002059c671000102c63378000815f00944b040ad804a28da054c0251499028633180008137199c0004099893e0002047c025139102260128dac8103009415281fd1d9d017e000802505a9017645f800080b700941e04051804a28a2024c20d04c1011e00086ab2406142a018c5e7029500b6018800100a2453c0168195000201440238f770b4e41f40038e69196612bc7ba8b871ed211ec1048ae0808f000401280510b161f5483e8007043a3ccc8548b9909d100b60008051229e00b47bb804720fa001c024821d1e650126000802500a2453c257802d008e41f400386710c3e3ddc1528fa104d242a47bc82e7062a155c4e28f58808f0004028802d1eee453c76d8219090d00b60168031806211040034031800201448a78210805b000402885a7216e32cc3fe81fd008e147401681c703aa074c7948025049a01447448dbd225e3ccc8548273062a38747ac80ad00621fec5ca805e808f000402884af1eea3a2402380491b7a3d8c70e813d1c8a02b40684051804a02640038051011e026c04e8dbd01023da442d84131ee23de414b8e6d1eb20224897805d00b63ccc6148c0b05461b5c0f08e1c81030d9c040409b8136003c1c180808137023c6598038811302240c581851cd204447514099a0aa023e22080070002023c2458210811f3b6c6de822508823ddc00385ad0ae60202044cf751b7a035c7b1407f8ffe01fa041cb2704da2bb202cc08300b201fc000849f0d5616b40448b8b00ca118403580eb019e1f7c2a281d511c502260ce8000810f045423b405980b22c9c71b808f0111016600084a7000200942768083012a01fc49980590196021a04ac2871681023e000849f12650226000802500fe016459386ab00ee01ac043d23902e204c202cc4cf166e0a0c4118059136d020e000807f0c96020c87187fe810701a401280010b42020c0b881fd24720a940308d7701ae3b2a041c0010b16168403f868305da020c59384cf00b2021c3328a4901f6364202cc02500b22cdc7578b44810f0bb43418dd2810700043558dd280ff0084034846e80ef0a0c59b406f804a07f40b89239054a03dc0304069894e0002031c02503fa05c491c82a5188d018601281fd02e248e41528ed080a7000428d85e50d5604b450a404f878a3e9412d4043957e01060128423144100de6a6802580020b24000804f006e00942b3814d008207bc24080c115c2010c8668aa2809f01041084043806e013c39b8787105e010a027c2b7006f013c02080370422030449d404f81de010e0208025042203045594041800200dc01291e10d8e22542c580410ace0534551892d162601ec1bb40418002010444a858b0d8e4784021802509da053486b8ad9009701ec1b8404380020094276814d008222542c586c7157e2aac750804a8083000444a858b0d8e47840128149029a00dc020867700862aac411804b9d5e25dc2c98ab6808700040128149029a07bc24080ef126a07c403d81bd0021010601b8025157e03bc4a2403f9db23b5c14f8d78807b18ac0304037836e00da01dc07b08d900e67fc81e4806f000435682f3006e0d0c899856702b20c6201bc0010d5a064c09740258976000200fc0010422040c3138d3c8037050470d401991320002007c0011ebe3c4a005cd4f1b7601d4004c47b15c1001600280091b8e035c7c1400982da0a7c6e640059efe37143028f7c8007001c05487cb17ba))) (q (q (ReplayFast.packedGroup 6 0xac00b81431395005e2418016805704f44e54029800603c407f8695003e043c08a917901ee14e2013c0f10a42398200fc007003e0f0c20b801f01e203fc07b814d0d2e1a540d083bf193221dc69c802703b615dc2bd8ee51fbe03644b68a092061009e07880ff0d2a21dc0fe80bf1039007e07880ff01ee1a340138d570812101400f8582804f03c407f80f7034202fc013802b006e00a4247802d04fe02ac6eb402d800603fc0e382951f2500ae05f8027008600a42478f9f044e379a014c99d096e02b2013c02700523d3413d8dae805309f41478db2804f36c47a580ab1e9d006e6a28e41043638ea00ac67b1a4a1cbc14590b900b242f4506401380f60ab2007c3690289002e08081d680130034034809703b24832003c135000e0024005829d03da12dc88581a31289002e034805101b60344054914d09ae19dc397901b0f421e5c2ed8185241a013c00a8a108013001c00480ad229a03dc39a87b7001604840ae80c510220332005c007001245343978797015a03dc06880db00a207b403480bf044646a40488015011a002c0fe84e500e20692005c223004e005403481c501d6320c02980930062134c0274009800e0a740f6806922162c9c00680090a5e01da004d14d0e6a1c7c14e81ed2216098c7d18b41038a018459b80d7092d001e0578423136d000e0038009020a003c01680130012041400780030b5a00ac0798007031a002c0808901177e041c07080450a8a259a001c00700120414007802d0016000a007c00b0012040408280f1001e006c2c185850a4245ec0e7401b800e0024082802f0fad003e00387d7097200240058105001e001c07080e30ffa05f401d4013801204140f2400b800e04ac0048101020a001c10880f1001615cc25c8103177e24040f2400b800e1f5c0038009042203c405a86970d1a01a40828027002600a407080e31e4604e4022851900360754005402f80522de2016c381070600a4053810680570674094802c804719dc56c8051130e178492e40078012041400340118d2e1a540ed90550395001e00880070066003c0048069154605342408b1300722b42008c02f0046001c008803300ae076c03a81290f32003c83c905500562da4271803e80eb015c0048069029a120403e8075206e02fc2718ec7053a3c3c4bb8039032d01f60e180e71abe435202bc00f00ae01d481b81de80eb40dc0fe4057801204a425c896703fa1f2c050812e80470024011806901bd008e003802f00ae003c01180cc80af002402884d50902030c066803980f607c432c40078012041400880330012001c0ac82110142236c00187cb080e06741bf40078022084425c8009000e04bc04580e70bde028446d80031966339a003c007211202fc0b68180802300240348011001e08440198011005e063401c811d035e057c016c02d070601f201cc00924020e0400180f300ae04940f28543025200e202bc6ef0077259c09481e4807300243e5896701e6173a008c033029a0044017803900860024240805721ae00ec03a405795c2015c143804b15b9015e02880a315c100e601780110422001c104834f08460392017c1050011004600481050021008e03d82831ecd0046004803300220284011828303e200bc76e80e9023a32cc0d7815f0071008e0a680090902010c011805700ea2cdc8ef80cc802303c4019814d0012120405a858b01820044017804300ea435c56c4075a19a2b3a02bc91b21ae24aa017c14d0096010a008c0f1016a0304017800900660534240804300f603bc008890f0f1100ce080800880373d9c7b082931b71002e0ad8db68013002402b800b022e02f40fe801b022208444b3400b80ae006c005800902de01d405e83b503fa00cc2718ed908f607a472c40758036044410887ca80170444016800b03c500ce00481fd017e10740cb8ec6801706f4005800903fa02fc0f7803d03e23b1c5c7803304223b7a01ec19f1cf20332005c009017e08442088385209e259a004c0b100ae002400580a7033a041c4b387cb017a1ff2005c01b013a002c02b80b1022200f41c28601000e060403a8146813b002c00481950972015c05882ed05c618ac30f80e10166041c09380bd032604cc4b3400b801206540b8813b23e242240b182e68013015c08880b1001205c43008089000e2a3401e838500ea002c570821b1e61002608880090bf604fc2f880b1000e07bc09180e91082259c0c081e7027a161c40488128013002400dc193021a328a004c0090222006c1c28057016200f63e58967017a32ca00dc411001307d4053809d01620444004840d031e1ffc067801b028200f2067c0cf194507d6058811100120a240c7c0f700d50026003816d1cca38c47aa80091eb505b6104814680af04440f1802d1caa015a058c16d03b607d410880f1031e02c427791ce83eb064c0ce8b9a82db084407880b10d2a1a5c6f0405782da015a0f7c1f5022303c408880c1016203dc0f741f5891a2d0203cd17d0b5901d6003807900ea157471641ef83de07d40b78e5502d907be0b780f101621a540f1802d01da05b20b7c1ef01e2044405880c10d2a07ec0b7802d01da015a0b7c111018205bc54685731ed507ee0f78111018204a40fac1e3005907be8c98b8f01963dec0f78f2b03ea02a40ff8f7303f617045a241f5884607d20ffd193081a) (ReplayFast.packedGroup 6 0xc8858993032d0026004801d0022079c00181eb015a109c5b24009800a00448e4804303fa17ac05f81c5039a395c83e800901de0ba200cc0050042009402185ef0022101c0f3802701a20ad4077872f1f6a40d400c800501b600440fc8b0b00060314107803104123bc4837808f05f20bb46718067175638fa010c01103ce000c0738a2f0199004601780210506008c09b805b0021008e2c88003002f108c0624011800a00bc0108283020a14ac01680030cee06cc09b814d002e07c47648ee1006a004401180371f9e120c4f24017805e00841418137002d00d6764821d1d6d00be017854d004b0094001402f805a000c8798ddf165500b6016802f21e60332017c005005a008400186770a56004c69282830b22406c0628137029a1e840a7808502e500b61818002804300b4009802101ee01ac01080bf035203c45be402d804206a4078802d01122df2016c1a901e2084448a4021805a009c0028021029a000c33b80cd238605fc0bc8172805b00140a680030cee1db4013802903ba2c2c06285fb041e08240188f1e8053061439980ae804f108c0014021800a000c00e8aa3015a0a44496401d8006108c0064003800600745e69246803b00740018685035203c459b91371681007600180630cfa491c50685e9047e060c10a8017a326032a001c005157e001400b814d000602a45938b3711de34940f888230e6e410c7e789b70e1a1d4c8fc8021004e251417a824b141a06dc01a801d081e06d2013c005029a068c69080ef0642059414d801300e61b7a010c0a9010a05e400989450346415a00eccb30bde11c404580f9183601240448530802f001455f81a901e2000c5768b41166e10dc46a40038006005c0d4861b1fdd005e5938017002a2bb40528944802f039c001c0050006007400b814d004204b434a8018804302544db873302aa45ba00bc1c50006007400b8094803b00740e2801f81522d0478a89b6803b02fc0d680031e9e020c00bd13922b202ea001c105002e040459385eb2272007c1c08095000602fc0d68e63034e3d2414c8f4d03a63cf410882bd1de9000e0028105227217ac00f8381005a009c0018b0b069e083c10481bb1c7a3a6c13881770346248200ac005157d004e0df83031109003e141804a801b00140218051014a0342004c91d127609c41ae400780860016002800900d6001a002c069000a13b42654005801200140b38099001e003481780e908de38dc21a802102961f4c009812d029200540474013800a059c0078013003a002404c800d205e00ec017846f0042019409480fd013e301c71b9089061e084402a8457026201e4084401d800a059c04c8028801f003400281670072003c00e4039801e002c00383010b5900160068039000a01a4014c00904ee03fa002d089003600a423786230c56061c002403b813200248d481b8807300e48448069001600348f581e0807301fc009d01700130034004802b00260e5a004c695000e00ac07b801301da46a40048011086610242c180ba806b48642f482ed047e3194044919c806746e415a4031841200c4019803b038200d428785f30c7e17c402882710ac61f0c3648039058500ee019850f0c7e19dc01d82c30e7a1f6400680df086e014201dc0350be617c401cc2f9018e02bc63281be806b00cc33b84f50bc207cc39a872f20361edc81a8dcf06a2344421a8557038240343d084591c12037a019c035019a00d4019824d0be617c40638881078a45343978797000e037c1a6825a806b0c0c53280338be617c421180cd018e02bc74f8221045e06fc04782d1204240a2018c303125d000e6f58002805f042c001402d8236000a015c0fb000500a607a8002804f0464001401b8172000a00bc1130005004e04d8002801f0454001400b8006009c00b80c10172002c3d18777006a1dc2005c017005200ac017801b004e030407881a1001e17bc1f581990015003e00180c30086030407d80b90b1601bc007801300be00b2009c07b056a1cd439b87b70f0e14f42a0860b0d1211ac00988ff01a232244a2401b800600ac0178029004e005c0d0810d022a424401880430006030405c8033091e05842b98be3003603bc0a540338bde05344968aa101de1cdc386816500e60fca017c0030052005c07d802f00d600c600b814d0182030c2c58031008623dc0cd804b134900c600180170186009c06080b900de000c0a680c3018203ec05c858b0cee010c271802d00be01ec7f9402f8006005c0608029004e030c07d80b90b160684035806f001e00c4017402d83fa02fc01680808063010c01e807b0bc205a2017c0030172162c017804309b2066c025803c805f011c069402d81aa054a015c003002e02e4060802702c203ec078805d02b206445bc40298006005c05c8086804f005c06089be802f000c08d8016803f44e40d8401781e203fc34b80f7003e005c086815f004e00a436f823f1dca309a014c0f101fe03dc00f8011004e005c0af868d0bfe05ac2c181c901920f0c0a84027804e422407880ff021a007c00889ca804f000c07880ff002e043408a801f0296004417480ef008600344f54017821a007c0458003035603c407f810f022a1a5c8bc801f0d2a05d414081db004e07dc291800301e203fc34b8695003e0a1407b828103b6045411781e702f630b4014806d01ba)) (q (ReplayFast.packedGroup 4 0x3c72012c0050412191c06f80d1037e097a010c0130151007e00880cd0027007c00988871289007e00e80e7003d004e00e801f000a010c077864704122a8418883f70e5e23bc00986c1168a491c28b865721d5007e4438011166d007600e8021003e0342010c005004a07b4000858b0022010c07782bb0e6a1c7c010819f0412288a010c003000a0094021802103da03bc15d87350f8200042c5863f006208243be822b0aca182c14f82ac804b007c0574023867a014200fc0010b16154c443801e803b0074010c0010b16154c00f401d806200441048df9019a006400e8031041237e4000858b00421df428b8013018e179408f4021806208246fc80ae803b00c41048df920521cf4821914d015d00460088006803300ac00040118a1e16440f880330cb610dc21d843d041207c42c886470a1e0d8422e82bb0456161c397804d0e3a1cf43df822920523d1416382791a3235fc05b9087031607442008238801b16b4000400981820002001c0bd0003001400180410012000400c80030cee108c05681a900a203c421b88d5018900260018001003219dc2118051001a10dc46a80c50016378c86b4001802207f405f85eb0012007400081c52112004c83e89ca803b001400881e703fa0ad43978fb5029a000c33b801d179a00a200ec01103ce) (q (ReplayFast.packedGroup 3 0x1e0018b40800b0014003867700c6004c9234007801600140088b37000e3c3c0064007800e0b4c4fc400d966e0044271910a801700042c5801500f607c400c8011000a0054006800b001e208c074842308e226da00cc68902d1005600a84230021004e00c8188800f00640ab4005800a001c0218013067a2b62009c005126a010c55087370f0e03bc26c86b308d1001e000858b0022001c03d83c908462512008c0cd00220004002801903e2037c2c580c100f60f2406891a102d2031c0c4817280230314001c0110026033400e80e7003e00740098021000a00c4000801b0006082406f8553004a084411085fb0046) (ReplayFast.packedGroup 0 0x40048003000d000600580050002030c001c003002d002e00280010186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31021 : (runProg 6 (evenMask 217) (s31021,get4 s31021 0) p31021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h98 h102 h107 h110 h111 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31021 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5578 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6923,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4562,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1126,(R Z5704 u127 127),Z1126,Z1126⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7320,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4978 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u27 Z1558 27),Z5828,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u111 Z2489 111),Z6636,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z5279 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u107 107),(R Z6008 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2661,(R Z6801 u68 68),Z2661,Z2661⟩,⟨Z3707,Z7777,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z5614 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6306,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2958 121),(R Z6999 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5770,Z1222,Z1222⟩,⟨(R u76 Z2281 76),Z6486,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7446 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5028 u107 107) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5848,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6712,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z7636,Z3517,Z3517⟩⟩,⟨⟨Z758,Z5298,Z758,Z758⟩,⟨Z1831,Z6050,Z1831,Z1831⟩,⟨Z2694,(R (R Z6821 u68 68) u98 98),Z2694,Z2694⟩,⟨Z3742,Z7845,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4239,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,Z5643,Z1067,Z1067⟩,⟨(R u57 Z2097 57),Z6354,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3030 57),Z7124,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4663 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1361 27),(R Z5788 u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2319 u47 47),Z6532,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩,⟨⟨Z635,Z5052,Z635,Z635⟩,⟨Z1656,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1656,Z1656⟩,⟨(R Z2586 u58 58),(R Z6741 u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3579,(R Z7707 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z802 76),Z5514,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1869 u68 68),Z6108,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2735,(R (R Z6846 u28 28) u68 68),Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨Z194,Z4406,Z194,Z194⟩,⟨(R Z1097 u30 30),(R Z5676 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2149,Z6398,Z2149,Z2149⟩,⟨Z3106,(R Z7238 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4712 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1495,Z1495⟩,⟨(R (R u111 (R Z2448 u107 107) 111) u127 127),Z6582,(R (R u111 (R Z2448 u107 107) 111) u127 127),(R (R u111 (R Z2448 u107 107) 111) u127 127)⟩,⟨Z3380,Z7535,Z3380,Z3380⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5244 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1732,(R Z5976 u68 68),Z1732,Z1732⟩,⟨Z2635,(R Z6772 u68 68),Z2635,Z2635⟩,⟨Z3641,(R (R Z7741 u28 28) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R Z5554 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,Z6184,Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R Z6868 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5583 u127 127),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z2013 71),(R Z6254 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z6950,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4578 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1135 7),(R Z5754 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6448,Z2247,Z2247⟩,⟨(R u62 Z3191 62),(R Z7357 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4986,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u27 Z1566 27),Z5833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2500,Z6648,Z2500,Z2500⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R Z5283 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z6014 u68 68),Z1819,Z1819⟩,⟨Z2665,(R Z6807 u68 68),Z2665,Z2665⟩,⟨Z3715,(R Z7799 u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4110 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2061,Z6316,Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z7037,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4619 u107 107) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5775,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2285,(R Z6494 u28 28),Z2285,Z2285⟩,⟨(R Z3237 u47 47),Z7454,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨Z1637,Z5853,Z1637,Z1637⟩,⟨(R u121 Z2551 121),(R Z6719 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z7647 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z783 u12 12),(R Z5302 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1835,Z6058,Z1835,Z1835⟩,⟨(R Z2713 u120 120),(R Z6830 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4251 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R Z5649 u127 127),Z1074,Z1074⟩,⟨(R u121 Z2115 121),(R Z6362 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7147 u98 98),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4676,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u111 Z2336 111),(R Z6544 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩,⟨⟨Z646,Z5225,Z646,Z646⟩,⟨(R u1 Z1666 1),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u98 98),(R Z6750 u68 68),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3594,Z7716,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5518 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z6130 u28 28),Z1888,Z1888⟩,⟨Z2744,(R Z6850 u68 68),Z2744,Z2744⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4431,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5684 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2159 u58 58),Z6408,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3117,(R Z7252 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z440,(R (R Z4724 u56 56) u120 120),Z440,Z440⟩,⟨Z1499,(R (R Z5813 u107 107) u127 127),Z1499,Z1499⟩,⟨(R (R u111 (R Z2452 u107 107) 111) u127 127),Z6594,(R (R u111 (R Z2452 u107 107) 111) u127 127),(R (R u111 (R Z2452 u107 107) 111) u127 127)⟩,⟨Z3386,Z7550,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R Z5255 u56 56) u120 120),Z680,Z680⟩,⟨Z1770,(R Z5984 u68 68),Z1770,Z1770⟩,⟨Z2642,(R Z6782 u68 68),Z2642,Z2642⟩,⟨Z3647,(R Z7749 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z868 20),Z5561,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u102 Z1966 102),(R Z6196 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2807 126),(R Z6876 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3919,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5588,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6268,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2950 121),(R Z6972 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4587 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5759 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6460,Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z7400,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4999 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1600 u87 87) u91 91),Z5838,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,(R Z7608 u98 98),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5289 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,(R Z6026 u68 68),Z1823,Z1823⟩,⟨(R u20 Z2670 20),(R Z6811 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3722,(R Z7810 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4119 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5632,Z1032,Z1032⟩,⟨Z2074,Z6324,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7070,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5779,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u107 107),Z6506,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7489,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,Z5042,Z615,Z615⟩,⟨Z1641,Z5858,Z1641,Z1641⟩,⟨Z2566,(R Z6726 u68 68),Z2566,Z2566⟩,⟨Z3564,(R Z7690 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z790 76),Z5308,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1843,Z6074,Z1843,Z1843⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6835 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4383,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5663 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6374,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7195,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4684 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u62 Z2354 62),(R Z6555 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z7518,Z3353,Z3353⟩⟩,⟨⟨Z651,Z5233,Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5958 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u98 98),(R (R Z6756 u68 68) u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3614,Z7729,Z3614,Z3614⟩⟩,⟨⟨(R Z833 u25 25),Z5527,(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨Z2766,(R Z6855 u68 68),Z2766,Z2766⟩,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4458 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5691,Z1113,Z1113⟩,⟨(R Z2185 u110 110),Z6416,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3121,Z7273,Z3121,Z3121⟩⟩,⟨⟨(R Z462 u12 12),Z4924,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),Z5817,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6604 u98 98),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩,⟨⟨Z689,Z5271,Z689,Z689⟩,⟨Z1787,(R (R Z5992 u28 28) u68 68),Z1787,Z1787⟩,⟨Z2647,(R Z6789 u68 68),Z2647,Z2647⟩,⟨Z3663,(R Z7754 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5566,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6208,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4071,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),(R Z5597 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2035,Z6292,Z2035,Z2035⟩,⟨(R u121 Z2954 121),Z6988,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4596 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2267 u12 12),Z6468,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3204 126),Z7418,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5021 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z5843,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6688,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3475,Z7623,Z3475,Z3475⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5293,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1827,Z6040,Z1827,Z1827⟩,⟨Z2680,(R Z6816 u68 68),Z2680,Z2680⟩,⟨Z3735,Z7828,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4223,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5637 u127 127),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6342,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4648 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5784,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2304,Z6516,Z2304,Z2304⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z5046 u127 127),Z625,Z625⟩,⟨Z1650,(R Z5862 u127 127),Z1650,Z1650⟩,⟨(R Z2581 u58 58),(R Z6735 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3570,(R Z7696 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z797 76),(R Z5312 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1861,Z6086,Z1861,Z1861⟩,⟨Z2726,(R (R (R Z6840 u28 28) u68 68) u98 98),Z2726,Z2726⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4391,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,Z5668,Z1086,Z1086⟩,⟨Z2141,Z6384,Z2141,Z2141⟩,⟨Z3102,(R Z7205 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4700 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1476,Z1476⟩,⟨(R u62 Z2367 62),(R Z6572 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7524 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z656,Z5240,Z656,Z656⟩,⟨(R u65 Z1704 65),(R Z5968 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z6760 u68 68),Z2623,Z2623⟩,⟨Z3620,(R Z7736 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),Z5545,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1903 102),Z6168,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2771,(R (R Z6861 u68 68) u98 98),Z2771,Z2771⟩,Z3835⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4502 u56 56) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1121,(R (R Z5699 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2191,Z6424,Z2191,Z2191⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7295,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4966,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨(R u111 Z2485 111),(R Z6622 u98 98),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z702 u110 110),Z5275,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1794,(R (R Z6000 u68 68) u98 98),Z1794,Z1794⟩,⟨Z2656,(R (R Z6796 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3690,(R Z7762 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z909,(R (R Z5574 u56 56) u120 120),Z909,Z909⟩,⟨(R u7 Z1984 7),Z6226,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z6919,Z2863,Z2863⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5580 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2007 71),Z6244,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6926,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4564,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1127,(R (R Z5705 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2243,Z6436,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,Z4981,Z493,Z493⟩,⟨(R u27 Z1560 27),(R (R Z5829 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u111 Z2490 111),Z6638,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R Z5280 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u107 107),(R Z6010 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2662,(R Z6802 u68 68),Z2662,Z2662⟩,⟨Z3708,Z7778,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),Z5615,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2055 u56 56),Z6308,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2959 121),Z7017,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5771 u56 56) u120 120),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2282,Z6488,Z2282,Z2282⟩,⟨(R Z3233 u64 64),(R Z7448 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5029,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5849 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6715 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩,⟨⟨Z774,Z5299,Z774,Z774⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨Z2695,(R Z6822 u68 68),Z2695,Z2695⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u87 87),(R (R Z5644 u56 56) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2099 57),Z6356,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7126,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4664 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5789 u107 107),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2320,(R Z6536 u28 28),Z2320,Z2320⟩,⟨Z3328,Z7505,Z3328,Z3328⟩⟩,⟨⟨Z638,(R (R Z5054 u56 56) u120 120),Z638,Z638⟩,⟨Z1658,(R (R Z5869 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2587,(R Z6743 u68 68),Z2587,Z2587⟩,⟨Z3589,(R Z7708 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z803 76),Z5515,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6120,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2738,(R (R Z6847 u28 28) u68 68),Z2738,Z2738⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4408,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2151,Z6400,Z2151,Z2151⟩,⟨Z3114,Z7246,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z428 65),(R Z4720 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,(R (R Z5810 u107 107) u127 127),Z1496,Z1496⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6584,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3382,Z7537,Z3382,Z3382⟩⟩,⟨⟨(R Z677 u30 30),Z5245,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u38 38),(R Z5978 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2637,(R Z6774 u68 68),Z2637,Z2637⟩,⟨Z3642,(R (R Z7743 u28 28) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z5555 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1953 102),Z6188,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6869 u68 68),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z935 27),(R (R Z5584 u56 56) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6952,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4579 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1137 7),(R Z5755 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6450,Z2248,Z2248⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7370 u98 98),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4988 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u27 Z1571 27),(R Z5834 u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2506 u110 110),Z6652,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3455,Z7603,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5284 u107 107) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z6016 u68 68),Z1820,Z1820⟩,⟨Z2666,(R (R Z6808 u28 28) u68 68),Z2666,Z2666⟩,⟨Z3716,(R Z7801 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4111 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5624 u107 107) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u102 Z2067 102),(R Z6318 u98 98),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4620 u107 107) u127 127),Z334,Z334⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5776 u56 56) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2286 76),Z6498,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3302 126),(R Z7461 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,Z5036,Z605,Z605⟩,⟨Z1638,(R (R Z5854 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2560,(R Z6720 u68 68),Z2560,Z2560⟩,⟨Z3534,(R Z7648 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5304 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1836,Z6060,Z1836,Z1836⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6831 u68 68) u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4252 u127 127),Z88,Z88⟩,⟨(R Z1075 u87 87),(R (R Z5650 u56 56) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2117 121),(R Z6363 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7153,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4680,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5794 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2339,(R Z6550 u28 28),Z2339,Z2339⟩,⟨Z3341,(R Z7514 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z647,Z5229,Z647,Z647⟩,⟨(R u1 Z1668 1),(R Z5875 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,(R Z6751 u68 68),Z2608,Z2608⟩,⟨Z3595,Z7723,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z5519,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),(R Z6132 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2745,(R Z6851 u68 68),Z2745,Z2745⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4439,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5686 u127 127),Z1105,Z1105⟩,⟨(R Z2161 u58 58),(R Z6410 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3118,(R Z7267 u98 98),Z3118,Z3118⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1530 126),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u111 (R Z2453 u107 107) 111) u127 127),Z6596,(R (R u111 (R Z2453 u107 107) 111) u127 127),(R (R u111 (R Z2453 u107 107) 111) u127 127)⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z5268 u107 107),Z683,Z683⟩,⟨Z1773,(R Z5986 u68 68),Z1773,Z1773⟩,⟨Z2644,(R (R Z6785 u68 68) u98 98),Z2644,Z2644⟩,⟨Z3651,(R Z7750 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u26 Z873 26),Z5562,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6200,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6877 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5589 u107 107),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6975,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4590 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5760 u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R Z6462 u98 98),Z2256,Z2256⟩,⟨(R u126 Z3200 126),Z7412,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5012 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5840 u56 56) u120 120),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2515 57),Z6674,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3470,Z7613,Z3470,Z3470⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5290,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1824,(R Z6028 u68 68),Z1824,Z1824⟩,⟨Z2674,(R Z6812 u68 68),Z2674,Z2674⟩,⟨Z3725,(R Z7813 u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4199,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5633,Z1044,Z1044⟩,⟨(R Z2081 u120 120),Z6328,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7073,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4639 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5780 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,Z6508,Z2295,Z2295⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩,⟨⟨Z620,Z5043,Z620,Z620⟩,⟨Z1643,(R Z5859 u127 127),Z1643,Z1643⟩,⟨Z2573,(R Z6727 u68 68),Z2573,Z2573⟩,⟨Z3566,(R Z7692 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z791 76),(R Z5309 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1849,Z6076,Z1849,Z1849⟩,⟨Z2719,(R Z6837 u68 68),Z2719,Z2719⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,Z5665,Z1080,Z1080⟩,⟨(R Z2131 u107 107),Z6376,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4696,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5800 u107 107),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u62 Z2358 62),(R Z6562 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,Z7520,Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z5234 u127 127),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5962 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6757 u68 68),Z2613,Z2613⟩,⟨Z3615,(R (R Z7733 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),Z5528,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1899 102),Z6152,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2767,(R (R Z6856 u68 68) u98 98),Z2767,Z2767⟩,Z3823⟩⟩,⟨⟨⟨Z247,(R (R Z4459 u56 56) u120 120),Z247,Z247⟩,⟨Z1114,Z5693,Z1114,Z1114⟩,⟨(R Z2186 u98 98),(R Z6418 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3123,Z7274,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z467 76),Z4931,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),Z5819,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6610 u98 98),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3415,Z7584,Z3415,Z3415⟩⟩,⟨⟨Z695,Z5272,Z695,Z695⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨Z2649,(R Z6793 u68 68),Z2649,Z2649⟩,⟨Z3665,(R Z7755 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u26 Z882 26),Z5568,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),Z6212,(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨Z2836,Z6892,Z2836,Z2836⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R Z5608 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2048,Z6296,Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z6994 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4600 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5766,Z1182,Z1182⟩,⟨(R Z2268 u12 12),Z6470,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3206 126),Z7421,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5023 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R (R Z5844 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6694,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3477,Z7628,Z3477,Z3477⟩⟩,⟨⟨(R u71 Z748 71),Z5294,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z6044,Z1828,Z1828⟩,⟨(R u20 Z2681 20),(R Z6817 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3737,Z7829,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5638,Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z6348,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),Z7103,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4652,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5785 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2313,Z6518,Z2313,Z2313⟩,⟨Z3323,Z7497,Z3323,Z3323⟩⟩,⟨⟨Z628,(R (R Z5048 u56 56) u120 120),Z628,Z628⟩,⟨Z1652,(R (R Z5863 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2582 u58 58),(R Z6737 u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3572,Z7701,Z3572,Z3572⟩⟩,⟨⟨Z798,Z5509,Z798,Z798⟩,⟨(R (R Z1866 u68 68) u98 98),Z6100,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2729,(R (R Z6841 u28 28) u68 68),Z2729,Z2729⟩,Z3783⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4392,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1088,(R (R Z5669 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2143,Z6386,Z2143,Z2143⟩,⟨Z3103,Z7216,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,(R Z5805 u107 107),Z1484,Z1484⟩,⟨(R Z2370 u38 38),Z6574,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3375,(R Z7526 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨(R Z1706 u98 98),(R Z5970 u68 68),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2629,(R Z6764 u68 68),Z2629,Z2629⟩,⟨Z3632,(R Z7737 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),Z5547,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1905 102),Z6172,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2772,(R Z6864 u68 68),Z2772,Z2772⟩,Z3837⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4504 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1123,(R Z5701 u127 127),Z1123,Z1123⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4973,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u27 Z1554 27),(R (R Z5825 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u111 Z2486 111),(R Z6628 u98 98),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3425,(R (R Z7589 u28 28) u98 98),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),(R Z5276 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1797,(R Z6002 u68 68),Z1797,Z1797⟩,⟨Z2658,(R Z6797 u68 68),Z2658,Z2658⟩,⟨Z3691,(R Z7765 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5575,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6920,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5581 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6248,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z6934,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,Z4574,Z290,Z290⟩,⟨Z1128,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1128,Z1128⟩,⟨Z2244,Z6442,Z2244,Z2244⟩,⟨(R u62 Z3181 62),Z7332,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4984,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u27 Z1564 27),(R Z5831 u127 127),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2497,Z6640,Z2497,Z2497⟩,⟨Z3446,(R Z7595 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z5281 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),(R Z6011 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,(R Z6804 u68 68),Z2663,Z2663⟩,⟨Z3710,Z7787,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R Z5616 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z2057 102),(R Z6310 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2960 121),Z7018,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5772,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2283 76),Z6490,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7449 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5030,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1633,(R (R Z5850 u56 56) u120 120),Z1633,Z1633⟩,⟨(R u121 Z2548 121),(R Z6716 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z7643 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5300 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,Z6054,Z1833,Z1833⟩,⟨Z2700,(R Z6824 u68 68),Z2700,Z2700⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4243 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u87 87),(R Z5646 u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2102 57),Z6358,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),(R Z7132 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R Z5790 u107 107),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R Z2321 u47 47),(R (R Z6538 u28 28) u98 98),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3331,Z7508,Z3331,Z3331⟩⟩,⟨⟨Z641,(R (R (R Z5055 u56 56) u120 120) u127 127),Z641,Z641⟩,⟨Z1659,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1659,Z1659⟩,⟨Z2590,(R Z6744 u68 68),Z2590,Z2590⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨Z808,Z5516,Z808,Z808⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨Z2740,(R (R Z6848 u68 68) u98 98),Z2740,Z2740⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5678 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2154,Z6404,Z2154,Z2154⟩,⟨Z3115,(R Z7248 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4722 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1497,Z1497⟩,⟨(R (R u111 (R Z2450 u107 107) 111) u127 127),Z6586,(R (R u111 (R Z2450 u107 107) 111) u127 127),(R (R u111 (R Z2450 u107 107) 111) u127 127)⟩,⟨Z3384,Z7547,Z3384,Z3384⟩⟩,⟨⟨(R Z678 u30 30),(R Z5249 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1735 u38 38),(R Z5980 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2638,(R Z6779 u68 68),Z2638,Z2638⟩,⟨Z3644,(R (R Z7744 u28 28) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z859,(R (R (R Z5556 u56 56) u107 107) u120 120),Z859,Z859⟩,⟨(R u102 Z1954 102),Z6190,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2803 126),(R Z6870 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6260,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6955,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z294,(R (R Z4580 u56 56) u120 120),Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5757 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z6452,Z2250,Z2250⟩,⟨(R u126 Z3195 126),Z7379,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4990 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u27 Z1572 27),(R (R Z5835 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2507,Z6656,Z2507,Z2507⟩,⟨Z3456,(R Z7605 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),Z5286,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,(R Z6022 u68 68),Z1821,Z1821⟩,⟨Z2668,(R Z6809 u68 68),Z2668,Z2668⟩,⟨Z3718,(R Z7806 u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4112 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5629 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z2069 102),(R Z6320 u98 98),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2964 121),Z7056,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4628,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5777,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6500,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3303 126),(R Z7466 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,(R (R Z5039 u56 56) u120 120),Z606,Z606⟩,⟨Z1639,(R Z5856 u127 127),Z1639,Z1639⟩,⟨Z2561,(R (R Z6723 u68 68) u98 98),Z2561,Z2561⟩,⟨Z3550,(R Z7650 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z787,(R Z5306 u127 127),Z787,Z787⟩,⟨Z1837,(R Z6062 u28 28),Z1837,Z1837⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6832 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4371,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6368,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7173,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4681 u56 56) u120 120),Z387,Z387⟩,⟨Z1447,(R (R Z5795 u107 107) u127 127),Z1447,Z1447⟩,⟨(R Z2346 u110 110),(R Z6552 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨Z649,Z5231,Z649,Z649⟩,⟨(R u1 Z1669 1),(R Z5954 u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2610 u98 98),(R Z6753 u68 68),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3596,Z7725,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R Z5520 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u38 38),Z6136,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2748,(R Z6852 u68 68),Z2748,Z2748⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4443,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z5689,Z1107,Z1107⟩,⟨(R Z2162 u58 58),(R Z6411 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3119,(R Z7268 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z684,Z5269,Z684,Z684⟩,⟨Z1779,(R Z5988 u68 68),Z1779,Z1779⟩,⟨Z2645,(R Z6786 u68 68),Z2645,Z2645⟩,⟨Z3656,(R Z7752 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5563 u56 56) u120 120),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R Z6204 u98 98),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u126 Z2816 126),(R Z6879 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3963 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z5591,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6276,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2952 121),Z6978,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4592 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5762,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R Z6464 u98 98),Z2259,Z2259⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z584 76),Z5015,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5841,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2516 57),Z6682,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3471,Z7614,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z5291 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R u20 Z2675 20),(R Z6813 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3729,Z7823,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5634,Z1046,Z1046⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4640 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5782 u127 127),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,Z6512,Z2300,Z2300⟩,⟨Z3318,(R Z7491 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z621,(R (R Z5044 u56 56) u120 120),Z621,Z621⟩,⟨Z1646,(R (R Z5860 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2576,(R Z6731 u68 68),Z2576,Z2576⟩,⟨Z3568,(R Z7693 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5310 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1850,Z6080,Z1850,Z1850⟩,⟨Z2722,(R Z6838 u68 68),Z2722,Z2722⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5666,Z1082,Z1082⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7203,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4698 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R (R Z5801 u107 107) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2360 62),(R Z6566 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z7521,Z3359,Z3359⟩⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5964 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6758 u68 68),Z2619,Z2619⟩,⟨Z3616,(R Z7734 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5529 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1900 102),Z6162,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2769,(R (R Z6858 u68 68) u98 98),Z2769,Z2769⟩,Z3830⟩⟩,⟨⟨⟨Z261,(R (R Z4460 u56 56) u120 120),Z261,Z261⟩,⟨Z1116,(R (R Z5695 u56 56) u120 120),Z1116,Z1116⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6420 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3124,Z7276,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z470 76),Z4933,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),(R (R Z5820 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6614 u98 98),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩,⟨⟨(R Z700 u110 110),Z5273,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1789,(R Z5996 u68 68),Z1789,Z1789⟩,⟨Z2651,(R Z6794 u68 68),Z2651,Z2651⟩,⟨Z3670,(R Z7759 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5569 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨Z2838,Z6901,Z2838,Z2838⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),Z5610,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2052 u38 38),Z6300,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4607 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R Z5767 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2279,Z6472,Z2279,Z2279⟩,⟨(R u126 Z3208 126),(R Z7424 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1614,(R Z5846 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6698,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,Z7629,Z3509,Z3509⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5295 u56 56) u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,⟨(R u20 Z2682 20),(R Z6818 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3739,Z7839,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5640 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u57 Z2093 57),Z6350,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7105,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4660,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u27 Z1358 27),(R (R Z5786 u56 56) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2316 u47 47),Z6526,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩,⟨⟨Z631,(R Z5050 u127 127),Z631,Z631⟩,⟨Z1654,(R Z5865 u127 127),Z1654,Z1654⟩,⟨(R Z2584 u58 58),(R (R Z6738 u28 28) u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,Z7703,Z3574,Z3574⟩⟩,⟨⟨Z799,Z5511,Z799,Z799⟩,⟨(R (R Z1867 u68 68) u98 98),Z6104,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2731,(R (R Z6843 u28 28) u68 68),Z2731,Z2731⟩,Z3784⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4399,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1092,Z5670,Z1092,Z1092⟩,⟨Z2145,Z6394,Z2145,Z2145⟩,⟨Z3104,(R Z7217 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z422 65),(R Z4708 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R (R Z5806 u107 107) u127 127),Z1487,Z1487⟩,⟨(R u111 Z2429 111),Z6576,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3376,(R Z7529 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨Z1714,(R Z5972 u68 68),Z1714,Z1714⟩,⟨Z2632,(R Z6767 u68 68),Z2632,Z2632⟩,⟨Z3633,(R Z7739 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5548 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z6176,Z1911,Z1911⟩,⟨(R u62 Z2777 62),(R Z6865 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3839⟩⟩,⟨⟨⟨Z285,(R Z4554 u107 107),Z285,Z285⟩,⟨Z1124,(R (R Z5702 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2210 u47 47),Z6430,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7308,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4975,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1555,Z5826,Z1555,Z1555⟩,⟨(R u111 Z2487 111),Z6632,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z704 u110 110),(R Z5277 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1813 u107 107),(R Z6003 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2659,(R (R Z6798 u68 68) u98 98),Z2659,Z2659⟩,⟨Z3696,(R Z7769 u98 98),Z3696,Z3696⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5576 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6234,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6921,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5582,Z917,Z917⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6252,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2939 57),Z6937,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4576,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1132 7),(R Z5753 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6446,Z2245,Z2245⟩,⟨(R u62 Z3182 62),(R Z7333 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4985,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1565 27),(R (R Z5832 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2498,Z6646,Z2498,Z2498⟩,⟨Z3451,(R Z7596 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z6012 u68 68),Z1818,Z1818⟩,⟨Z2664,(R Z6806 u68 68),Z2664,Z2664⟩,⟨Z3713,(R Z7798 u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4109 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R Z5618 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z2058 102),(R Z6312 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2961 121),Z7020,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5774,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2284 76),Z6492,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7451 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5033 u56 56) u120 120),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1634,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1634,Z1634⟩,⟨(R u121 Z2550 121),(R Z6717 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7646 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z780 u12 12),Z5301,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨Z2706,(R (R Z6829 u28 28) u68 68),Z2706,Z2706⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4244 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u87 87),(R (R Z5647 u56 56) u120 120),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2105,Z6359,Z2105,Z2105⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7145 u98 98),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4671 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5792 u107 107),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u111 Z2332 111),(R Z6542 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z644,Z5222,Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z5871 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R Z6746 u68 68),Z2599,Z2599⟩,⟨Z3593,Z7714,Z3593,Z3593⟩⟩,⟨⟨Z811,Z5517,Z811,Z811⟩,⟨Z1885,Z6128,Z1885,Z1885⟩,⟨Z2741,(R Z6849 u68 68),Z2741,Z2741⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4412 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5683,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u58 58),Z6406,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3116,(R Z7251 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,(R Z5812 u107 107),Z1498,Z1498⟩,⟨(R (R u111 Z2451 111) u127 127),Z6588,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3385,Z7548,Z3385,Z3385⟩⟩,⟨⟨Z679,Z5254,Z679,Z679⟩,⟨Z1765,(R Z5982 u68 68),Z1765,Z1765⟩,⟨Z2640,(R Z6780 u68 68),Z2640,Z2640⟩,⟨Z3645,(R (R Z7746 u28 28) u98 98),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R Z5558 u107 107) u127 127),Z864,Z864⟩,⟨(R u102 Z1960 102),Z6192,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6874 u68 68),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5586 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z6264 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z6961 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R Z6456 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3197 126),Z7398,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4994,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1582,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z6658,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,(R Z7607 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),Z5288,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R Z6024 u68 68),Z1822,Z1822⟩,⟨Z2669,(R (R Z6810 u68 68) u98 98),Z2669,Z2669⟩,⟨Z3719,(R Z7808 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨Z1023,(R Z5631 u127 127),Z1023,Z1023⟩,⟨(R u102 Z2071 102),Z6322,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7059,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4635,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5778 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),(R Z6502 u98 98),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨Z1640,(R (R Z5857 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2564,(R Z6724 u68 68),Z2564,Z2564⟩,⟨Z3563,(R Z7688 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z788,(R (R Z5307 u56 56) u120 120),Z788,Z788⟩,⟨Z1838,Z6068,Z1838,Z1838⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6834 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5652 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6370 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7178 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4683 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5796 u107 107),Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z6554 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z7517,Z3352,Z3352⟩⟩,⟨⟨Z650,(R (R Z5232 u56 56) u120 120),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5956 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u98 98),(R (R Z6754 u28 28) u68 68),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3613,Z7728,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),Z5524,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u38 38),Z6144,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2761,(R Z6854 u68 68),Z2761,Z2761⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4452,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5690 u56 56) u120 120),Z1108,Z1108⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6412 u28 28),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3120,(R Z7270 u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1536 126),(R (R Z5816 u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,(R Z6602 u98 98),Z2472,Z2472⟩,⟨Z3412,Z7579,Z3412,Z3412⟩⟩,⟨⟨Z686,Z5270,Z686,Z686⟩,⟨Z1782,(R (R Z5990 u28 28) u68 68),Z1782,Z1782⟩,⟨Z2646,(R Z6788 u68 68),Z2646,Z2646⟩,⟨Z3661,(R Z7753 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),(R Z5565 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6206,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6889,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R (R Z5595 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6985,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4594 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5764,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u12 12),Z6466,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3203 126),Z7416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5018 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5842 u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6686,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,Z7616,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,Z6038,Z1826,Z1826⟩,⟨(R u20 Z2676 20),(R Z6814 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3733,Z7825,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R (R Z5635 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z6334,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z7096,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4647 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5783 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2302,Z6514,Z2302,Z2302⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨Z623,Z5045,Z623,Z623⟩,⟨Z1649,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1649,Z1649⟩,⟨Z2579,(R Z6733 u68 68),Z2579,Z2579⟩,⟨Z3569,(R Z7695 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1852,Z6084,Z1852,Z1852⟩,⟨Z2723,(R (R Z6839 u28 28) u68 68),Z2723,Z2723⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,Z5667,Z1083,Z1083⟩,⟨Z2140,Z6380,Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7204,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4699 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5803 u107 107),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u62 Z2364 62),(R Z6570 u98 98),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,(R (R Z7523 u28 28) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z5238 u107 107),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5966 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6759 u68 68),Z2620,Z2620⟩,⟨Z3619,(R Z7735 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R Z5531 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1902 102),Z6164,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2770,(R (R Z6859 u68 68) u98 98),Z2770,Z2770⟩,Z3833⟩⟩,⟨⟨⟨Z268,Z4500,Z268,Z268⟩,⟨Z1119,Z5696,Z1119,Z1119⟩,⟨(R (R Z2188 u98 98) u110 110),Z6422,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7294,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4934 u56 56) u120 120),Z473,Z473⟩,⟨(R Z1547 u90 90),Z5821,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2480 u64 64),(R Z6616 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3422,Z7587,Z3422,Z3422⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5274 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1792,(R (R Z5998 u68 68) u98 98),Z1792,Z1792⟩,⟨Z2655,(R Z6795 u68 68),Z2655,Z2655⟩,⟨Z3689,(R Z7761 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z897,(R Z5571 u127 127),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6218,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z6918,Z2839,Z2839⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z5611,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6304,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2957 121),(R Z6997 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4608 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5768,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2280,Z6476,Z2280,Z2280⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7437,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5027 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5847 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6710,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z7632,Z3512,Z3512⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5296,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1830,Z6048,Z1830,Z1830⟩,⟨(R u20 Z2686 20),(R Z6820 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3741,Z7844,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4237,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R Z5642 u127 127),Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z6352,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7106,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4662 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1360 27),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R Z2318 u47 47),Z6530,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨Z632,(R (R Z5051 u56 56) u120 120),Z632,Z632⟩,⟨Z1655,(R (R Z5866 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2585 u58 58),(R (R Z6740 u68 68) u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3575,(R Z7705 u98 98),Z3575,Z3575⟩⟩,⟨⟨Z800,Z5513,Z800,Z800⟩,⟨(R (R Z1868 u68 68) u98 98),Z6106,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2732,(R (R Z6844 u28 28) u68 68),Z2732,Z2732⟩,Z3786⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4404,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1095,(R Z5674 u107 107),Z1095,Z1095⟩,⟨Z2147,Z6395,Z2147,Z2147⟩,⟨Z3105,(R Z7228 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4711 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z5807 u107 107),Z1490,Z1490⟩,⟨(R u111 Z2431 111),Z6580,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3378,(R Z7530 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z665,Z5243,Z665,Z665⟩,⟨Z1726,(R Z5974 u68 68),Z1726,Z1726⟩,⟨Z2634,(R (R Z6771 u68 68) u98 98),Z2634,Z2634⟩,⟨Z3635,(R Z7740 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R Z5550 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z6180,Z1914,Z1914⟩,⟨(R u62 Z2781 62),(R Z6867 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3840⟩⟩,⟨⟨⟨Z287,(R Z4556 u107 107),Z287,Z287⟩,⟨Z1125,Z5703,Z1125,Z1125⟩,⟨(R Z2212 u47 47),Z6432,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7309,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4976 u56 56) u120 120),Z484,Z484⟩,⟨Z1557,(R Z5827 u127 127),Z1557,Z1557⟩,⟨(R u111 Z2488 111),Z6634,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z5278 u107 107),Z705,Z705⟩,⟨Z1814,(R Z6004 u68 68),Z1814,Z1814⟩,⟨Z2660,(R Z6799 u68 68),Z2660,Z2660⟩,⟨Z3703,(R Z7772 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R Z913 u84 84),Z5577,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z6236,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z6922 u28 28),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31021 ok31021)
