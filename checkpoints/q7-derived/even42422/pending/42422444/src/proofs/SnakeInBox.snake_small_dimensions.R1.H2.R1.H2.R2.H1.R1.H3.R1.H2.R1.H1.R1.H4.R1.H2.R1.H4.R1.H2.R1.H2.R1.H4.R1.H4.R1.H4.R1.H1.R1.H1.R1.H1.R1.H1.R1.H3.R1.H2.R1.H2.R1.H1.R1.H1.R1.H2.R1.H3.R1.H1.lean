import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s37673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 7010456384819777716246) (lf 90117)) (node (lf 6912663591) (lf 1116978477548650524) (lf 6912663591) (lf 6912663591)) (node (lf 113263322349706) (lf 16643981402) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114718383) (lf 1130511271360757822) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321394720901) (lf 954857688062918700) (lf 8191327230915257237530) (lf 86321394720901)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1117019159479009382) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 747680004065902600) (lf 1040507) (lf 1040507))) (node (node (lf 5704425491) (lf 105559156588555) (lf 828755801064947750) (lf 5704425491)) (node (lf 34638576115755) (lf 954868679756480570) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1130534358286712852) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 999903577189629960) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 1035953267681312868) (lf 1071975465952673840) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 15906676901) (lf 1130507971080994852) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3473785) (lf 882787994900496406) (lf 1597575)) (node (lf 162730942431240) (lf 9150404810258172526636) (lf 162730942431240) (lf 162730942431240)) (node (lf 13893198023) (lf 139654620758136) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 12214255623) (lf 111063023042592) (lf 1302673)) (node (lf 417811) (lf 1144014369366425654) (lf 417811) (lf 417811)) (node (lf 6376022039) (lf 138000118136840) (lf 6376022039) (lf 6376022039)) (node (lf 1941693) (lf 93461307195400) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 1117002668079775816) (lf 7305793449980110340134) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 14227767354) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862815) (lf 1103496267982045206) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 1071978764487606280) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 972888582535184458) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1026926275271098432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1130507971215212582) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 6051225691885624573972) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 8191327228716233981974) (lf 2483200005)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 9150621005030519259220) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056518695862450) (lf 1130525566756962392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1144014369366392843) (lf 7305658340891777351716) (lf 3288473613)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 134705073340424) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 999889283538255880) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738740763) (lf 15435874315) (lf 855785095679164458) (lf 50031738740763)) (node (lf 140200551833759) (lf 126450683035706) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738332016672) (lf 1130517866014703642) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522857) (lf 8781316788803793485836) (lf 3522857) (lf 3522857))) (node (node (lf 3422871587) (lf 7822284264148849655836) (lf 7969903271426765963326) (lf 3422871587)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354878750920) (lf 1130511270018580522) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408215) (lf 738671705970737172) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 954848891969896476) (lf 765696602269892634) (lf 1368199)) (node (lf 1062952877763674276) (lf 126455380754476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132995625029) (lf 1144040757645852762) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 675621309442588680) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 126452897726522) (lf 936849888569327652) (lf 3422740499)) (node (lf 135802102669463) (lf 1144014369366687798) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 1130514566540247052) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 107756703318024) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 125353386082394) (lf 114361557975088) (lf 18143888187405)) (node (lf 12953567416) (lf 139646433312826) (lf 12953567416) (lf 12953567416)) (node (lf 15504023779) (lf 138002265882656) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 8191048000041778364428) (lf 3522869) (lf 3522869))) (node (node (lf 368677) (lf 10469720092) (lf 7969930297422576746566) (lf 368677)) (node (lf 14564270279) (lf 1035937872572366920) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 134704670638128) (lf 1941733) (lf 1941733)) (node (lf 3539297) (lf 972878684514615316) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 891795194289324054) (lf 548875)) (node (lf 127005338427555) (lf 1026906484061798428) (lf 127005338427555) (lf 127005338427555)) (node (lf 6376005711) (lf 15033253984) (lf 6376005711) (lf 6376005711)) (node (lf 1958097) (lf 1103500668712976446) (lf 1958097) (lf 1958097))) (node (node (lf 6346382602072256233604) (lf 94564040146955) (lf 972867685371379744) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1116987273641803820) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 134700106678280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 882787994900283400) (lf 2089211) (lf 2089211))) (node (node (lf 10182981046450943836164) (lf 1116998269764829248) (lf 936839987327270950) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 105560230330426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 1103472078725873686) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 972885277557686280) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 1144039658738401380) (lf 999903583229689918) (lf 2214846487)) (node (lf 46734143692867) (lf 8486457142587358347328) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365639) (lf 1103496268921569316) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506497) (lf 891789696731316236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1071939182068629526) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 954857684640153644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 116555346821204) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 100064618561590) (lf 972881979022753824) (lf 1433739)) (node (lf 3959840787) (lf 864791191127326774) (lf 3959840787) (lf 3959840787)) (node (lf 7986536471) (lf 16845832200) (lf 7986536471) (lf 7986536471)) (node (lf 69826975227967) (lf 108856349032456) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416376981) (lf 14227767307) (lf 7453376409769309945894) (lf 12416376981)) (node (lf 69823350956063) (lf 15435874362) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 1130525562327777302) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490079) (lf 6051198665889813790732) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459926) (lf 7379517370382741323804) (lf 999913478834339920) (lf 999903581552459926)) (node (lf 6912811079) (lf 9371981922920320254016) (lf 6912811079) (lf 6912811079)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7305604288900155785236) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 1105931) (lf 101165404782618) (lf 11074117765)) (node (lf 59926672416781) (lf 9371810775139363586092) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 9372062998708729348180) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 666609712007053320) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 109955995090955) (lf 765702099828031524) (lf 5435957257)) (node (lf 11437260579116744491030) (lf 139650191573046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 1130484879725854732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 855775192826560520) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 16643981323) (lf 972878685991010346) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 1026943867054456890) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025179345) (lf 137999715434528) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 7453160222693544607756) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 864776897476165660) (lf 7453376426261984362564) (lf 11476967587)) (node (lf 48933703852101) (lf 1008916274136957000) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 1130525563669954602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 828753600833699860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 1026906486007955484) (lf 7674611231267590848538) (lf 106507)) (node (lf 1062952877763625100) (lf 954857685043019820) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 747678904554258440) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 136348502523962) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 135802505322647) (lf 9150593966940080570422) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 122052099309576) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875768844) (lf 136348770959450) (lf 972881979022753840) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 8265042170506912530496) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 134705073340448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473719) (lf 101164465258508) (lf 3473719) (lf 3473719))) (node (node (lf 125905692565667) (lf 10469851164) (lf 8781650087062056714310) (lf 125905692565667)) (node (lf 14564335817) (lf 9372062992111659581512) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324327) (lf 134706147213360) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457381) (lf 7305793440084505690132) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 738672805482364950) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 1116978477548781596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 15301689444) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947))) (node (node (lf 774704907278172292) (lf 1116987273641295879) (lf 936839987327189024) (lf 774704907278172292)) (node (lf 4362477613) (lf 900819985864540214) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834291348) (lf 137998775795720) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915397443676) (lf 999881586956746760) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10537312389) (lf 13422911560) (lf 891813892429758502) (lf 10537312389)) (node (lf 12953559213) (lf 954873077803057210) (lf 12953559213) (lf 12953559213)) (node (lf 6510338139) (lf 1130496975025029142) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 936857579513495560) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 972885284000301124) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 1026926274868363328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012121219110) (lf 1130525563267301412) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227973) (lf 972878683977744396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3441021) (lf 999900282413105174) (lf 1089541)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 1008922871877861460) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1008906378532012043) (lf 909835981346619424) (lf 1695879)) (node (lf 3422855189) (lf 8265042165009354391606) (lf 3422855189) (lf 3422855189)) (node (lf 1777753) (lf 134703462531080) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 122052099178504) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12349259924) (lf 1138778) (lf 8781541983078813581350) (lf 12349259924)) (node (lf 96114251527134608588390430) (lf 116554273030202) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051161) (lf 1130494776270176282) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277089) (lf 828743704692031500) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 10469457948) (lf 7305793463174249873470) (lf 10625612834976808796176)) (node (lf 927851487757353094) (lf 13422510152) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504023753) (lf 1103503965637296166) (lf 15504023753) (lf 15504023753)) (node (lf 3342673) (lf 747678904554356756) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 819740903148535836) (lf 936833390257373210) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 8412616112101741101100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 1117015860944044122) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 738667307118723080) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1138746) (lf 101166076002340) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 8486457137089800208438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 1130493675819008012) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 972868784883023880) (lf 3227907) (lf 3227907))) (node (node (lf 86871888846986) (lf 1008922873824018516) (lf 8781505956480817807402) (lf 86871888846986)) (node (lf 35738356162593) (lf 1144037459110920250) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095056) (lf 16442064928) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178801) (lf 693631311650439180) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 7822320292945868685340) (lf 8781541999571487998020) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 1144024264971337800) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 58830516477995) (lf 16845832240) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178845) (lf 8191102047635353419796) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1155211) (lf 1144000075715018763) (lf 972878684917268506) (lf 1155211)) (node (lf 4228259887) (lf 1026915279752085548) (lf 4228259887) (lf 4228259887)) (node (lf 12544182333624451366932) (lf 9150621011627589025888) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25233924214) (lf 882786895388639240) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 139646432919563) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 1130494775867523092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 114361557975048) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 1026943867054456843) (lf 999906875724562480) (lf 103914386186381)) (node (lf 6644392003) (lf 9150485886046581620800) (lf 6644392003) (lf 6644392003)) (node (lf 59930162274341) (lf 1130494776941264932) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 972854491231813644) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 126458065109076) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 134703463465030) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408231) (lf 7674737328758622568468) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7305658333195195957270) (lf 1335429)) (node (lf 3288653833) (lf 100067101294636) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 136354877866086) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 1103503967650562116) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 100059450884107) (lf 108856349163552) (lf 647199)) (node (lf 1466419) (lf 1026920777309962294) (lf 1466419) (lf 1466419)) (node (lf 7986733145) (lf 134701180551176) (lf 7986733145) (lf 7986733145)) (node (lf 2007277) (lf 882790193923571720) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 1026930675263766600) (lf 999900283486847014) (lf 954848892909928580)) (node (lf 1564735) (lf 1035937872303685690) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1103489670912180246) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 972891874627551240) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 139646433312779) (lf 936857586492899398) (lf 6375858207)) (node (lf 1026937276696404162) (lf 1144019866924826688) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504007367) (lf 137999849750566) (lf 15504007367) (lf 15504007367)) (node (lf 3260743) (lf 7969903243938975268876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 95668988559498) (lf 105564659515436) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502259728) (lf 1026937270387376212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 1103503968455868496) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574581133446) (lf 100064618692662) (lf 1071965570347876384) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 9371846809433940754486) (lf 20669825044) (lf 20669825044)) (node (lf 6510288969) (lf 134704133701640) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 882795691481792520) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14497022102) (lf 15301927012) (lf 101166478655530) (lf 14497022102)) (node (lf 140200686117047) (lf 1117009263874179130) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 1116978477548388380) (lf 7674737351848366751806) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 13422641224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040037) (lf 134701583302698) (lf 2040037) (lf 2040037)) (node (lf 3473749) (lf 936830091722489876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 864776894657298443) (lf 8781388854094412939290) (lf 188423)) (node (lf 130303739125901) (lf 116559775957036) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1117018059967332442) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 882782497342062600) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 6040272907) (lf 972867685371478052) (lf 1812111379)) (node (lf 105015777091735) (lf 1026920777310224438) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 134699570036748) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 882798990016725000) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 1117009264881107028) (lf 104465953177648) (lf 18143888236565)) (node (lf 106115691421881) (lf 126450951569466) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 138001460477984) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7305604284502109274124) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 8486403079600620503068) (lf 8781623064364780814404) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 138001997414448) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 864785690750451723) (lf 8191210137324945391642) (lf 1155085)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 9372063005305799114848) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 999880487445102600) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 12885426187) (lf 8781559996377811468324) (lf 14161240211)) (node (lf 136902151184567) (lf 1144014369366818870) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 1103490770289606676) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 882809985133166600) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 1117015861950873696) (lf 999907975236206640) (lf 846763051944411276)) (node (lf 15235326147) (lf 123158187999296) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750348836) (lf 137999715532836) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162431) (lf 7305658327697637818380) (lf 3162431) (lf 3162431))) (node (node (lf 3691307043) (lf 1008892084881145884) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 15033172058) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361574202983892762670) (lf 134704671424600) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359083) (lf 7969930269934786052116) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 747680004065984534) (lf 155653)) (node (lf 56628540137507) (lf 8412724189696705167388) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 17046683738) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 1130512370872401982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743109) (lf 954857684640038923) (lf 747687700647411744) (lf 95117487743109)) (node (lf 12819226795) (lf 9371972904725949218860) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 9372063008604333998182) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007723) (lf 82466593488904) (lf 1007723) (lf 1007723))) (node (node (lf 1946329093) (lf 1008911876090232843) (lf 7305676356389798494246) (lf 1946329093)) (node (lf 34638576115739) (lf 105559156588602) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 1130488178931875862) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 891820483057057800) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651824268) (lf 125353386131556) (lf 882809992917844030) (lf 990895282651824268)) (node (lf 15235375299) (lf 139650862661696) (lf 15235375299) (lf 15235375299)) (node (lf 15369543845) (lf 1103489671851704356) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 7453250294686092181516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3506553) (lf 891795194289455126) (lf 1204363)) (node (lf 1400875) (lf 864785690750566444) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1008922871206723668) (lf 14966972619) (lf 14966972619)) (node (lf 13651140118577370775602) (lf 1103500669249847366) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433745) (lf 12214255627) (lf 891817184522125344) (lf 1433745)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 5570617367) (lf 16442064904) (lf 5570617367) (lf 5570617367)) (node (lf 1810621) (lf 3221487624) (lf 1810621) (lf 1810621))) (node (node (lf 12282159251) (lf 1144024265575612488) (lf 7674728331454972461094) (lf 12282159251)) (node (lf 35738356211743) (lf 737338) (lf 35738356211743) (lf 35738356211743)) (node (lf 139653010940110) (lf 1130517865746268182) (lf 139653010940110) (lf 139653010940110)) (node (lf 3440925) (lf 5534689831825006821388) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 999910180299456586) (lf 12819095703)) (node (lf 1026937276696404100) (lf 9371972915721065496640) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577781959) (lf 1103489671985922086) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 6125012668180596998164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 738675003700281370) (lf 4630683653)) (node (lf 59926403964965) (lf 8486367059599694495788) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 9371981933915436531796) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 1103512765085892696) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 105562176487482) (lf 7674593222366639472676) (lf 5435957261)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 138003608223752) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443547838) (lf 1071946878649925640) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50031738707987) (lf 868363) (lf 882806693443436586) (lf 50031738707987)) (node (lf 864796144030826654) (lf 7114276922) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944727638820388896) (lf 1130522264061280282) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195179) (lf 5682272791614206427148) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 8265006121918684200988) (lf 7969930293024530235454) (lf 6644097059)) (node (lf 48933703852103) (lf 954873079279550536) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084387) (lf 1130512369530224682) (lf 61030211084387) (lf 61030211084387)) (node (lf 3424599) (lf 7305649324896429572116) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 954848888546885643) (lf 828755800259641370) (lf 1630343)) (node (lf 1062944631225090188) (lf 11543593004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132995624981) (lf 136347495776346) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 693635708220506120) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 126453166161978) (lf 972878685588357156) (lf 5570224147)) (node (lf 105015642841239) (lf 8412724203990356328502) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398212635) (lf 1130517865075179532) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 108856349163528) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521685) (lf 126452897726554) (lf 118759604551728) (lf 51129505521685)) (node (lf 12953551032) (lf 1144050653250650170) (lf 12953551032) (lf 12953551032)) (node (lf 15369789635) (lf 138002668584992) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 8781343810401557757964) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 123155772080156) (lf 8191291226307494019142) (lf 6778363941)) (node (lf 119311039013061) (lf 9150620998433449492552) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941677) (lf 138003205521456) (lf 1941677) (lf 1941677)) (node (lf 3375461) (lf 999900282278887444) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 972859988789952534) (lf 286739)) (node (lf 819750800901554310) (lf 9150611967044938924060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 136354475212896) (lf 7449747535) (lf 7449747535)) (node (lf 1941713) (lf 1130522266477199422) (lf 1941713) (lf 1941713))) (node (node (lf 702640716170477700) (lf 94567328858156) (lf 91262686642208) (lf 702640716170477700)) (node (lf 16040583343) (lf 1144008871808679980) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 137998641561608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007725) (lf 891795194289242120) (lf 1007725) (lf 1007725))) (node (node (lf 10537312403) (lf 1144019867529101376) (lf 972868784883105830) (lf 10537312403)) (node (lf 11585104751532957909018) (lf 1116998268757737530) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832803997) (lf 1130493676490096662) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 999906875724562440) (lf 3277077) (lf 3277077))) (node (node (lf 4228128799) (lf 1144039658134208523) (lf 1071961177267748926) (lf 4228128799)) (node (lf 55530236715075) (lf 954868681233039424) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 1130517866685792292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 972854491231944716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3375485) (lf 855785094336987158) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 94564040261676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1117009263874228308) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 100061598367755) (lf 999903577189629984) (lf 1695883)) (node (lf 12282388643) (lf 9371810780636921724982) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856315781190) (lf 138001460477960) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 69826975096895) (lf 111055640723464) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563860629) (lf 14228217940) (lf 7674737338654227218470) (lf 14563860629)) (node (lf 69823216705591) (lf 868410) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621381278) (lf 1130534358420930582) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 6124985642184786214924) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293663) (lf 100066027552796) (lf 999917876880851032) (lf 53330676293663)) (node (lf 6912794691) (lf 1116998268758081600) (lf 6912794691) (lf 6912794691)) (node (lf 9076870067985174806694) (lf 1130517866820010022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7674539170375017906196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 123154362793995) (lf 855768595756744730) (lf 13221601413)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322158224) (lf 1026943867054456922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 675616911396012040) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 109960491499578) (lf 828755800930730020) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 954863182601158710) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 1130488178260787212) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 882796790993436680) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 999900283755282474) (lf 85232590957989897410068490)) (node (lf 9371810785588483047582) (lf 1035951066443415610) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890961617) (lf 134701314785312) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 6051225687487578062860) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 7674737355146901635140) (lf 12013838499)) (node (lf 44535120437257) (lf 1026930672914874440) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 1103512761998884906) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440987) (lf 7231871355800711905300) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 1026906483658555403) (lf 8191120065332397817882) (lf 221195)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1026943867457142880) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050661371723958) (lf 81367081844744) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10403094675) (lf 136347495383051) (lf 7674728330355460833316) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9371954895824997842998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 134700106776596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 104465953177608) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 139647037456474) (lf 891820483057057840) (lf 86322065875085)) (node (lf 5570601027) (lf 8412616123096857378880) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 138003608223776) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 882782497342226444) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 136349911810076) (lf 8191291228506517274698) (lf 125905692565637)) (node (lf 972891882211819716) (lf 14227816532) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61030076833871) (lf 138004682096688) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506533) (lf 7674728321559367811092) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 7674584207470803320854) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1144000075715657756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 136354743648356) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1103490773510832196) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 1116987274916986924) (lf 972868784883023904) (lf 139275)) (node (lf 3288702993) (lf 12214288438) (lf 3288702993) (lf 3288702993)) (node (lf 5973368903) (lf 137999044263944) (lf 5973368903) (lf 5973368903)) (node (lf 2056429) (lf 84664543035400) (lf 2056429) (lf 2056429))) (node (node (lf 14295474325) (lf 954873081225707592) (lf 909828290939273254) (lf 14295474325)) (node (lf 12953559197) (lf 109957203165242) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 137998776008726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 972886377069330440) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 136347495776263) (lf 999906881764573252) (lf 6375596059)) (node (lf 125908377182403) (lf 1035933474257322048) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1130534359360454692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342661) (lf 7453340366678639755276) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3473789) (lf 7305766419586253045782) (lf 872488965)) (node (lf 783720904639398026) (lf 94565114003500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 9150593983432754987092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 1103512764146368586) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 1026920779659116598) (lf 936857579513495584) (lf 1433759)) (node (lf 20669939748) (lf 8412616117599299239990) (lf 20669939748) (lf 20669939748)) (node (lf 6510288981) (lf 108859906113544) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 765702099425329160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14496743572) (lf 15033491552) (lf 7969930279830390702118) (lf 14496743572)) (node (lf 96114251522628260181950494) (lf 1026937269984591930) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690051105) (lf 1130496975293464602) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293473) (lf 7010429357724455305228) (lf 3293473) (lf 3293473))) (node (node (lf 10625756950164884652048) (lf 85767947239452) (lf 7674728344649111994430) (lf 10625756950164884652048)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040039) (lf 1130525563401519142) (lf 2040039) (lf 2040039)) (node (lf 3375445) (lf 101165002129428) (lf 3375445) (lf 3375445)))) (node (node (node (lf 882795696851353733) (lf 819740897712504843) (lf 972862187813208090) (lf 882795696851353733)) (node (lf 103915460059301) (lf 900814490588217388) (lf 103915460059301) (lf 103915460059301)) (node (lf 745555) (lf 1144037459110920282) (lf 745555) (lf 745555)) (node (lf 8523800679) (lf 747674506507681800) (lf 8523800679) (lf 8523800679))) (node (node (lf 13959831692) (lf 116557292929082) (lf 882795691481890852) (lf 13959831692)) (node (lf 105015777091763) (lf 954863183674900534) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930377) (lf 1130494775330652172) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 999890383049900040) (lf 3252619) (lf 3252619))) (node (node (lf 85772310036618) (lf 1026937272333533268) (lf 7453376411968333201450) (lf 85772310036618)) (node (lf 175926223028272) (lf 1035953265466703930) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958062288) (lf 16844718112) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 828747003226963980) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 900805693421453340) (lf 7969930296323065118788) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 8412724213885960978504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 109412288176133265261609034) (lf 138001460478000) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 8191120062033862934548) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1269899) (lf 1144000076588236828) (lf 1071957876719599642) (lf 1269899)) (node (lf 7449485359) (lf 1035922479141044268) (lf 7449485359) (lf 7449485359)) (node (lf 12544200348022960848916) (lf 9371981940512506298464) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161176) (lf 891794094777597960) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 900825487650652224) (lf 7969885242734605287460) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 118759604551688) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 1035951068658057312) (lf 909835981346619440) (lf 121506572230797)) (node (lf 13356277955) (lf 9371846814931498893376) (lf 13356277955) (lf 13356277955)) (node (lf 1603340847750594628) (lf 1103475378200330276) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473723) (lf 7969732107153134878732) (lf 3473723) (lf 3473723))) (node (node (lf 125355399856260) (lf 8486457122796149047324) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 14227947604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503516619794991923246) (lf 138001998348358) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424615) (lf 7969885233938512265236) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7674593214670058078230) (lf 1597573)) (node (lf 3288637449) (lf 819749696221659180) (lf 3288637449) (lf 3288637449)) (node (lf 14027448519) (lf 139653412798566) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 1130525565414785092) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 864791193073483830) (lf 114354578391072) (lf 81605370723245044590002182)) (node (lf 450611) (lf 1035927976698921014) (lf 450611) (lf 450611)) (node (lf 6376071191) (lf 137999715434504) (lf 6376071191) (lf 6376071191)) (node (lf 2007261) (lf 891797393312530440) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 1071957877524906022) (lf 1237015)) (node (lf 35738356244535) (lf 109958276907066) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1103490770423824406) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 999913472794427400) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550798358) (lf 1144050653854679160) (lf 972886383511928902) (lf 86441664369572614550798358)) (node (lf 954873085387358340) (lf 8412724209487914467392) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007335) (lf 134702523793446) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 8191264172823892541452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 1513262256791027728) (lf 9150611997831264501844) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 100062672109579) (lf 999917870841004064) (lf 1187857)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 138002668584968) (lf 8120967257) (lf 8120967257)) (node (lf 140204310257855) (lf 891802890870751240) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14497022100) (lf 15301640203) (lf 891806189405732906) (lf 14497022100)) (node (lf 140200686117039) (lf 1144030862041055290) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332287299617) (lf 1130511268944838682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 7674512144379207122956) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1144000075715264540) (lf 7969885257028256448574) (lf 1335331)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 138000118186026) (lf 1876169) (lf 1876169)) (node (lf 3490133) (lf 972858889278324756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 10470088732) (lf 6272640667264605274138) (lf 319495)) (node (lf 103915460010125) (lf 11543461932) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1144039658134208602) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 891789696731021320) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 9328869434) (lf 855785095276511268) (lf 3422724115)) (node (lf 135802505339063) (lf 1035927976699183158) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454554312) (lf 137998104920076) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 891806189405683720) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 1144030862645379156) (lf 107764488110128) (lf 18143888236557)) (node (lf 106115624304824) (lf 1117019159478976570) (lf 106115624304824) (lf 106115624304824)) (node (lf 7181475939) (lf 138001863180320) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 7453178237092054122508) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 9150485866255372320796) (lf 7674755370644922777670) (lf 1351717)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 138002265882672) (lf 7315742821) (lf 7315742821)) (node (lf 3440993) (lf 882806691967041556) (lf 3440993) (lf 3440993)))) (node (node (node (lf 80999653353768227677749252) (lf 900814492534374444) (lf 7453376403172240179226) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 9150621013826612281444) (lf 121510330785989) (lf 121510330785989)) (node (lf 16711884985) (lf 693636807732150280) (lf 16711884985) (lf 16711884985))) (node (node (lf 7748434236364146507923) (lf 12886040640) (lf 7969930278730879074340) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 9372062982216054931510) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1130514567077117972) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 891817184522125320) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 1117015860944044043) (lf 1071965570347876400) (lf 990878240020267148)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 134702523777060) (lf 15369789637) (lf 15369789637)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351))) (node (node (lf 6912532515) (lf 1026906483659063324) (lf 6912532515) (lf 6912532515)) (node (lf 113263322349706) (lf 15301640282) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114718439) (lf 134705074077790) (lf 17114718439) (lf 17114718439)) (node (lf 3391851) (lf 8191327227616722354196) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155659) (lf 3244399) (lf 82466593570838) (lf 155659)) (node (lf 56628540203047) (lf 1008892085552283676) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 125359358771296) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712428351662) (lf 1130514569895690302) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 95118293082253) (lf 94564040146951) (lf 90163174998048) (lf 95118293082253)) (node (lf 16040452267) (lf 9150620983040286703660) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1144050653250650218) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 101165136265224) (lf 1007707) (lf 1007707))) (node (node (lf 5704491029) (lf 1026926274868150283) (lf 101166210220070) (lf 5704491029)) (node (lf 34638576050203) (lf 1008911876090232890) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839366271999406669852) (lf 134700240994326) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178773) (lf 909834881834975240) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 891817192172601406) (lf 1302559)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1103490771363348516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 7969759128750899150860) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3539321) (lf 972859988790083606) (lf 1335435)) (node (lf 58827831877675) (lf 900814488306401324) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1026937269984641108) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 954863185621057590) (lf 909831583300042784) (lf 1695889)) (node (lf 3691405347) (lf 864791190053584950) (lf 3691405347) (lf 3691405347)) (node (lf 6375923735) (lf 16844718088) (lf 6375923735) (lf 6375923735)) (node (lf 1126034063100707004) (lf 12348293128) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12282224791) (lf 1144024264971190283) (lf 7969876236634862157862) (lf 12282224791)) (node (lf 69823350956087) (lf 15033172026) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 1103500666028621846) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 1071967774337515594) (lf 14966579351)) (node (lf 1630279) (lf 1035933474525855808) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1103490771497566246) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 828747003763834900) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 747682203089240090) (lf 4630814725)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 1117009263874359380) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 1130534362850115672) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 105557411708939) (lf 7969741127546529169444) (lf 2214731785)) (node (lf 65425170161703) (lf 12214681654) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 138004682096648) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 765703198936973320) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 85231410240267290920763402) (lf 1138794) (lf 891813892698193962) (lf 85231410240267290920763402)) (node (lf 1144019871287656622) (lf 136347495645242) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212121) (lf 1130525562596212762) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244331) (lf 6272568601973985820684) (lf 3244331) (lf 3244331))) (node (node (lf 3422904355) (lf 8412580074508629049372) (lf 8191291221909447508030) (lf 3422904355)) (node (lf 44535120453641) (lf 9150539933640156676168) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 1130514568553513002) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490135) (lf 7674584206371291693076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 85770967400476) (lf 7010528444612839030810) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 136350985551916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 46734814781461) (lf 139646433312858) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 81366008102920) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 7114014731) (lf 999900283352629284) (lf 3422773267)) (node (lf 100617327796375) (lf 8486511180285328752694) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 1130525561656688652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 114354578391048) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875817996) (lf 9329000538) (lf 122058139484208) (lf 10478164982626875817996)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 134704670638112) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 738667307118886924) (lf 3408183) (lf 3408183))) (node (node (lf 827429) (lf 125354795368476) (lf 8191327255104513048646) (lf 827429)) (node (lf 14027399365) (lf 1117002666804592712) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 134705073340464) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 1071957876316946452) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 999881586956828694) (lf 548883)) (node (lf 1035923583015338118) (lf 9371972895929856196636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 139653010145376) (lf 5302214727) (lf 5302214727)) (node (lf 15973843152) (lf 1103503967247908926) (lf 15973843152) (lf 15973843152))) (node (node (lf 774698310208405636) (lf 1008900880973791243) (lf 101166210138144) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 9372062976718496792620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 134700240912392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007709) (lf 936831191234035720) (lf 1007709) (lf 1007709))) (node (node (lf 14295408787) (lf 1144019866924613643) (lf 855785095410728998) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 1144019866924613690) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123160135106716) (lf 747680009770287126) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162391) (lf 1071964470836232200) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 891820490707484740) (lf 6375612447)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1103500666968145956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 891813890684928012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3391869) (lf 891813891356016662) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1008900880973905964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1144030862041104468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 100064886997046) (lf 891820483057057824) (lf 1302663)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315781142) (lf 134703328296968) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 69826438225983) (lf 114354578259976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14564139159) (lf 1106010) (lf 7969885243834116915238) (lf 14564139159)) (node (lf 96111964126363120197550110) (lf 16643981370) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 139652943691934) (lf 137999044313114) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211553) (lf 6272559594774731063308) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 819740900128636956) (lf 1071975470918910040) (lf 53330676293661)) (node (lf 6912860231) (lf 1144019866924957760) (lf 6912860231) (lf 6912860231)) (node (lf 1892581) (lf 1103500667102363686) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 7969687075554907602964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 882790193923620890) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 900814489514475564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 1035951066443415642) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 693631310173929480) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 1105978) (lf 7969759141945038684196) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 8265096208204882935862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 137998104789004) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 891803990382395400) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 116557292978260) (lf 7969849217236121141290) (lf 711654513434574986)) (node (lf 1144019320927797406) (lf 123152416636986) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1013431976714764496) (lf 137999849668640) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 6125012663782550487052) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 9371810766343270563868) (lf 7969885260326791331908) (lf 15235063971)) (node (lf 48933166948361) (lf 1035937872303833160) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801067) (lf 1130534359763107882) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 7305658332095684329492) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 1116978478555529244) (lf 891813891624452122) (lf 352267)) (node (lf 3288719403) (lf 9371900847131911159852) (lf 3288719403) (lf 3288719403)) (node (lf 12544200349672429731908) (lf 9150612004428334268512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 101165002031112) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 136348770959418) (lf 8781532974780047196196) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 137998641659924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 107764488110088) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 139646433181707) (lf 936856480001851440) (lf 103914386186389)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520133) (lf 138004682096672) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 891789696731185164) (lf 3359035) (lf 3359035))) (node (node (lf 94569074278532) (lf 139648446742556) (lf 8191327257303536304202) (lf 94569074278532)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 138001461477438) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539301) (lf 7969876226739257507860) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 747680004737122326) (lf 1138821)) (node (lf 3288653861) (lf 9372062967922403770396) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 139653278580836) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1103496271069052996) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 1144008871808172043) (lf 999890383049900064) (lf 253963)) (node (lf 4362477585) (lf 100061598400566) (lf 4362477585) (lf 4362477585)) (node (lf 5973368855) (lf 16441933832) (lf 5973368855) (lf 5973368855)) (node (lf 2056413) (lf 765696601867108360) (lf 2056413) (lf 2056413))) (node (node (lf 14295408773) (lf 109960223211592) (lf 936849888703545382) (lf 14295408773)) (node (lf 12684992669) (lf 1008916274136809530) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 138001058545686) (lf 8523620447) (lf 8523620447)) (node (lf 3162395) (lf 999907975236206600) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 136348502524010) (lf 1071964475802632260) (lf 4228112407)) (node (lf 125908377215173) (lf 105560230543424) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012120989734) (lf 1130496976098770982) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162439) (lf 7453376395475658784780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 7969849206241004863510) (lf 1409359877)) (node (lf 95669055742090) (lf 1116987273641410604) (lf 95669055742090) (lf 95669055742090)) (node (lf 1513254010252492816) (lf 9371954912317672259668) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1026920777309929483) (lf 972886377069330464) (lf 1695903)) (node (lf 20669939732) (lf 8486403093894271664182) (lf 20669939732) (lf 20669939732)) (node (lf 5973385289) (lf 138001997414408) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 90163174998024) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118759605059732) (lf 15033171979) (lf 8191327237512327004198) (lf 118759605059732)) (node (lf 106115691372719) (lf 1035944469373550650) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 137999044444186) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 7231790286609372577804) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225564) (lf 1026906483658801180) (lf 7969876249829001691198) (lf 10625756967207516225564)) (node (lf 1035937878814244998) (lf 125357748158536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892553) (lf 1103512761730449446) (lf 1892553) (lf 1892553)) (node (lf 3391829) (lf 882786895388737556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 85765799510027) (lf 7305649328194964455450) (lf 1105927)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 680003) (lf 1035953265466703962) (lf 680003) (lf 680003)) (node (lf 1040503) (lf 765688905285599240) (lf 1040503) (lf 1040503))) (node (node (lf 1204243) (lf 116553870163979) (lf 891802890870849572) (lf 1204243)) (node (lf 101717107957927) (lf 9150539923744552026166) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 1103475376589717516) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 93461709930504) (lf 3260675) (lf 3260675))) (node (node (lf 86871821664394) (lf 1026937269984591883) (lf 8781541985277836836906) (lf 86871821664394)) (node (lf 175926223028256) (lf 125351439925306) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709823844560) (lf 16443179040) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309873) (lf 7010456379322219577356) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 8265042150715703230492) (lf 8191291225207982391364) (lf 12013887651)) (node (lf 12101460473106039095304) (lf 1008916274808094792) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 109412288176133265261609002) (lf 134703328297008) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 882786895388868628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 819749693805658123) (lf 7453340374375221149722) (lf 1400971)) (node (lf 3154468903) (lf 94565114265644) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429617172) (lf 1117015860944126048) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 25233924184) (lf 936830091722391560) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161207443) (lf 900825483422728203) (lf 8191246171619522560036) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 137998641790996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 122058139484168) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 123154362876000) (lf 936857579513495600) (lf 103914386137229)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594596) (lf 1130496975964553252) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3506491) (lf 6272640659568023879692) (lf 3506491) (lf 3506491))) (node (node (lf 125355869642884) (lf 954848890023739420) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 136353669906516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584176538449985582) (lf 138002266783818) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457383) (lf 8191246162823429537812) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 7969741119849947774998) (lf 1204359)) (node (lf 162730942447652) (lf 8412535047308448284716) (lf 162730942447652) (lf 162730942447652)) (node (lf 14966989007) (lf 16643981418) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 864791188308672523) (lf 107764488110112) (lf 1187979)) (node (lf 483379) (lf 100062672142390) (lf 483379) (lf 483379)) (node (lf 5973270551) (lf 134701314785288) (lf 5973270551) (lf 5973270551)) (node (lf 2007229) (lf 90162369658888) (lf 2007229) (lf 2007229))) (node (node (lf 3691175955) (lf 109960223342664) (lf 7969849215037097885734) (lf 3691175955)) (node (lf 35738356244527) (lf 1117002666804314170) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 1130512368188047382) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 999917870841004040) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 94568469331996) (lf 999907981276201030) (lf 10671579287)) (node (lf 1026930679425286276) (lf 8486511185782886891584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 101166210834470) (lf 16577847527) (lf 16577847527)) (node (lf 3457353) (lf 8781559983183671934988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 26941055131685) (lf 864785692495446060) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 9371972926716181774420) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 1130534362313244752) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 6272640672762163413028) (lf 1140957193)) (node (lf 34638307680295) (lf 12214550582) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 134704670638088) (lf 8120901705) (lf 8120901705)) (node (lf 140203773386943) (lf 936838887815544840) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 15301959780) (lf 909820588183650346) (lf 1269787)) (node (lf 140200686117023) (lf 123151745499194) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 1130512368456482842) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 7969660049559096819724) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 8191246185913173721150) (lf 2617548835)) (node (lf 44535120453701) (lf 139651399532616) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 138001058709546) (lf 16711983305) (lf 16711983305)) (node (lf 3539285) (lf 999880487445200916) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 10469212171) (lf 828753601236353050) (lf 581639)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 116562394103954) (lf 126450951569498) (lf 116562394103954) (lf 116562394103954)) (node (lf 974903) (lf 936825693675814920) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 125353386082362) (lf 882806693040783396) (lf 5570207763)) (node (lf 101717107859607) (lf 100062672404534) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 1130507969470382092) (lf 52233044189259) (lf 52233044189259)) (node (lf 3350935) (lf 936842186350477320) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521691) (lf 1144030862041055243) (lf 108863999754288) (lf 51129505521691)) (node (lf 106115624304824) (lf 1144040757645852730) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778806339) (lf 134703462531104) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 7674539165976971395084) (lf 3473717) (lf 3473717))) (node (node (lf 303139) (lf 9371846795140289593372) (lf 8191264204709729747014) (lf 303139)) (node (lf 119311039013063) (lf 1026930673317609544) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742765) (lf 134704133701680) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 891813891221798932) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9887580933094851559428) (lf 11543085067) (lf 7969885237237047148570) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 9371954890327439704108) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785941) (lf 1117018059967381604) (lf 121510330785941) (lf 121510330785941)) (node (lf 1121531563521802424) (lf 82465519747080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 954868683179196480) (lf 8191327236412815376420) (lf 1220629)) (node (lf 16711688377) (lf 900825483422728250) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 1130517865612050452) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 936853181466918920) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873428) (lf 1144037459715145824) (lf 972891874627551280) (lf 990895282651873428)) (node (lf 14161600707) (lf 126456722931776) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 101166076616740) (lf 15369789605) (lf 15369789605)) (node (lf 3277119) (lf 828755799320117260) (lf 3277119) (lf 3277119))) (node (node (lf 3691372583) (lf 1035913683048022044) (lf 3691372583) (lf 3691372583)) (node (lf 13826089098) (lf 15435874394) (lf 13826089098) (lf 13826089098)) (node (lf 16040911055) (lf 138003608961118) (lf 16040911055) (lf 16040911055)) (node (lf 3441003) (lf 693636808134836246) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 855766396733489174) (lf 286731)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 126458870415456) (lf 5436465223) (lf 5436465223)) (node (lf 1958125) (lf 1130517868430622782) (lf 1958125) (lf 1958125))) (node (node (lf 95118293049477) (lf 94567060422700) (lf 891802890870751264) (lf 95118293049477)) (node (lf 12819226791) (lf 9371981911925203976236) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 137998104625160) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 855766396733407240) (lf 1007675) (lf 1007675))) (node (node (lf 5704425477) (lf 105560230330379) (lf 891803990382477350) (lf 5704425477)) (node (lf 32439015923739) (lf 1035933474257109050) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 137998775877654) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 936856480001851400) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 1117018059967332363) (lf 909831590682116158) (lf 2214846491)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130514568150859812) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 8191120057635816423436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3187075) (lf 999881586956959766) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 11543199788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1035944469373599828) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 954863182198259723) (lf 936853181466918944) (lf 1302667)) (node (lf 3959840803) (lf 8486367065097252634678) (lf 3959840803) (lf 3959840803)) (node (lf 7986733079) (lf 16443179016) (lf 7986733079) (lf 7986733079)) (node (lf 2089087) (lf 107756703186952) (lf 2089087) (lf 2089087))) (node (node (lf 819742003734659206) (lf 14228185172) (lf 8191237165519779430438) (lf 819742003734659206)) (node (lf 69823350956079) (lf 15301640250) (lf 69823350956079) (lf 69823350956079)) (node (lf 139653010940062) (lf 1103503964563554326) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522845) (lf 666609712812425228) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 9371720694350722990108) (lf 972891881070067792) (lf 14966841503)) (node (lf 5302198343) (lf 9150620994035402981440) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 7231817312605183361044) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 109960223064075) (lf 765696601867157530) (lf 10000375941)) (node (lf 59926672416805) (lf 9150449846254446313516) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399313) (lf 1144030862041235540) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 109960223064122) (lf 8191102056431446442020) (lf 3288473609)) (node (lf 65425170161687) (lf 136351656640566) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622493385) (lf 1103463281961631756) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 101166210138120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590831888008332066826) (lf 16644104312) (lf 909828291207708714) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 139646433181754) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212113) (lf 1130534358689366042) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326251) (lf 7231799293808627335180) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 8486367050803601473564) (lf 8191327250706466537534) (lf 11208532131)) (node (lf 48933166964745) (lf 9371900862525073948744) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084331) (lf 1130517867088445482) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 747678905225494548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 85767946993675) (lf 7453250302382673575962) (lf 1138699)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076869) (lf 1144050653250650202) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783927) (lf 738671705165299720) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570256915) (lf 9329000506) (lf 7969849213937586257956) (lf 5570256915)) (node (lf 105015642742935) (lf 1008906379203444790) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1130534357749841932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 118753161773064) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 136348502523994) (lf 130854232637488) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 118755510911008) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 747674506507845644) (lf 3424567) (lf 3424567))) (node (node (lf 6778363941) (lf 126454307012636) (lf 8781623065464292442182) (lf 6778363941)) (node (lf 14564270277) (lf 1144024264971468872) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 138003608223792) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 7453340371076686266388) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 6125057705276382412822) (lf 548899)) (node (lf 1035927981061849222) (lf 1035913683316555804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 126459138850916) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 1130525565012131902) (lf 1007735) (lf 1007735))) (node (node (lf 774704907479523466) (lf 1026915279751708679) (lf 891803990382395424) (lf 774704907479523466)) (node (lf 4362477615) (lf 864791188308705334) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 82471626653704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 972859988789870600) (lf 893021) (lf 893021))) (node (node (lf 117108525670547) (lf 13422878792) (lf 882806693175001126) (lf 117108525670547)) (node (lf 11585104749883086422042) (lf 13422362682) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 909835981346619400) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 936856486981271620) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 1008911876090445888) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219142) (lf 1103503965503078436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195205) (lf 909828289194442764) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 972878684648833046) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 1026915279751823404) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1130522267282505802) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 936856480001851424) (lf 1433735)) (node (lf 100067571941522) (lf 900819987072614454) (lf 100067571941522) (lf 100067571941522)) (node (lf 12618104419557378146326) (lf 138001863180296) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 14093884496544902529118) (lf 118753161641992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139157) (lf 737291) (lf 8191246172719034187814) (lf 14564139157)) (node (lf 96114251527134608856825886) (lf 17046683706) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 666609713886167052) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 9150404801462079504412) (lf 1071978769453793374) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 116561655005256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 1130522264866586662) (lf 16711999717) (lf 16711999717)) (node (lf 3260753) (lf 738671705165398036) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 774704906874748956) (lf 891797393312579610) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 696403) (lf 123152416637018) (lf 696403) (lf 696403)) (node (lf 991351) (lf 76967961526280) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 475147) (lf 8781415881189735350308) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8412670160794827784246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 1103472078054785036) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 936839987327189000) (lf 3219847) (lf 3219847))) (node (node (lf 711654513434574986) (lf 116554273030155) (lf 8191210146121038413866) (lf 711654513434574986)) (node (lf 1581121) (lf 1117015860944044090) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 138000118136864) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 109961632350236) (lf 8191246189211708604484) (lf 11476983971)) (node (lf 48933703852041) (lf 1117002666804461640) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 16443179056) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 7674593213570546450452) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1144000076319801372) (lf 909828290133966874) (lf 614411)) (node (lf 3288719399) (lf 1008900880974168108) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429731860) (lf 9371972933313251541088) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 206716307161176) (lf 855765297221763080) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 139647037456442) (lf 7453376408669798318116) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1026920777712959542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 1130493676355878932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 108863999754248) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1026943869403299936) (lf 972885277557686320) (lf 121506572230805)) (node (lf 6644359235) (lf 900825485704495168) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 1103473179177041956) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391803) (lf 936825693675978764) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642914) (lf 954848888949997596) (lf 8191327260602071187536) (lf 125355869642914)) (node (lf 58829979639883) (lf 125358553464916) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 134703329247300) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359079) (lf 8191237155624174780436) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 828753600967917590) (lf 1204357)) (node (lf 2617548809) (lf 7379517379178834346028) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 15435907174) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 1103500669115629636) (lf 1007715) (lf 1007715))) (node (node (lf 385035) (lf 100064618299446) (lf 891806189405683744) (lf 385035)) (node (lf 11215908654132681342992) (lf 1008906378532044854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376071239) (lf 16844587016) (lf 6376071239) (lf 6376071239)) (node (lf 2056381) (lf 84665616777224) (lf 2056381) (lf 2056381))) (node (node (lf 117108525670533) (lf 1008916276754251848) (lf 972878685722574886) (lf 117108525670533)) (node (lf 105565801250972) (lf 1026930672914726970) (lf 105565801250972) (lf 105565801250972)) (node (lf 6510338079) (lf 1130507970141470742) (lf 6510338079) (lf 6510338079)) (node (lf 3195163) (lf 1071965570347876360) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 136347495776267) (lf 909835988728627270) (lf 6375596055)) (node (lf 125908377182341) (lf 1116998268757950528) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 134701314867238) (lf 16040911075) (lf 16040911075)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 8191210135125922136086) (lf 2483101701)) (node (lf 94569476931722) (lf 1144008871808286764) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513262256791076880) (lf 8486529211176512684116) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056403) (lf 1103500669920936016) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 1035927978913873974) (lf 999907975236206624) (lf 1695919)) (node (lf 169328146415636) (lf 900819988146356278) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120901717) (lf 138002265882632) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 101166075904008) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118759605059732) (lf 15033524320) (lf 8781623047872106397734) (lf 118759605059732)) (node (lf 106115691372703) (lf 116555346772026) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 138001058578458) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7305577262904345001996) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919820304) (lf 85769020981276) (lf 7453376422963449479230) (lf 87046201075363972919820304)) (node (lf 1035941177416278150) (lf 126457259802696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16711999689) (lf 1130534359494672422) (lf 16711999689) (lf 16711999689)) (node (lf 3424597) (lf 891794094777696276) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 85771235573788) (lf 7674584209669826576410) (lf 73735)) (node (lf 103915460059277) (lf 9371846803936382615596) (lf 103915460059277) (lf 103915460059277)) (node (lf 679955) (lf 125351439925338) (lf 679955) (lf 679955)) (node (lf 8523800631) (lf 76969035268104) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 9060433978) (lf 936838887815643172) (lf 1543675923)) (node (lf 105015777091751) (lf 1008906378532306998) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 1130496974353940492) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 101166478606344) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1035944471588290644) (lf 8781650071668893925418) (lf 1286173)) (node (lf 175926222913568) (lf 1144039658134208570) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 16845832224) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7231817308207136849932) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 8412616103305648078876) (lf 8191327254005001420868) (lf 15235113123)) (node (lf 114912455614661) (lf 9150593976835685220424) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288167125515646877738) (lf 134703462531120) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 891794094777827348) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1663115) (lf 94561892663307) (lf 7969849208440028119066) (lf 1663115)) (node (lf 4228243499) (lf 1116987273641672748) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1144037459111002208) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 972858889278226440) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 12886007872) (lf 8781541981979301953572) (lf 12013756563)) (node (lf 12953526455) (lf 1116992771199942710) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1130507970007253012) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 130854232637448) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 123152416636939) (lf 972886377069330480) (lf 121506572181645)) (node (lf 14161584323) (lf 12885639232) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 134701180649508) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 828753600296828940) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 139652204838996) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13503584176538181550126) (lf 134704134553680) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539303) (lf 8191264177221939052564) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 8191102048734865047574) (lf 1335431)) (node (lf 162730271342600) (lf 819749697295401004) (lf 162730271342600) (lf 162730271342600)) (node (lf 16040730831) (lf 17046683754) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 900819990092513334) (lf 108863999754272) (lf 1187975)) (node (lf 417827) (lf 1116992771199549494) (lf 417827) (lf 417827)) (node (lf 6376022087) (lf 137999849668616) (lf 6376022087) (lf 6376022087)) (node (lf 1941725) (lf 91262015504392) (lf 1941725) (lf 1941725))) (node (node (lf 3691241495) (lf 1117002667811340360) (lf 8191210143922015158310) (lf 3691241495)) (node (lf 69823350956091) (lf 1144024264971190330) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 1130514567211335702) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 1071975465952673800) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 774704903854850076) (lf 1071965575314260038) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 9150593972437638709312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 138001058676774) (lf 16040911047) (lf 16040911047)) (node (lf 3490121) (lf 8191327223218675843084) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 8191246163922941165590) (lf 4630618117)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 1035944469642133588) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 1103503968992739416) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1144014369970962486) (lf 828753601907441700) (lf 2214731789)) (node (lf 34638307680279) (lf 123157516910646) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 138003205521416) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 972867685371379720) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 50031738724379) (lf 15436144742) (lf 972870983906361386) (lf 50031738724379)) (node (lf 140200551833775) (lf 125351037190202) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517664) (lf 1130514567479771162) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 8191020978444014092300) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 105563585773596) (lf 8781541996272953114686) (lf 2886000675)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040009) (lf 1130507971483648042) (lf 2040009) (lf 2040009)) (node (lf 3359063) (lf 6125057704176870785044) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 10470121500) (lf 8191102050933888303130) (lf 1237127)) (node (lf 846771849111306380) (lf 125355869110316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1117019159478976602) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 972854491231649800) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 125351036928011) (lf 891813892295540772) (lf 1812127763)) (node (lf 135802102669479) (lf 1116992771199811638) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 1103490769752735756) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 12348424200) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 123151745499147) (lf 111063023042608) (lf 15944730714125)) (node (lf 12953567420) (lf 136347495776314) (lf 12953567420) (lf 12953567420)) (node (lf 7181492323) (lf 138001997414432) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7969687071156861091852) (lf 3506485) (lf 3506485))) (node (node (lf 6778298403) (lf 116558702215196) (lf 8781560015069509140550) (lf 6778298403)) (node (lf 14027399367) (lf 9150611991234194735176) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 138002668585008) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 936849887495585812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887652990688889487364) (lf 11543863340) (lf 8191264180520473935898) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1144039658134257764) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 738672804676943880) (lf 2056315) (lf 2056315))) (node (node (lf 1946329107) (lf 954868679756480523) (lf 765703199339659302) (lf 1946329107)) (node (lf 136352328261814) (lf 12885426234) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1103500665894404116) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 972881979022753800) (lf 3260687) (lf 3260687))) (node (node (lf 990895282651873420) (lf 1144037459110920203) (lf 999917870841004080) (lf 990895282651873420)) (node (lf 15235342531) (lf 12885770304) (lf 15235342531) (lf 15235342531)) (node (lf 15906676933) (lf 1103486373316771876) (lf 15906676933) (lf 15906676933)) (node (lf 3309887) (lf 7010528436916257636364) (lf 3309887) (lf 3309887))) (node (node (lf 6912598055) (lf 85769021243420) (lf 6912598055) (lf 6912598055)) (node (lf 13624688778) (lf 868442) (lf 13624688778) (lf 13624688778)) (node (lf 17114718415) (lf 138004682702958) (lf 17114718415) (lf 17114718415)) (node (lf 3457387) (lf 6125012669280108625942) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p37673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37446abc2731a2a355c69b805901be032c090930926231c4440b86fca61f1b5c37f530d850e1a5c34492b48eab026c38082970db31b643aa530b831e064c694530380d601b469952a1850e1a5c34492a106920d3416b8362a5ff209c38652a1a5421a5c349828700e24bf41308061068e02840c281a70346067c981806d04f24c2c10582d725fd4c2e6bc8d0b1a5e35246c880cb082e4b84677c07102ae0564044804719dd4b8602c92e0a59b026c96686e4a61334546fe8059082e026a983c28700c24c1616b820aa6070a1c030820b05ae36f238dc8070e354c0613c806d0822173c53a82290e861b3c37d809b019634b42748d6aa5ff374410d8ca8a5e300a496b802d016a069c0d184011a26342c6818d1f1a5208f42e784e914e94a8634b8693050e01c497e8261003201c4349860d01a202321a3c6970d260d1c978807125424afc143826125fb073c11c52fb87ae0e7297cc7950e554afe9508d931b6e085c66246d78dae1c4c09052a19bd64a8495f52f780e2022a950c061050e071c950820aa5eb063c09052f385ee0d8a978d2ed068d4bbe4148716a5db1a5c34992eb84ca09a403a828325cd4ba613492e7839208e2972c4230a591e5641387949bff20a437d4347868e37fa971c72b03654b7e0d8809b259a1caa96ec07302a14b26964815b00e2339a968c6970d124ace1b18344868f37ac9698dcd068e08f46c9823f19ce012403892b31ada3314968815701124b7495d52d180ae032c968826d00da4b7c0d381a3033e391c6958d47258a4b8606f809b0df21bec36586cf0e561c5c0d98511028d4b7e344834d25bb0b5c96dc2191b6d4b5e0cf92a8a57f4afc6db52cb8e26201c39d488b8e1a209c37247078e5a20a438343479bfe37ac44583470d1207bc6c982151b6e4b2c16b834c91174b5c44552cb868e0a1c6db8deb042a07bc6c9488b911602840d381a3033e391c69592cb1c6a48ec2528e2aa5b320ec40752d380ea4b4a910c07724414b5e05380b5034e067c7238d4725ab13a496a47fb905e1fea96ac3fd1c694b4e141823483df07bc00c81f4a5a306140c381891a8e34ac960c073259d4af62968e46868f0d1c96092bca59f03c40aa52cd904e1be2965cd471ada4b2434b869509d2267c0bf817d008e0232964c15702b2056c6808ce7258f011c04452c58826103c961ce2b247638d2960c689015a02bc1a652bda57a4ace14392b31b6d4afe10c8cc4a57b0d1c6628deb0432086c6db86df1b254aee34492b98142028c1a652b780c20a1c36fc1c704150d1e36f83470cf637fa371c061050e071c10646df8dc61a245468a890cfe0c6466285ad150a157c32992b70fe61b7c41f86b0a56f4ac42c846e38c9e1b8a95ac36306911b8e18c867f068e12c49018689151619bc40c86e30fde16b4543855f0b224ace66292b1843237aa901c64b0d623916901866e868f0d1c2dc8e4515114abe031837307694ab600d802d03d939161a385bb1c8a1a2452a8a8d0b5a2a14329855f255a20fc36f87f30b1e0f1c66252ad8d122a3433f83190d614aae32986b1254b20e4371882b90561a421a3c34725494aa60398154a54b0c6495252a7884e14b2952cd2b1c8a1a2433f920515164a9452b85b1150e157c326867110321b8c3f7849d0b1d4a9625e8e44a40b192c90252a3884e1532950c2d71bfd0d1e16c8dfe868b0d1c0598344a53f1a241458605253b02d41a4476b8bf61b02370c6e10ed54a6e18592658eda1b8c40c867083a749943b641d183a2074c320501d8402407294cc65f252f134494ac64305fa19f2949c0fd02654a46325926aa4ab49543b6528f90364a364178758a517207436f878706a54a2636587a908694a1e32c83a909554a16217860ca507198c940c64305f619f293fc6630c860be433e527da44a00ba93dc6e30f0549e60e4804903e149de32b86b2a4eb1b8c3c18354a4e70d5416692718f061d8e41d8762a4df06b41aa526d822605f2935c6810d6549a63ad83550dbe1e1a933c83924cb20ec3ab5263856a489e34892270eb5498614d820105951ede40f87b68f8f1f1c41d871ea4bf1a2432f86c0a4bb183434f867b0aa9496e3e687df0ee9496641d87c6a4af1f1c92ac83b1031494e36f87670599494625587b30f7f20ec3df524f903e1d6a303c6070d49493618986a4a49719bc924c53d248f207440f87daa48b195c19282caa48712d4920c44f08d948fe00b802b073548f61418232a47701dc210837b080148e605080a50a4948de2139235834a14923bcc8270ef148ce344923186221a92917c063076148b64038712a45706942918667024d48a634887e7244f207c418522583960734320522380c610841d852218846100290fc65f0a45487621580b8a437101421b52198c86197c33e52178d122d8290ac8270f51484e2a386a4a42332dc2748cc287f701dc1ba83fa8a4f106c03183d706e60eca291c527016a148a1fdc41907f5483e41d882aa41b0a1411a4231839e08c2905c6710aea482640d87e5905e1f92903c0ef01f205f221ec43d088a02e2902c6710d62480e40c9201907620e20a7c0f9029d47fe26286748ce7194433951fd88b2116c01751fb8d0e0a8c18d8308a3f3073c1408212a3ef13e4342851108a613b28fac4bb097a2da2558c4bb097a2ac28f9cb9f09722dc28f8c2010439) (ReplayFast.packedGroup 6 0x37b40e286b315521a2457c867f053a0c2c3b6883b10324c6417e8af6a633192c33852cf9aa6086464b5285a6324b3c6dd92fd194a08a40629284a5374d6c69a526580ce3662577c83d0f9320bc3e446b3a4ca195c151867f25360c2c3b687710eee20ec40f878d0eae1d9c42282b305960794100938315de1aca9c1c67f24ee4e0c2d7851918b94e0e28c8c56a537195c33f8671103620bc3b79370a4cb0a8c33f868924ca3214328929aa4cb0a8c0e28689175a19fc185876d10761d5c17e8ded1a6e067c1a682871b3e4e646e841c58cfe1a240e282a306161db43bb883b0f1a1d5c40c8845117649949c182b303ca16e463f53838cfe0a8c1858771103e1d9c3b6883b0eae4e0c9ced2452733085415952658cfe1a24642927715df1a24642851918c522ee3288670838b1a2457c8add11760d3c1a2938f0cfe2bbc57b926506160c340e282a927321e2c3c6884527371464948539980b20d4c1aa8291051e06249cbc22902424e569848744a4cb1a2457c864b24c92bbe33f829d06161db441d8757056607942dc8aeea4eb49d43b65393903e20729c8c70101354e3e69c92c11a2d4e3617b835ca717110c2aa53898f8a1f7c42147b5905e1ed29c2c29d05694dfe1a7938526fe485a545c68914662a2c18f8a44a70f2c249c2c689270a0c6c1958baca70b1a2457c831f15514e0e9b8938186a649ee93d876ca6ff0c9454e537d8caa1454359537b853a0aca9bcce05082238429bac07326e94dde0cf834ca6eb08dc11a802901664aa2960c19d25814dce039937299ef01cc019803519ba33dc9b9c0eb02d6054a9b8c2a306560c2a95ac83b10724a4268acd330b9e34fa088cd151aae04446cf82191951345608886970d120a2c68a92b4a42348446494d158516044434480b50346069c30292b30b5237cc6fe84a51a294dbe20f80b8a6db09b41378d94a6d712946e1534d8826103c9a649a78d12068c16c834c8d97086c6b841f581d64b5a088c6cb00ce0a2c18c86970d2a1a249b39365016a067c30289a702fa0444033828b0d124d9405a860503ea086c2d08c9e83eb0a2c3449365016a18149b58d710b5a07d29b5c28b0d124d9405a93698b4218124d3c5e70cfe1a244d380a1014e4da4963936b26da056c2d08d4ca6db1684698536b8b42334a963c0a1014e4b1a9b4c08f19974da49b58cc902b2332a9b5c16102b633a29b4cced1a5a057c66653658d124d924d3c9a7240a26929b3c68905fa0bec1a246cb8d960a2c344936505161a2405a81a3034e181410c8c911986167c2528cb4a6031a249808604a6cb0d3417b8348a6c710049b0c4190c194d7e6b081891a3d4d7614e93488d971b2c0c2935d26724aa4014801703da4c5a99cd3391a06061c683535d8d96061434482d925820d3405b935b0326061c2968d6aa6b7086464946cf830a353c0c381891a664b0468846cb84320d1c969933f19421b2c36746d78dae4d5a9acc12101be035c674535780b61bfc39d809b0be2081a942c09b1bfe1d0a39cc69325091b4e0d3852c8d97104420a86ca8d9f016c1a3827300da026c37e86d30e721bec3678743037e1a2411485cf0d96163410382bb0eaa0d3c1a253559b8a48ec6e15351837e163410353458242344298bc2150432326a96fc72f0dd3205c37446cb996e48ec65a4067868e09cc6ab8689269e4d1403386cb03464b0416c8d31068a35341a781870252327c678805702b24b7a365cd5700ce4d1468786cb03123532033c06700d601b46988d95033e4c5a9a2c0cb1a991b2e6ab8d0f00b20d1c9a7827301361be437e86cb0da61cac38893511b2a35349a280590d12048415d8345069e06e429785231b66129428885151b4e319491d93538b9e36a29a8c075050608e40e48d710436327a9a7c411082a4d366d4923b1b4d4d1606a80df26894d2e34484a50a5a36ca9a4c2b303a60c2a9a3c83b0ed94d1696b8d30a68702d41a6534180ee0ff299fc0cb018e325a99ec2b326774a3c338408d80e2023299cc189031e34b299bc75905654cd66d4858d1c394cce41486f0a41f188c348920f101d4a9695286b2a66338849958e3aa65f15d496cc62325b21f8a39bc737265b20a43a1532b884e4c6a994c6f9104e1bba98ec41926394c9e20884151c394c963cd86dd81361b7438153238dfa026a990c36701360ebc37e931f902e1e5a98ec07107f94ace34b86890c7218b417892b2a6371a24296531980d601b469a8dbb262f4aa41419315805208e2986c28304714b3e0c381891a6a4b3c68952fd88221054970cddb24763762950d23b1c4d355e95092ed25a60d1c9708dbd068e4a8497082870d2e1a2403692fd06c60d141a482bb05ce06140d3819f1aad4c1606f930ea603100c3aa52fd868e4a849708dd0a5e301dc20c80b8a5c34bb4969828700c21a5c34a868905ae0d3410580a7016a06140d3819f005a06ec0e3817f08024bc49708d531a6a336c6bc8dbb1bce376c0ad84e90482267a970c05926064bf49709301047a08fc66852e184e635846708d3f1c62032c0ad841725c14bf634b869502fe335c6ba8d331a9e37146e4824502b613a44cf52f18346029c96992f11a214a8614380612542071c9828287068e1a5c344930d030a069c0d1819f06c60d1415d92fca6274c4404d530fa61e026a984c8170e214bf603892fd2606)) (q (ReplayFast.packedGroup 6 0x347a9dac0b501661a249b445eba58217ac9d9c2191a2517ae2f593a1818a4cfc6a945eba7424b040cf86390c5a07dc17a813d02a206840c280b50166015c10c82171ba6379c6a98d790bd6201c389873127564ebc9cb53b1882e4b129d7c68915c20c7c54a53ad9ac248ec6af53ab8e621c4c0c280a700ae048406a851102a6055c0d953a7900e1df29cbc185014e015c09081b101aa4e5a9d2c2c3274708646e953a1833e4b0410c9394a72f055c0a953959ba60b0c68945eb84ea06fc03686890dfe1cec04d82070b0e17ac30292c51c8d4dfe9bf8b089bff004404d8dff0d9935e66bc8dbb25cf01d497353378802376a968c19100d64b423c8c8170f214ca60e482648f371e043cd52d1865a05143bf87d50e394b3e994809aa50b012412a81c903d9485e37d809aa42b026c21c92150df12eb60628d4c95cf036406b8d312582343a483cdbb060a374a472c075273120e60ab81b08edb4b7c0d8475b838e4c1a3acc057017a01ec03286e90de51cfe06f81208c4f0c14113451b89f2114c28884ee87a3144463742b180da089a0a8c70d11ca146c0e2862703e64b0431c862d02a202b4059819f05ea16b410641518e1a23940e2875b0eda4e8c1e8823b258201cc02b86970d2a18e4316867f02a24aa4075818304aa0ac417a831926ca4814135828b24ca08649678dbb037e4a12158c76d11ca071438682b10eb61a5c03981510d2a4aa4075818304aa03549d182f707a24c6440d882f0eb2241c410880d0e7e08ec96082bb00ae07dc16b821d018e0a3c41c8d071a9e35640368195063e04849ca822a90734c6440c883b107219fc1a8938f1b7e48149488189024201b420b9312920f4dec58448e58e1a4b043b68073038a1a5c31c862d0d264e8c47282f527320982472c6970d26067c9b2828304c11db63ad82b10e1a07143b683d127460bdc47282d71ae208646bc48e5a6ea35d46c08a8b1af20a4498c8b0910360c0440ec82f266d1dbe95480eb03051db638681c50a3607b4313d2c10c7218b401481c725ae0bd22f8c29106ad146e03986970d2a005c0268049242d0ac615883d088630c7c1a943d18eb6071438693a305f60bdc33f8bab16be0c7c9d342b183ca07840ee821b03b6071438693a305ee1d6c02b92c100e61a5c31c862d0d26192c98c83d11032207414e82b11076207c5848a3316aa20e43c3835706a6031418c818b064e0bd49cc85f104ce4dcc67943d1838a1c349d1875b2632207440f87db0f0e206441d8839104220343ce881b105e1dbc3ac864b03ca07840ee821b03b60bdc02b92c100e60aec31386390c6a18b433f8693056a03f409984b10eda031421883530632062c193831f05ea2d0c4728b550b0a0e1c1f38b1b0be20f4404d86fd102e1c449cc8d1101ae4d121e8c51b0d5e102c20a83d08be323945a1867f04521d0c41486fb0b5a026c5ac851b0be21aba218c4b10c4e18d433f8693120e2e545848ba1061e0c2c2c282770452062c1f3874316de20a437d872d013606c40dc851b09fa10c429e476d8e1a4b040e282bb0cfe341c1ab80d7120e2c24187830b274209dc9cb475b838a1c349d182fb05ee4b043448b61175a321414e8ae70eb60ad415980fd043604cc1ab84b10f1619d43c688248eb72b9c33f81c50e1a4e8c3448b6105ee2eb417d8c85274e0a7496086970d261d843ab875b0f1a20ec40f88250eda1e1c187835704460a4433a8a8b096209949b9813295cf19fc0e2870d27461a245b082f7175a4e9c96086390c5a4e9417a81f7053a0d44968867f038a1c349d1868916c20bdc5d682fb190a4e9c960829d0d2e1a4c0ed81e115162b9c41d876d061e4ea6111826095cf1d5c40c82b50cea03f457353a7853a4d74185821b27014e9633f831905ae4d7410d82171b314e8e96086390c5a04c40fa82eea743065c0ca929106164e7e41e9359905e1dba674c057018a06240d8812126121cba4e4c19f050e0d22386cc930e1a33a469a82191a6e34c409781291392340a99cc7b10f021bda665c06308362e2e1b983b0939301846a186950d12126c24e8d451a7a148c21385a70aaa1d461ef83b68e1b34d434b869501fa05f469681c51a6e0bdc33f870d139226dc1a8935d1a72085416b8d308e1b34b434a80fd038a34dc17b86270c6e1c342458b8b06a234e416c81328e1b03f46658d2d0196071469b82bb025a340c99c8c9300b24d6410d82190e1a34bc698882700920b5c0e387511a7207b4138835104760a5a5c5c10517154e6e9c987868dbb1b743d85399839e0a0411c53838a5e148a9adc67126931a4440d882f10594b46159875d101a1cfc10e529b8eba203439f52178306054a0e2c1c526fe4e1c18c869706bd2b9e2588132943f1d843c6882526311ace923853e838b071450f938f1a72046c57381331bda2d0c90b86890d662d3428985231c1d1ace26b86b305fd2b9e5a1921701d64aa40d085191c1d287e9688689038a0d14359cb43242e0bf45af9319103220ec41c939a838b19fc0e281db26b907160e286890d662b9c94d819f069a0a0c34b867f0d26098450f829d03c24d2294dd35b050e0a2c94d9264a6b72b743448af9069a069c28c8d4495cf1acc33f829d06161db43bb883b0f1a2064422935b15ce2bda9adc68926322be2573c68915f2189c316867f0cfa135c9be8ae6838b) (q (ReplayFast.packedGroup 6 0x373411c81c9042e364a26fc0e11a8e01ac0c28057258a026c37d88290e861c5c05a80a1014e0c140df822704764b2496a8148857b4e8403381a326d6038415e8db31c1e351426f8dc9060a1734208841516c34a8471845cd89be37240df80e11a8a01ac0c280b5014e015c04d86fb0dfa20a440b87430f2e08b42e78e3124761004713836506ea16349dd8e1a89bf02cc0538239058b072410b8d90857b4e8403381a3030a015c34b8689082e0d7c15e84df00d6026c37e88170f2e0b145b08d4d1b4236a46cc86ad0b992d8605982190bd7085c6bc45cd86a213a45cc44df81c20fda15ec0e1057a0fde2f58d30858b02d405980a700ae0fb4200802d06ca0dd411c8dc11b2a0b149aa42bd882e4e840c2805700d6026c37f88070efa1bec41487a300ce068c05a80a707fa0af2162c58d27750af60358417030a0af470284e90b9e0fda15ec67f0d121ab41828b4706662d8427484e709be17342e38da9058a0af490753378b9e2d0a033c067266d4dae03381a5266f4ecc6875313882210549d652b3847608d267bc5cf1b7d2b9e41788119022188a033cae700ce33da705c1c904d133de10c8d52975b1c4439f4ae780ce353239dc689275e0c6c1928b4681171a245528b9906562c0a033cae7034e022c39d811b016a02cc3448d992566019c5d6860499e30dcc242839a975b4f146d9473b834e03140708185016a029c02b873b175a1cbc3988817100e1b4437f8cf1043207f40fc8d351bce01ac06f809b0022103c1b2933699e303140c280b500ae000410c81fd1bce026c20793411bb52eb60c280c5036206e4344873b05760d1434b8363034e038410c8d351bce056429b8cf5025e378a573cae7175a1cea573cbad023603840d4808b030a015c6988da101be1cfc5738ce90e22334c0ab8159102e33c43bd92c719ee365413b8e01860a0cb25d6c11b01c206a431c862d05ea022c06293a51a6236845738cd3175a055c0ac8cf1258e33dc0708d311b42365413b823b1b3e01ac0c280570d2e36641af82ff1ae236dc9a787549ae302d405986890b66181267bc2551ae12eb60708d31018a061405980a713760c149e34ae781c234c4035808b018a061405980a702b606c44dd8731060a201c6ca86f5046a08ec019807a9377037c03589bb0289022e1a78ae7175a022a5c5c11b01c206a434483bb19ee381c5c58e01079a382c8ffc5490a452e2e070811b035202d405686890a461524705849d1716380a67bc3bb016a02b41e283cb1c062e2c7004bad8d120aec1a293a493771a2438b88290e5a4e0c0d9408b869e1a2457382bb068a031407081850d2e1a546988da100d6037c18d83251b3e022c0ab817d028a044c0978717167636bc414872d096606ca045c0e11a6202840538689137605640ad8cf119a6011c0454ae7818a03840c280570e7634c4035873f0e26201c37f8ae701360a3c6cc4ae7a69a36cc0d38bad1b411cee07082191a6a061410c80c500ae01ac39f8713100e1bfc39d821715cd33b62c3860495cf061405a80b30d1235e40df82750136081c97e85870c0a37aa2f5c2191a6903860c280b50166029c0cf81a10bd64edc9b580e11b4236cc6a693c11b2a4dd411c823b005200b40a9840102ae36a40378ae7175b0d446cc4ae7a7862eb40d88ce90e622b9c4038cf10dea4dcc03d8cd281c34edc05a80b3014e1a2447293cb0de24efc07046f180da01bc252935481c323940cf818500ae03846df8d4f018a33b4378809a99db23941388dba8de34edc4728d4f018a067c6df936b0df21bf441388170e561c449cb83511b7503869d0936b276e067c0c2805701c2000c67b812104ee4c4a070d3a127964dac9db819f030a02cc05680a700ae03840a9802901aa048438988070dfe026c13b8279041a38442d484a51c0503869d0819f199a055c9e5936b027a05440c2805701361be437f80e1104e201c378872b0efa08fc1128d531ba606cc28a8332999b09dc1368dd281c34dac9db819f2582061402b86390c5a1a2437c86fd0dfe209c40b88070dca1cac38880650242035c0708ccd275606cc28a8ae105de0bec63382b5251e47fa666cccd26e633b2378c0bd27964edc0cf8185016a02b402b807b0eb21bc41dd88290df6026c252827704f2380c70885a9076d4f2e472936b276e06840cf818500ae383c6b58dc9018a01b413b93cb01361be437e8827102e1cac388939706a2379a9e5c8e50342372403680b5014e4f2c718923b0802389c0158375080e054c70d8e3b02ae00e41e0931d19ca1d6411f8de6a79702d40598689081a10447138e47279316a4302536ba6d6068415d85eb1b6623946e4813d02a202d405980ad014e082c01693b50802391c2e78e30a6d717ac05980a726d64f049e3cd95047207246b8cd71043636629e0c5eb276e04f40a880b501661a249e08da90b9e36dc30293c5894a167c6d353c3806600d4669937319e14f062f593b7247612946d353bf881e105c20992c50c0a16a41fe8e1ca77b09fc6e6536ba6d60aec9db80b5016602b4053820b042200b420085a7094a38729b5c8e505764edc09e8151016602b49de85cf0422169c9b546df816602b436f53bd85764edc05980ad042212949da85a71c554eee1e083aea77314e421c53b7a58217ac68788e51a2204f40a880b5014e4ed469585cf07fa) (ReplayFast.packedGroup 6 0x15c2748ddb018e02a49cc8e350506381435680b7015e4eb46c085870ea24cd26c0c09b0e021f5440485f699a30b142748e35258e371413c93b1032601ac02b8cd10136031c6ed4cd1858a13a49638dc50326019c02b86890dfa205c38893b31c0a0d3415d8d8119a236a29d9c6ff100e1df471a827903260c14356832f1bb64ebe1a88d60a58f13a496353ad858a4e929d5ce05050e4b529d2c6930c19360610c8dda858b356c3048d81058a0a24989cde70f3308646d942c59b0238ec98982c51b921e640c38d6a8f331a2430285871b0238c403393ab1c1e0d343cc93a52707101402b836d27054eae34486050b0e1014064806b00ae09dc04d86fb0dfa20a440b87170e861e5c1169397274b167c713539780ae4e0e1e283ae858b360403a82c4a62736047188e3b015610a471393831c1e0b146e4939726264c2a9cbc3c51b0238c4064806b00ae4e5c1368de6a72f10149444799857638c420280c900d6015c3cb8799102e201c37e8713013609d46d98cd185ce1cfc66853839b0210a471383c501561014064806b00ae06441628dc904ee4a2604d92890df10b169cc82c49b03360414480b7015213a41fe92d59bda376a6c0cd8126821a246c0860509d248566ed85a11bdb08646d44d819b0213a421484251c3a48542528cd09a5f34bc6e24d818c1236026c3c0750472007c34b869300ea08d411c80b9039237b26c0cd871b0209dc6ad84e9032601ac02b86891c5a0324204809b0df2209c3d492d50c0a4e0c2cf8e1ca707102406483c50a2210e296ac06b09d238b4064819300ae102404d86f9104e1ea42148e1d078a4b52001c00300c94b5671684090d122cbc2898432a58f01d4697d3991a5d361e09f8143258e361c9c1828b25aa383a9c1cd2900ce1a2496a8e0f069a0d2415d834f19d235aa9b5c0210171361e6ad8d86a64f08f40884d879b0e13a49638143027e019c3448cd11c0a0a2c1a6834905760d3c6748d60a58f4b1c96a8e0f05164c4e4d38dfca5ab0c146e4807527320a14162c239058a36ca964d3411c094b1e2748d871ab64856702828b134e37d26f6c0d104d1364603a8285047200b421284009b0f0c146c0c4e91ab635d66e2807527320a146974d5b80ee10941fe4d2f847236a40e482171b0d34b62d383b69a2f391c2528d2a9a2b3444685c4a51b91019e9d0806699df0c145914cdb87ba112a381c7030135334669484e91a3d0fc611683f0975b0f140324b8b8b5a07ca4e6c4a51a3d26ee0a88d151a8d1d666708ce709d21c362e783f88dbf0c0c90746dd84ee4ef22e6c2bb041508ae29c921481c31ba43d6406780ce08ac0708dd3276a355a070c067045602d405980a701c24bf46f582c71bb210341fe8dda87e3173c1fa42c78d124f22116c277060a0034007814b07e208b2070c0e100ce2394981822b1b7609dc0c2805701361bfc403877d0dfa205c38880e1045634d403388e51b760c140c280b5016602b405380570d2e1a4c9da8deb1aa60b1c6f381a51a26037c09089bb0576055c0ac815b19ea336c36f8261258d0b1e4728dbb04ee0c1434486ad168e0ccc27482bb1bb61004016820a8457019c9da85cd00ce355c6ac822b00ce23946ab82bd0b9a0384981818500ae1a5c3448d6d2626026c37e8d2d1a9e0d7c40b8305161a2c243cb85cf0db908ae2e68d6d00ae038403385cd1aae239415e8d59260606141158d4f0b9e4c4c04d86fd102e1e5c36e82c71a591b7698980b5014e015c2f48d61247610046af836506ea0ebc1e08d5a858f0c142e680e100ce2394981818500ae026c37f88070efa0ccc15d88e50d2e1a2434986df1a92098411e8a36857f0b1c15f920e84574c0c3868d4f030a0c14115874310521bec989809a84570a4411545cd81c2019c4729303030a02cc05680570d2e1a4c2e686dd1aae18341af82bd0eb208ec1308265038e4c74106820b0b4e0aec582809b0eaa1bf41a888171a722eb44e64b05a64e38ac2068e34939b383c0d28d168eb3038403388e52606061402b821b1b222c140d28033139a08fc6688d391a2e2e2c0ad875899a31a241a88ded15161d5452485ef1a8d273634b869501c201e40bf81a500ce23940c286891a6636fc688815b06a2037c4dd8ce906562732582c06711ca03840c280a11b2206945828d0b1b0234bc6688cef1aea0c144dd4b0580ce02cc0568b049b2302cc0568b051b214b1637c809a9bdb0d441828a228b9b019c05a80b3014e1a249df850f01c2019c4729303030a02cc05680570dba355c0d482bd01361bfc403877d043617341a8875504762c146c98d2f1aea1ab4182832e960b071c10685ad03dd17362e68d808dbb4ed403345cd9bda0b7436f42bd999a09c46df406781c2061405980a700ae1a5c34a936b00ce068c15e85cd0dba34c46a68da11b664d3403580c506be36641a88755047608d43048d950aa236ac182853916091b7636e936b254308646f34e1b8b3e376236ec2bd0432354c06286090dba10246ef46dd81c234d40358d530b9a061402b86dd016a1a2405982bd0c0a167c3048dd91bbe14e41e284389b83103c2098e052476380a2e6c0670346173413d826f1ba5173603381a31b4209c46cc42bd80ce068c15e84df89be09f413f8da089bf36dc13d8e10857b4e8403381a326d602cc05382bd1b6e35b47088e4709be)))) (q (q (ReplayFast.packedGroup 6 0x27346db8da7277e36ac031841b0f2e36ca62ec5eb045a0e9462e8d750c5a18d42d582c50d122d0c5a38b410bd23342630c0d1011131761168ced058a17ac9d2862d0c6a0e942d5822d0d1227346db8d9518ba4f046d78db298bb02dc9de49cd843208b2408c191030e35622f5c609045a000c10c8daa845b000c16280670d12377c2f5822d1bd6355c6cc88111bb24b8420d89cd1b76173c5a18c65060e085c6e8936718c6287c15949cd8506361a408cd571b3237ac34b86350c5a1a4c1d2858d0b5631745a082171022088c2e782251bb629cc98e8264902336ec1418d788bd7000c6ef806b00ae374c0c8822d1bd609fc04d87010faa20242f58dd90836018c6e98deb04fe4f046f387978d5a17dc1ef8587076d17ae6e9819100d6015c1168deb04fe026c37d88290f46000c6ef82c500ce1a242f588e51b76273495f83c70e724ed46f145eb9bbe17ac20e93c0845b000c3048dde8007000c203840b080a4fac1f892c2800710bc34980030c19039e10c926481cb4cac6f340038006019c34480e505160d3407393c905ae37ca073c0e710224f72073cdd908520b1c9ee40e580060b1403580570f2e039447293c9057a10ac212842927e63874701822d1b850396001879700ce1a24408933700061e5c67680030f2e179c162806b00ae19fc344827101361bec414871718c20c145a18b470296039c0728e1b1682157c329858f15ce1fc2630c0030f2e2044a0392a126d5204621493d68f2f179c162806b00ae19fc3448dd31bb2064491d84292542376c1638dbb120e36649d58b43168e4f1c04d85d116821bec32988290b1e1c5c3f8814b105e039c0728810800710bc34980030c1917ae1d2862d0c6a16ac3448dd31b3237ac6f386ad0b1a3182001c5eb078a0b1433f86890bce000c18c828b0c0a16d42d98bd1240a2f3a001c5eb2792019c3449337078a01ac02b8797199a026c37c86fb104e20a43728717139a000c6bac30519db08646d04003858a01ac02b8002939b01ac02b8ccd01361bec41487170df2209c3728223058a241c00147978f2e27349d5826f1b4127363cb85eb00d6015c344809b280e36441428ced27c11e5e6e98dbb1b2235d22f5c42f0d2618342f580b700ce1a24215879727e64f6c9854797884a10ac2f588e5016e019c344930106920d341a782d705ce34543cb826d26251e5e9898dfd0f2e2732989cde7094a344a980c3c500d6015ca0184250bd62394162806b00ae36fc6dd8dc504e24f922f5c42f0d2617ac30652bf9ba650146f549a789be4f5495f45eb885617ac0c993128bd710ac98985eb0446269c958d36d04ea36624d3c5eb00ce1a2405b92b106920d3c21289a725aa1e5e035805701361bf440b87970df620a43d186f9104e1ea41e282c506da4e0c1fc85872602089421c852f27ed269e05b8dd1094a269c68945eb816e4ac4055806b281208e40e4940b0bd609bc365540b816e02ac033868906920d3ca0482350476109402b809b0dfa205c3cb85eb2602161c10c93831b5117ae05b85eb1b3150266dd940784323652958c425280e4ac46bac2c500d6015c9d58d7527cb026c1b693e4a80f0f1403580572807333494453cda6564fc271ed3cd2802500c71e9407280a389aa03ce070836380aa02c689060a1ab45a34e3da80238f420d8e2aa807371c20d8dc2a803107c2148e20a7ff10ac20f8e3aa7eb4fd46e253e5a7ca1bea99bc52d27e5389e7138dc91c8e48ec18293371c614ff62968739858a01ac7238dc90e724fec7184df3885237ca9fdc36d0e194fe66328515189d4fde3448b470a2a2cf29fac36d07e508b604d86fb10521c5c3a187a304594fce0c881931c1d4f8637e88170f2e1bec414871727064e5c9f08e0499ef01d467b8964a7e3100c9a08b049b5f1ab46308497075236bc1f48bd0845b08b41f953ef8f5210e29f6c8290f454fae204840516c1000e001814aa7d3015c94453e780a20e729f2c8290f460fca9f1c02b07fd4f860c882c500d600341b6814b060a35d29efc6890516019c1a4869726ca0d8a9eec6890516181470dc59f1c364f5e10c8da6858b0b14344806727ae14b29edc2e706994f6603b8400a7af0b14349841d085618329eac27304fa36629e9cb2b165e4f462f48b289abf4cac6af53cf8b9e2a729e6c41d084e38829e5c3cb08650b1e14482c6a75b0e942068407275a2c129e4c68905124da29e3c2191c3538be1e383c51c5e152471653c5883a10ac71e43fd80ee108c1fe53c180ce4c6a9dfc0670d124a9c6d353bd80ea08e40e486caa77708646ef53b7883a14b29dac41d0a9214a29d9d3af1c3a10143048e20a75f103420393ad8c1238b29d5c27104f63662950c689050a167c30243f18d12019c197c42b0a590b16162832f07e21ce603b8739275638ea1f8c32f07e2031c6f343f1858a0cbc71883f11c1e4a846ab8db2a5430cbc95043f1858a0cbc723841100d6015c0c8827f01361bec41487170e861e8c9d688e507e237229d6d313065f0b14197933527494eae20c83fca4cb49946cf536b9b4e08646ec533588324d02963d36b08014ac69d18da09c230d1c7084cd1a56236da3a8c58d0bed0cbe2748cd1275613a43a88dc519a209ac1628e352762064c0358057060a1ab46ed80c701361bfc403877d275e0cba3a8c2c5276201ac0c98cd104d6) (ReplayFast.packedGroup 6 0x1c5a2f5c00d000605443ac88e50e864b049d087970e021d0c039806702aa03ac36e83a5160a015c34485eb0f32371467d806d006a026c37c88270dca01941e28e2f0e7214a23ccc0670d1214b436e805700de026c37c88270e561b94001815100e6019c0aa80eb25ba055c20e87990b9e35b41a881b08bd71d0c960800302a217ac36b8d0b0b9e345a36bc6d71a551e5e6ed8dbb0b9e37aa3acc00d00061bec3ac82270f2e10b439c4759801a137c37d807300ce055406a802925824e8434483f10a5a003426f86fb00e64b049d0806702aa00a406a83f110221bec9608219262517ae68f84a51c610fc605b82390bd5003600693c9001a0fc437d807300ce055400e802b0eb2369c2cf83b88eb300341f886fb00e6019c0aa801d005608646ec93c707711bee00183f689cb139426e920e87e300349e4800d07e21e5c9d08759050a1bec96a47978006019c344852d044d1bee1b6840d00de4eac03392c100ae026c37d88290d9a50243cb8811a696343a3cbc07300ce055407580d500ae06fc0088035043233d23acc07300ce055400e86890c0a02e42c380bb0c1214b49d58003044e4b54206800b0f2d0fc600680031a7e000c69a80670d1214b4001840d00de09c40638057044e026c37c88270f5218246a083c508690036001806700ae02ac05880b70806107c215842907e2089c3ac92c102aa00a406a8239057a00346ec8e1d1a3a01bc04d86fd102e1c4410c81210b9a369a006c0b70156019c3ac8155005202c400687a38b42083215ecccd057a36ea3ccc3f100ae33cc6e380351759003620f8797001a4b523cbd3bb1b55003620193ab000610ac113841f07e200323acc0030856089c20f83f10852100c02b8d351a7e35046a28d3d04e201bc1e2809b0df2209c3d484390a6a12946a18d03025a34da389c07300ce055406a92c10006054402b806f0822173c6ca8d110586048438988070dfe026c0628d4e8e2f000c113807300ce055406a92c100ae3734723871700da4ec438988070dfe026c0628d6c8e87000c4dd473b9a2233a46a74739816e02ac001815100ce10749e284231a8238b40aa85cf005208e46e345eb8806000c0a880570bd601b404d86fd102e1c4438b85cf1b521c3468f471780ae34ac3868db68bd7100c05b80ab00ae34bc6ca8d1100de0b0c04d9311268910b605b80ab00ce0554014823901aa4b0400181510c7218b417a842d084617ac380c1951a56347c36bc5cf1a2117ae36e80c90806000c0a880570dae17ac036809b0dfa205c388870100ae1634695870d8586048236bc3a50c5a18d42d580c9080602dc05580570d12002c71a8da91a5e347c0df806d0dad10b61d280ab00ce0554015842f07fe10b236bc2c30dae2bd22f5cdcd0b1a36521f8c0c50192358a162c7950dc908b6039931502a9089e0ca81991a524b046a2400d80de0f149f4400b80ae01bc992938280074e840058003001a0d1c6ab800f01cb08649a7400da7be000e00582c50d2e1a240068003001e03941828b43168e17bc1af8d6d02930d4458140e58016000c9bc923b27e1000e006800b0806000c1638d5b01ca380c2068e0481cb0b1467740038016100c0338689000637042968e0e8007000c072800d058a019c34b830502920d7c58183511abd05260a4879901c9052600580e504324d32001c00301ca00340058403081a4b240058413081a0b14182814907fa4eb20a4c2230d2e1a4c718931d04ca339411f8a2a8007002c00180670292388491d8e2d081e4cc20a4c00b000610342098e2d07fa38ea072c00b00ce05246ec92e1081e0392045c73b01150526005840d0826376c1fe8de6801b002c033800d2762003c073841508224f345b040e79b9a01d49cc92da801f4bf46f5400d801600340079355081e0fc46e4400f88264ebc1fe8dc8801b100c6c892a12765002e116800b001a355c073400d8016000c033868905160d344e686091b560b9c9e48d23280212949ff400b845a000c162806b00ce015c40885eb11ca0af404d86fb10521c5c3a187a30f2e317439c800b1c0e3844701923b1c0a33dc2e7870d001a003c0a3822902ae08ec11f8cdd01a2023a005ce3d057a204403583051686236c0a58149274a002c06c8157044e08ec11f823d26821d64a0285cf1c4e4cac70e473998ba1e5c001881100d6015c11685eb11ca0af404d86fb10521e8c16287391c0e38449fd93351c091ce662e8797102201ac02b822d0bd6239415e809b0df620a43d187430e2e0b140338689060a236c0a58149001a002c06c8157044e08ec11f823d274a1ce43ac940527f91d666808ce71b2601346304739858a0c1446d8689168e01ac052841d08321ce43ac86ad011234040268d9298bb000c2f588e5058a371c6de8c5d1c7a370c668c06107be34b262ecc5d0bd623946df82c500ce1a5c668873b06be022a668c8e50d120b742968d1498bb17ac47280031b8e20440358057045a0af404d86fb10521e8c162841927e91e5e001881100d6015c11685eb11ca0af404d86fb10521d0c38b86890512317466887971c0d334600182c500d60c1446d814b0292002c06c8157044e08ec11f823d0c1233f46718d8b27920134052808898bb0a2447286891b8e1e5e20f93688e034d4c6db45eb845a33b462e8003102201ac02b85eb09be026c38087d51012)) (q (ReplayFast.packedGroup 6 0xd440338c8b01ae138c0d08cc3081e026c37c86fd104e205c39587110372048415d85110115138e00192c119220164037868925ba055c0d88731100e1bfc04d8403081e14b466140678006328465286970cfe1a24349937301d6321c13292a9047e2a2c51e81a11492288c2e485d100ce330a0e2c0031956000c65b80e7258218e431682f50d2e0d7c045813d038a0fbc03793ab2582138c0398003193e329499f8c91192e0b0c0ca835101361be437e8827102e1cac38886ab191603ac41c81528d57035c09046a980560e822f7c003195117ae29d84328b9b079490544e58b7e0bfa271c05900b6343a073c0e702a9137e0e38289085b01843d14303805a0e82073c0031956039c34b835f06050fde0e381f281f7048c07d43f181420294296430391ca000c6508ca50606325a15fc0752419039e07381558006324a073c0e702a905461428604829302cc29640e782924eac0c8806b0d2e18e4316868906be0fdc05380b301ce36a46ed8e351ac2016c1a880cb085a38c40d282f51a3e4e1c1618a8f15560c142f78dc525661d52073c3f70166029c34b835f02920fc40d28151046a0fb412a80e71a9a354c10a8d4881cf08ec31c862d05ea022c27184eb27560644035867f09be0d44065938707de13942e585c50b9a343c15f80e68b9b016c3aa44e59b6e08546c944df8c7218b417a8d991bd64e540738a930d120c7c56440e78116138c275867f0d12039c9c341518c7218b417a869706be4eac26f84e51a9a353c6b68d0705860542272c08b09c613ac0c8806b0cfe1a241a880cb270e0fbc36b805901361bfc403877d09ca173c2e585c51b2a0b0c5478aab0caa1b7a272c1911b6e37341618e0089bf1e5c483937e87e3000c1f88ca4885b358471a819100d61a249d886ad01362e6458686f9027e209c200c72b03610fde0a4834707ee0fc2073c5cb0b8a2a3c0738aaa87ef1a24296869307610fc634b835f0292000c3448cc5192e484466183510d5a2e621f6c0750d2e1a4c9748234876310743064149829201d4142823903920d1c0019317193d0d1e0018ca4844f000c65b4149844e1a5c31c862d06be05240d282f5001a0c140018c9f194a325c648835105862a3a181c30506a22bfa113c227083e1a24296814886031bfc04d41498d2e0d7c0018ca1194a325c90883050291089e0018ca1060a1a241978226858f13542aa42278d2a15440019211198632ec64b8539167905560018caa82a30c149e740e786061aa490740e5a59e01fa033c6ab06021392006cca100070034073800d00ce1a2400180770df605540158401016e108c1a4834d069e0aec0724003801a019c37d807302aa00a498686fb258200341138003068d003e403870a8007003c00181510d9e173c9af4227801a019c344828b06920d341a782bb065e0396039806702aa035496e81572582003c0728ce9032e35aa072cd07031a34a2007c00d01ca4e840078d5b1aad003e072807700ce1bec0aa802b080202dc2018425134e003a072c00d01ca039e0338689050e0d3416b83490d2e0d8a072d3a1001a019c34480e504d60d241a6834f0576039c03992c125ba05540ab802901aa08e4958873a81cf000c698826f1a69039600680670df601cc0aa8029261a039c006800302a2089c1a380e50f2d089e0738403001a1a24145860527ba103490a40e78006054400686fb001e0a0c1458797068e50242e78dec801f01cc033815501aa00a496e81572582003402b868906920d3411c834f05761cec036809b0df21bf441388170e561c440d881211a0d00360018067001a34e403981550056003c1ff8e04801f000c006938f1a7201cc033815501aa007401493a102a201bc0078da111ca36fc15e85cf1c220a2411380e7032e383c21593c881cf015c073809a844f100c20682c71c05039e02b86fd102e1c442e68120801f4e8c006c00300ce1a24006800f11ca0af46ad80e7247601dc00180670d26089c69e815500564d8a113c07700ce0ec411393e302a9089e00180670d12340c11384a50a5a35121d8c00300ae4b0469a93031a8e031c20a809b0df2209c372822727b20dd469d803907820192113c69326c1039e9728226801f003491d83ed001e4f5c970400f801a003c03b80670df64b040aa802b080210b420c84231a46129471d400f8006019c21293d900564aa41fb400d80060544006800f11ca1d0c9608701001a003c472874300e6019c0aa80eb01aa00ac01493a125821b742f580570d12039c70e8d1f19f6371401a806d0762026c20193b10a5a38c21d8c06100ae1be437e8827102e1b94388806502420eec15d83b081cf003400788e50e8601cc033815501d60354015802927424b0436e85eb00ae1a2403780e70136100c20784112579039e001815111ca018402b86f90dfa209c40b86e50e22039c2e78dc319e64d1401a82bb00ca0eec1d8c20b016e0ec2073c6f9104e1b9403080571a0238ac01a80650776169c1da400f8bd6000c03386890df64b040078195044e4a9c68e400f8bd6003c6f692e0801f003426f86fb00e64b049d0806702aa00a406a83f10e26088c365800f0822039a365d375047601bc039806702aa035496e815727424b0402b809b0df21bf441388170dde1c443868219278601ec66982550d951c3602b8d130e1a3662389c7132782) (q (ReplayFast.packedGroup 6 0xc542f186a487330e6400d83a29bdb01441d14deb8c6a1a926f3c04b06ea0e6a6f1c29b0ec20aca6efc7bb0f31376e2898dd989f214fa6e9c5db1ad5374628c84f49b9b0c7c1864dc785360c9416647498faa1d226e1c771249e4e126e0c4b71b7f36dc2374dbd8fb214f26ddc51309e136de3dd8db3904619ba6d7c7b708dd36ae325866e9b530a0c1a44da78aca158c0174d618a0235826a9c4fb1aa5368630080b89b334e6c1aa4d958226122a6c9c10502cd362e25b8d629b0f1fd43bf4d7986320d526bac12f02f935b6348860f0cdd0c3e14e830e9ad701bc03685d69ac74d243374d6180d601a46afc1ad02c9356e28d87cb272619ba6acc41d089202e22ebc55b0bad354e22884f29a9f0a0c9bb4d4d80de10443ef4d49802e07b26a2c37307b248ba6a1c04b25ed350602681f29a77063c0c98191206d34e60b0807a9a6f19140f94d35818200fc0724d2f8a12060a162c03907820ebc16280649a5b34ac8bb83cd22d534ae1e083c722dd34a67ce858d1f29348e0ce80f10299347e26a8552998b01ec66281b29a3b065416181209a2f012c0464d15883a14aa689c58b15cd343e68784090826476a687d1eb080e4772685c6a70a59341e28586a486ff0dfc1be86409a074b2c0904d0186ee0e6a67ec41b076533ee2ff86be99ef102c20391a5232e167c1ed83b299eb10243ef4cf380660f2c6744cf1879e0194677c6ed0f6210e2676c047011933a6655806499cf02dc2254ce580264bda671c1a70685337602392f699a70c542f182669977069c65d4cd181d2049a36bc1a300be1b5a666c1b300fa3316999872c99870ba41718640997f109c0e24cbb8516487265bc427076d32d61b98caf884e48ba418c6e90e1220c40324cab8dce4ccc03e4ca9853a0c2221dc7b1087532960278cf09943106c9174c9f85664a343c28352993714ec0d94c9787b648ba649c59f0389324691686d49917106c2254c878c161a9212dc25d04b61a92630c5b903dd317635e8604975b0dcc9174b9986e60e6a5b0c02d07392d1e32186a4961b1f7c9714b0588d204224ddc9bb06852aae0848a8f801e1b52545c3730389292600f81ec9447012497b49cd8db61d5a4ddc28b0d7d098e20d81c484bf098c350825e920f160c1cf48db8776112a41dc7c50e5120e6024883781a24bda41ac0d1011920ce0238090906312d408443798d221e2c1aa437786f20ddc320482f80920974046482d8ec61d5a179c7990fba14f2175c2eb0c660bca072c06901c920a634092a4904f09f49ab400b881a002a313c06d0c4d207e06493ca902f10249dc481580ba4d42409c681240920468fa91f28d570624355480f880e4e5a406c68726b9202e34393709013000c9084807809a07b2401c68124051ffe34092768ff3017c915406580ae01922ebc6830bad175634185d48ba71a0c2e944f58d0a13d2278c68509e113b634284ec828b01ac0a2407f80d201fa114c06d0451051e0358146829701ac0a543af80ba0eba03dc06900f50fd603783f4840f016c103412180b204821f9c06f07e501f6034807c87f301bc1fc46af8d021aba184c687061113ce34284f289df1a14277430f8d0e0c3a186c68706190c2e343830a8d631a0435846b58d021ad23f9c81f0fe51f0e40f87c28ecf207c3b347e7903e1f9a3cbc82f0f2d1d2e417874a8e4320bc39046d1902e1b42384c8170e111f7e41392c48d93209c36447a1904e200a3c6c8270f411e2e3c6878a8eef1e343bb47618f1a1d823a7c78d0e9d1d063c687408e4f1e34393419b8fbe066a3eec7df0fb91f363ef87cc8f8b1f7c3e247bb8fbe1eea3cfc7df0f3d1c963ef87248feb20343ff47ef901a1fd23cec80d0f391fa640687e88db720ec36d47d590761fe23e9c83b0fdd1e063c0880a8f631e043d847938f021e4a3e8c7d510111e8e40387d28e63201c39846cd90521b323c7c8290f1d1a4641b86908f3320d43484797905a1a423bfc8330d211df641886908c47205431147299026188a36dc80f0c4514163e8850483371ca40cd40118db6004236ac6d500211b4636880108d9b1b3400846c98d920042196c305032209dc196477b850608e23b5c0df00b24bd23acc50b24d91d3620d8cd08a371a1428d47438d024df239fc6890ed51cee03a923c812301c4048420b80c2082a1ffc07707fd084e0308212841f0184107420d80c20832108c061042108e603a8238846701d4119423580ea08d2118c075046108de03a82368d8f1a2436346c58d121b12360c6890d811afe34486be8d871a24361448b8c8e122a1d9c0630765049e02f8126811301c4044408f80e2023a2c2c6450b0912463238490891b191c24644898c8e1222247c647091d19f6321867c829f01cc0a7414d80e605320a9c07302a50ed603183b4876f018c1db473986f6488a38bc06123f11c560018cc48e27000c6614711800632fa386c00319751c2e0018cb48e03000c65746ff8006327a37ec00319351bee0018c968df3000c64846df8006322a36ec003190d1b5e145936e8d9f093c365c75d09c720343a6417b862209820bcc17b0d4605e21dcc745102e1c440c8805b05861cfa15ec7a9086d071603183b881cf4c243bd409b8faa1dfa045c8270e29019e0018cab000632dc0e288e5057a1a5c1af80e700de4b040018ca5267e324464b8059032a) (ReplayFast.packedGroup 6 0xf2c2dc839f2319505e02f8130a81b5034776541380c6504ca0ac3c507963fa2a09c063282339cc1de8e70a81f0f141e5918ca7ef0b0c45b53f58bca48ca9f4c1f327ab1794352528380c63c741e291e4a3534a0c6de93d523520bec03180610026007c9f493f5078a44b42dc821703e643ca9fac0610026007c76885b903e63afc2d993f6a7d316e40308013003e07cc9fa90c50b7e079448c53d5a5060184009801f1e3a44d410b93c321f94a0e94185bf27a9327e14d8c9ea7ab4fa46de80630042004c2dc93d507860f3c1e4839d1e0550362dc839ea817127480742c586ce0b129f4c5bf27d1502603180611d9a501e860821b220d4fa66de910900c6018448b853b211e018402f849d20054426031806107860f3c7664dbda7d20bec6de94070162027c2df844b00c6018402f901b093a44aa861c0611d9e430c10d9108a80f4fd42d984b9115d4fde0f288b3040226026decdbd27ed501610a82171dcd500e98a82b2a7ef0184009801f0b7207cc9fb94019da243149fec21b22154fde009801f0b7207cc9fe821727ed4ff675f821927f94ffe0318f1f0b1a3c4a9fbc0611da2004c00f93f6a7fb004c00f85b903e643629fdc05f1cfe085474153f79dce08549e18ebea7eb16fc9eac89f0b664f529f9c78f071d22be457820112e54fc6031805f1e3a3a4424e8f14a7d70c9488f53e99b7a46a49f2c05f00c646ac8ce849d206146a605880ad0cfa197c2954dbd8cf636f405880ad00c214ac88c8dbd27ca02b4058852b0cf6018c8d48609233a16348d753e58cf636f405880ad09b213442958021002616cc2dc891b12ae26041cf838d23254f8e19287ff27c30d4c9efc78b10894f2695293c90fbd4f76352850b07354f6e9819384a7af086410b90d0a7ab080448d4dbd89621364268867b1b794f2619082ca9b7b4f2432f85b30b724f1c0108013073e4f3c6de891b12ae26041c68eed042e43726dec3a91b794f3e0318eef042e437a9e6c3a9071a46329e5c21922b936f6030805f1226245c48d89190cb2113c27f82010ab2227c17888c705321a1c5738dbca793018476385b9220a4f1c10d90bea78f004c00f81f2a78b196441d9286a78716e40f953c18162027c2255273831e064493953bf8a1612229dec42907654eee2d392b0a7730a1c9ed4c5d814a028c62e53b581b2057c0a353b38cce1b029d8c27301824c8a9d7c1d104151e9e1fa85f30fa21e9a0a5c4e902954eb602c819727214eae1c18640a74b027c04e8375009e00ba3a3c0f5024d0a4e02e858d00de173c0df829304521d1c3c085f285270a4c864d0c90be54e8e1cb804d0b094e866cc8674a7330c540bf8d2f01d64aa29cbc7d50ead4e5640d87e50ae505963e38164a71f17ec33286bea70f11641ce537fa62a0ad29bec38d2617156c2b946138c26185498553798a1215429b9c66706721b0a70dc4ff1c3533b6350869f02fe33b40be44ed89f2144c27646a9802e1aa29b8c5df03c60a44128536f864a0d529b5c04b012146568ca8ef70782467a9b4cec7221e0f048885367a202444c2e7911aa6c71df492782b2a6c3134433e520f8cb6157c907473f8cca1cfa9afc2af0c8147e68fc853ea6bb135c33e535799221aaa9aac7290f7611b29a9c5250d893ece2f383190d813e967d98fa502b63cc29a6c81b251a4e12468c8d126994d4615a934f8ec22094337534da5fa21fa9a5c5e70d814d1627e8930a66f01c400a8075004a07cc13353318aea4c563f4875ca5fb0c44962c07100ea4bf2762c29b0569234676288d0a1ff0c4c96250c98fa24e4285ecfaf02b63ca2762d315004a08ec00a81ed1d8a02a4012820b00ea42f499890c89d8b02a4012820b00ea4cdc762821b21fd4cde03a932ea66308647594f439e863d341618f54a65f085c10a8ed4a657489c9bd532590364c5e946937aa62b08944a253138ab615d2988c5dd12894c36228846ea61711bc15a93038ec21ef2980c015004a07b22cbc5970c814bf62f18264a5eb1dfc3f48572a5d31fd42ea52e5802a00940f94d879b0e1752971c6870f2d4b8634392b4a5ab194496a52dba6b21d9296ac2cd0cde4b3e3708824a5970a7493152c98a2613ba962c07100e614240bf4f5d82c205647ae4daf9b5e1df26efcddf08d93dc60af8f709fc33f84838815f1f214b0e14081cf04194afe4458120a57b184430e84aa84974a343cb824b05714aae34085dd0bd24aaa95ac5dd044a20ac9a3830883af07540eb8640a56701b41369390a563071c10652a7906a0c5497b52a580b606f436452a180de103c3ef52778182032c7275265818e032486b523d833e0532915c6530d61488e21483b6a43b4ad440c4aefa41219c249cc90f071a24e2168caef09dd0b26164861505a14856019807ca42313a41f9520d847e34d2902c18f01be0512901c0e1086947e63ee8798960b010c58251f38b9e17d28f5c075050602e28edc5e3011903de07b92a8a34b1b34373516f80a2391e2c181f29c7b01440174e3b833a03c40934e038842380a71ac19f05060d0a718d24f0f0d38be18c835c9c5b08048864e2b8ab215d2713c44f096611ba70dc44f1c3538862ac932e9c3b1f744214e1b89661d0c23787b7107d3846284854e9c1f141c3524e078a0e1222702c0eb0299380e1bd83b29c031f9c3fe4dfd8bc21a926f9c6430747))))) (q (q (q (ReplayFast.packedGroup 6 0x397c1dd85472636018c9a68e5328be3fec72d83bf1cb1394e030801f28ae3fec729944f1cae0854728534d9cbe018c030805f269a3b349fdc49d1d014d3672f8063003e4d349fd944f1d76518e10a8ee2a7f7007ca27849d27f54d36031934d1dc251861df8ee2a69b018c02f934d1e061274744534d80f249dc031805f003e0efc01f8e8b1d5206249a68cc5047609144038ebaa69b02b4031801d0026055c0ad81191d36053c7034e5f8162151c98d80ad00c6017c7898cbd1d1e3abc0c48ffb1cbe01a405f86091e3e1054685934c9ff7027c0098ffaa8bf018c65e8cb1077e32b298dc0b1015a4c6aa2dd33b1d89515e01080130c8e19141cf54418776018c78e8f15077e3c2c2a793fd8042004c243839aa31f1aec238918f27fa15240978ef4a7fb11c435d918f28824ff409784cb077a3bb49e3c3bb278d0af63ef82bca64f4c9c00653fd88e2463c9fe49399272249aa20d18f28ae11c295ed2bd0b1d464e27d930ca31f1aec238918f07820f2c1c3806323261524a20519380c604bca1b518f8d7611c41dd80632326152409784cb278e503c8c7544ba69e4e12857d0ad078a42baa20c12f2339464e1dd84cb278e04bc8c953c78042004c1cd46bb9fbe510435d83a912e51aee23894410d76512c030945b1d8e16b476f8215278e3adaa2dc6bb025e11c2a25c3bb0042004ca25848528a316b41cf544b878201840979433a866443a35dd44108e21aec1e3945128bd1aeea208fdf054a25e405880ad00be516c78e8e8f28960ea44b9852b09521aec337897580c6018440d87e512ea17ec2d5544b877602c404f8f09077a512aa2fc3c100c234ae89282191a555106a2f84712882018c030812f27964442a2fc4712882515e031812f1ddd5106031944128b63c4aa20d457077602c404f806328b647341e59440a8af3f7c152897928ae11c2a28c061003e5142a2ec6150569516e7ef9459854a12f44bc5457897a0eec058809f08960084009839b090a4424031801f1e265156a27821728a944260318061225a44248955455a1e60f3c8784fc3873a160c10b8fc29ff74a9c643447188e2018c73980611f9a3f1610c8fd688e311c41dd8ffb27820f041e28fc49ff70eec23883c1078e0f140308ffb28aa3f3c7f58ff90996241ca1d545580be514e2a481329ff73fec7f7944d8042004ca1ec4cb073507060e181c10db5504e33786db103139e673b83c31ce911c673c943d00be04cc2a48e752826132c1dd802100260e7c1de84d7096239841d485ad131a255c25184a91b6e11c2a1ed40d1cf125d61c385570af625bc4ba85db0ae53f7e1dd80b1013e14bc4618fdf287a112c73a543d8a5e50f2a25c44b1e31511e2ad85db0ae950f61dd80b1013e3f7c225943c8f3f1e7c411544590da06b4484543d918650f425c8f18a87b230c9fec12f1de13f7ea1e93fd025e3f7a9fed445078e511c33a881b251a4ff40ed82b8a7fb01849fe5447a88a0f1c1e0943d11860a94030801f28962634a23944d28a34ff4a27c5831a8151368e9860923b1512e030801f0b5a35049fed44b042e4ff2a25d0c52893086486c5447878e0eec058809f00c216342259132a88b12e40318061225a510e10c9176a883112c8f0543fa51a0ae2a1ec8c3077602c404f8063287a112c7f8543d91860eec1e093c11f8b3faca1e943f278e3f12a1fc061042e3f3aa1ec0611f9e160ca1dc2171f8950e60c490449fbf230c1dd80b1013e50e42258fdea873017c09c83bb054a136c24280630776230c9e09437a33250d61e0918ea86708648ad49078042004c483543180be508aa0fc583278d339604f8ce49187230ca0f940d00c2018ca17d12f285b08648bc542b829a3d667ac904f02be3db27acc16102b23d62a12c21721e537f63228dfca843192c357541f918650660318f15281b02c40568524a7ff0c7c94853f788ee136a461c3bd078a02c405688c30a4a3c2a774c0b100424f62461c3bb054a230c26d8ee8a50704640984ee98042004c1dd88c3073e160c1e283c31d7e018476882151dcd230e1e18ee9016202b4461852525054d360308ed100aa3c7c9ff827d1b011aee0308ed100be3a3c33386b70cca1aec9ff93f71dfd3ba605880ad0d1214a438948c3877615fc24083c50c8e10bc35288c3062a3ba28d2c81d10353ba61dd857f016202b4009801f03da1834774852b0bf60ea449f4ee980c23b4c76082151dd1230e2428481234a230c42d51a983ca4dea461c0ad013e121425882a5003a004c0a688c31ccb4bdc72748c39cca06b448488c3269a19d28d2c6470d4a02b404f801d00260c441898089029a216c731ce4f1cca39240ad8e629c9f4694727815f1d2546960b081591c9936f60f385df0af1245e24294168aff0084009857f07390a966de91a90cf60a9426883bb00c60084009891728323bba48bc3bb0042004c1e283bd28191ca6a078eee854b46a4a1594210b7e19742688913089e245c33d9425108e36f4031806100be015401080130b6616e4a0f8919073e08042ac91111d8e405c6ce910f0756032408e872900720a948d28064a85716fc02f91a90cf619dc03082f10532245c2688913284a1d7c02f9423056950a63da87d9284f13fc29f542589fe017c3dd8e27284703f4098542189b2227aa0fc4d9123550762279286a8370c441b15419878a) (ReplayFast.packedGroup 6 0xe9c999884b0d9a3b740de8ebd03fe4a1435d43a7874e485a39dc1fb1f9e236c238826f1cba032c0c4800301ae027c00983bd115e1cec1a783511df238d40d9815702c24bdc35d473b84de032c0c48055003e06e439787331faa4c2436c806d1a3a0a5c76c8ef904761cea71ac18900aa1cbc7ea930900da01ac3558ed91d320aec71a4fd58e560e9c3ef48db80c2236c7654cb38162027c010801319653f3e7e781fb0782394c1dd80b1013e3f5410c844b0042004c2a484cb073612948b84fd59f9e07ec1e08e5307764f042658e530a9207ec03093c7094a449a7e7c1fb078a0f040308fcf2246507c8614fcf878a08647e783c1078a507c7ea4fe98f6a11b27eac21922d93f3e10b90d69f8b11743204f5f82c205647af4fc3842a0d5a729c00301fa129a672c6310c7e0bd2659d43d089524fe8d791a30b9e452a483c24500f51c260cb812083f7018c38481fb213120c604f8013011907ee0fd870900c6018410c908e8e1307ec031806100be20c465987090312406410c90228e1307ec03180611ca607ec00180c5006a0eec031806100be0f2c45781b30e5e1c2449f8ce504324064483912099cb018c02f916b2046241e48380d708be0422457c52f115d32ce0ab800302c2018c04f8061002632cc97b8f789967000c0ab81fb02c2018c6728cb29f130c7c7ef4db389561f146d94e85a862000a729d42522553336056801d02e20532418c8310312017c031818d207e000c07e9453234d20c61dd80b1013e20c4225496f889e4f1249fce5300c63a12418c1fb000625bc3978ccd127e031401a80630e16018402f8f892032369406b88311f8644b27c4c0630e1603f402f82171f1204cc7e1c54b1ff53e260318013003e34dc6c24ccd83f6000c06280350e5a4ccc0318ccd1a7208ec5248e531d0b397ca044a4980262922666c06300c23de4659c2191f1125be29781fb000603140568063003a06cc0ab942b127f055c67248af8a72230a0ffc16103fd212e03681bf0d9907fe05f807c83f7018c1dd81ff10963c440fd8f1307923c0c4578554924f00ec0af81088e331c2438c48af8042004c283839a83f7000c0ff84cb00c607ec754484982c233320fdc06300be3a2c06b80611d9a0eec02a802100260e6c7818043127216b4424893f124e07ec1c4820126ad212e0ff852f00c6017c7458cb10e16000c07e83bb0042004c7548189094e152c265839b1ff63c0c72d804302c202fc66644a780be04ca0ffc3bb0162027c22581fe871718ec24741ff80c63bbc02f8e8b1d0a3c4c33d80631e22000c02f8e8b1d0a3aa4a0c85390812128425380cd0312035c0308ecd196625e475380430cde20640e0884b00aa0e2c4b785ad12e622bc15d81ff261d0e2e1c584370f620042753c66f0f3e0f4a742c49b0972516272ec0631cb33a9c75683bd1d51236e1de8ece8d7739741de8e5888e33b841de8ee48007000c23886bb00c63bbc02f84a51d091aee00186bb00c6236c0978e729d1b017c7448e77877a3a3249cc3bb1271236e00186bb11b611c2730c05f094a1be248bc05f0df2323474483bd1d1a152c64348db80be12940978e6080071aec03180611f86000c888812f1f99000e7e180030d76018c48b8e7711b6152c7e28fdd1be21a947e7801d0026132c08c4fcf8026007c18a81ed279d3f16031812f1f89236e0588e77013e236a73bcfcf07963f0c35d8063233204bc7f849179f9e0f2c7e189171cee018c3058ff0922f3f3c1e5891700c6182ca1b407f848a01fa7e7cfc3122e1aec031918d025e3fa27e5c8210ce93f0e35d891707823f0c09783c1122e0184a194fc380c23f2c10c8fd4922f1aec1dd802100260e6c242839d122e11c4058809f00be160c265844b1f8612947304fc380c20f14a1d8fce9cf3017c0c681971cf9245e48b80631ce601847e683bb0042004c7e14917922e39de09786ba9ce302b400e92a8922f0eec0108013122e0e6a695c7610571245e48b86bba2fa0eec010801d00261aec2848507073639c408c8d2a9ce30074009811900c639c473983cd1fd139c61e383bf1ce11aee8d386ba9a57018c73b8ff307823fb235dc47100c6007c73c8d2b0d7644248c791e1079651548e6518f80c6017c1e7849b207934ae24b8061003e34ac1e083c523a644cca27821721f545f6238918f22fa1aec69584970d7545f6031917d22124d341e79425843245d29a6c063288644228bec061078e0f14899821922f94c6e338928f0569463e8c791a787764f028c7c4711ff3143c2a74e7980c639e47fc8ff3079e3fc27fcc3c7078a3fe273cc0631cf239ca885c3c5234d3a3e1e791989a57017c2528e8e8d77018c02f8f1309363a2a238d18f0d764c6c1e383c100c234ac238918f0d764c6c1e38061003e4d34885944f042e43629a6c471231e1aec98d83c700c2007c9a6944f043643129a6c2190d754c6e35d918f00c64c6c030912d269a0864696534da31e018c98d84710d760184896801f289e509298dc6bb079a11c48c7801f26364d34031806127fb0864890534da89e394a98dc06300c2007c6969107289e397e10b90d49ca70864a0446bba31e1aec23883bb00c6394c98d8f131e220f2472f8f02a6370eec98d8f19077a397c784531b87760f0c1df8e5f1e0d3f7e90e93189cbf4ff42aa4e538d7611c48c794411fbe)) (q (ReplayFast.packedGroup 6 0x157c2f485d2a94b30442ef8a62a947177452f48db81fa184a1c1c38306ea236aa50c5850b760e6aa4fc4c1293b0414309549b8006227aa4cc50117d90de60d68378a2e3176c5bd46138c2645c2a4bc21506a552562ed8c04a927176c60954918bb62792a47c64d0ce15236082861328e5522e9ec93c788324f1aa44c1e51c55521e082945aa90b10649ec54838cce1b0a893d12708e550a628a94291a7947e628a91f8a903176c3cb547f88a25172a3ec2ff026151ee341855b0bb648a69148574a8f30a6c8d254778c121afaa3ad385056a0a6c54c5473a4ae19ba923c53f248e19ba3fec7fd0fce4c2aa38c003124551be001891e91e7000c479546d80062472187c13f061d40863279020a8d700a40158239016e4f62a27c0b3016a513aa34c283033e0d22a33c0fd0569519614d82b68baf176c2eb545f8cae0c94358545d8d06157c3268ae72879074e0e98ca8a5971a1c9655459863e4c6492a8ca8a8af496c6a94a1f943e4e12a2ac285289d514e33285aaa89f3f3c11c52a7a54e20faa26d2670d6145c6337881b251a1ed48b85443a60611baa20d1a50ce949de3409276a87b206c338493b8c9624ec3fe543b863249baa1bc7970efa206c927945d0ce150ce0d68168a85719ec752541f8eae0aca92bd43f103513b622884ed0c96495aa0cc46d09560ef429e49ff820a27faa06c5131fbd501e1ab939b0ce137062278dc0a79f006c0f95257a4ae19c29e3c4250c194f0673c8138a773007c0578238a41f1a0c14d920ea7630c3c0e9937aa43b487433753998752163a9cac1c90b094df61c69242a6cb02bc017534d896219f26e0c1051b814d266db846c9b83193c6e04fe58f7a1d847624d999b3219ca7f1c1eb0b093f667ec8fe50d5a3f8a953d393263149de3cb881b2631476e17b82eaa35f0c7c40651a7897e13045f251a3820a11d498182b89227000c489518f8cbe1b0a8bed39f0d6135966b285350a7635a28b8c46f224f188415a51098d02192c6b15053a69219d26b2cd650a7238fa810c4bb1ac51e9e20887a6852709b4149501b8a124e62662c0bf1989268e06489a2895302fc254501380d24ec2729c0c50365002e064800a924f193c729407f81b2249a01ec03d00fd212e02d884a8297064c0a550058bb64df27fdc0d123b53fce061807c9a7300ec69c4dd188a637426ddc4f91b7533ce0618cf28c4f09dc3134817819a205a40ac2791029245e0d089169ebf06840a641ff807607fa713c1a32771351e06392769a7f0c943ff4d3d89fe389a699c0d1254d1aae02c86aa9a6301ac0378d3f247634f40368d3311ca34c46c88d470c6a18b47af4fed82a600ac96e80b527b2067c0334e61815a018c38580b10d1239842968712949306845244fe98342053a118c28104613f56035806d061d3f3e01693d89ee310ac14280b89ebf16342d589409e8f109c6a24d6b8226123a49dd3930ce121f60e3820a8e93178449d85e30bb201a4036887d03ce250c12787491ad53ba619c93b29dbb078c2ef8e2a9d3300a400b81f29d1b071c1074e858c7e0bc2445c88b00c939e6668813a9cbf034404745298856069c35e85289cbb013408c4e4d89f63932729c4b7089e12ba726c50313c1392e7af8f7120a53916283848a9c6b19643278655190532ce0828e1a949303e495449a3879e17aa4bac583039207c2424c64b109125ce2cf93bc92a3501c10c8e5e922f108c294490783c207944d143a38a120e8a35dc6bb170a12dc5cf46bb896612ec5c6457f86260d72238c06b01be063c6ff41fb8c9a15649ca8670837b12dc25d89508007394c00181bd03f611c40de805f000607ec8d389731d06017c0308e8107760084009839d0b06085473f447180be01841e291a712e6406ca0f82172025000e0de81fb00060eec4ba8471078215fc35d854b00be1be464346bb80be515c68c457f8a92018402f857f0d76063480f8219204d1aee02f80610d7515fe02f80610afe1aee8018219200915fe1e083bb0afe027c02f8013254e51347a3457f818a00d4297805f00c20584662823b149215fc10c821b201d15fe1e083bb00be5134810447192ea017c0de86f903f632342bf86cd08e21aec725805f037a25d40fd85491d2239e42098e7d000600ec05f816100be018474080551d0609bc90b9333120e01ec73f823b149115fe1dd86a10afe245a4bac3bb03f606f4a26897380be3a341e083c5207524e61de8f1a918713ec228846c915f13ec2288fe89093391435744a9807621220dece53037a0eec0108013287a12a242dd28b0ce912a60fd8e531f9e06f442d88af0952129446144a99ca606f47428fcf03f619ec25880b1015a25e41d484a5095219bc4b98eb10a5619944ba48af83f6394c7e781bd10b60eec0108013115e0ea44b985ad0739216e1dd8cb30776129478d944d281906f677481bc8d9b152c35241bd9f9e06f4001809f00261b349538e7110b5236e0f6858490b703f4727817910b51b367428e531f9e06f41dd80b1013e112c366854b0996321c322893919591cee323864309b51b3605780ad26ca019a35dc06b00d201b405780ad003a007c2388e4d1caa08cc18a814c88e3027c00992a6837b07ec7e784711cba000c39d81bc874f1dec1af41bd91b609bc06580af003e06f403682391db906f6783804306ce062446d80d700aa) (q (ReplayFast.packedGroup 6 0x2aa655485e9154d2c2658485e9160d2a7698c8fdf10320c7c1929201153a532454d53d1a7a22caaaefcb5f0bd22d6aaeec21b042a3b1aaedc3150bc209842f08645050a054411c80b5084a4f760168da900ce4f724bec97d0a2225aaae8c4530a324a1aae7c50b23fa00bc087848aaa975744ae7954aabb302e409d95d785fe48ae092813298e31ad49158c5f0a2631c2aeacb2f18420a74a2055d38c7e0bb28bec31f22fa0c32aa2c51916252da65b48b71171a12fc5cf4b69aa8a130c2608b68aba32fa462484bf18f1573e26184c117b1573618f8308984714646114edfa20a4f5c76f4b8f8a2a2e3aae5c2af06ed5726192831f153d571e3b3883eab8b0c7c46355c38a122d1aae0c0ed01de19020e9d37b063e074a54bc29d05362a5a550d4a9154156fe9929318a4cf499ca2f4b9d840249125c7cb69171e2e7428c83a9233956f602f80ad06920baaaddc08502fd56e605c808520355396338931929c956de18f8812ab6b142435252a7a54e5082ad9c1a32b63136c09955af862a021413254cba9962fdaad6c0130042018c1d083eaa07712dc25e8bc2a07312f45b34e89a0763a241e29038aa13079ca8455ab888214b2ad4c55b0ba51e9e13f87a6ab4f13ec5ff55a589aa4e2aad1c4410aa955deabb882aa71319549c486ae85a3195428c845305a21aba94ac4d72529568660084fb17e9567e1c68bbaab3b0e345d8559b89fe2fbaaccc761104a22eaacbc4c117e54b4606c92d0aa0b54142ba5389a71212b290ec64b24393f2e7e58574ab23079c14d9590a413176c9044d5b8976356aacac5df0bb62a22a09c78d0ddd3f2e3f48fca8ffb1ff4ac553138ca2504a1f9c41107e548263379209262553063df8818a3e355dc3ab47418fda1d048f84c35a98230d2ac9c65508a61464168926aab2319744e694a8aaff463cabf8524a58f01dc9634c2d89fe13e4616558f827a05f2ac6cd3f24cf499ca544a438bd2290aac5c55b0ba9561e0f295869b7b079c6de824f0e9e1fb2ac4c4bf071a230aac3d4a9262a4c4aac2c1e72807500c98955838d0a1a0c62b5581850a497a974c77f0ab64ba2abfd25f0856463aabec4230a49529699882b29af3143c6bc918ea947528ca52557b86fe07126adc64f1ab555e605a844aaa3b02dc14293529277547449d5577a4b213baabac6850d062ffaab9c3a921bd55c6014802d08b955be14893e2aadb0294295556b8f2e20f435755698d021a0c64255678536498aab2c4b31815558eaab9108a5931f249644d8b8c9e362aa68c50f0d85530ea6194d0aac32b14aafc5dd143155765f985dd14b1556e00c802d073555663428683189d22be4579556aa2b1a0ca8a4d6d9ada1d84159861b0c2a358aaabcbff0bba296a964c4512591555660485dd14b9554e2898a3caaa3186c159490f8006243a367c6cf05654d2631086152691553e342868318515536328864d15a1552e61a84c5178d552614d865105955516aa28b84aa8f0a441a95545898a2d9a5ebcbd718f231d463883a90bd2479aaa1c66705fd2efe5df84b30976550a5dfcbbf096e55125dfcc33097a2efaaa2c4b517ad46b68d591ad205e466c88b9163229246840cb8292aa8712e45e255418c9619443268af4aa7f4d04a9ec423084a522a853d0a7238a14ec85550a78a6e14d4853553ba152470c29c91c6830301cc0388180aa73447410b8efeaa6f1a143418c62aa6b1a143418adc9adb20946b6553389f22af2a98c0b70a4954be0848707036554b660f85dd14cd4c1602c9304aa5730742ee8a64aa53142c08984cf0921549e0898182aa4b12c42485467889a1884a33552385320acaa90c5e1168d547e0f082b2aa3b4c6493b88192402137626e94c8a7c3517c19293e0aa3703f49a855198a2a12ec4245467a8ce123aa8bd22503d95456340868518c9544e0f094a8aa2319446b154c78d0a531aa87c78506ad53f60d694fd02d150a62599428aa1b091415c550b8c9a358aa84d3192a0f482c40d861f1039541630a9402a3ab47548f183c11e35540e92b8674aa0313e45ff54ff82261242a7ec7230e4e493c348861b056953ee27c8bfaa9f30c943a154f7980213e460554f595be2e5c1928c669ad7142c6b554f396f213e45bb5407835a501aa78d2090cdd53be027839c927724eca5354ed81fa3b121c1c5e1070553ae5cf8501139553a60f08a7ca9cf192ca72c64d1835293e25e8a4ea9c727aca70c5011815537e267848aa9bb301428089e4a9b72de428089bea9b306b49b754d1a9a22faaa6bc5db17dd4e569ca8232a9ab17849e354d38bc61832945d28b0ce1327e1928c9e95df176c577930aa9a313e45f654cf89f62fea9cac565272953163b094c4a99b12fc1c6846c8fcf1f9c3c354cb89f6300aa64c5e90ca61abaa63c4511bbd504e14d9412a98b185415953c7a78e4d02a61c4fb09fe2fe2a60c4fb09fe314aa5fc4431a3d52f628a86aea9770ea425e94baa88712d42279442a97719bc41087ef0b1d52e62ac864d241552de14d865b0db54e662af85e9273150663ee87c50f761954227851528313f967f28d3ca96b079ca3cd4790ce5469614d91a50cdd522e32f86be87070e0ca4554b38c9a279aa58c42f295f179c30654ad80920242a55c1e729530a6c15953ab87024eaa695cd2b0d21528e2ed94a2870700b400d8382a94f) (ReplayFast.packedGroup 6 0x7de3568319057607dc09690cb1fb241cc13b911c9487204c0f08a4283ef0c6435682f503ee16445be4b5b96b60d1417f820f1aae29b25add319104a1e2c0388b5b0262049405c8d5706a63b7c10d82871dd5355e356831f232a55125adc2bb263220943c5812d16b60d4c1aa818d019606cc39793090436355c10a82d71d9a12947404d579cde1aac7434b5ba63220843f7864b06321ab418f82f503ee16445944b0996121ab4876905921f23b0c87b90cf09d20f041828b1296134c6440d928d10264dec9e84a6d9dd6085c886496f85da1b3e09682f48c5b1ad428481d30b5a1784322804903da00a40e5862d009207b4014845d0d9d18b628495b50bde1c4431682fe8d9f012441a81ed03b601e434b92250aa21924287896f14da2c243378c8516c6371c2ee829d0d9d2c2640d8819251a1efc9bd8b5d1676507458f496f8d022d6c5848b7117562c2c5d38b8d053a157c4b74b5ba29a355c5ad91ad0d5d2d6e41e883f251a1f0c9bd8b5b283a2c728a6d4af109144de143820ca23b0c1496850e785161812854d181226e086478f4e31abb657da6e3d5f51519355eb028a6a98e34c64412878b10364a34409954726f628c251fc6571b8d1ad635a804903a616b42f08a37906a57ec04646b583a616b46ab86b50e6f2da4b06873703c228da39bc1e12aa628fa35ad4c30bc208bc2d681d30b0a15946ab8c710c1a034422595eb016e02d41a4820d177e1ad471884db0e6d38c635684db21cd31c62f38bbf0d6b5454718952b1056480435a8c71063e2d3a718d5e5261a200a6abc1d3186b552c61a8c23aa2a54b48298c2097af0c7c1aa4815aa8e38c49bd4737a176471c1a8917e8c433b948b683c122e9074e11785ad0bc2191411d831503a6188428495b50c6a16141ff8255253e089c033800d0c1a0d1c38a83451aae09b467e85cf05761bfc38581bf102a1cdc11446218c4215f43108565062a17841308085062a08e414295e28c432efc2f0822f0b0a07a40e985ad0c8a44741da825503b60ffc310845d17ae453418a90a9240d188626d871107fe1904310914d17ad188633594c32baa583426d83150cea579440d8c230f6a5104310846f261a03f440985e7215257bc8b450a9810a05cc854511d8bc208bc2c281db03a616b41da911c826f0bfc09b511d85322f5a416c453089e30aa0e9c315045e16b42f086450ac616148d781d32b6a17bc31b850900560bfc316855508824c741db83848c5b18b46ba812d25ae4aa417a80b32561074e5df81d28b8f52a44168dc683a717842b1822f0b0a09540ed802b062a16b42e3911d03a6453431094c30cea206c3da95d52c1a57941db8c23016a11bc95480fd02f9447632285e1045e16b42b1858503b6095488e51ada4d60c7caef511d8b8e00ac016831517ae44741c0929f229a45a629184db0c42530c33a95d5103658343da95e5184611bc98680fd1026105c0be92a901660674aeb820d235944760168385268202dc05a8403083208341a4914d29865754b0695e509b6308c9a4930d1026470c77f9169223a46ec067858d0589171e0428173278e171c0168bd72152453614e8b2ca153136caea960d2bca4c3440985e7082e183422580b7016a08341a491bb22d2447483b91c1229a42a40c38292a61b0c7c28a8b2497af136caea960d28820acc3ab92012c1e179caef8bd724c70c7c3a151af8bc2158c11785ad0c8a4f1c8d74b098cea212440d928d26f62c228d7c3150c7256d431f8085070a171e9118c8b0c19074ea6195152baa5834b0891af027a05f407e94412bbe4dec0e992630ebe171c3dd8c45261a318a8d7d441235e577ab08d4412c1f2cb49bd831f0eae4804638560d9702582e98c881b251a4dec57f5609863e2cb2b03c2e9026108be2d6822eac0b2e3459c8c45044a074a9ebc6692b7a19025a7c515169d44e601a8064a197432c89c821b1dad49ee0f093b09553551c93d830c953b2a745544edf9dbe3adc9eb90beac070784aea421d83c20872955c4bf234e4aac5f1560183c24dea61acc2d186957fe04695fd814602841a455fbaa721832afcd16321c608f48a455f7a632206c946951eabeb32141128b62abe7136c09d55ed89961552543ca8710915506aa08d62ab7b0aacaf6550b80c202bcade529fa53e1a92117c22f2a161784af9860caa17012c41a4f8994aa29ec25f8a6a950f290c7c48a3094fb069409c4a31946217a45194a37946e29f452195e5151217a45424a439486291253ec84914c928de51b8a7d151a2a1ca968687185a542aaf9c22f009657c6a9c808cabdf048c09955398146029430250e7aa72439aaeec29d28b929b65468a6d14ae2a1c337844f29824a1a76fd5dd1dbd08be2c1822eabdb0ab401755eb883a112aaf4c28904194a7e94f80668d6b1abc35a865316b60c7c5d355e7a6f62cb2117c22f06ea0ffa8b2d1191dea08648b24c238a2a308aaf1c2610c1a339c11c422f862a17841178260a7bb43f489a82171e3908be02583150bc2191411780b7016a4f7411c55db853a2c229dcc31f24d64e7c186422fa772021402580712bc6142c089822f0916132c02580852bb61784af055e590923f7caecc31f27a108be08991fd08ee08bcaec55e38096576c04283150bc219141cd802d04720a0c03395b52bc3112c3064aa990923f7c554832b1611)))) (q (q (ReplayFast.packedGroup 6 0x206c9468b5126f6090ca2c4b51964207849a482b2946328c45a84297852e2e9eb018a66852f16b414b4b4b96962c925a6c5dd16552d2e27c8b22852f06dc14b87f31702290ea95868129ee2cb45b887970f090a5e0db8ba714860a5a543c23d1951290e6d588250f1657945b88a432aaa2d3459e893b1695290e2898b22852f2a1c14b831f1006290c2898a5c974f53cc51c9109171f17745bf4b8d9b56206c57f928d2c012a161118ca88fe728d45238a8515120c7c329855f0bd21ac441e883f108a4a343f9878b26f6525c2c84b71863e551a46dc5e111b528de09e80fd02f101de03b8a36945b28b489f8f8b04824362516ca2d047a09147c24a2d9ee608fc86646fd863e0c2a14bc297145908be1a38067045e1bf2550c4ff0a8528c6a74937a934f01340c1476f8ede05fa114c50b0a122efc1144737844a0c221d3d54b1462269a114c509036e142c27b85ad04510d760509578845330d439b8229063e2cb4af286ad074d06de0da8313036e14240bf818303ea0d7a0dbc313036a178432281b70a161a945b885e10a160d72088d2d3022208fc006484b807e3fca1aec64506261a9431a8aa1109616120dbc313036a178432281b706ba1a944258b71a5da0d7a5adc1c9046d212e189817f030624fc40343a79096269a1aec1b7036a0d7418985e104ca07a41d3435d977e0d723a9c1790e2304cc0ce92a88db3028c05b95e086bb13dc18981b50b5a1b641ae83190ea51b6627b82f70e221b64610471189ee1c42585c0291a912c2689a821922fd06de18981b50bc219140db86a50c6a1614550ce6102fe060c039893f01d607d40278067146f0dd401749a7aaaa49da425c8490a26555c93b43ff87fe158c1ba8584836f13dc2f081b5062609a42d6884b06ba0c64a8a87532a9628dc5188f89036e4aac6154753984608a61149515134e1d4c532484b977e212a51bd55524ee302a518c4c12aba49da425c1b510961784189826909ee308a425c2f71095269e7ef85132ac5236e00c802d2941212e2f081b5062609a427b85ad0e2308a427b87111096442409e955d11b605e2114c2291815212e38893192212206caae92c92aad1c463408a650e221d4e0db8b451542318a388cb2d06562b1a0e9c40f1a1d06d60e983130bc219140da850b0d4a1c44a6a80670dfa142c1898347045e1ccc49f926c8e23074c32285e1062606d428586a524da18dc285816b0b06123a0dbd52b14ca144c59688290c2a194c95a8c80836b074c18981b5036e14240bb85e10b5a1c44af94733874e0982388c35f0e661834068844b016e1c42399d0e705161c4605a86df85ee0d3236cd52d2a2a550214bca311456144c9534229aaaa44220dbc5e10b5a0c4c1a7807102ae191435286351cc217bc37e85851bce019c1a386fb267e08a40be81550252061c37c80df0e2214bc0db872d0e664bbc36c8147101208bc11d808504c20a5c65d92c3134d08be96993268453379c033923f25ad06d60e983130bc2055c3229285045e1424ada85830df617bc00685ad0dbe05ac0aa81870df614bc024834f05ee04bc0da8e8d0aaa1cb437f8609106a4c749968275037e1c5411d82270b9e08a2117c1d306261784322822f02ee1a942f78711825e2efc388422f8b5a074c189822f010a0d7c3a9941b05ee56cc1a64753816e0a2c22594d2845f178411746dfa50a0124189834f0bc2191435287010bde003436f8043146e07b411d94d5068e019c113826d0eb60da437f817d267e4b5c14b80d510961d4a51bc31302fa24fe016802925524b5c05a8759a7b2019a1c0c38127b108be0248a3683a7074c285822f0bc2044c24787590c7616123acc0490c8a1d640e9850b045e123c31b825b106a15441f8808c8eb3074c117893f16121d6431f8d6a9613142c2f086451bd616123acc1d30a1608bc0388049161207a43ac816b091e116c8fe80ad25512c2602481d3045e07b401481c70eb2142c0b592a9091e12440cf819d0c621b3c098475983a61d6449fc1d30a1608bc2d685e102ea0c5424784910c6218ec31f845908b624fc2c24a9d8a321454628493f80920ed4af88a9d2bfe24fa550c29d256924fe02481ed038e4a1429186cf02620bb409380b5030a4f6455094f5127e371c5f491431dae0f048a2493fab92146449f8baa954345648c5910d228246248c29187082e0a4a54ec0492bfe12c433a881b251a01240f681c703b60ed436782ed153a4dec5504a9d8a462a745c78d5718e11b3e36782fe912349a415946b59de6458c10c911683ef532ca8a8797103653920e9c1d30d6a14240fb84b10aaa20d47088047088212c4296862d834a04ca0fbc6b503a608bc2d685e10c8a18b42c286350ac61594ada817102ea07dc44844e7a6b22b9c273830a948729d42f48a7291233084a9694cb2a2a414a0fbc3b52a2a18bc31e855703ee2244a958e3514862e5c5b88b0b174e2e34228829d2789290ead09609105107de284852f02ae143c9bc854f088211243049335106a004c0fb462d83a601240f6802d0c5922467ef92a7150e4f4418f8e3083ef07dc5c09515148654acad08797107a1a443bb878b2c120d4c1aa818d019606cc3958b09082e577c1398fd50fbe07844484b099c6a1ac2521d5a12a561a443b095e683ef08dc325931910421fbc5848b5b148607dc17f820f1dbd) (q (ReplayFast.packedGroup 6 0x206c40c882304fe0c6427c84531ab61f243df87dd117234ec8fb84ad095614f4335889f0b0e0b0c0058ed2a0bf258433b4d958a163652817c66d0cd6161c1a786490cde3d0e22784ff1036206441187b524021efc3ee94191a7a49049489421095614f429f810506ce062c20a80cd03624be41d748b980c2017c8ed4865816202b429286771266258445986490cce19bc40d87c9013e004c45c83110626022443288a9112e21444b1c13f0a35219600186490cde208c3ee902f0a7e14f406680ad003a4aa440c87bf069e0a6ca3c93510082258c18c818b1e86219422984ad05861db27a1c06100be05640b08f42a05f13e4280886492c7192433286670cde20643b188230fba206c4b184f90a7a033482f48b98c921994333866f10461f7440c876310360d7c18c902f0a7a14fc066896320be1a143e493590c92225c22991f7053a32a457385d11171417e34287bf0ec61f249ac928d00aa0a6c16582cd0402238422991f70a364e149bd8ca9095607041b6840d008209d42384f2180c63c542c68f2092c722a49308962a05f13e4496476d80c23b4c82f806502b21db24b0c4bb126522ce4998677116625f4332851112c2258a7e6c1051d8925863248667097619bc40d84a1094a14440cb8fcd00064a343248631205e24544a68687053a4e142678ae701fa1564246839512c1432e285811329bd3f363da84bb1a7a22a4001834f00c60184a1882011f9a44b2071c0e301ae11ba817c51111ad406614e830a931317642c28988916724cc33b866d0c9222cc25d8515000644fc80c82f70cd6432c8d285b183ca16c44c450198cee24cc25d867510361ed44598003227e145402f902f1a1b133c647c93300be256ca118d3c91671994499851112c624cc33b84bb0c92406433788190ec622cc14d8201059d22ce32484bb0cce19bc40c87bf095e0ea440d928d113e46544598649191d22ce030805f1a1a1b6c2ac85bb1165323e02f858b0db6323c10b82b2a32b199c14e8896a03324cc288849f00c6017c03090190cce0804454518b85460b2a8c4c5e7109145d62c68848a063017c16190309f9b018c0308ecd025e3f34847916d820a041c8b4c0c503624b7c03246778cee251a236c44f09fe018c030805f226a41048f29143107a210c3da87dd283211b429e891f070e10bc1f551438c9249ac35782c30b1a22f4334898c8cef19dc8a1497d926614544be514d800644fa8a1c663015a0bf49e0514180c6018428a84a509362644100912ca27f1454491511d899e445a87cc49d218943b6285924ca19f14544cd50cd86260532865c515117d41ce27f84c1248d4166a2f95c7248940e603180612222129488c4ff38d0e0a7436d4fd9a51a1a1c14e86db0f2e13dca334f8b9d8e16347774f8985460c6c1654f738bb61f943fd8e2b1daf38c4761c1db27513a1e0ed821528110e2e1c5858492f306f44ac84b312f139c62d495e883a7143c0e94e6f8bb656a2718c5db2b1537ae3448dfc9bcf140ca4c4da18bb64c2a01ec0c1007934e605f8d389aaf198c17d935c9a9301649874cf7830e49ca640c40519ed31ce1e5803900c9092e63982498d160924125950e98e71e5c3be8785249e54341ab4c718a7a38749354c358cbe1afc145918e8c07199430186c0984704149c24ba786c61a843064b8d809e0e6a5b8d2ef24092db62658e4496d317fc6d04b518a3e33ea543c33d067602e2521c1ad0a0214fa51ec08504d128de025804f02f117562ea8b76946313ec49848db824a04e2457c4fb298d1dbe5b685e916dd1d4e05493648e234bbc37342f3862634ba0dbc81b115e55720dac45b2551042e0db8315036a1784322826504d20724388810b05e51c460da85e1036e0c54134826503921424179410bab6a34bc0bf876f02164b5c05a86dda682019a1d3c56511b50bce1328239014602dc14295e08487145417942298226132c2a781791492122a0dbc5ad036d07de18f944d26f506de0fb8c21036e1b740fbc24303ee06d41d384b10226391422d875283ef08a4a9681f6845306dc114824309620e9c3888a30849b08941264a3194720784b054815ab4e2fca3f9c4b720711c462a7850f1fbe576495345d589f62dd21d3c243074e308425d8c73146211ae326933a874f06dc12184b1045211aca7f83a688d706dc121846b074e0e5c1c98243036a1c4425880731ce2175401495ce8e23044c0bc45d5896205b4388446b836e090c11481b52a4e0e9e5b494c3074e290c3f942438b5a090a14bc4cb0a9d090e5d381b704861b72128c2252c024e5c2ea4243836e0a5c121845f0a5e06d40ab846b1b5620943c58b8d16e236ac412878b10364a343a5864b169a0a44aa385f106520784a3982b304a20a8405f803b2a5d1c1e383810888d736ac40d93591029090e0db81b504862d446d5881b26b220545c68dab104a1e2c40d9359251a11ac18f937b150e0d4a235c64b169a44240f0947308d62c8240aca27146e28e2121c1b704861b7640a87f282230d1c08886dc84870a5c0db81b504851bf614e86fc848714bc325866f104a1e2c40d874b147a2e34121868f052207842f8954704a251cc0c584a8947b192c337881b0f6a4d6451e8c23146f287c14e8a370df9308e51488c314552d4640a8a64947b28ec4618a3c902b2e04596831f03c22052121d1091b56) (ReplayFast.packedGroup 6 0x13fc32a884d09620dbc3a18c71107a20fc42287b50f861e2c1a9828f01c612ac2038d4886df242418f88e8823f242403085411da63f4415d803500ca040495f411d89fe0eb4426800300c6018402a834f05ee22f408f811d05863b4c8b68fd0823b047414d844f09fe32cc70d810706dd0eb6227865500c6018402f84ad27123a4480f903f0f8210542c680c50f6a0b14920436f823e45a478a8ed3023e195434082c303fa07e43a18c71107a03342038ae706de37fa0e0ceb11f7a425485b900d006a04040e043ab8e0a2562194c4ff0a7e1f643da94311a790c9e26c914c8383128c32a85150d0213fc29f87d90fae1ed490081c124821d0c1b38c911a39070e253800f03860c9c18e832901fa24cc030805f022621bc1d5899b0c9e4d4433a82990536209445f878b05ee0bd4a1d890a8757000c2df8922865324cc031805f0976266c152849b092e14dc8044327838603f4499895b1a7a1ef43b0938511dd070e05880ad0a5624cc03081c30a2a4fc4152897916110c7602f8138853f40c488c420581fa516a0e1c97d054a02c4056852b0386259c05880ad0a564f9422989330caa0a9434080fd0226081445e829b1d8a1d5c90092590db61abc8fb85cb1329081615280b1015a14ac49982f7288a081485d41c3a7e2195449980fd00c212ec89a821728e5066e0ab814c801f066c00784b100be19e409c419b9266003c25d800f038618c4499829f0336511214fc1c3001e12c402f81392a86081649980b1015a018c02f90cf0a56403424e90b684074f7c5eb419b896236544bc400f8386003c18e829f064e0a9431886491266066c332898d0cce51bc45e829b0652256422784ff07560eb4426862f00c2015423681ab035e11c43b287c10cd60814256811d040508161528667117a19247c488e884070a6c10282030b1637fc3119355008a378a238d28d0f6a52a492084710f2e19ae34388e888e30e1c0ed85d90ae216144c2446d889e509c3ec87db0fc24a343e1878b295212b41ab83550586086c74f4329854a24cc030805f099e3654a719445201614fc8498d670946344c3ec4327801e0c7415281c328de18c433b800f063a0a9414f8667117a0a6c0e1864900be256422784ab0f824a3423882b4853f070c007819b063a0a9442689330c9201544cd846d053e19ac4ac84db09fe113c1dd84ab0f8a1f0c42187db24d61abc29f853d064e0ca420581af25111c16267946e853f070c007831d08da0a94a3784cf063a0a9400781c3033602c4056852b053e1504334898d075a0aec030805f203e11b44cd884d126625643828319064e0ca4175812f212a3f440d781011a911c1670d911f01fa0b6c0984541933602bc0568061117a0d2c9f5429f816202b4295831d054a003c4cd81c3033624cc057866b12b20a7c45e834b064a15049f1429f889e13fc340884d0c92015415d8669131a0eac2c6858b0d5e4e2441e88430f6a2b9c3ee8d3d01c60a7c29f810726ad19ae0e1800f063a0a94a3784cf08db02c4056852b054a266c499819b0c62018c030805f08da479489a904112b2450c42187dd14863654436431d8cd6003c49990cf0cce070c332898d05fe0c7233bc93300c6133c6ca944521690c7645e80af015a018c030805f0cee40b488882c306860c7233bc06100be129410090168cd724cc28a865f0cc6198445f8003227e136428a899100c2017c8a0901c833724cc48482a50cbe1454485400f801e24cc288800f0cd6192433681c3033622a2335c66712f90c76031805f205612948c2400f9266070c05880ad001e199c29588f70c9219bc412878b00c219dc18e835322ca0b6c88f854184323c0218ec6670c9219bc41187dd1486150415d88190f7e25ac2298d5b095a063c3b5866b0e1e0c745b84677a43a0c7c466466b8cde208c3ee88190f7e206c3e484f908a6356c8fb853d095a01ac2029304801f003c332866b0cee22fc90e831f112d19de324866d0386066e02f829b08e24d42007c9330c9219bc41187dd0cd6290c40c87bf0ec6206c94680030cda017c33b889f1236211c14d94a926a203f4084819b0a82003c22f95b08a8320943c588230fba06bc2a08323819e0d5a0cdc1ab023e0c8c67b819a8213035c22b84ac801f0104001806300c201540848705001e1bac032876d09563b3422a92a48edb0eb41d593c88cef24cc324866b0c62070c33788230fba290c33b876d01fa19b402f947c8edb19bc40d87b51a7a4d4414d88a48cef017c2678d9510a204cc14d951a8cd724cc0e1864900be226c479829b0cd623f4267929326a119ae336866f10361ed402f8d3d08e303f4a3e41c3a0be02c405688650a5622cc49986770cda0d3c3248d3b1f3e136c1dd88b90cd640bc2c3866f03864874195834f0c923d0c46941c38cde208c3ee88190f7e206c3e487b500aa256c4b58c2d1a7a113c839868523ee146c29e8107262612b425580cd03120db4206813d0eda070c0fe8470917334ec32482f711720c6490e8db7191d40be45f902f11493e7e78e8061161134ee05880ad0a5618c404f806300c2017c02a8021003a004c69d83bb099e44d48208f1d23ca36549ec92f7029a47b47cf908100de0db42068033017a063c03286e50f2a4bfc3ef83af040a1daa69dc0b1015a14ac499866d0c92018402f9471000619bc424921d122a))) (q (ReplayFast.packedGroup 6 0x42f635585cf21771eac9f683f4a14f01441d04ff5809e0462678c0c919e13ef632286431fea3ef425b81e518d93fd632286430c8e12cc25d8ff4a13710a40e250958c860bfc6535081a67210d282fc6450c8e0e62826c0c9006e31cc6c1504984f247ca168c13f05a1410e17d82eaa083140c5f8503f8a125692473c6870d06239a725c67324aa47ea584ce4b16113ebe9a2885e9257217c281892a898f131c9c54fa18a123f8a498c93709f224c2669c07100ea334a518ca31125530de61b8d3e86f314041bc4f67a17a3e827b2cf652086057c7d74e5782be3d9a72ad28d295128767ac8a1c9ca3395481f8e51047a395a81fc23f04823ad276ac0a9014e23441a14eb382b606ca72ace551d66091476a5039805a00ac15750318bb6561a817c64f205540b65c28501138140aea788da0a0431a3c76b49f18a0213fc4f84fe38d121a9215ad50118110a862f283971fc503fe15080ff0569407e2808796a03b0f14711481d903a187c2bb500d818e01926eec0c9018e3772805c6430c8e2efa800d3f30dcd3fd60f28c3a9fdb194499d94a89a9708646a54a7983ca078453c4fd18c3e0aca7dec6450c8e0794617430380a20c0c0f94f438bbe3d0a7ddd2d90ae53ec61e683cf1c293eb613e826f1bd13ea60648c729867281c0828c329f4711242aa4f89873232b27b5c0ab0a493da624e849b1c493d5e0f295be843b4a6c10e4f53a75247ea683c647062a341a7a6c1e3288d3d0e0f387049e433af41e390f096c300645b0480d827e203276bc1e50e093b4e19586511d624b3c98c4eb18402462a73ec0571cf93a460638e909d5b1a5c3498261045d3a4606580cf1d5939f602c805d1d15386e0c781871cf937fe06480c52135378e02b80c704da0c026ecc64b0bbe54226dbc33906c1359e28994209a83193c288924a9a77132c2484d1d81ae0624a974d138d3e1a8c1324d0d809220d2674c1e5145d1d663ac837500cd32ce0278488932b49042279250932332cc4c889949997142c2474cb382c226525d4c16102b23d32583c6312ba52a9e5d48b0706562a9a142c2850471326e32d82011f11324620d83b6991f47ec18d938098f72a1c3614c37a7be4dba616c5030f2d2dc65b8815f02b23daa5b8cf5702c2413250eca1d1e6d266e4cd8f2a96133cf47d6815b1f752a2e7d3815b1f6928767db815b1f51266e7d1815b1f6126567b481591ea526460af9048931307940f08a1c806f00dc032407b806601ea4bed2251a8125ae189817e92cf06248b4495b8b3619024abc18b2001242e7f6815492130f5c66548fd86da10341d748f380660192477c507099604ec2a7813309160bdc45fc1a50e8d22e628395ec9137005c44d430b85460c2a45bc2e705ba0d82459c06d00d63d3a44dc02b0739222e016802b2b9521be0668c9a90cb429ca9d4851839e0a04105484d98d230dc2608c7a908f10841bd81c48bd70f0c2f547bd988e132c63b476d80b2016c167417b8bc605ea388cc3d099631ba387c28904211c1638286112a091c16a8386708d9f041428186128d5f14446ec46ab880a10d233bc64d0bd21aba335c33706c117363f788408b8f1d849bd45b18ab61fa43fa8ed70ae916ae188835e89df496c27745958cae171a2c5c4e920b915860b5814c8a83074410744a38b4e2a2a06cc03501b2056406281470e220192238c3d7196911b606c8187028d0eb61e68ce8875714dc0c68e5286df03c47af43298a9257aa193c0d108324bdc00d93d8853f134490c41c3840216520e0d385023f4c0c69e411d8bc648ca071c31929a1015600781c300aa038c25889330cea206c946811d023e2644001892311de16c49bd411f896219d440c9201000619b403180610a2a1d0c42483190bce047c1a7831f0d9e18f42d588e0823b047400781c300aa038c25880b1015a14ac499812f053e14548c481c0853f038c25889330cea206c3da928d000602bc056806100be22fc49182f7099e256c27f9241070e0d2447782f50d0e4dec31e902103b607944c441c18006018402f851510920a7c80f90951da607047e8429f80c6017c2c68f21216e40fc7fa81c1818a1aac01a888a823b003c0e18055096224cc33a88192402000c32780b1015a14ac031805f0536047434085150e8653e442485e7023e0704161858d207d0706031806100be44bc80f858909461b6a08fc5150c9e12c403180611e86047c48d85ab0ac2155c48e89190bb6173208fc4cf0b6a255a08ec1c300aa12c40018923099e24cc4ad84ff11de19d440d87b524820e1c227928d0d0e4dec9898d8b03b607942ab898881c712c449986751032480440d87b5000602c4056852b023a038c08f411d896224cc33a881b0f6a000c05880ad0a56047408fcd0d1245047633a88192402000c031806100be14543a1919d22320c648ba82eb116e16d444f40e380c2145414f874280ab070c05880ad0a5624cc030805f00aa03f409780e3054a266c08e88bd05d60c643a18e1b11d220f44ac935902264064436813f12cd047609780fd09620eac4cd84ff0652386c1d682c32071038e0e18933064e433a02ac1c3016202b42958933282e000c02a82a509b244fa02ac0030962018c030805f00aa266c867884d28de133c4ac84ff03820eb408e8189121206bc08f80e32b1a08549f140e3921251bc2678959089e) (q (ReplayFast.packedGroup 6 0x1641628127240e453204dc3bb0e7100c679b83df0e71002679780090b49002e35e90e680133cbc9198e4900ae002c135828905020a1c7a08f2d1e6601b40e78f3b081600c479b83c504363ca40e380090136161c2fb85f30d5a173c79f8f3922de3c249348f348137082472440318062073c79d800b05023cb41448f41016e3cbc9198e490946169c79a8e0307ea3ce2018cf2f001609ac1408f2d039e3cec036809b1e6e098c018409b9c92169c1b2809b1e7d00c679a8e491e5e3cc400582811e5a0a1c799821b1e52073c79d83a506ce0fac0cd80311d19066e72480570b0e203c096931f03363c8a0e7c1cf0e9a3cda131ce4904363ca40e3916e839f39240e782099e5e082474691d28413392400582811e5a0a1c799803180623c9a0e7c00b05123d041408f2d00da0a1c799826b1e5e08241318f3907f63cd41b381ce84c73d04796806d06da073e2c384152466392402b821b1e523cc48b78f3507821e6c1d78f3d263e04b499181951e45002e0308f2f2466392402b82c51992331c0058f3b25e23ce403781cf1e6e10341b6821b0c123ca47988f4125621d6c43e82dd05aa0b7c13985870b363ccc7918641032a4c8c98f83af094a0eec1e383c11e7e3cf479a91890cf64fda0e7c00b1e760184162841b0172009c2d3826280173cbc72482c5039e3cdc20384130b0e16847a0827304363ca479880090eb621f416e85f71e663c8c35681951e7e002c79c8423258d104e79792731c91073e2d381ce87eb10441b485cf07ea42ec3d2436587b63cd4724918b25110cb60e8820c84ef09cc99141cf839e481204dc427013607120cdd165050e0a041448f331e5a3d040ca806d2019026e04d8f3d079e4594016836506f63ce420292c32bd23cb485e8f4081370f8465b40319e5e09dc03691a5018a0aec030805700b20b1410d8f311e52026c0e38403033600c4032832d1e6a014420940318806018402c803100723cd4209c07709463ce42068f3683370d440cd432d87760f042098f371e7e169c65b419b80b20b1437286eb0ef21cc4196814ba282066c79240f986e633ea07ac18d254103567248f2f04324a147954059805631cc79b80590806103406a405980b24a7a06ad3d91e7101660a58f3f01aa0a04796806d085a3cbc91980f51e4601641438f33032a1f7c39580b7058a3c9c1a88195232a149206ac0d51e4a03e40158017003a008c0148cc9198e082c106859b27ad052e6398f3701ea129479140d59e5e16948fd814b0bf200a44ad80d49a1710742a485248bf331cc79b84151e824a14724414b8052052c1438fa504150c1635e83f0829747ec2c38f330b42052c6398f371e82105406ac0f51e4601ac0c780d5085a35220a5cc731e6e3d0420a80f51e46063c0358059085a03540158029058a0aec79792330416214490b9391016e3cb497787d1060a4f6479c85cf029617e46858f3e98e74a7c2d3802b038a106c79d916501ea3c8c02c8403084e3cfc0cb842d08423ce403787df0dca00ac24d83b51e7a0f6479a8c731c91256e15d820e8b4b3c6479540f59e5e3c64795802901e603d46648cc71e620b7410785a512b547ee8fd8f26a53f3cac903cf191e5d10b694f826b0052082c94f842d1e8209fc903442da53e09ac014842ca53f3cac13a8f2d04d64a6e0148238a513015c2049165264642ee3748c72839f00b40e2884721360ed420184271e723d0479f92891e56073c79685cf07c20f6c79e8e491e6a14d41b490bb103d4a262138f3f08064a22115c18d04554a261f083db1e7a392479a853506d2207c3d5821727da3ca41fa81c90b9e3cb2942cf2f05121684939d2b123a54036205827f26451e6e01c8367082a0efc2c383af0f361bb48068f2ea4db03140325269877a4c8292dc6ed0f62205a64bc373192d45960668f26858b0b14724441388263cdc20b840f1e823ce41bd8972858b0b148b28f2aa4ab075c11c525187ba3242919c0cb1e4d481e7d28f32a40b169c10651fb81963cba162c2c51e4d47ce283848ea3db0f7439c42c59c920b148edcf2904363cba162ce49018a02cc0e393bb25623cdc2c385a11e821054162916f1e69474e10d8f28a387068c09351c184e23cba8d7c405235b0da41fa409b86a21f7c395939101360aec16e832d1e463c946a4914101aa066a8d2c18903163c8c1738f32a32b14bc0dc518b831a3c9a115c409045546261e283c71e76152479e5175831609c43ef516d87be32828b2c2191e5d453679882dd1e5538f61bb8e3c8f43033c21c40099e323cac0e380cf0f421ea4402931f0fa2105402e83c5087200242c392c325623cb414392b31e660654791820f05ba3cc2004c3c5101e4e0c0048f390a2e3c2479f514388460e027d2c2d71e613c6610c8e489e13101c78c8805263e3c241d74f1984e6033c20385f70d4e3c241d7931f0f5a10e429789171e4a061c7934f0986ca4882004c00904e6033c203805d251116766e190188b2f16742cb4cfb87b625ca5aec48b1b2a38121d8c0b916d20ec467d4af595ea3c241e291d295eb0ef41e08f1894cf177c533499193223e92553caa716ba0c6c57a4a9b954e0c9418f8a9aa28303140d84435880e10d289fc55109b539c62148e710b5200b40e25135825a329a2f5c4070bd5447e06b8d48a03b407471b50f1808e0462867d0bb0869) (ReplayFast.packedGroup 6 0xa6460e8ac70cba17421b8c4d115be318c8188c58822b132c2688c0a80ff01fc26584cf09a248bc08a851b0c9e12c41b88427016e25cc6508299074a120c2e894d30465120e03f84cb099e1344031922f0156043408a851b08a6193c25883710d0a0ed414c863f08be0e943638483091e0e1c2d687110bb6156c7dd4371876a161c14c83a50c9e114c1b88c770a3236ca1b8c4530c9e1a1428884ab0f821f143e48ae7108647dc1b88c1f25221e9c913451b876a161c917840309620e947e98997132631d4642845309f2144432a84ab0f821f143e187c910861f6c28d8743244e376c29e827f032203348644fd398160ed42588ff70b5a3f4a7fbc65518413f4e28884530d0a0a641d284ab0f822b9c2ad8c129ad7195432e8afa8ba3114c342851109561f043e48ae723ee172c2e8915698cf193c22985111b651b1e28c864b08a636ca03fc11509962fe426884cf076a48bc0558063021a1b1c63384b1180221242678739245e109c03184d1194225cc055810d0d8e0ed46338c01016a029405b864f021a12c431f845f04723f4c07b907f1fee56f46b5927100fe064490e4d6b9ad6012c043848f09ee491c0ac89e09fef3f4c07b907f0c7e117c1a68ff700fe49c4a698d6a9fef06440c390aa9ad7345c6b5808e9fa73f4c9198ff6a4e33e6c9198f86a0ff41ac83f92338b9e2ffa633cc67096218fc6328483091e0e1c81785ad18b51b1e267922f084e25cc265863324661b1c934d27118052a7654e8c66a467018c267922f0156043403184cf245e134426584b10c7e04549349233091e120c938c51517f148ce1c38397246549a605a80b7015656f41a65233a7f249a49194115899e48bc213938f076904360868115005d49a628a8c5b205e319a919cc4b19da40bc6274eb3830e3aca241c50b090503660c380d8a093104482445eb819a17aa918c4ff2999489e32a94bc849b17741264de380da378a8e0c31314793e9605991c09b27140c6c94d5f8a02357a67dc5071f490b9e1738cfaa423095493c4111a5da04426ffc0c71bfd23ce05e88f29ed7029c7b5446d82b211b2335c2f70cd538d63538e34a40f178c8d248b380d222ca902c0d11a85139e34384e6a3f7178c13451e18bb6500a8edc5e12941474e32794baa39b140ca464c8188063202114c5090451472e2ee95849b7b177c6de51c186765472149c4150525469618882688ffb176c3fe51a38a06527a8ccc37306fa123a8cac1ef03e60724689471987ae322a03fd3b50e3201fa8c5c04d24f93ace05f8eb280f708fc03d4f0780960dd41ce4e85833e47aa6c0c6311d092bd60cc86ad1b010fd61fa8af5078e0f0c1df8f0687eb0fd48c583cd07923c428c5d1cb079e3c0a1fac3f523991ca63949198a3130a1c108516586e64bea638c51518e145362f18d06a2831d9c1654e1d9c3a290a758c65b1d6142f62fd8ee88d671acc33a50bb8a2631c2845c77b2b5d421619c835aa1070214069500d86264e327f7c453250d070e32e83a903853f4632a831f08624f7c9354fa58992122a7d1cd57024d3d0628384c91aae33463a38cd109153cfe18983629e7b132c6ca4f3b89fa04fcabb4f3981fa563a79bc64527a93cd618c94829b330c6c18581591b313cce2f19230852f141c14b4e0f8c8e383a2c7c5590b1d0fd61fa91e09e630c441ad41fb83f60e1ca47881b1fb22062522c5db0bbe29122b3c56704713cbe142825e85e32c2c72e42ef85de0bc4143832c9e5b0a1c1094f2ba4e20b2a794c65126b5087e39e821e9e4f079478c4f258d0e0a8c5734f198efe1a443f487611e313c8e2ef81e70fca4a3478ccfd10ae93c2618f91091b56487441285330f162f5a751c4bb0ce914ae0d2852a9d3f07bc0f985e32651188e2ac86590c453a762d0870e9c93193499e47d38cb21efc3e992bc86ff0dfc9174e03850e338a6a4c503234526ee4dd86c299f7068c14383428c4f0f7c64543b9881e48420dfc1bf0772189a67ac77d0c2e15ca41bc047106d120e24184d118411abe1bf83b4890727b42838c0d09ee120c2408c030962133c5de85230c9e14442298d410cde206c40c88230f921efc3ee851b09561abc0ac83bd1fdd33b654e8c78999307942b082b8998f13046b14c7398e6331c75182172115331e10d82151d3d31ce8428e9d0432420a4adc5e319d921f6014801703e1203e3438d628f37148c3bcc1a70e7d19a60f2829d267917e62ed8bfe8b4b176c974459b862a05f22b0d3150aed128e283855488eb0f842d38e02885b0684abe44138c6218fc17743f595ea0f2c789438196a23e8c05c43658a0604149ed8474858b17942c24281a44e544a13bc1a70a55098e0688088841710240cc87de841303ac2b041cf819609da0cdc31306bd052e41a801b290903560668cf480b3012c03b403185fe19ec0994009801200c4795826f1e5d00c6004814b23823cca004c0590012034c06a8f39033600c206ac41101a9066e20a80d581aa3d0202cc059240e3cac0a5cfa51c924adc8ed40599e5e0164724821b0432052c79481c71e55052e00480a31c9208641058f2a80b33ccc9038f2b00b201bc79c806d1e5a00240528cc9198e4b0c798859b0cd20b541c0864080b30aec0cd8f23032a002405d8e4900ae1f7c991872b2612066c79181951c9201641628f271e5e1dac1a8814a8337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7400992b4925b05840ac8ba904323d42466c94711ee248c49681bd119a04bc47081bf062620c40c148cd837e0c4c7308981119a1a92491c013003e248c0f6498180c2004c00f8d37197a36b410b8d8c925b3cfc0df491f80c2247c4968e69042a39aa496c21704363f1a434c86d1dae21a2491c1bf06223984009801f1a6e4fa248fc0611f7e399c10c8fc0923b191c2838fe292370f04859491989ae0c72474c3a3011923860df801f11bb05ec3bd85aa919b182c716489fa32624b2272c21720290b6e2f28d06854b05f46998178837f238416d82a509ca0bec44f81bf099e23344c2895911d2156422786590d0e46a414e89cc919b227c0df84cf119a254c46e844f053a51744c148cd8c9a2332470c2db0cb2139415288e11266227c17d805f1232261446e84bb2526512a48cc4e5054a0bec4a388cd8cd22332470c8f7037d0b6e44f82db054a139417d8981131a193c338881b1d2a238247bc4c72301227e2dd81be90f70c5413042db8b6a06fe001889f03ca24642d684e5054a0beca378003113e23dc030891b0c9a0b6c16981bf2516086c10a8ec8837f0a9400184e505b6231c16982fb28de23dc48d948f10421fbc326889f03ca24640f0887b0bca076c057805f003e0c7c49193b30bce3cbca3682390abe09842c88ccd042a085c9978e97037e3a0a16dc4e5000623dc030805f05b60c6417a86672b8a248a16dc2a509ca0beca37800311ee246ca4788250f1620843f7881b26b2193444f81e512321914730806100be4a2c1aa8295051e086c74382151d023b240c482db123e19042268003118e0a74a2e891c923f0aec00185570b2210549529019118d227e15284e505f651bc001889f0b5a2464810947b1239227e001946f1236523c40d928d26f6231a272c4e5000631dc48f889f0026007c9e182a50cf6000c031806100be16e42d989191236079410090c121f2403a81bd04b206d1ace25d86b2a04b129481252b5823204ca8c0c4d5088638b62dd95ac89cb13941524c7798ee0a9671682a523024ad432781bd00be04c407e92bda896234a95ac90f00be4ace2678138854b0a944a35181921e135418e4e2d80be508c71650738c9e41ca716c2a5121e0c742588e2d0c2613fc26a89329c5b135449981c111d124562658e06854b38b4a85921909b238b40018d5712660a9428889149c5b23dc05780ad0b7e46041a592b30b6638b419294709c5b000c0308e2d12354ace2df949aa303486432f80ad09ae0a9428789baa05340a48bd849d23013b9e77094611dcd40d6221860c9f73412c81a44c78a0e131a7b7c28306e13d9e868867b21b13d9628584909cdf191cae0847f231538067008e6e9e973d2c7b3415f9eca057c0ad8fb89ecb00240ac8f6e9e973d940b081591e954aae35f834ca2ab45548bd827922754556136827322a93d6e034806f1eb54a960359304a50b14e494252a38b7607ca94fc06d00d201bc7c15291893a126c8bc504ba096129424d91baa09746f424e91c6a00f043424650038a12166a6c5c6c10a59264e4ef89eb1c9a362a3cec40b087103be0778e5c87a7198c17d934d07a616cc4e343d38cc60bec7ff89c10cfa13644de8659075216e44e28993071a15643dc87e90f3a1fbc2bb83d3042e164a7ffc2fb0cc64d824c9c9c109ae13644c9937d13793ff602481f29d2711243064e7b875228720c7c187031e402270dce1b030e063c8014e1ba8723ffa4abce1b1d26062473d41918322063c0c48195209506464ab81870322401a4abc9571ff94a2628181051a55109621293d89ee301d47b85285880a033407a93eea4fb15640f28576a4f314646375275a64a19ba939cbf50a0627aa938cf79220e08fc8815269a58205e2923d2d702f148ce036826d26453e0603680691f0140ce24b849b206548760d08423255200ac9ec51f1ab2a2a042ee8c7ca3c30c544f5515783b64dea864c4b908a614449e2507f8ca6144c9354f2b9e560d52830cbd725b6326a82dc31b24ea2f5a817c6c30fba143c5214fbb863e3eea255c513095540b67fc93fe9fef01c412f434985160d227e9c6a308364a8a7ddc35527364c6274ac1e5262d3876015801b02310a36746828c9b6704fc8f8938489df13bc1854c778cda0bfa632d23f1fe9314e9ed919297af0c6c1854b3d835a2f5a570c63d05dd2b7614e89c383ca47824c9d02d0a0613fc4e147db9642130459247bda0c2416c10c8e9486cb0e341b247a78bb6307a388c6cf13611b1e70e8d3e8c7326dc0828b368a7b05645eb42b7a6060ada255c31f24390dc6319862b0c7218fc92a411581e6470a03fc3a50962132c267922f12e6109c03f82ab022a0dc429e864f0d8e2b5c57584ab298236aa363c2990962132c267922f084e01fc1558973076a04541b8853d0c9e55d422f86c718a61ef4229866f10362b9c2ad85ad0e211b1e25884cb099e48bc213807f055625cc08a83710a7a193c1d28dab10321efc2558b3d065649a490e44ab88a61464255453d876a12c42d6897319420e943278c670cde206c40c92010a7a1b1c56c8ae11eae2a52363c6c7167e52d4a698a2a8d8f480432785d118b6176c2ad8483205d174619587428a7b4fe46328add1686146e19587fe89070e1c7ec43718c661afa08ac4cf12e60ed4917842700fe07541558115074a12c426885ad06e2) (ReplayFast.packedGroup 6 0x29845be8e4b165140367348260a00f22948734ffd9bd6042a5dcca4b0bba2ee27fcc0d104c93f9627e8abc9f8f13f45fd4fc183c251e27dfc7570ec64912725c2251c953e7e05995309ee317744f44f51867e199c283896109960e02519c6870d0628ca797c3151e6d0bb633382f705d9269e02489a69dab0b7409942f5834a0bd219fc33f0c024eca761c50924993a5e0518d4286b30d643524e8789fa2ff2742c3952a513a0617b83371cdf04941754b85897612dc5c24e6baaaa1304aae4349833e0d22734ca2304c9399e2b2810c92c3199c1a089609ccb176c60b40e39486038c93741f1805a006c0f84e618626549a209c4130659393e93c8c4a9c9312ec5ea4e3d814255b2716c43f088e02e26e0d083017136fe14185669b6701240bc4daf867e02e26d3c37312e535661308ffd04c90c7618e8bb4996732cc2454d41a9461e5a69bc64b09f2144c9254c8f88360dfa61bc1a701712f7628c93fe978f4dcc2158ee8978313f46d9443d89aa327421e855496d7140c6e04b178d021a0c63f446f866e02e215bc44f020a0adc2374afd8a2a1aca528c9f10a06280a4c6c98d139d275e7fc882891ef12dc5d74623896e2f022d8c4b7178d13be2ed85b083c7144c61b401d803a3f7a04fc8f713a102260448cbb2532022465d8fff197616cc4eb84ef03c6188c04f8d3683c72bf45488a2503c62c624ebc4ef011232ec5b58b1714a235041488c8f044a2f72277c0891976275c2774623955e0a748d484530ec2188a4ddc5251375275e7ff85b3155a275c18e8d379a6e2f868188be09a6f0a8c5e9c55903ca52924ebc00f16262c64229830889df1a24044914d19762dac58b89d70b662f6c2778bd3035a34dc6a0cfff156534de32c829d0636080479544ef8d1202248a689d7197613247ff84ee99ef0a6c7244ccd8c8e43b265dcc7b17753276290854e98f72ed418e8ed7176907ee2ac864d03f505960b284f298ef08947184bdf86722f2e17b836096d30e1c07e9524950f1f8c3ea8e3089df02242838b1715662f2c2a78453063613f409f850f09dd294e418848a949f0a7498d498d89fa2ec24c2c9cf0a022eca4c1c1a72a620d0a4bcc0d31149259e19c8ed51149258629086c292b3142c245849108b20e74025818292a7147c290894d8676221a4a3c3871ec924ce1c3892da8ce4c4a491c88b0739188e00786231569247e27c8d40923312ec5274913a0720dfa152c19f02f908a628582291e7a044c2658f650aaa153c0258a490549243e39f85c091ef12dc4ed47418c9e4d6a0f1c1e31dba0a443a04003800639ba470c0031ee1235e001900691a7000c8c5410d80060432466c0031d090e06001838080b3000c02c48c7800638f21d8c003076122f60018da69153000c63d48a580062a1a44fc00316d101de0018076912f000cade4887800656e2436c00323d521a60018d5890c3000c65d40b9800602e221ec003087900be001802e9063000c8fe45c78bbe079c94445058b8e1fb2031c31d00c62c3a273c31305fa0d8a253c10503810cc672f860c863b176c5dc415d85462f5c18d92d519ee0d5406f815d028e022c282430983ca15640dfc29b296e507a0dec4d70aa902c619c900c815b08e414282830d81027e2ef85db14a502265d88b0f175e2ed45dc85db09f6018e007877d249e46a202fc2fb2431004e5e2959f17bd003e3438b0e800706fc00982fd037e004c02f89191266003c001867d252e136448988c728460702030c3c12245015630786191b7d00862278dae803f0c4479b401d8a1e3842009c90f11ee01540078061002602c40568063099e129c29284870111004e4a388f700c21a6c04f81bf05ee004c02a800f1cc2008400e801f0a1e06f4361845d0c9e0c64157866f0c82206c2ab83090d0a0c7414e84e6861322a44a688d7089e3c92009c1bf11ee027c17b89330026007c18488a9129a1944260866f10364a34a89888725462382184c1bf00c223dc2868055013e0bdc007869b0d461a7c73080b1015a008400e801f0d0a149422e89790c9e1b0c3378319055e206c7cf864126b204bc2ab924710620c7414e83091d8649d218ec8d3112e02be2279312813f23dc4a38961063a133c327866f10361ed402f813101fa227c95e406180be0184959806111ee008400f84cf0b6a16ec2538569037e003c17b84cf00aa191c73080b1015a018c00e801f055e190423f8525011351dc1f54061815e23dc4bc88cd12660eec0df80ad013e018400e801313060cc4097892310d221b418890cd0112247c639892d10c121b647b8933119a02bc4c18331025e06fc491886905ee25e41dd886110da256445e8881820a3f92436ce610cea206c946886d114a544ca3c888103ca3cdc4a9486d8a025272430c1bf069e21b4430864f0cea113c839881b10321ed43df8d3d095a00d44b34869837e0eec1a780ad00c200740a6891f18e600d429c818d07d245a48618159042e415a057c923066223344c1812f10d23984030891f015e1a9464c8ca3109f085464e40af837e02bc056809f003a004c00f8311219a213a434c0af015a027c00e8013003e247c0a68869109f02241198e4f1ca2213a434c0ad003a053435085d91cc2027c0098f371cca21a24c1c8cd00be0074009928293033a9477a85391de10cc6466898081cf039c198498180be)) (q (ReplayFast.packedGroup 6 0x3ff42d683150642358c0ef846328ba392a0efc6510ce2206c946951303bd11864f983a913a1115e1008bf083bf077c514445580220114328867110364a343368ec50b76136c07e83f38cda0bfc09d43218ca219c440c87bf10421fbc2ee955d14960b0460b40458ca219c440d928d0cda3b1407e804505630bfc33940458d0619440bc80110b5a16ec0228671053620641588321180e2fe42af8453296d0c8632886711fda208c3ee88210fde290ca03851117622ff42af83a9042a164a158c683139e278c4f389e10abe4322022c1790022077c5a5804483bf1944338881b251a20643b189c6808b3a14336810b251205e42d686510ce220643b188210fde1a0c6b18c170bba2892008c56f008a00440aec4b717dd03fe25e8622808b15bc0bc8457137a2aac29780450ca21a0c6178d62808b1944338881b251a3b147f6804110321d8c14d876d104a1e2c3fd93590d06176c2ad8dd3008a472c0ef84611ac64c4c07f84fd02c611540ae93a10da20c843a287a5056238c41f985d6937b19440bc867110363fb40ed8157008a4d644de83150bc62a3a22bc4570ade28ec341865113e2358c555d4d70d9e524251dc6510ce2206c0228de70fe5115e22b865102f219c440d93591fda076c51d89bd0bb20c54547cf53164d28ee22b856f0ca21a0c8598d6288af055c022c651241240ac022867110361fec6e9855b10321d8c946868305363b140ef931308c21db422a8457155526f6328867110321d8c40d928d1fda26f44e3c31b251526f6a898ce88adf19b417f86510ce2206c946856f29da19ca2b7c9bd02f215bc328867110321d8c40d928d25160c6c593456f8ca219c440d928d0d06176c2b7902a937b004425d8c0492671fbc2c94673899604ea0bcc1790ce624cc4e38b75096e16ec4de49c785361944338881b251a16b44e3844d151d271ea768b6c926724cc0bc86510ce2206c94689c7138a3f345c349c78bb61a0c8078f28926719cc0bc86510ce2206c28384cb160a03f4248838715de460449949c18d064a5a339c67302f228ea4dec6510cde20643df88210fde206c94685ad137a3f345b392c7171126f64de89c10582271a51dca3b0ca247d433788210fde16b45b292c716f928ee32891f50cde206ca6d89338d0645c43cb46738b7619ca3f9c683290119ce0bc94db0d0619445bd85db26b505e63398179126608a481f85090cda16b47fe83150fe6194433788190f7e20843f78b650582392a499c6511266142433682291ffa1fcc18a8b011476078493a49338ca219b4102813682f305e433989330cda04dc328845f0fe619bc40d87e516f640145b24b058ca2516a0bcc673126619b409b817904521fca0bcc651126619b409b81790cde206c3f2928d254505e65ba8509062a060c0438f3d09964e1c7b241378a12135409b8e3b02fa05e42a78555034a34cc567c017024d24ce32882048ce72b3c49986510ce62e1433788190f7e20843f78b7516ca0b042d68b7c959f16ec4994a8fa8ba2df2499cb790ce619445bd86830bb6331c5ba46738ca219cc8fa8a8f287919ce49986830ca219b433994f31ac519ce95e867292672dec2858932951f54a41c387e51b423a145bd436ba0422b3a008c6510ce2206c9468ec51fda010440c876305361db43fd86830bb6156c6e98aef03be2a3c6168ae701fe0dac0088793097a0e3a547c0410ce2206c3fd86830ab6374c57781df15ce03741b58a8f16094b260f294a8a5171944a54928b042a5522963c55f0402326e1d48592944b157c1008c9b0b260ea451241178e1e1832087c117021e22f295fc2110e1e1b6295ec315256b142c2dd8ffca2b308648ac52b38bc6028c1b88260a54b140482952a3a546544c52052a383ca511a339c5dd147111862ed867310321a0c328829b08c2358a160c44f0ca20b02493c44f0c9e19d440d8ac10d06156c573829d15250b062af945d0752164c1608926a533113ca2e4fe59fca26aa94bc5dd203d15be79484f70add4a26344914ca1db0ea4633492da1da27822b7d479070e15bc49643ad817a0eb2941c3112b751e76067879c9ad7193c6b54c678976319a03dc0bd00f5247e25d891e837b14240de4f5b80d63d6a08ac2e302293cee3438f3a9b0f1a0c6c34cc789fe331a1d6c03f0759169634185a4a2eb032c8ba40d5831a03525aec1b516b94936343932aa3970a6c8e549338cea206c94687e50d06156c4998da09c1f178c7074055a0a60154aa7524ba9f63012923d5752986414a8fed57520a547ae320837708fe2e328c9c93120a5462e1c68b2088c3156c57784610db516c625e85b0a303271427e8b90a2d327a427e8bfea247044c285859aa08b04e482291c29f8f3f1c4f240af896e02ba566c4bb096e2b32346ce4d0d1a43e627e8beaa1db13e44f15041a082279a346c68d1325439e20e841f255543368d18a08a08b04ec07481389c9f145472741a3834a068c3614e698ca219345764e57a6f652a454c4ba9a92a31aa553c3110bc639a40bd4a9b95362a9a4cdc99b1752395c82250c3a99e2fba617cc2f17dd430635e835ea167566c6024ad195ca130456850738bc21914926505797060c6c597504b957e13fc55d50159356140455f500f96ea140c4df4c2f8a06279257ac41715e9294655d8503135527c64f88a51185d305e60b8ac31c97) (q (ReplayFast.packedGroup 6 0x21fc8294e2d9ee22672705c95128c63b32700cc2d0fe1379e30480d3113d2a1e54394469bbf4b847d98d868717178c1c54ad195a2414a6edc5fb0b6a57826e0ce0b0159180e19d860295a32b449ad4d9993d613f4600449594d612cc53d42cf892a0b3a579c33b067a38b4a69465d8cba19645794c31896e30c2628cc7509663112620c9bd10a228b251dc127026525e64bc835e8e4355742ee88c317fd18863108a3b0e412f164d2850114f52dc61d48be8951734f4628498398820ea45e240139622004a109d48b1306497a004cb71151600220b4c2131e5a05a26afc8370aa933d6a3b855099db0afc96986c099d34b740cf81a10d85119e2338b22998f326c32690409937358c199ce4d0665316e1bb8fc4985f299c60a4c1797e213ec5fe45918ab21642568c64d0ca22b425ebc5df14b92f56a498c1c9237396485783cb12352f0e7e983b6959b2f545e18acc97ab46c477c83c7236929f653e93c097870f341df8efa97672ecc195832515fd2ece549831f15452e260c1808d01424aa25c3cc45188217a4624483fabbe2d8a1c2c63f07091ac632b86b1228220fa5c2c6812ad52d9e5f785df14b12d9605a93c096232c445b28c3a90ff4c4443f4b65871a304a588c38d17e92c1627e8b018a022fe2566ceff078246ea1e8c3d118b52a76676851115392aae2f08584951f0e345f64a4b8b06170237cc1870312055496086f893bf277c73149c79496271c1e083cb2371292e8d98ef9078a46c2502ca1d1cc60f045b88009140a056c7d34a3da82a3fac1e08ff094770f2c1e2916a944b504473a4a059f6a0f047db49f38bc215942c249f1914a0d7a4efcf4b042e266a4e3cefb077a3bf231cc639138d0b461688bce937f26fc76346a19d121a8473b8e8a93a33b341df8eca938f466c8858ef2937f44441e2911492733c2c49c8f14937b5004a0294491d7d249e75f90fb078a43ca451c511250d228619d83b0901f203c76783c31d99203e1e383cf22551dfe3bf8ed084f73b4489683c5226509d613a827d04f64542394d03b188a12d45f2406180c21ca21bfc5a306fd1e9669682190eff44941e0912c8e8b3aec75e83bd1d711ca63948ece8e7b3804a2347299d960ef4766406180c20f2c1e2912080c3018489547219dc20ef4771470d818a06e237eced91e1a173c78246a187960f0481e468d89620f341e38d2d043643a2339c70d0e020ef4385461d8e521874a1a8ef08c7318e477883c31ddd18e61e38e8e870b18f41c24623996e488ca45461da81e0ef477645d7816e4d0a2b7c56f178612cc5ea456f896a12e461842218e7a08822a1c77f0fd20e342b9861d1bbd14f6a158eae88cf1444592436b96ca4e645be4333a1f2277a14acb2309fa26c2144cb7709fa26fa105c4fd13c500f637e853d27090046008803d1589077e95992f723f500f601e8011157a2a4c22985ad053a5174561403d807a0044560416985121b0201ec1df007a00442b6881b0fca36841c3816906d6119c493416989ee132c24881131fc9040e40d856c81cb4dec54a403d802215bc01e80e500222b32072c0110bae00f455d86751032193c22785ad1586157c7f98a92807b00442eb8683007a557c82985bb156100f6008803d09762afa01ec23b0022175c31186751356206c411882515462afc45188a10e421f743c581ad148649bc1ab85430812066413882950602082c9d386ef007a040c0728d5f157a04fc6ed8332807b19d440d87212a0600f40b446238d0619b47428ab120a6177495e8a188baf00440ef856faa662afa0efc01103be1a0c3a0456d8c9e19c20efc5db158102be2b78f248023004432880af0ce2206c946951314c504de338881b27261f9467a40af802202bc09b86510ce2206c94685d6826f04dc328867110364a340ef41378c460044328867110364a3476288250f1602bc09b856d1f9a30c4937831b0c7115b63508011015e1944338881b026e1a3c34586730bca3fb40ed87b5140a27d4260856c826f19cc2f286510c4619c440d928d00223b1407e8fed03b602bc34686510ce2206c9468ec526b227a409b8d9916551a8605780110ca219c440d928d0bae00447f681db0ca219c440d928d1d8a03f433985e50d1a02bc4f48c09026e14044078b2a8d1b133c1ca85850c761232339c0110ca219c440d928d259230422ebc9e91f9a2fca239c61d08e502be00880af0c461944338881b251a53b48019359027a2f5c59540af802219cc0578c0909fe1a342f286510ce2206c3da84c11fda076c2b6c44f0bae4902057c6730ca219c440d87b50022302460884b709fe4904350868b0ada02ba350cc0909fe5444346c687165519ce0088bf30022188c3288671103248049448c0929f2307a311c01116fd175e98983870adf155c2c24463853651fa133c07500e2099a22bc5e3266d11563228fa1207e042a1f9ce2d1b810e2e6698a3d01710c86347868c85831a8c350838a856312f458841df9d8a03f433682b082f312ec5f64137897a12ec5d940118ca219c440d928d1d8a03f400884b107e501162dd8bbe802304dc02280110b5a16ec0bc86cf0ca219c440c87bf10421fbc4e782c113cd05e6328867110421fbc5f88baf08ae157c64d413788aa011400886510ce2206c946866d1d8a03f409b81790ca219c440d928d1d8a0a6c28486830cda) (ReplayFast.packedGroup 6 0x176419f88110d460e4c1cb889711ae11fc31d8ce907fe24448d08fe10b92095c8a44911813e199c67486450cce1a2458482571daa3932473c20d035a396246bc6450c82399c24548118d1219146f5826108f64952394c72910222672461c32100aa027c7a8807500e2097c43f46d9aaea19d482986d910352046071955486d720943c588230fba30245bf80e313d10c86029866d0b7620441b594e7064122de2c289f30c76158c46b4885897a39221b5c8110b760dac25e8bbc86d701542dd94e70a0e204425880532632208440c87ef240222141b5902d1db122165bf902d165520462dd8811110a303460d8bbd0752319c6014885902201542dd888529ce19bc41087ef10364a341c38c1f165e306c5de937b0abe0ea42c982171d4d22162f085850c762452408d4e70cde20943c58819240220843f7881b26b24a342dd8053102222141b588b724c600f44f148b7964a4f4c913488596fe27a46048b3d16552046a7380550a0e16ec02984cb0cde20643df920110421fbc442836b205a2042442c885205a2d6458d95d1168522165d28b6f2ba22e52408cb2927322c3a394cb8f14711b66582892c86431b6440886711036209494693590f1612ec25e8b15007a275202ac05516422fac2298bf32bba2fc202ac66d064212dc02a85e50e2219d440d88190f6a193c2279241070e16142ab8ff282f312dc0bc4333889e3fca02ac5bb0cda015474787290d06193c19940558cda0c84442805520a61a1434189ff2a9d0cce199935a910b5574a4e8e2c90e702dc94e4733875218d64a88e0b1d75043e31d810f1995115631d863515c1014e2dd805281830bdc7984053813e2f7c336810b013e070c029809f08aa030436c85c31d9649da36cc4bb097a2f622e1c5c32aa9184e18992f288ab19b40298bbf013e014c25882f725e61a8c2aa854f083a3b3a198c66d02150bbe2858e6085c7121c09d42c5aab627ca029c5ad00a502be473919280a719b402982c5013e02bc0e1c2f72835030633582be815f027c5ef8053013e02bc1b180c10d2e070c1b082e30d2e191455582c10c7618f409582ee85c719142428477026215ec66141c380a6027c05780c10c5e2aac242960706c1030604f8053015e0e0c1b186a30cd60afc2f081c306620d3c5ae852301810afe14b93b71171030694f95f922c63e448a491a120e246ac060826d081e064c27488850ea9070e11a82bf0db1048eb008b4c80a719b404f8053015e0c4c842810a80a7027c02985e50622098417b83a70ef63cc2029c66d013e02bc02984db17be070c3228aab0c7618d431e862f05de048c1b041c38cda0e9c11b805309b64dac5168a33070e539c337881b0f6a230a091ce271379014e33681c30bc20b8c2c2856500a60c4439940538c8a027c17185850c7a18bc31a863b015e0bbc09182e30b0a18d431786450c76027c31e80af05de348c2b28563179622dc1da83390662014c09589bc80a7014c017892b122221fc8848a0510e50b8e33682e303870c4c0e142e38bc2556c17183111d5e0982171cc65013e535411782f7247e19141b0813105c60ba42bd8c5a815f0bdc04fc66d013e02bc00882c586264ad2057c455013e004433683a7015e0b140bd40af815e54d42d684552096558456840af813e19b40578315256a004405783a711b902be04f8011015e0c4c30949199f4a08d2309c66d2569119652e84f914b502be2d685e108aa530caba86510ce22b44a2d881b2aba2d3473587b50e420e1c23280ae88d719b464d4455813e19b40e1831300210b1664d8fa50471070e2f08454813f070c04f8abb0386027c16285bb097a2eba162c011058a16b40e1809f2a9a19bc40c876317e208041029548858b070c04f8fc114b1027e25b81c3013e294430981051355027e0e18011013e1944337881b251a3f341d38fc111ba2672102c3190b55027e33684c3040a16ec04f42058ca2521a0e1c5bb0386004418882c508d60d7c18c8ab10962194414d867110321d8c166811b040a04ca235c011038605ec2d68311058a0d7c2358abf155a2b0c8768abc88d70c644288c730cea20643b1881b251a16b4aa48201180e2ff44f38d5b02b23b120e1c2c50b5a070c2358a171232183c3268651202a2b9248cc67110364a34a89951f202a186c9ad446b838611ac48c899d14664a9248cc2c514b911ae0e182c50cea4a3c4e641c38b5a0b140e1891908d6170e2628bb888d72afc603846b2a25070e5dc867510364a3452788210fde16b45308a190c9a08040e183a90b26170c5314a4faa2658045494a1794ba131400789851e52285a4e6c1e12a2640546b642c58b760b121f6c55f13990b162838011149e0c442f28f370c6a0ffc162806704c24aec1418d4307d9293e00888ef117203f42658e5f0c9e31045278ed9897a2c3a620d44b1882289a768d0e31de6086c8b14ecf8a9e1b4c1b04ae59e522b942628ab49d9712f44c64b05aaea2c143cb4ebf8d4609a275ec26119ba028c11c4eafa34a3a5e74b8238993716ec0854331811e54e419848c399361c86390955d1186296a747cbb909865572744c4c3118539de2ef8a18969b2d345134a6d94da436a316c62d0a9d2e260be818300922e2273ac60907e939668498fc32111393632081d9106136be1a08dae9a2720e46894e4ba472149405583b09c63)))) (q (q (ReplayFast.packedGroup 6 0x4a349bd864b1656462c57746d983de00722bbc3870aed1ace2ed901e89f31acc27c84fd13411ace5378501133d18461c68e88850705740ed87050bb63fb4562415d803a014c1418b7b13ca057460281ad29ba184436c8c1509761acc9d0850f1e69057614180531f8e184402982830db230544f2893d1ea22fbc0ae949c8db30074029828316f6279498c846b852a2c9a1b5cd1d05990a5640d8825251a4d643c5803c85133af413442839dae0a0c308801d0bb60a2460f866718123a8c25d836a85130a0c00e86d9263220943c5881b0f924d649468289007a2de44b18b7685131a3c57f8b25035a2bf2141c2890e42141c30887292aea11ac14182948e53176c4a28f51183d11ae829813716d2189a144c721003a4c6440d8825251a4d643c5872924ee4c64412878b10364d6494688190c9611ac27e8289007a2c8a235c9e908d626c2394c5db16fe27a401e8b2a8e4319b439089e90d06176c4c947219dae176c5b58bf28ae3041415c8571224d1b667ab89b08507193c8b4867115de156c1414611803a004209bc1370c22183c97a4627a86e183c30d931a8ba73a4c306844112cd155e3448ccc841713e41054381993a0e02270c31512b1059627e816489831a1486442ed84fe2bd2115c0cd04550926347824885cf0ce417642b78a060ada0fac65518e1060e1e08e16824707d40c1401d80a60074173866d0246178c97e91c103360cf419d889f07622bcc33285c08907528c76b446b8ab6120c577446589865272173c123003a0b9c1ffc3390b550b9e00e812302f6088c17381e507fe179c2fd8a871dae399467b8ac487ff19b4029846500390b9e336801d024605ec02983ff08d617ec1428e690b8200a42d580532b065374338935b10360b9c94684cf28ea470c949446b8cda014c232c3ff02f6214490394d301a2189c23292fd0cda170457985aa88cb1cfc6df945287ff0c441ff85fb218252fc2e043ffa5fa178ca698e930882110c452890e824700745ef83ff1dae048cacc8e7687ff193c0298b270ce20a7440d928d2a3e297a1a6c62100c2086410a8744866f12c44a3430f83ca30345fb8c1f0982156c2ed8fca803b00740298299982a1e9c76b42839036120c40c401d866e007209accbd1bc2086c6c6401d853205ec111830f003a178c98c881b26b2014c30985ab0632353c141834d102632a489185e716922ccc30684c106ba16d409a430f861e0cde98c881b251a0a647ab941b25920bdc549430f853205ec111931910364d6402989e5164e0c3c5fd43218bb64b2456242e797520b9ca6b91a329210b9e8668c388563359ca588d36803b05ec188801d03360c6414183371fbe0e2c287844126f10076284831102f616aca0d83191a9e35d400e429980a60a641588c2f1dad0ac614c8dd91eae289a14cc053182a014c52f80532632206c9469601164d06de08988ee826b19b40cd8319100617042f3860d07d246244de4123a59239da087ca8f180903ee22280d2815f40e49d5409f97f6177c52d4055896e0ac2029c5ad0b76027c190805500a61a248a683a7062a178433380ad04c1014e2f0829900aa19b409192b52aea014c2c282c1021e03f4498887f286d014e09183970532015404f83212aea0cfc11a80530bc2191405784b10b86365431d863f026a24c43a040af824601540898393072e0a6404f83210cce55d419f823500a61784322867510364a349ac80af112e04d431d8565117a365410680fb12de04f418c81b720a62d2cb008464836f40645a6413582260cfc33386891c9a190423b922b1c96520c17382d7026902be43f80ae82470a642f0866d036e16142ab8bbf0cea048c3368bbf2aea491caaa8bb9169a177414e8a612192296a0dbc2990cda0e1c5df81b68663193493a41b78cea06dc92343218662015214cc299207e015214cc2990452015214cc0550bc20c8404f866712c255d41d3833f0a121a2479782990b0a083467a863d07fe12c4747838114621d021ffd57507fe28c471843ff8cce2d4419f896101720e044b78c5d1d25048e40d928d2aea298c091881b102a1e5a14cc0550642142432285e1013e199c4b0957516a20cfc3448f2f070e48fc9548a3707363404013829901720e04258867510361ed439083ff0f2e11ac3268c1688d719d440d87b50e421fecaba935b182e157ca2e846b0bce3a4a235c5d309c2113c5f543ffa51a547c531432188d60152071c4bb2ab1015602a80e30b7655d4765874080ab015407186d880ab027c02a832101c63d447d791fc81c7027c190866700aa176407184b10b760cfc46188850b860ffc14e87290c9a517498d844d01fa123424586a310211ca625d8c0687ff12ec59240e391860c8404f833f00aa19d4412878b10461f742ec866700a60dac2ee872901c60ffc2e489f30b0a08e42b1810d058209822e4c397072611dc2e443ff80a60c8404f86670cea208c3ee88250f16230c07185d900aa0ffc45b40e3926e217c07188fa8b93199c3448645112e15ec32043ff80a60c8404f8675104a1e2c461833f07fe009449b885f11ce23ea1ffc09f00aa0c842dd88c30cce176419f80530cea208c3ee88250f160dac2ee872910221a8c1c9839710321efc344889711ae11341ff89e113c6279c45189ce87ff027c02986670cea208c3ee88250f160dac2ee87290d12) (q (ReplayFast.packedGroup 6 0x1923d0ca8100061e8488a4a9180ae3b1a540c003222a02941dd8a81222e0f241e1910f175a4442540ca81014a2a446a2910e9523000c88a8a8f87963b1a540c003137d165e7b791430b2e3172001c0030c12446a537c15702b6231e702905c83e312940959016800707c488b8003223202846854003a11a06340688f771d8e105c88282730006443c02b90130dd20eb49b48edf22da34d411d92ac875b23cc76341f181a23ddc8468003221e3b1c01983cd24da07c482e815b075907c637393330dca44141398ec700ae03447bb803300d2423405d81f122ea1f7c8868189202e03c403e8157247907c620a84112222073691d9112800744141398ec700ae03447bb803300d2423405d8d9b1b3e2424888841503e2445c1e3926d0dca45d43ef910d030e062482e90171dbe04ec07880a1013a39e408a82e9118e0ddc0e69225000655c20f8c9092222105488282731d8e015c0688f7700d2423405d83e314de485c9998edf00a2160c1ce81f1047634e47e48715890a1c52537d08d01420634685911894c7197ca458ce30d8106463d489a2831f063c70d819120aa1d6c8364a5da55a2c2c22e47e78fce3b72282c1e70a0a38aa4eec4b52839238643688e11b15044608880668df31be437d49458a0e34ea485c6870d221ddc92681db1952088c13d46dd8dba1a92239c7bb08e521ee136822a901f031458647c9a0e6170239ec65b0ca62bea38ac58307311a5e2dc8bb48cff26bc0828ad48ce725147dc44eb83c2299207dc4d5088603ec2a9443d8cce004207dc5bb0a3e148481f815d0d124b940088667067e3d4421e80b90d36254c0f9804901f50ee61b483b9282601f2183c41d186d09ee2f1887a82ab203c13d4077934e07b2015c1e503c22a02006c02d0d1200340158067068a4aec3bd8ead061e4ab434b86950b723ff4553402b803600ac016923b00ee4cd4339400d93ba19fc344802b005a1f2465d85b3041e1bfc4858a5d15662adc55c8ab50bb617a432987151ae20a141a392a9001a08540aa83071c421cf42758aae94bb00b410786ff04022f845ed490b9522080458c47c98d2e1a542dc8bcf1ffa276c3e4890a93bb1a5c34a866d18f63ff44858c7b0d12277458f8a5d03b6014a4eec66d18f61a5c34a8ffd0d12298c09f89a913ba3b4c2d689d894c731ec3448aaf17a23b4c2d68bcc94c316b4a9c4a5da63256fc40d8e551521294634894c526b51ffe32b82cb2b8e1ffa10ed51305220872101c20324c5293e3da928d185a15c6281857084a317741284a3d83b6007251cc32b1d611b2e148824d83c209343659600924f249c79083cf07863aea51bceb521aa0f1c86c403d8f161d843bb803c9463271c3108351123528b60f581e9005d1c2606b8708944f14547e84a25aaca2fd250cc91522ed264e5f18be90bd22f924a1c05d00de103499144e18f62264a241c1e503c22902152ce9d128504de08983370ad6120c26783150a1604dc152889b255205f2152c50b091e06d40be41378452044c50b83372512148c18a90212a2a142c1528125035204f409b85db0bf2356c60444838b6a138219bc56b090504de09b833720a5285e0fc801093ff317c1008ade939b1ab478649b1a40a15924d5c34500cd244e489922e93432d848b7499f8b3e488a4cac405103d264e1de843492b300e40328fa9018a42424a9d57124490f4672783d0928f45fc48ad291204e125c81144e589ca24544a3821527f6382a4a3cebb093a39fa48ac95104360864a0544e5922a127480884e51d05251681990369287497c701948a927b1a3448a83bf1dc124e691c95ea926f028c673493187ea19e4357492d9f2e43cc122917692570f0c77249159c164352488d1890e1e497a487c6630cf923ee02b805d1ddd23be65b92230d7d239e99d82b8916f2e1445b48d79922488c306415f801228741de815f20a2057c7ae8faa9187002458483bf143918ee8ea8939078a0f2c8e745658bca15940f48584854318ec15088308ff748943fd48bd83c20ada45bcc851b8e320c2af8d868b9b1954a6485cd2731228e451820c90ff21fc50648a3aae20cb243fc10518791d160e3874490bf28440828c44902b29ac08289a4902302245b9480583ca51ea209c5150caa38bc41442eb8cc6190c20982ea900728f451247b9978e14949b9458f871a163a30cc5df1005090e34082428b1f0ea432c9241132a1ee428787ef0b1e1afa2b9c6190ae5200e0f392288edb12fc32983a90a2a265230cc6190eda1faa3fdc1d704c11f2609f8b1c8f4f2dc464142e7875230620e8c2ab0cce0744173420b925a082c580458f8bce163a3b6c7bb24611d16af4860c8c0b02cc05a86048e530d04737472180ea3fda368d28d26b20a0a2aed59718610c869178ca1084e4de20c1c1831c450c3e01693ce859b43fc708895303350a0e9c28f39203107e6141866d0ad607e400e86d925ca066c19d833d015a199435c8af30b8102b62f183b12b5e072405641f9850615ac0fc801d0db23a640fec19b25ae448a0fcc283003a066c0ed83190e420c3c325931910263f7c40d8819082e1f949468763288e2b14190829b2a925194a5c920b0af21db416681fd03f2010c06b855d0be620144a186d08e430a0c00e81db0ad640fc63d87210e52206c45d8ac88e531f94946944729522be2390d3191036) (ReplayFast.packedGroup 6 0x20bc3fc8583242207bc4a98d5884e3423488a8177222e14d40b783bb01ab3b1c40b818d019a1ebc06a87310e1a08ae147910481bf05dc88b911501be446429a84091d8e05167d486ed0f62207a06fd08d070e05dc0b780df202e48dc1f540df81be051482e80eb1ebd051606f8145222a05dc88b853b1d663ddc104c00319b9051688a816f02ee445c29d80cd077610ec39a40df831244540bb9117039a055c437872f0e5a4c249779333093a212c8888f77084e05ac82e80df0a461dac0a292190a4a069c886857f06361aea0bbc16f02ee0f84888417782de0f9c0bb41cf8006073c138911b10c244320bbd08d222a3b1c066816f0776443c7d486ed0f6210d20b7d08d02de000c11581cd1c3a04ac80b81771942444425295eb223105de7638209221e4454547910f222a3ea437687b1018a10d488887390f2105be76384930412443c0ab816f222a05dc6798f7682ef000c6cf817502d605da0b7c4930006367c76380c502de133c0ba817782ee256c5a344cf8412443c763803902ae000c7bb807d0de61ba44798c8b26d105be6cd8d9f02de05b464344938456073426d442585363efc762422ba22e07345df92190a46446488b84970b6644441db867d016a198c9e04209845644442129117041210940e69117177e243c53e4425839a136c1d6c5b907310e3e4ba85c086ff0f1c763422b839a013c5cc41cd8456073409c437b893632bc88c41d59f521bb43d8899504650736115911703aa44540e68305879e3b1a0e6c22b222e075488a81cd060a444491b91190a6a044c39c911322322f24691858a860b08ac88b81d5222a0f0c0e680fd092e124c089908d0a7627545e48bc116290736115911703aa44541bd910f07d63b1c7d486ed0f620c144ca81cc86f70eec115911703aa4454001847f07b63b1c888837b1eee432c66e437b91e61bb43d883678bd64232182c53b211908ce39c91128457133c242910f03aa445422f822b22221ce47639113079600e47d48369200108ae242910f03aa445422f83bd06ce3b1c01c90011f51075600181d5191657ac888911903e244648888497222d0756115910f03aa444c1b4845f00060eec0898cdd1eee00fc1c787930dda0eb20eac0030832112c88e84192476444424e81d5202d08ae1f280030e32444424291172bd6082624b911883ab125c91a91188397242488841b9847608fc122910116b642fa0d5cf3303dd0646061908100f9000e1bf8f771d8e441402c9119211a000c88a8a81035644040c882551dbd06ae02b806d10f506460d580a303aa08ca02cc059221e2a040018ec712b21bb43d886eb0e6206ac84680f3222a02ec88292390a5e1e740dc911b06a20c1202cc0591d8d03ce0c58189221a045480b405980b204e47a39111084a012c0d58edf0396391a02cc057211a06ac5408003222a02ec050811501e6049c88682ab03223f2409d80351e8e019488886e5080e109402c9105222601bc8ba419183560284079812705560454886908d0006445409593a5222e444c0378405000644540c89104835706ac88b8ec706fe3ddc8468003222a14ec8828057150202ec050837b2222101c115911b04e61e7467887a9000200d43ef8fc9030e082482e422b800644541bd9111080e06ac88b8ec7211a44141158a810b2e49b40008191060b0c14886419180ae45d40c84597800644541bd9111080e06ac88b8ec7211a1bb43d889a286f70dec88780a5192d0dee0d591171d8e423400191150a7644141158a810b2e256437687b10f3a265488d911306f6167c65f437fa11a3b1c0198a8124da1b9c99980bb014207fc03e8a6f1f9106ae0d58f7706fe44447638003222a101c54080bb240623ca212cf771d8e000c88a8407150202ec21287ad086614bc91c41ab86fe08ac54080bb1d8e165c88781ab1dbe019401a8fc907ce1c520d5c003222a08ac1bf91110b2e443c2038a8101761b9437687b1087214bc846910500064454203805d150202ec1f387a1221a23d488d8ba70356444c4ba8f06835709cc3ca805d11fa35342c381ab0ede20444bac5831dbd23d635e8e3c8f430c641a8917506c223d22cbcec722222a0405d803900ca1b9437686e90f62000c88a908d220a101c02e8a810176366c6cf86ab0872444c297842d20ba01ac0c39175039e48cc886911b0b2e4402270c4e10dd90dfe11580a51b36367c1bf47918d56444a1bfc3e106fe32da115c22b2232000c88a8539211908ae88c822b0f223dda212ca8108491e46763908d1502000c88a88170f5a109637488f284571094888805d22322a040019115220a42343d0911300de1e4488d827304551e46889836d211a4414763805d0006445488c8a810bce1e444ba910e8f2300e44ca87ad0f564a1410d879127da09b41c88a87235d25d6889806f211a441402e8003222a2a044ba887b220125d60258edf04aa25d23d0c003222a102454080bb087242347638003222a2a0405d80d5220a0294139826d223651548804425a2321e84553911306f64414139842522352a9e001911508122a9c3d687ab0f224fb4556910495630eb47bb4aad84e609b4763911b1502000c88a80f9221e00e41b491af0722086c5434aa79502000c88a80bb08651e8600191152232102488287a11d8e42340019115150202ec06ac0570f5a1ea437480d50002))) (q (ReplayFast.packedGroup 6 0x34ccada404f80fa444c0378035221e00bc207818d0116013c88b408b8c1205ba01ac033026200d4763808b20ba031402b80d500fa444c017840f031a01bc48491110752030c40793910a2a1f4430485f72235030e0ce8073000609ac05c841f02dd022e76380c500663f2402b80d500fa444c017840f031a01bc274846d0e36022c180872b045606c201ac0d50186417403980db033a3b1c03e9113005e103c0c680331f92000c02b8035018a019437286eb0f2a1e3407a873104d606cc05c841f0836446c888836d11fa14442f683f881b700bc80b84a50395030e017807d222600cc7e484e90185036601a926d25be394a06ac0331f92055c0b092051eed03260ab8d42809f3b1c02b83cd018a4b34075402f81924464027802f137e446406a8003065100be88c80d500060ca40198fc922323b1c01a80c500ca1b94374804f222200ec7bb802f202e062408d402fa232036401d8f77009601c4027911100fa444c206836d00663f247638035018a01943728795075e1964374805d096201bc0018d9b1b3a367c08d818701e6062c82e910d01e238ec43082e922360ddc2c4802f03761b2406d80dd1076042208dc07100fa444c206805d00de1f7c0e79104807700cc7e48161007503a60628ec681b3000c06c841d01aa03a422540d980fa444c027911106da035488780e901b21eac88a80cd0d5503a6887807d222614bc2a4911501bf01ec76340d980663f24021878f072215ac044852281ab0f9c1f4910f009e444488a80cd1d8e02f62708fa8809f01f488980031e8e443c05e9115019a013c1dd8ec71f521bb43d886aa809f000c01980bd1e8e109c917837d01aa47cc02740d5996e16cc213922f06fa006c0018033017a3d1c26d8ccb0a4a4bdc0d08f77132200ea05ec4270a92336a03ed08d017a443c03e911526821084211911122320ef429c80d481870364763407da11a03248f6807c817b00cc7e480df1eee02f401d8161211902f606480c30179037e06483e70096000c97b8d1706ea367c1cd82db1e0d0326019813a8137112c03fc507073100ee03f9117222a00cc7e4803b0136444c20283050321026e064809b222a42340ba8ec6819301fc88b911500663f2401d91110786101c0c8407f80663f2401d8ec700fe05da061c3d90e7101fe88a8ec719e6443c0618d9b1b3e0eec4df809b06e6320490a86f70f6210dc29792af0b4616642d9837309b611dc03f8640817b423403ecec700663f24062807d0dd61cc405e815702c20c9c7bb40bd8832000c05e83e9089502f629785490366063488c407d818a00cc7e4803500ca0fec9b4404fa22a013c1b983db0e72444c9578ec7019214bc90d87ab266601f47bb804b28a101f60198fc903fe423203dcfa901c22652027d10f222a14bc7638fa903aa1bb43d88995222616d4423403381be013c019811b202e03a403d911509463b1c03e814480f702f4888841b027248bc05e911100f600cc02780df06fa381c70e41398886037a08dc11b006604e20a2d0f11eed03ae01c926c817b000c0278cdd1eee00cc88b80bd0066445c03d910f009e3b1c24b911906de073204cc0eb1cb901ee0199117009e037c297807b2222026488a92051eee051476388f30dd6125c24e87312232405c0d2908d1d66231a0a2c07b222200cc1bf9116817b127480b409980f644440199117009e000c1e180990f5a1ba466e8ab0813301ec888803306ce445a03dcec700f6242488a407b82da3ddc03d807d8066445c1e788f30dda1ec43758731017a013c06f852f0866102488c8f5f0132417203dc37307b603a480b803306f6445a019c14500fa00cc652910e8067037c763816d1eee00cc05e807b222a152484691190372444c0f8905d01d6013c0a941f182b60ee20dcc14500fa1ce203dc07d028a3b1c03d8405046505b6001804f19b905167639111028a44544df840700f6443c064804f01be14bc0018d431eee33bc479414581be152488c81f1222101f626a80de80f7037c2978144809f367c6cd80df009e3ddc001804711d1013e06f815700fa443c763908d009e44541048174809f013c82e816d211a3b1c03e910f01be14246cf807b222e12141f181b880f702f40ab852f0006242488883c711e61b9c37593330e6206cc1d5818b2232443420e88cd220201ec882404fa11a3b1c03e910f009e037c2978eb30e5e1ba447983bb041209c488b83c72222149c2d6916484e3037c2428549171a44640958373202e129488842098a1215549bc8f47137d06e66fe839882df446c139910480fb01f405f908c80fb037c03e9017007e055c297908d031233140dc910480fb05bc03e8ec7039b417406f852f079a23cc375873101333acc846407d82ae01f488883bf007e05dc763407da11a01cc01f815701be14bc001807d0dde1bd43c68731036602640c6818b22324434213923b119a21848899367235905de47980bd1955037e0bb80df02df04ac88b40df82ee037c0b783df2222125c88c841d246905de06f816f202e0fa41ef9117093a444206fd115211a09c488c817702de0eec76380df04123ddc0ba8139034a29ba06fcec7222a42340668177222e05bc1dd815702ea3ddc0b5905d030e21bc39886eb006e42fc06f813882eb033447986e72666485206fc0e904e2446406f910f039a000c6cd8d9f02ea) (q (ReplayFast.packedGroup 6 0x4ee02b9129211e441c898806f031a09cc6a6880f0e56055c3868839052234d47bc411180ae47248e7916b215a4744065818d04e63534395870d06a246c48c6875b27f901eea6a80f500a6160c00f85e10a5e044430684df00f64ff48b5407b9bfe074c03d94251f520f2c677407ba25201ec8954111a39e477403d91e281eb17849e3801f02763c3c0298f151d5217842978ee301960444788860d09be10dc76687a900b609bc07a411180a63c3c75480cb022201bc00f813b1e2a06342c18f030e1603ec2d685b900aa14bc304854b1e2e09cc04c815719361f245868cf5002223ec1708e7c8133063441c809882233aa400f8f15031a160c78180fb0a5e154c2a784490a12288c04cce5b007e12a40f88e7301323a6a07dc01f052d02a67c6919711f6427c8ce914522ba4634207818d2419027634486c3022a1902017cc19005e000a02ad4bf003f17842d680550a42181400f85490c19007e2dc80550a42326c1fe81a700ce02742d585ad0c0a069405985bb196e007c28785e10c8a18342a392130152014c00892a70b064ac48548ce5091216c2054cd99183247845c0902900b21e9c1d482d10321016685c8351237d015602a85e1015101562d685bb0b72027402a85e101f61834300889f0d6e1af42d5805902221a8c2aa88b90d1232dc1fe8645114625bc156814900a630640bac733177505262c183851459044632285e1013a16e42dd85ad0c1a1adc34483a3196e3f8c48e854502222eec4e78b6b175d044634485e10222370413241118b7619140418e750b06077c680405980220bfc3878059005e306207dc055013a16e434486450a92151c0ce8f33029102a619793b70c1902762dc809d0b5a306400f8c1d0abe2cb41288a64813b02a42d6809d0b5a02a427b801f0a1e004495380fb2a2a539ca96935a81f7014c0548509295a151c02a851f0a420cfc06980b881530ff433680fb19360fc404781111bfa02a418b40fb815200442d6805300aa178432286890a3e14847f1819d067e199c2aa80b9256203ec62e860c81f74ab458592a912de0c5c31f889711a636ca054c5ad00a601542f0864516b602a4344851f0a423b0ca5680fb0892034a07dc89f12ce02e4774828c815316b40dd8605065d02762f086a30a8e0d7c005860c80ab16ec2dc85ad002a009404e81ed00a902762dc809d0b7616b428785e10c1a015496285830a92076c054409d8156029c29685b9004a16b404e8015003e05d435e81db03da16ac0d780fb129506be4a581af0363193c99d41af85664dec30f88cb23a6238a00fc01f0156029c29685ad0d12005401285e70b76143c2f086450c1a16e42a48547190e01540ed858303da02a618a8027015648bc03880730152193c338881b251a0ae49bd80fd10ae230c46540a9804e02ac917807100e6263c4b4892123c223b422983a91eb22f0202ac0a9004a083401380ab245e014c4c787331241007e2f383fd0bc2183474985ad0882151c02a81b3003e06bc0298b5b036206ee2f085bb00a618340ed85ad0a9206ec0d2813301fa072c5de94e705721d8441284bd0cdd072e92b931883771784ad5860c83671a243698066836314840ce8967051a21a20d7c5e10b76179c30685ad00aa151c00f85b90f923664596952b09d6493202ac5e70bc218342a485b900aa052617f8a7c80ab179c2f085b90c1a151c2a484410b5a16ec1fe8645033a042c0a4852d0166069c0d280670dba32440d781b319ca48ac07e883704be076c2be858303d6122408c95c10c9206c499e829d00aa51ca0dcc3a90f4a3c4a0d8cc19036220fa0d9d2b1041a26c412f41b199ca264c1d486352456160c07e8489170e12d46298c00835f32444728253035d05262f385e10c1a067422081490bce178474985b90b7618340ce810b0a8e11043228307062e1b720d7c4e513790676290833f10d106465af85cd1639061e58e8be514aa05de2af825082eb227c029894a82df158c2c2416d85ce2eea0afc15f13d505164ed8b1d101a2f3a06ac0d50c6904ee78a840f1e1d04e68ac8eea823707940f08a82821328445059031135d03ce4838a79035a120a075c6550a2a113c259868123f200841218799170a20a40c580cd0f8a102c13f911f095903a60d783231541037e516805281bb06b49d08675063240bc41140db8402000a06cc051073a133485340d58752276a064c1051405030e2ae8c50817f3bdc10c916681173e2c77b407d87b64aba027c3cd079e434c29390d6808714240ae403b842219949d74035a13640e4abd40338c9a1cf2017c201158d000e001908c801710ac0054003952200bc01a91150a72033403e9113081e063403782bd0086443c001803b0066369c0b74033806a26fc3748035222a03340198fc922723b1a01dc035005e445429c80cd00fa444c3d6921a800700bc01a91150a7201f4889800301be443a001c3bb006a00ec7bb802f222a14e40c680331f92000c76380c901b1010e03e9113005e00d488a853901bd00d6017818d00fa444c0198fc9006a443c021808b009e02fc1dd83dd1d8e444406280650dd2250a05fc08b005e01f488980331f92030c7bb80bf03fe1bbc54880f4818700d4061911126d2022c0198fc9006a443c021802f031a01f488980e912861ba40328ec68187000c6cd8d9f1942006c7fd8c8b25ee) (ReplayFast.packedGroup 6 0x111445242db855a007216ac0df04fe0a3400e8297034e16ac15642d18c6e1d6470342b5851a09fc06f84b1056a236c5ef82be856b09fc06f8297096229f2156c01f03dd0a36008828d04fe037c114815d003e0a569728f50851b00e4146828faa2a1d02146c64f04fe037c338828d0bb6007c11489e516f611ac60a428d96fe037c13f822913d2307c14a8b2a84ff12dc5f9827f096e553c01c85db0e8109fe25b954f04fe00e461c94d70e8109fe00f80df82f2037c07e811301e2088632788e681bf12ec06f81b1964a06060ae81db01c706c49bd40df81be038c01c8741097603fea4a8c0881bf12c46ca850b01c600e40298e8503b629442e183150302116c22c80de807309fc01c8221096213dc9c5902101fd088601c8229051a193c338881b0fca08848b4428d897a26342dd8fc684ff007c01cc20b298613dc258827f110a044c24883870c9e2bbc01c84bd176909fe25d94c31d0a54a415a864f070e2bbc60241f1a70a2c9201fc03f03e109c610a8eb884d7197c4dd42538c461872128c29b2b1a0c949f182150ffd09362f181ee848f4dec59242439a5a3b9a119c5590c3108ae2ac92c903ca4cc2110c0f1288d08263f3954683ff04140efc1e505723324239875e83ab493434881db0eee2a1413041cf8fca079440e41cd896a163a0ddc62f037506be05a81ae8397193c32e41bb8c5211520d9c315071506be05b90e6833b135c6ab8a7d0a9d06662808245048e53f20c9c60912721afa0c8c01f1769063e0d6820282db2ba41008c18829f053c2dc8c0a829f00740ed8fed157d052693a8b2482773a3438b817a82230c6475840fb8c8a4fd207acc771f661cda078c1db02b903be0f282911e460882054d28d2591029e0f28c588133029c3dc88d080f7222ca77406590a24adc1304059803e170201ec03d0d2101562dc8c9a8073160c029401f80aa16b407d8065013200e400f805303b645a402c807b188e2f9c26180f480f756fc59084651635016650995bf136d007e00f8065007202648b4805303b603ec03d8011290602a418c8059293a2cdc4068c2880f701940298039003e076c9b98ac50ca252a402c934e8073026403280fb0b5a0154077803900f61a0c078867510321efca4e8bf717e22facae88bae81eb52746218331167503c63478cc68073007c258854f00f61a8c03280530132154c41c844901de00e41d280fb0b5a01542f080f10dc603d40f4877b201903d627b80530b062c2c17881531cc6266c5028bb924ee086452b824d163d03c600f84b10aa61824077806500a6160c01c80fb00aa12c41d288f709860efc1e38acd17ee273478540ef80b2019402981db01de1854a2040ef80ca19bc40d928d00a6076c07d807b239a4dec59040998b72026464d407b8b5a01ec04c89e700aa16b4032807b013203ec01c8461015203bc1d4803881df274c4ec8463135102a604c806500a6160c01c8055003e520c33386bf0c12273c1d2861d0c760b6425286a081331a2403285ad0b72015400f85090f9210f467a407b8b72326c01c85ad00aa273c1d489e680cb00e42d685b900aa05b202cc5b9003e178425885530c121afc36286670ba60bfc82240398072016402a85ad0bc23244306405980aa267a01cc01f0072100c9a080650c12343c0e9840523c500e62dc85ad0072306407d8055003e0164304807b0aa602640378bbb01521884078863b0c3a0184077812d025e086413782011d16447c73940f18b5a137c1d395e88153160caad95e90c6902662f093c70b5a007c29791731e1e42c48ee80ef015101662f0860d0b7216b401c8c1900aa007c99a807b0132015c02c917322f245ec0378bbb01de03c4961910712a2080413e858322ba4c8c696812d261204bc81187091fad03c68bd913b0b9e307202cc09900ae01ec99a85ad003e016485890b7217201bc0778273043608649c89087211e1f4437192c32146425c356904880b3026401c85ad0b72007c02c821b043243d4897919d0dc63a3417b91bd06a22e0202cc09900f64cd407d85b9007216b429780ef00b202a60548219225102a696191531bc61cc4386821b06a243bc37191b680b33064297821b043202a487b9131233e1b8c74682f700b22e02054c06f00ae54dc13993910602203c3e887a30152318c2f4851c8153196428c85f50b9617142c98e0117e9026603d9335007203ec2d685b9003e14bc7548f151e2e3c3c77180ef04e601bc60e85cf1db64b0c31a8ecd0b06016c7818b0d02ae026203dc0a91d52032c7714039803e03d4a6a807b0c12019401c80a9818e031484c406580ca103c20b91de80cb477420891e880731914385805329aa01ec07880f500ae16b400f852f007202a485b912f22f21b8c8de818b06a245d4395870c80731914385805329aa01ec07880f50a5e007c2c18609022200e403280ef285903c6034806f00d63e5483d88391a1a05cc12d40658432019413e917a81df06340c98199032e413c851900901e24b5a032c0570fbe0864372872b21320194386915d1a5a0d3c097812d00223f5c81182bb223d02a6297801f00a6160c07a94d500f6182408880570afa076c38580fb0b5a16e42f0864502764b0c9588e8d0dc64554059833f1796326c41c929f01520b7416a82df0c8203bc0a78133143a063c3668317101e08ec7b68d352131))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc04982fb20dd024e037806d012651a4148913c812701bc17d91868003233c0038067012a0d144d5806b00de01a400088c106360c2c83a8f930ee605c40b987f51bfa262c6e989988003001c0338095068a26ac035806f00d201b46e6831f0eee41d47c9884502e205cc0b58fe7214a0004057926a800301ac0368dcd0eee2114000926311610006035806d1b9a1ddc3b88767063e055c32b82a30126000404b94c30a66117c1b540978d0e1a442ec8b46812b01ac462890d120622744058777108a1742033c06b00ce143c04b8095033e231444e880b273e146a0cfc00500ce143c04b8095033e001c1bf806b00da4ee49d886530cae079c4a085af1169067e035806d070a21da04ac00700ce143c00280f7012a08da07bc00510f20d6c4624095812e001404a8231000e019c21180f70f0a067caa340f780d601a4036874b26b237349b8836c812f001404a8231000e019c211890d112a23c404b80f7033f0c64295904281ef01ac0368aa8812f23c444a890d00d6230418d830b26b21e14aa34095800e001407b800500d601b404a887924f6231204ac00700ce245c035806d012a025c1a28899064a419204bc06b00da067a04ac50f00d601b404b406780da08b4033809500d23e1c0b98dc9000e0014103806d045a019c0038259118a0b0c1a28899064a453a161c2fb22950966002800700ce01b411b806b24f508de035806d10f221dc44a80978caa4ee2033c067012d081e0b88206846b227418f889881ef22541ad88f080cf161c1168095000e0014034806d108e019c07b8515046a3e0424b83a91f0a1364492423582e205cc1b7820780d601b444a88f12762079ca90898a80cf08b404a80070b0e211c103836f00cd081e034806d1f0216347ba820713923dfa103c391040d08b61c58094840f1ab448688f10636230204ac005012a08d411b80b71f9d0256035806d20d601b40358007000a01a404a890312fe2c9444689771b9a17743b984e30b7229e4127409580d601b445980050296025483440f780d601b4481897f164a45f4057c653012f16cc4a040958a72411a003c0050c861a2432f80072a7a025404b918f19da03dc05793d881ef01ac036906305ae1ef204bc095000e001432f864300d601b404b80f7033f0bec83140f78d1202bc91040978cbe33b204ac65f000a33b40038095085a463c61a819f07220d0a003c0050cbe01ac037806d000e33b48334007800a001c04ac68900cf190c0b881730e921a92003c65f00de01a40368ced1f050016037806900da019c07b839d1f063d6c002918f186a4a6c96b4005845a019c1ce8f5b00d201bc0368f83000a3e4cafe88cc800b01bc1ce806900ce00147ce80f704b23e6a002c06700d201bc1ce8f5b06923e4c9608f4901ee3e6c252849b1f2a3e6400284d924450016034806f000e001404a80970b0e16a47bd82c31a06081a116c067073a3d6c037806900da3e0c05b80b504590e7607b8067073a01b403488b325823d147c3923b094a3e021cec0f71b22522ca278da9071603dca45806700d601a47b08f631eaa0966356897f0a2225b207bc06700d601a403680f70342069c7ad8f4f1b22497c29140f780ce55f490f864300de01a46708f5b255203dc52480290c821494034806f00da3e0c05b842b084e159c12c8940872301a403682fb1ef90966694820d1ef5019e1c880671a6201ac037806d073a341c12c953f20cd0e76494892f00d601bc6a987cf0eee0e6e7ea88ce8723019c698914d00d601bc1c888f112da25746a987cf0eee3f521c8c0671a6245341c8892f00d601bc6dd87cf0eee0e6c7ea88c4873701ac0378dbb0f9e1ddc0368dcd119d0e46035806f00da240c4af8b2517da515c6e6406782e6019a0dec509037a019e0338df28717513ca3592a880cf34c449f836f0ef608e403380b726810dbe69892c100de01b46888dc50de248746e441bd80de01a403681bd1a624dd466b8dc5263a48749bc41bd837a110c26b836f0e92570a1b7c06900da08a41c5835b11aa232425a836f0b5e237c1c68dbc871701ac037888310ee3f543ba87cd1aa622221c2c8750cae4ee21bfc8c5113255bc478436f919201ac034894117860ea47cb817120f90d9e1b3836f06fb135c15f4377803e25521b7c36706de265c6e988010eee0dda1bdcd530f8e364a1bbcfd511d50dbe00f898686cf0dbc1b3894886eb370c7ea4367925e0afc26c84d106e61f3c3bb8fd506e61f2c3e187b711aa23242288511246227741b388de86e701bc8fb436f80d601bc4bd895f057e114c26894c309e61f3c3bb8fd516490db62dc88de86cf16bc4a0435b9faa0a743b8924f2a3d0cd6784853127fd0cc619a846e86530cf42f188a0864f27ac5c081ad181505564938155042a085c4de892b0c6909a6994826886470bfc01743078d3e098434f8e9704d1099e34f81f304cd0c1600b802917150bc68ae918506a2427a174c20d256227ca173c2d70c71061e0c38c1885c332bc2db8cbe85bf0e340ff42dba32a09a2126c58104990afe17e82be85ab25cc67e94d281f703ec06d42bfa4fe41141b042b58efe27441e683c7224109fe13f91e723b20f0478f427f84fe47441e38f0c84ff0efc1e68f1681f746241ad40df81be09fc14688b9052e107425e82b505ee234416a82bf05b6141c07d85ab0112) (ReplayFast.packedGroup 6 0x2aac0ed8b0b255a054c1da860d04c60dfc10594d5007e051606f836e807f1b1418c8ee9183205141d48375007e08c489d403f8752351c1b98f031cb63aa478a8f0f007e3a6a1b9c3a906e608649388a7a86ff007c49c437b8d12545a1b6c36d06ef18bc35f86c1067a3ba4468801f06b6178491c83b086db3ba400d85b90bc2155c00f835b0b5a0ba49ca85bb15564e8c1da81db0396082c1b68319067a183449c92ab0c621234258836f183205141d4837506e6302a1bacb4518c627fc53b822522050dce1d48511285e3c521b7d57506d50db600f85e10b761b1449c860c86d749d45a6905286cf16ec26d435b816602dc19d860126a50d2602981db01c62d321a1c71116410c6ea918640861713145f64165897e05942a1430194a2183c30d933c85db09442ca84a106110006000911e81d7000407542cb8002203a161c00116190af600082ec8523000415e426b80024eb212cc0010da90916000870284830004180423f80024e4211bc001104d08d60008754846330745328225165908b612d8834843f1d4c10641ab8a3e2382077c5650ef5039626882be8127177c78c404f843e039435381e5009e02c404985df1c561fb43b0856b03de16cc0d583bb0c4652ac55280a985220ea486a40938d4e013c07280b10cbe024c02f867b26ba0a7ca6181cd14d1024e35380e503ca15ac0f7804f0ab202c42d98911143602a406d865b012608043f8867b0b260f1c862404f8b6606ac07286a7016215ac5c98a7303ce07bc077829121a219ec7b3804f146d081e3bc938e83570afc0d5833d040d06ae17e85b3045a1ee448880e5035508b632f929484430afc103c67b06c106ae2b581ef1dbd067e33d861c82cf148433d855281cb059c6ab85b301c9059e103816703560bec072c1e5033e4c540724207843e081c456903112c9087e17d81aa840f55fc32f8207016e02942ff832914c5081e103867b0355081e15f826a837b0eec0de835d0a4208120dec3bb037a24e4102c609291506f632f86890c862d4426b935d252a0e8c2248d570c12497ca45886d0a8e06f412f8d5f25ee2b3c01841bd9d3239748e1813283570a7c35380b1077615ac1cc85b30c462fac9e68bfc833f17e47158bfc82e73f34082944282cb0e3430b868b0ae502c660180b102ca02242df8c0082cf1e6c9c741658b762ec2088cc1914022d14615882d0cb204147f987b3151502c60b280b1022216b45e6864d02ce523c40c876307fe2abc14d8201040a0b2a0b3c0b10b5a2f343268a4d0ce2206c0f0928d26f62c4a088c1650b7602c60b3808901622fec0fc83ff1e8613e44028a74816302c40fc8ad911760a6c40d8819251a1d8ca8f8a710b6a16ac62a8111167d05c60b5801c82cf007c044903f02ba007c0b381f902d70ffc0f7416783b6007c59f89fb053a059c61284b7056d059e00f86890c8e141c0d541659646059407181db00a62fea0b2cb2302ca1a1c7a185f90e0a076c0ae8a5b2512530c3a041659e86193c338881b251a4dec0ed815d0022296c333833f12c2334c5a8888681cb52a4072411f8ce2206c946937b164503de05180a5110d02be412948e812f244406d4095820a0882049c2010152079410f406f80de09041228db880df35cc11f8d7680db079463e406b98d208045714069823e0ae2033c667158d001e4f58e7b17750006000810326b20e6a002c01f0a190006000885d000a0d9c003895f1202358438f93471faa2362003c367000a2524033806f000e240c8fb87cb249e3ffc44e92c90b722412003c00709fa00144a4806700d601bc034845309e61f2c9278fff11624b242dc897080d313f4035806f1ac206b438f872524b21e246bc84f080cf019c002836700da0414034837511b101b64a78bed11fe0dcc3e38d6080d301ac037806906f5019e000806b00de219c4318d530f9e1ddc7ea8854800b0004002806700da219c27d886280db13f4281894e80cf252400284f70992153c287800100ce215427e88d880cf2524000836700d601bc7ea83750eea03f43e68cfb089a13d4433890102c6416c049400592920004035806f00ce141c264854f0a1e01b43e784f111b200141ba406d80ce000439387771faa01ac034806d10a9019e035806f00ce1c8c38f924f24b202544a4800110ce253c0828ec50127355c4554067800201ac034806710ce364c4a7406792920004035806f1aae019c43188531aa61f2c92792c90125019e035806f00ce025622984f280cf25246ab87cb249e019c45392c906ed019e03580691b25001e000806b00de01a4033896d10e2001c1bd895c800f001c033897f000221c44b684fd00d601bc034845309e61f3c393806d82ce001607e800480cf001c49a892f00ce0d9c47c84fd12920d9c035806d0f9a210c28c95931aae34fc11a4093803e21aa033c0930f9a019a049c00100da219a033c77500cd01b6035806f1ba1001e036836700d601bc034800712da24340d6845302c9001e035806f000e358438f92591b7624ba036c00110b9019e000836700d601b442a8dcd10b1001e1b388f8800b141c45c84cb128a2db490283fb0a9e3fa47ad400192920d9c0de80f70002019c003800501260bec035806f00d201b46fa8f8f20de451c0b99469230e0c7c10340938002019c003800500de21dc04982fb21420d448af409380d6)) (q (ReplayFast.packedGroup 6 0x18e2073c5ad0b72014c60c91e107521a8c03085bb0bca00e401183b5005e039c086807301dd04361cb85c914a503be0388a1c81cf16b42dc8053183247841d480610af600bc1a086670b76179401c8023076a007c0128029055617240a6819301ce0b9c0ec40e784ae2872060c6890bca19146f5830704c211ec0eb4061805e199c2dd85ad0bca00e401183b500a6007c2dc800503262eec193891a807316b41d391370b76007c2dc8038805f16e400282ff0bca007c2d685bb257e014c2dc85ad005d001697e806101ce001404cc331018100162f280990c1a001453040e78bca0264306800500aa0c4405280bba01a0a1404ec01925ee09a204cc5bb000a0154188801f0bca02ec2b289370132029411c900c813316ec188801f0bca112c2d580d125d5018604e94d30176159404c801f0b76018205dc00500aa160c9029206813b16ac00285ad0132175c0a84099800a0c442f2817b04ca015451192b90b55018649b8238800b01842f28689000a333497e85ad003e191408e85b90b5601d40e5835b02ba076c0f581e925ce037c418810d0cde15f4306881b0d724a3418d40618bca001497e85ad0c8a04742dd85b90b560cf403a813b0132183491186b90016227ca6a8bbb017601842c1848102a9018697e85ad0bca183491180750276007c0a78645069e08ec2b288dd054215f404e8e7d0c76188403081d30a2e09bc11a4099800a007c322811d0bca1a2466685ab06b604349739207240a03ba002c00501ce02640cd40e7803e0d6c97e85e5024218342dd85ff0336229407395ae8243066c00f835b0b76039c2d680750276324400f817b0b72160c5df84db183206e45dd40998632007c03a814f0b5a1794002805303b607a404c94d3085e035a002c645000a0472086cd1302f5039e3bd92e70589035e33681cb0ce220643b1881b251a4dec48f8a9524c22d0204cc33d25fa422c44f4093a5120002048c32505361e2c3b086e1273a0d4a03ac3ff004d00d60f38092804f16e404c866700021a243228027006a15f458592ad1f8900d601a801f067e00042dd8bbf0b5a02442f0807481230094980808f841a26f2013c5bb0cce007c2d688ef004e160c322863f03b600045df8689067e0cb435a82d32766023c04840278bc200d431e802700eb01d406a402780020054013930123b5035619f8667076100d6333801f0b7616b40008bbf067e1a243228341290606944518ce5137a00d491540a986820bd4a414099803e00041b340918bce39d40c3408f800216ec00f85b9177e530c327836e80eb028c00085bb003e16e42d683a7041a00e65df84db1379008e1c9816e800316ec2dc803f000e178400f86890c8a16b446b8383004601d40ed81930c1a1d1401c808f244a0fd423c88030c3a1884030812d05fe3a44137891b0d42339415d81890002002c0e9863a811f4c0435381ed100e012473a88030c3a1884030812d05fe09bc6f386a1057606141a080d70242271c51880e68073023ca7b80390c9e49d458740758bc216b446b80230b7200fc00f805313e6064c5dd860d2bd20d32011c0070bc216b446b85b9007e007c1cb83931496014c60c80230122026441a8d1700ea1834a7b92390e1e023c17386c2813316b42f088d71496014c00f8bbb1832299404c8b9f03c202a204cc3a9097224b203ac05302e9008e60c8a4b004a01d401180711242224c10f83a912a23942048c689007e191423b85b90b5a292c00385c905fe150476f408f801e2ee43a08bba807f001c33286670cbe17842dd88d705fe004401f8e8d064500fe60c8bbb0752437c777803b84364572003c007072a0e5c00f86890c8a16b42dc857b1496014c01d86310c7e0d6c48c894b1c9a084433587b8807700fc2d685b9000e0e5452580530bc2155c1cb8091003e1a24322835b00760cb46748c19255e292c2ab89df01a900ee003803f003e0d6c34486450cce00ec1ca85ad0b72292c02992af0bc2155c1cb80911296023c35180990bfe18244bc409998320354306835d25ba277a047c5e1000e16e41ca85ad1496014c00f835b0d121914333803b255e023c3448edf0c1a0d6449c86c4811f16b42dc8c190bce1ccc0c3403f8bc2001c2dc857b072a16b452580530c8a121c1c9847f1296007c48c835b0d12043401f86091dd200ec0ec86330d820d641c7403f8bc2155c00385b90af60e542d68a4b00a619141c9894b003e0e5c048803f0bfe183201fc47f12320d6c24292af14961a2408680d3114a074401d81d90c661b042f38155030d00d6026837a800f00fc304801f007e17fc2f08099000e0cf42dd868902a616b43228339006a155c67485e7022e16e404785ad003e0514029834d030d05160e5820b03b652b40a2815f030d023e4198de6800f00fc30485bb007e007c2f0835b0bfe054c3618525034a16b41749223247206a40ed8557011e082c67485b906c20d7c3518263091e124467284b103960dbc0038c1884c7076c01f85ad2446007c1ad82e90bc2155c10585e7025e3a041fa81cb028a061a0d4c5e70b5a014c2dc818706c20d7c73a812f0581054e2f08557003e00fc2f385ad0c5e192435c86b70cbe199c2dd8aab11a2488c0ed8b0b02a652b41058145030e182473a861d025a06a46f3403f803e0d6c2d682e91dd217849ca85570b720db40e583770b76) (q (ReplayFast.packedGroup 6 0x5141e7800f0b6a0f3c3238bed2986191432180371f5244e415c81df0ec231b4057884c828b191c29a8bed191a329c0948c9519120634082886e827714d420486450c8e10e41dd83cf07923e22091c1230276326410c8d6e8277086c4274123994635dc10b8d9681f7191434e8699038e03ea037c06f19b2333c11e8cd4821b328c1e68dd481f735640f74091861e48ba031c6450c862a7450b83d0801f018c2d9800e810b02443484063976e003c34b808500c5030e2c380fa811307941764085810a2ef400785b90111025e2ac832b0546194c1008a390ffe1d943b48f250fde127c2c940858d1e003c2dc8bb5010a52243f192010faa1a3c58d8b1309ba529a042c00f0b722ed414e868f17a5003e5dd8085012e0644007856b0ada206c18e8796812f2eec04b9021176902160428bb5012f2eec2b6881b251a014c8ab8b0e810b2eec2b6881b0ad6003c18e87972986261409b8bb703f62c3a036c31f050501a6042856b00d2022403694c3071a00fc0ff85b3039a283a036c56b01120e340308c751422469c0368d4880d301842df8c75010a018442f81e500d102160428061188a0bf40618ad30b66025c61f40c380c2311417e8db6810b2fcc042868b00c200fc0868c75175628440d68a4f0f0a1f641aa83190d86143c0618a42821b15aca61803f021a04142d985bf141e15bc2c78088821b15aca6185bf01120e340ef4085a9860214085c1e52aa23c9a042c75d0ec21fa4348861703ca15d2030c061298615b440d928d0f6a042c0868085020a15c4313408580c2042ca61812303ca0212091c06100ce042c2b6881b29861e5c2ed89e8821b042c2b6881b00ce0184a61810d0fe627d2085c10b022701dc0178026821715b440d806700c2530c0858b6b021b001c030803f17da2dd406f80dc8217282434194910f2d03de4da80f126f50216345830080cf01dc042802f00cd02b6261830a810b0184a618085040e55d40568b27053a2fbc6079299182102b62b6881910361e5c2ed8e6517e62cac2ac80c0810b019c18a84570bc60cfc01f8085036602941d8408580ce0c5422b833f007e02b2033c061298615b440d80271a8228cc7a1958280c3018403b856d1036019c19f8961007e2d4400f8509062a06cc22b80b9134e021474f406781ee1f9400f94a300ce55d43cb4067ab4e533c033944681ef007c5b380f72a9e1e5a07bd0c31e462962030c007051a05740ed856d10364a34030406783ca430a01fc113021a00fc34486250746197c33380770cca306408580672a6e20b407b94b70eae3f3408441138cbe199c03b86651832042c0339537105a00ac0df810d8cbe199c03b8ac68217007c01f40f7807e007c32f86670cca03dc60c882d15aa01d461d403f807e03de3338077800e0042033c5590abe31f201fc067007e197c3328c190cce2b541008649005e3114535855f2a2616ec3ae8983126500fe033865f0cca306401f86670c9200bc2dd8077053654dc22780f7146a2d7c1f6951281ef113c10080f714aa2a241d4855f1e4a1fc42c940f7889e080414d81e12c02087415b87570ec63fcc930855f063228440cd8baa80ef2a7c57b802f0abe288406087572c01019e033865f1825019e033865f0cca3064416807586121a2c11540678cbe019a01fc65f002b05e45124007802a001400a801f002a00fc00385ad00ea16ecaba820b00a6076c56885c32aba0dac36794b2800f001c00a403f802a01d400a80530afa0054029803f0c8a1a2403b8ccd161603da03bc01500a62c2c189803f0c8a1a2434f8b8900ee044c4a940f78d12254c52e935e807f005400f864901be005401f94c32aea0d246b14015802a0cf42d586d8802b005436c40d7a49219d200ac10d085e03dc0b8810b003a076c0cd8319002a192433280df01ae052200ac10b021a066c00e801502e204ec34f812282770cec0d792e72b5e2292091c10b023a4aa400e8015062625ac941825d11420d7a086c5ab0216005408680a5113e534a08ece99003901ce189812312d500561898073004a0054038826702fd04360859083114903de085831321fe1b6408680f726f2147c4a6835e81ef042c0b886d9021a0b3487f854901ee047436181af1151047608586d9021a406c04385090d121894116801c821b0cf40cd410b821a04740fc8e6901e2042a090ca79048d042e06f866f10364a34085411d82d60572086d0bd0e7e23442fd86030cca057436c92e70622178ca698ff90651042e9bd9479153103be017800081cf3a6c0ad8e5a81831964199402f800a03042b6881b251a00bc0ed937b003e0a342dd85ad0ada20643df8b0f1646119c7f78b28818316e42dd85ad1832307400f8c0b165a157c14e8bbb09823002054c99f0c19023e4f1851513d901869bd83428073199c054402f8b7616e42d6801f005e00e418a92b502160e9c5df84db067e023a01cc5b900a6007c60585b900a616ec5dd85b900a600bc01c80612906143c9d985e7003e538c2d68c19000a0ea425c87d30fae0c9c29f40618b72014c610801f0b72014c60585b900a6001400f83271702080c5964039803e00142dc805317020c9c00f85b900a60c6401c835518161e0c9008743184100e62dc80530b762eec030857b005e199c34485bb0b5a179401c8023076a007c32280c101ce12148f5819305a6) (ReplayFast.packedGroup 6 0x157c0778110815f007c59f4091812230040038c030c9603c408f409181860394a6185bf001e02bc15f84b105f2031c048856b009e300ca8a85230b6600d405e8515184e29a40f283a921ca467418782d4817b0afc25880e50b7e003c048804f1806030c06394c3071a07fc05e4091857e12c406180e50b7e003c06380c5019e07040828090819f16e459f40c793f22fb459285b906ca312a061cd57015f030c0578c00818705740ed8fed157902be15f84d70b7202bc06180c515b222044fd40c581ca16e461240c381ca530c17e80c51596013c60186810b66309c1198a690622030a062c0af009e300c07294c30b7e003c15f84b1071a02f40f28d48817b1db42d989fc815f0394a6185bf001e27e456b817317d902a62dc8ad8812316e44fd406f94b600bc5fd4063982a511c60f40598f021f44122826b00b60b2202bc40506d2433a01cc3c9001d00de3128039006e015c30486c080af024401c4037806e016401c8443083a069c2924039806e1a6430680390d7a069c19740398d3600dc34c860d0856016402b862b0d3a190c1af95a50a4a148c01c909505fe03846e740578c8e016402b8443088e00dc20e86250d3a190c34c8063015201846ed81690e2e00640e38261106a01bc532409181220162031c05900ae110c22380370c4a1a640318f6b015e069c36080a8815f035468a40a980b2015c048c4430a4600da031c60900af018c02c83bb006e143c322869d0c8e1a6430685b509be179caf481172586098400c802d012232646c48d771b0a49946b98d7b00ae101c16e82d71a1235fc0ca92330dd20e8482640918c8a190c323802b00c20242031c05907be018a048d2a70235018e34c860d0c8a04ec738830f0245016601b800f00b202441e68063015211c43a6810d0432368a031c059001e02441e6806281531a6430680f91f61024602c800f0c8a190c323905f195a037c5884059812232f401b86470c8602a4658800f20be32b41de80591971024601b8091015e02a465a8e16815300dc34c873b0a9202a2057c091006e190c32380bd015e01646f040af812202bc05ec699015102be32386450c86003c5888061006e02448ff80bc8123003c01b850f0c8a190c32383990122018c1e583c11622387c2a494c301ae043a031c00f0c8a191c1cc8091006e190c06780598a92136a01bc6450c8e02bc031800f00b200dc1cc809183060f341e38e12806f016434d854f006e024402c8063015e402c05ec74d043236b2048c05900c6003c32286471bc20e64086405980c619143238399006e051403180bd015e031c07d8059001e35441e08d5d0c8a190c2e085a71a950166304800f078219143218647162201640c68441089214bc02b80911c5209cc20b812f04360b2c67c8d8502ae05845118cde81231914321800f0c8e2c440488417081e38cc23a82191b69024610c809104e609b46da812d1b9502460c6852f00ae191416581570122057202cc18d018a14bc25880570c86375c3048de9082e04d4120873102a6016442d8587057904d66f48fad04f2365c6dc812d8b4e4b0a07dc0630e75031e321864709b6031c2208dd50c8a086c0488d82818f384c09684a51a3102f603180af1bca191432182190b8236c42d380bd1c49018e01b83e9006e110c3218647002a00dc3048e3f029e388c0318e091bc202bc06380571c8616d415e858d1b5a4b0c07d813480c718940a780370886051430486bf029238fc7118063094a3492031c2d900c505263238148829f0f7c01b4145806e051422183e90c8e37e40a4c643002905166e780af006e1914323800f073237bc1e08df10e9a038610c8002817b1914323800f07820e6470c40af806e1a6c3218647015e32f405e854f177d02f6321864708860052057ccc1015e323401b80bd07ba038205ecc8d017a03862528cb0817b191c3218645073232b4009800f096210bc1d2856d0f3e0f52057cca7198200dc34d86430c8e04b40948cbd192a153c644853717da125c2348bbf19620f5c6564037815e00dc0a281491bba03846908d2507c20f9c68d80bd1a3103860a48145077603841f3812d1bde37ec6fb8d5524b63ea2070c1491bba05141dd80371c6e37e471f84090252359467f843901c244e20a4c0af006e323489a8cbc828b00dc34c860d0d36190c323899f028a44fc65e4145801e1a6c3218647227e4072067ce131c2a0f1465640af8d32183432280af061e04ec26f80cf1982053c6f240cf894a033a09dc4291925033e6eb8cb104323692057c0370d3218342f386450d3a190c32381230b424b0c7388261015e00ac030811b109212946eb821b196102be6c784a51b0900de34d84b10a9a00dc7de80af0936363a057c4b1006e191c34d854d0c862efc2da86450d321834187909b1ed100de05780371bba033c65140af8d3612c42a686990c1a191432186471c72125c5df8e1f0b6a10a40e28fbd061e362201bc69b0962153401b8cc102761ebc3988144806f02bc1e781490a6a04ec3d687af0dd21cc47d48037227205440a98ceb025234120a9c18d0e19054632286471bde0c0c6bd4149879e003c2da869b096215340a48dfb1bca1a6417b8117029f08646d841498c86191c35d40af8c860d3c0578de51a4e37ec17f82d91ad20d4470640af8d3612c42a6853502761eb43d786e90e62)))) (q (q (ReplayFast.packedGroup 6 0x1a2404184d7057e486405180b900e2048c05440b98172522c92f81a70106135c90c85b91d323e8c18782e101461d6c34486a7244202f42df800f0486034c026813281a7003c15a827f1d3214bc0f981c901ae053410c8d4704fa39f44ab80d301da08fc16187d10ea2039a076c411082a3c3a069cea11d560a4c75440bd87ca4f9a05cc6090147028c04180b9061e0b8409d948a817316bc2de86228147020c26b80950b0604741dd89a0812b0fd41f5800e8107197c041825f022e025405184d70a9d028e29081aa812b1124069808389ae486415f80950d3e1a8c13087210246059c04180b90a3e154a041c4d7057e486439080950246059c34f86a304c2028c041929b1f45020e39080950a12141c26b85b3057e486409180830266154c90c81670cbe1a248788e1d1aae03b465f8111001e02f407840b9817221b4ac041238a12197c06888370a8e1b0ca45841f0dae36bc018409589ae1a2406b81230239021e00c80170036021c157845d0129048e09192050aa9048e6ab865f0776153c28f868901de0afc152811f856a26f431a893d0d1a0efc138411d8b7e003a08bc69f1d7d01fe03f8554822316f415f83eb0d523e8c7fa80308127024c64d4037806e248a086c0370ff501ee01b807a81f700dc30340f9806e323a078c037126103be01b891281c700dc45140e1806e1aba06bc0370745033e01b88d2818f00dc4be40c5806e222a061c0370a8102f601b8d00816300dcae040a9806e096a053c037190d027e01b9224812f00dc3524095806e1902048c29d16c5021e00c801b0ad10176218823d2b99004602e8010810b132c316405d8db207e4007808500ba05740ed8087098a3fb4571408782ba076c00381f9010e51e4578408782ba076c0fc8dab10364a3472b405d83f202440078085023a07f405680851b56206490081f900ba3012042c085012a4c6440d8509062207e4003809701fa34bc2cd808703360c646a78fdf10261b442878b550aa217a47fd8b5304c20c1496b4097812a4c6440d928d03f2287c54c8a3d28c902560fc8091800e3052042c1f902ba076c7f68ac080bb178c158804f80ba013c5bb405d80ba139c04240678c3a003a027c06700ba013c6018091012a02263408088812b031402e409180ba019c55e8d571ffe530c4028c4f00ce01740278c03157a355c7ff94c30b7e003c2d98beb2b3a1db45fe408f85360c94448406f863e0752033cbfb0b7201760428c0100ba300c0338093251201bc2b69393013e560c3be8229249501be02e8c01010a300c03392891e86296a02ecc0101220044600806f011e01742b6881b0fca3d32047c6a7010a326c037805d011e0894600809128b22e42047cc0100ba01bc2ee86a7051e02145a5801f0452430a037c06f164601742ed8c01010a1a9c048828f011e175411494f2811f3004353828f09ee021452d83150ada206c9ac928d00d90176600808f00ba192c04a8669145502566008f43011f1a9c047805d180215b440d928d14e2580459f405d964630042b688250f16206490088210fde206c9ac928d0576192c0428157012a3eec21895b727fe032c0c68273082e0174111915704f502560488b7680bb0c7cae6830d0c3e0aa415381470e3a1c6c3e88237048217cc02e85928123300404881f90c260212048cc01000e2fec047cc9b010b023c00f8095010a31646ab84d7015216cc14d8c550402196c0488c030162197c4888b5107760edc1d4958318ae44b42af85930fe21fdc57386e1059d0246047801f012a021462c8d570152135c2d98c550cb6080414d89fb017a024404b8325084a141c795816313ad0216048809503ca02140538c190456156456f80c301621a046cc9228814f029c06185b5001d030e042809512d2024404780c31ea255a46cc8f2681870254500927305be30aa053c085012a2b7c964924f012a024405395370ef9029e04a8d98810b02f4048808f1aae013c2d98c030d02029c56d89fd1d0e0212053c04f18061a040478d57012208ac7f28f26812f27ec56c8c2518aa041410084248123025404880c3172e2c0c0538091011e02545cb8d57154a013c60185b3012e2e4a061c0c3012a3002061c5b9018603162d98bfc818703140478d570d16031c06189fb011226b2063c68b152a022459f40c59806013c5fd40c3811e355c55e8653063e0a748308201084a056479540af871a003a04ac9e1015e05740ed809517d502be04780af0ada206c0ae81db251a1f94a1f82b301fa187c2bb8944815f15b440d928d011e05740ed937b015d029e2dc8b90811f029c04785b917f5023e05e80a7009e300c0478fff0b6616fca61800f018627bc5f681ad04062cc2061c0a7009e300c1c681ff13f21db44fe408f814e013c6018681017a03143ae87570ec24a343f492010ec61e140638691202a0a6c69f9245011e080406185b31899031e062928d0f0a1d5c3b19201014e013c6018681017a176c55e829b064a34fca2f8a3f248a0d541a98417032e09f40658059011217ca062d2c91579030e0278c0329b216cca448ada814f029c05ec09116ed029e5fc8c01014e27845ff856b0ada206c4e0806e814f15b440d80a7136655d45a186b3167d029e05381db01c63002053c15d014e538c05e924d18b2176c63140a782ba029c05eca010b5a30640c78c0318c6) (q (ReplayFast.packedGroup 6 0x10c2ed8f3b0145002e34480d7004a03dc027800b0632028c09f8071052e0472005c025271e056434480d702aa007c0b680430bb6013ca41811308a6483a002c5ab000a002c2f180650c1a0a2c01980a1283617042fd86de8067178c032860d0bce0014005800d002600cc008816d0622403411187fd0085019601980110622178c224900d013a1dea019c00b001a0014009804f001e05b40218da10fd61eec08e958901fd00360e183110bc600cc707891d0086002c2d5800d009e0c441a785e30476175c03293d9068e1bfc113826f00b60fbc99f86f9046900ce027807300160c4400285e30b5600cc306828b0a5217042fd859f0bfa024c04b9377001a4f6440440938a520c4404980a10175024e00781510c76120404c40338b56002c01980928133121c44d8a3a8127175c95c844a8067002c0028939271e1702005c00b0085005608280f68017002c2f1903529a610fc2238033013210bc0498073002a066a04cc31125fa27c2049c3110bc6002ca698447201a088c81a812d0b6a00140b685a515ba051a019d2fd0131002ea0d85ab05160c44002816d0bce178c277875d25fa0bdc00580a1014a0fcc084812118463f34049400b8b6a048c2d5800b1a3e506c17b8319000a05b42f383110bc605647b987f109de210497e90070bfe00cc2c8815d009e41fc0694123a5fa10fc22390070b55005618c804f298635ac07f80152176034a090c11d00e6131c07b80ff008614bc091800502421a0c3cc87cd009e258c051407f835a01fa003c007186505b60038c128123001c048416b800e12520b4c0070461059e0038b4e82c7001c33f4161800e0c9a0afc007116d0576003816c82b7001c40a4109800e04220acc007183100ae003802a82af001c2754155800e36620a9c0071789004e003801282a3001c54e414f800e54da0a4c00729d5051e003883e828b001cab4413b800e47c209bc00723c104d600395a0825f001ca95412d800e538a091c00729c104860039492823f001c4a5411d800e2fd2089c007158d04460038a648207001c5c040ff800e302a07bc00713d503c60038a0681db001c4d240e9800e29aa073c00714f5037e0038a4681bb001c54640d3800e308205ec00716c502e60038c78815b001c62440a3800e2cb2049c007153d01de0038b3880db001c4e54063800e26e2030c0071429015e00389f680a7001c5ea4043800e307200ec3bd21bd001e00e802f069219b40038043003a014c14780932985014e021801d00a6076c10583008087007c00ec007053200740ae81db000e4c64031881a803b010c593801d00ae010c003801d00da0c542b6881b26b24a34284806080db010c027856d1032480440d928d00ee2f74036407798fe2a0c5ab86cb174501b602196011481018660a806d16f500760308315000e010c2b6881b251a4d640518c6f164a091c0ed8077003a13dc0368b9a814715b440d80070146076c031c7e500c5028e0038043003a2c9c0218b7b0086305418f940d009d01de003804318de192c58b80ff26b5018e02180632b7e2c9a030c6d90ada206c9468121103248040038043162e528c3cb8c15164e0cd45bd400780c215b440d928d000e044c03b9289024201841148077822601dc03080a3052a0572051c1b1000f044c03080a301be01dc003804325122dec021856d10364a3433380dd01ed028e051856d10364a340218b272c02297a051c00100c1015e00886d88087028c02b8043066e02b409b807317062df498c881924022dfc02785190ced01ce039914c815b05740ed856d10361f94a2381811655028e02b8043066e001c944818115fd015e02b80b9069e010c19b92890c9e057414681db24122caa02bc0b9165e4c6440c920110361f9402180570146176c2ad8da1288e0e1c0ed815d026e02b49e89519164902b63258fd8814730249318b2a80af1a9c069931910364a343f28043066e176c6d09447070e076c0ae80d7026e013c31b8ccb127603f49c28b288087285c021856d10361f940ed9447251a4dec5954043817a15b440d87b500c2015c007804f0c222dd402180ad17da2fdc2558b20808702f42b6881b0f6a015c007804f0c222dd4030833702ba0c549ac928d00862fdc0368b2080af057481f8061077615b440d928d0ad6013c05185db00ae46a459740578ada02f4412878b10461f7440d8f5716422c9457f87db09da073c074805681a72cac7ab8c1e817b070c19b40b99d2a040a02bc0571a6d02a615d8bb320ad028e030828f2042430a039c01106261a4c344804f00e60984309835f0bae353c13b9341101101ce34a868900220c4c0ab834f0c260d7c2eb92b700e609dc12a93410df61be41a386ff0e26089c99f936d00b64a84200409f89a60afa008c31309ce06dc81f8005013e004c9798010813f001481f81b707321c0406b407f80fe092ca7e4083813e07ca03fc68f049250cc3918725249e1e2415c819906ad01c6082859c80bf24dc106402589ae009402f80710d12197c0624071804a16fc03f86090b7e009403883ac80ff16e403f40718b720094a77948b0a423d0409940258b7e020c012860924bd0096012865f0b6623ba012c025040a020a012c00f0106486403880250cbe151c1c0800f00e20a1c08f4025804a4c1c08f40839aae197c3448553012a147c077407198c2) (ReplayFast.packedGroup 6 0x51414e9363005e036a009c11d00a6004c3b080a30d0e1a4427d804e8027007c0b691a9000e000402980bd003e1a040b68043009e156c27d92f4800f040c08e8001000e014c00985e3062a0084a61814501a601bc0514021803e05b481f80ae8027001c029801300aa05b4057903f00a6530c04940138002051427f8797107a002c9b180270121002e02a802a800f00040298155007a047401080070016004c02281e11a550116340861b00c212cc45e401382aa000402980130d021e5c41e80448017000406e815b001650a2022c15500fe0184013d4f9004d008601e801f0056055400ac01500a6053c6954007800202e434080f101ce055402980070b8e0084022816c807b05540008053028a02340568077007a015a046c001028a0554029808d0efa1edc07d80631a7903ee0298155259600040a285e302aa014c080408d800205142f1815500a603ec04681018026041418f813703a903ee000814502aa014c0318b250efa007c927816d03ca0ae207ac001004e0372079c2010d61014e029813b00aa014c09d801f01fe047400a81c10145014e017805280ff041403f400f801e3bb4060918c801f003c0558eee80db01b47ed4015802a0472009c013015903b62418a790236262407981e281d7025c777406380c6041403b40a78002326a04fc01900520462046c155259501b673680c51fb9004e08280608023004c04f806d023a04140088013013e03da009c06d00220df400f800502da00ac0ad81ef0bbe0e64009857921ba1fb417b87612952058a040c1e101d1004607e8509062605f400880eb01da029c284801f00220c4c07e82f301d60d8c0cd90ff00da023400c801b0096269c040877b2442218492e8043058e004c190802b21d61bf406090e8811b0c4c07e82f300220d8c0cd808d00020bdc95c40ed8342007c9549375243a21f475640eb8a12154407e82f3002234340a58313045e029a036c0fd00020a5c45c806d276d037e4da8a03141a289c4e240db83ca05b201ac11101a61a0401a40d78a2a0214521400f877a003a06ac3c3001d03161e0800e81830f1400740bb878e003a055c3cb001d02761e6800e81330efc0074097879e003a043c3a9001d021625c800e80db141c042406987a601b202ac00100a9009e27f80ea804b007c00080bd0b5a059c0a38e3502bd00763f0878b0be1002e07681ad01bd00060058001004e16e4a51400b804e16fc00785b9003a01949448399037a188c04b4001800201a401385b900163ffc5f7400b804e0094343800b1e4e3ffca61402580d2009c2dc80650016021c7ff94c316662cd451480251db9021e00e9289164101a601385bf001e16e4005845f2986021c0348165164d01a6013800b00ca0074344806908be530c19f865f12160bec18c80e30e5255fa043c00b004e16e42df804f08be003c08784b5115d01a6005845f2986009c2df800f0b7201940498165097e01a404381e1145d021e15d868725c64b2c3be87c1020e04043db81e114fe223c0ee8659089e0ea494384af24861c241c4922d04b101a601385bf001e002c2dc845f2986024c0b281ef00ca003c9268b5305f6188cab94027800201a4013816d00ca056409d8073814614140884069803a4a2408e814f005e05b40328159014615640398053018220aa01fc1030b722dea012c7ed0ec2042a00ec001004a01940138099003a0ce411085c0803b021c344801d01f6009418b401d804a009c333800b007e01a4344800b00ca199c012802701324ecc0438ee9062e00fca5180a706321a0c04e81ef001e199c7ff82fb07324384477801d21b9027653c848306f2241a04cc025004e019400585bf02b2010c0b6802b01324ecc774947b0632054c104814881330094043868901f62f7c18b4087804a009c27b80990b7e010c043816c81331a7c333809927661afc1a0800b0a4a48e405580d48133182401286670132019401385c111de003c7ff809c8133019401280270cce4a042e04025804a199c0004025800202ec04c802f004a05b205dc02f00ca002c2df800f11de3ffc17d92190732064c0cf4099805e002c021806981323ffc03440a5a13e19ec85a409980862d546358a091ffe129c61c403f808605b4088803f0145024e5928a792499021e015947a8003000432f800b0132084c34480650b72029404385bf001e188c30480930d1202ea052c001053e000426880010cbe002c052957f034601942df8623013216e406b86890189035e00580da814b000432f80a500ca16fc311800b01ae036e0c9809481af000432f80990b7e16e4344889b2386031603d80308133000415f84d1013102ee062839e813300042dc80990732003c032865f057e002c33d819304a502962688000813b0e640cf40998b7e000204bc19f0129024e0cf8e74807f079c9bd875d0eae1fd49a3829d01e9000603281590146044c04980db05fe001408895130eba1d5c3f487631dba3ac40b683190002010c01f934b02ed024e032800b0e1e08448c48f9f0d8901ce00586892986453409640718b3a2c92032c5ad0b6600ce0b68043004b2b74051400b809e009401984530016044408f801f02da010c2ad86852b223d440894033804a04d401f801f02da002c08880430ab6176c0518169053a377a005c04f004a002c229850f0d12035c07b801f02da))) (q (ReplayFast.packedGroup 6 0x4c0048003000e00dc011800f1dbe4b0c92880190036112c0688e3d04be3bd408d851514f1006e01380070bde00240158057016e038c76f4019818a00ea007ceed0436456a001c027000e00dc2f7800900ae00cc0078019076e01f44cf80e1196e02dc2018023022a0b94001805b06e209d453682171d4a2604066818b05210066003803700ce00ac009400f800e00dc2f7802b001e0edc0098066801f009c05b807f00e500260088019004e001c1878037005637b41da8067001e00b4095806d005e00e40248125298612c401a800910fe006c034808706a207d201cc007004e00dc02b85ef0086020a00cc007005600dc013856b1bda0c3c1da806700720064021c3f700862c1a00cc049000e15ac013830f006e00ac6f683b500ce00b409581250c12076ca618019006a0024a3d808b141d006600c8007006e017c0334039804e15ac187800700ae17bc01b802b1bda0ed40338083009200b40958125006a002403480390087018c03f844a80730bc404680af08c100d60249268805b0c3c97285ef1d3204c401381bb00ae033c01a8d80804f01940038037007200440138007005a07bc18785e300ee010c03393bd0c19010e0008039126e0d7467e8609008e01aa016c03900223b7c013c211041e02dc49b802d16c2009a01cc029000f0074021807900720194648801108821124003809b0a9d01e601c854700f100e60328033003a00e2035c0030272022c03540078102001a045c003017e022c2c693ca808702440088065008600e431880570066182c6488081257e004c5b0800d196607cc76f409180ca010c02b86b51d1a3b42046d18322b60d4484e40398072023403e80eb233500e60488039012e3bb2048d19101563bca046c0d501823bca040c0811dde02748c64081813202ec7764015804a0052037c08100de2b2200ac015011a3c5406a8f1c811b025c06091e4807f160c0634017802e00fa043c01701bd020600b80a880ff005c439400585c2001203cc19d000900c600b803080ef0364002407385d60012037c017176501a600b806880d7005c54d4063802e57f2030c2fb0009017633c800480af198c0024055802e2e82029c0171545014600b8b74809b005c5be404b802e0d12023c0170695011633d8004808719f4002403d8992001201bc4d9000900d600281c7009a3a3410f8663016100ce01980031de208648b04033800a00cc2d9824d0e8900ce870916104363bc2017c005096219ec052853d018a4272015c4d1000900a626b8004802f001417e8016804743741c38eb7005202ac92890e0803703245f64017800a000479f85b90b66506c0f783611dbe44dc71380230261002600b801b029a33f40048a1d018a398a011c023013d00a686f90dd018a3ada013c3b300cd009628885191819008e07280048043084410780b30052049a00fc01f00423bec04e91ba804302640628efe803f46d477c80bb2361004e1d68004801b00142df80050042003433e863105c6007a006c0051ffe16e401086950cf200340098037003d003600285b31ffe141c34a863f08fa038400687470265008601080050046013c28380010a46142c15f8fff0d3e16cc2dc88d703de144407690f521fa02ec7604023800a013c28380010a463ffc34f85b30b724afc03581ef14f249e48634021800200147ff804f0a16141c15f80210bbe2f5c5338a451cee267428980850d8d0086002856b0a160afc7ff804f0d0a141c27b80ed1e31007e244848d277e004c00f8011106e1a8c34f82da803f001400f85bf000a19f433186610041007e002801f091a122434a8679005e031a00fc005003a007c33086630cf2008604a8b65076d007e2468489277e1a8c34f8695021a0a2200ec5bf0009004e659801d0026123200eccb30096014408b4015a3c647bc05d8f1a802701340238116802316e4002400d88f60d7404a4005800a00bc0194005800a040c019801f0002034c088800d0022001407f816101ee007406b40118b7600ca006c0a70065002e32a926b0a32013a002c0010009001e7799191018a466a002c005000e0034009802b008605b4008800b288e1fb43a78169049e01e4177401382aa001c0068005006a05b2002c5ad00090046003800d000a16b409d400b800e00340884005800a001c00585e1003e05642dd801100460ed400982f7257e021c31a401382b2021c0ab90de8023002c0ed805502aa04bc92680248017001c0068159027605b4003800d00e5001e0008011028a001ca61800b000a014c17b81110502044a005c0210026002c0ed80148043002c003800500aa07ba009c00b000e001415694c280170044a618007000a0004029801303c2020406e80e70d02002c0ad956701e9002e00380050015004e0108d7d0022530c02980131a55008600894c3000e00040298313249a02f42098b248027530c029924d00c5004608e80430002007c06d800700220ae43ab816d0ab6034c009829d0145004e340844f0caa1b6a003c1030026009c010800700a6530c343882b268e4b8c3c2829d0002493401e80ad00ba03a201ed4c300a6493434387990f7620ac9a392e30f0a0a740009241096605ac02e80b8804f040c00994c30002014c0a2802700ed008608180132986014c08e802100020514013c797107a02f40138b248043014c00994c30002) (q (ReplayFast.packedGroup 4 0x169c007400b802a0034002852f091218dc31f804f0a4602142888f1d23ae02ac06291ef01f24792002c06f003a002c0258013002a003400284890c6e18fc07c801e800b001448480130096013c29180251e02471c05d91bc800b141c01e854f000a00a472288bf026500a601e804b0a0e568c168801507ca004403d4005807a141c025854f000a569400f4005807a242400284591c0d002e45c8b250096117c54b85230056013c014802d027e05040a18c0d0a32002c8e390ab238a20f4946824703e20104383886e805b41dc83c90190a32126424d877124a62baa014c00d117204f471d80290ce603f48cc8491091606d41ed80b5245d00a64328070804f07940139266804301940108003181d0086001804d0042009e192800305364b240f282510eae023c64f84170ec6063413980cb00b2270c2f9402380ca2bb2010c00300ca2b0a001c5e90006001c56240038006022400180750026000c14d844d089e0144006848b091203f41c3937f24f9006e2b094a880070a6c15d85e90b0e1a9c100801b064a2e7421287650ece03f4946878729520d4c10d804b00060084764401b80220152001c031000500660948002802b01740014013808a000a007ca19128e2454812400981de0052003c06100070004003802900ca004400380370056) (ReplayFast.packedGroup 3 0x4403280010006306c00380050042002c004829b27c2499c10a90588017001c002802700062b0a004c0030045001600180650099000e0018005002d000e0088007000a002c00180091581002e00280011829002614d832501e50016002800900a2002c001865303ca07dc590400b801200140008bf68013001c00080091592000c32981e50012014c0fb8a9280130074057855903ca006a002c001000e0074015804f000a0214288852f0a46002c0078e41002a00340998cd1014202d42258008801f00140428e41002a006423f8f1d007e4f7487e80c30436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37673 : (runProg 6 (evenMask 217) (s37673,get4 s37673 0) p37673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7179,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z5034 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5730 u38 38) u102 102) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 Z2860 120),Z6572,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z284,Z4214,Z7392,Z284⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z5864 u117 117),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6751 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4439 u109 109),(R Z7568 u28 28),(R u26 Z450 26)⟩,⟨Z1458,(R Z5511 u93 93),Z1458,Z1458⟩,⟨(R u62 Z2364 62),Z6168,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z6853 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z703,Z4674,(R Z7729 u88 88),Z703⟩,⟨(R u65 Z1703 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2599 116),Z6368,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3613,Z6975,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7240 u88 88),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5220,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z5752 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4325 u38 38) u102 102),(R (R Z7447 u28 28) u80 80),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5430 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u43 Z2202 43),(R Z5984 u68 68),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3208 126),(R (R Z6781 u68 68) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4508,Z7605,(R Z514 u12 12)⟩,⟨Z1558,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1558,Z1558⟩,⟨Z2437,Z6214,Z2437,Z2437⟩,⟨Z3452,(R Z6882 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R Z7755 u28 28),(R u71 Z746 71)⟩,⟨(R Z1763 u102 102),(R Z5639 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2646 116),Z6416,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3661,Z7054,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7287,(R u1 Z43 1)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R u120 Z2064 120),Z5781,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2964 121),Z6692,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4367,Z7494,(R u7 Z337 7)⟩,⟨Z1355,(R (R Z5458 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2254,(R Z6018 u68 68),Z2254,Z2254⟩,⟨(R Z3259 u128 128),(R Z6803 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z615,(R (R Z4535 u38 38) u102 102),(R Z7643 u28 28),Z615⟩,⟨Z1598,(R (R Z5561 u93 93) u109 109),Z1598,Z1598⟩,⟨(R Z2479 u64 64),Z6276,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3515,Z6900,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z825 1),Z4981,Z7783,(R u1 Z825 1)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6464,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3718,(R Z7084 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R Z7332 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z5263 u38 38) u102 102),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2141,(R Z5831 u109 109),Z2141,Z2141⟩,⟨(R u121 Z3046 121),(R Z6731 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4402 u93 93),(R Z7526 u28 28),(R u1 Z401 1)⟩,⟨Z1377,(R Z5487 u109 109),Z1377,Z1377⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨Z3339,(R (R Z6831 u68 68) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4626 u109 109),(R (R Z7692 u28 28) u88 88),Z663⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5583 u93 93) u117 117),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6328 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z6929,Z3570,Z3570⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z5004 u38 38) u102 102) u109 109),Z7823,(R u26 (R u20 Z875 20) 26)⟩,⟨(R u116 Z1852 116),(R Z5698 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6518 u88 88),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3764,(R Z7133 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7195 u80 80),(R u1 Z14 1)⟩,⟨Z956,(R Z5043 u117 117),Z956,Z956⟩,⟨(R u7 Z1986 7),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6586,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z294,(R Z4223 u109 109),(R Z7407 u80 80),Z294⟩,⟨(R u71 Z1174 71),(R Z5308 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z5958 u68 68),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6756 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4462,(R Z7583 u88 88),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5517 u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),Z6178,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z6859 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),Z4690,(R Z7738 u28 28),(R u7 Z710 7)⟩,⟨Z1714,Z5612,Z1714,Z1714⟩,⟨Z2625,Z6382,Z2625,Z2625⟩,⟨Z3618,(R Z6985 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7247 u88 88),(R u65 Z31 65)⟩,⟨Z1046,(R Z5225 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4338 u109 109),(R Z7457 u80 80),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R Z5439 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2209 43),(R (R Z5992 u28 28) u68 68),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3229,(R (R Z6786 u68 68) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4515 u38 38) u102 102),Z7612,(R u76 Z575 76)⟩,⟨Z1563,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1563,Z1563⟩,⟨(R Z2451 u109 109),Z6224,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3465,Z6887,Z3465,Z3465⟩⟩,⟨⟨(R Z754 u80 80),Z4954,(R Z7760 u28 28),(R Z754 u80 80)⟩,⟨(R u43 Z1773 43),Z5646,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,⟨Z3689,Z7061,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3931 u38 38) u102 102),(R (R Z7297 u28 28) u80 80),(R u65 Z67 65)⟩,⟨Z1092,Z5246,Z1092,Z1092⟩,⟨(R u120 Z2076 120),Z5788,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,(R Z6713 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z4375 u93 93),(R Z7501 u88 88),(R u7 Z341 7)⟩,⟨(R Z1362 u28 28),(R (R Z5463 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,Z6032,Z2280,Z2280⟩,⟨Z3317,(R Z6809 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z623,(R (R Z4547 u38 38) u102 102),(R Z7648 u28 28),Z623⟩,⟨(R Z1603 u93 93),(R Z5566 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2485,(R Z6296 u80 80),Z2485,Z2485⟩,⟨Z3527,Z6911,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R Z4987 u117 117),Z7797,(R u65 Z843 65)⟩,⟨Z1829,(R Z5680 u109 109),Z1829,Z1829⟩,⟨Z2729,Z6484,Z2729,Z2729⟩,⟨Z3735,(R Z7097 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4098,Z7338,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u88 88),(R Z5269 u109 109),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6735 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u93 93),Z7539,(R u65 Z415 65)⟩,⟨Z1386,Z5492,Z1386,Z1386⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3353,(R (R Z6836 u68 68) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z678 u30 30),(R Z4644 u109 109),(R Z7701 u88 88),(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),Z5591,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R Z6338 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3577,(R (R Z6936 u28 28) u80 80),Z3577,Z3577⟩⟩,⟨⟨Z897,(R (R (R Z5008 u38 38) u102 102) u117 117),Z7831,Z897⟩,⟨(R u116 Z1861 116),Z5707,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2836,(R Z6530 u88 88),Z2836,Z2836⟩,⟨Z3780,Z7145,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7204 u88 88),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R Z5052 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4245,(R Z7418 u80 80),(R Z298 u102 102)⟩,⟨(R u20 Z1193 20),(R Z5419 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2188,(R Z5964 u68 68),Z2188,Z2188⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6761 u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4472 u38 38) u102 102),(R Z7590 u28 28),(R u76 Z477 76)⟩,⟨(R u126 Z1541 126),(R Z5522 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2402 43),Z6188,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3425,(R Z6864 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4706,(R Z7744 u28 28),(R u7 Z719 7)⟩,⟨(R Z1735 u38 38),(R Z5626 u109 109),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2635 u52 52),Z6392,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3635,(R Z6997 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7254 u28 28),Z35⟩,⟨(R Z1070 u93 93),(R Z5230 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2035,(R Z5770 u117 117),Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4343,(R Z7468 u80 80),(R u71 Z329 71)⟩,⟨(R u26 Z1296 26),Z5447,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2242,(R Z6002 u68 68),Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R (R Z6790 u68 68) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R (R Z4524 u38 38) u102 102) u109 109),Z7617,(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1578,(R (R Z5543 u93 93) u109 109),Z1578,Z1578⟩,⟨Z2455,Z6244,Z2455,Z2455⟩,⟨Z3472,(R Z6891 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4968 u38 38) u93 93) u102 102),Z7769,(R Z779 u12 12)⟩,⟨(R Z1813 u107 107),(R (R (R Z5655 u38 38) u102 102) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2695 116),Z6438,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3696,(R Z7069 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R Z7302 u80 80),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),Z5252,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5821 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6717 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R Z7512 u28 28) u88 88),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),Z5468,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2284 76),Z6048,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,(R Z6814 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4562,Z7659,(R (R Z649 u93 93) u109 109)⟩,⟨Z1614,(R Z5571 u93 93),Z1614,Z1614⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6306 u80 80) u88 88),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3545,(R Z6921 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),Z4992,Z7802,(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R Z5686 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2738,(R (R Z6496 u28 28) u88 88),Z2738,Z2738⟩,⟨Z3742,Z7104,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4119,(R Z7358 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5286 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u58 58),Z5845,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6740 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4419 u93 93),Z7547,(R u65 Z424 65)⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨Z2319,Z6120,Z2319,Z2319⟩,⟨Z3373,(R (R Z6843 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z686,Z4651,(R Z7709 u88 88),Z686⟩,⟨(R u1 Z1678 1),Z5596,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2579,Z6352,Z2579,Z2579⟩,⟨Z3593,(R Z6942 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R (R Z5712 u38 38) u102 102),Z1888,Z1888⟩,⟨Z2842,(R Z6542 u28 28),Z2842,Z2842⟩,⟨Z3786,Z7153,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7220,(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z5211 u38 38) u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),(R (R Z5745 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),Z6618,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4315 u93 93),(R (R Z7437 u80 80) u88 88),(R u7 Z315 7)⟩,⟨Z1235,(R Z5425 u93 93),Z1235,Z1235⟩,⟨(R u43 Z2195 43),(R Z5974 u68 68),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 Z3204 126),(R Z6771 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4490,(R Z7594 u28 28),(R Z491 u90 90)⟩,⟨Z1553,(R Z5527 u93 93),Z1553,Z1553⟩,⟨(R u43 Z2413 43),Z6202,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3445,(R Z6874 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z4719 u117 117),(R Z7749 u28 28),(R u7 Z725 7)⟩,⟨(R Z1759 u102 102),(R Z5631 u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2642 116),(R Z6408 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3647,Z7023,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7265,(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5236 u38 38) u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R Z5775 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),Z6678,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4354 u117 117),(R Z7473 u80 80),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5453,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2247 43),(R Z6010 u68 68),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3255,(R Z6798 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z4530 u38 38) u102 102),(R (R Z7633 u28 28) u88 88),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1586,(R Z5549 u93 93),Z1586,Z1586⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u12 12),(R Z4977 u93 93),Z7777,(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),(R (R (R Z5659 u38 38) u102 102) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6450 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3712,(R Z7077 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,Z7319,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5258 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R Z5826 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6723 u68 68),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4391 u93 93) u109 109),(R Z7518 u88 88),(R u1 Z392 1)⟩,⟨Z1373,(R Z5482 u109 109),Z1373,Z1373⟩,⟨(R u76 Z2288 76),(R Z6058 u88 88),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,(R Z6821 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z653,Z4582,(R (R Z7688 u28 28) u88 88),Z653⟩,⟨Z1633,(R (R Z5577 u93 93) u117 117),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z6316 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6925,Z3564,Z3564⟩⟩,⟨⟨Z859,Z4997,Z7814,Z859⟩,⟨Z1846,Z5692,Z1846,Z1846⟩,⟨Z2772,(R Z6508 u88 88),Z2772,Z2772⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4203,Z7367,Z247⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z5852,Z2166,Z2166⟩,⟨(R u116 Z3106 116),(R Z6745 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4427 u38 38) u102 102),Z7556,(R u65 Z431 65)⟩,⟨Z1427,(R Z5505 u117 117),Z1427,Z1427⟩,⟨(R u62 Z2351 62),Z6142,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,(R Z6848 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z699 u80 80),Z4666,(R Z7715 u88 88),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5601 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6360 u88 88),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3606,Z6964,Z3606,Z3606⟩⟩,⟨⟨(R u20 Z919 20),(R Z5029 u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,(R (R (R Z5725 u38 38) u102 102) u109 109),Z1897,Z1897⟩,⟨Z2851,(R Z6554 u28 28),Z2851,Z2851⟩,⟨Z3801,Z7163,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R Z7189 u80 80),(R u1 Z5 1)⟩,⟨Z932,Z5036,Z932,Z932⟩,⟨Z1977,(R (R (R Z5731 u38 38) u102 102) u109 109),Z1977,Z1977⟩,⟨Z2869,Z6576,Z2869,Z2869⟩⟩,⟨⟨Z285,Z4215,(R Z7398 u80 80),Z285⟩,⟨(R u71 Z1169 71),Z5302,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6753 u68 68) u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z457 26),Z4443,Z7571,(R u26 Z457 26)⟩,⟨Z1459,(R (R Z5513 u93 93) u109 109),Z1459,Z1459⟩,⟨(R u62 Z2367 62),Z6172,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z6856 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z704 u80 80),(R Z4678 u117 117),(R Z7733 u28 28),(R Z704 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5607 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2602 116),Z6370,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,Z6976,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7241 u88 88),(R u65 Z28 65)⟩,⟨Z1023,(R Z5222 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5761 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6638,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4327 u38 38) u102 102),(R Z7454 u80 80),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5432 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2204 43),(R (R Z5986 u68 68) u88 88),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3209 126),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4510,Z7607,(R u76 Z522 76)⟩,⟨Z1559,(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),Z1559,Z1559⟩,⟨(R (R Z2448 u107 107) u109 109),Z6216,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3454,Z6884,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R Z7756 u28 28),(R u71 Z748 71)⟩,⟨(R Z1764 u102 102),Z5642,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2647 116),Z6418,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7293 u80 80),(R u1 Z44 1)⟩,⟨Z1083,Z5242,Z1083,Z1083⟩,⟨(R u120 Z2073 120),Z5782,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6698,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4370 u93 93),Z7496,(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5459 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2256,(R Z6020 u68 68),Z2256,Z2256⟩,⟨(R Z3260 u128 128),(R Z6805 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z618,(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7644 u28 28),Z618⟩,⟨(R Z1600 u93 93),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2480 u64 64),Z6280,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3519,Z6901,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),Z4984,Z7787,(R u1 Z827 1)⟩,⟨Z1823,(R Z5668 u117 117),Z1823,Z1823⟩,⟨Z2720,Z6468,Z2720,Z2720⟩,⟨Z3719,Z7088,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R Z7333 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u88 88),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2143,(R (R Z5833 u109 109) u117 117),Z2143,Z2143⟩,⟨(R u121 Z3048 121),(R Z6732 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4404 u93 93),(R Z7527 u28 28),(R u1 Z402 1)⟩,⟨Z1379,Z5488,Z1379,Z1379⟩,⟨Z2304,Z6084,Z2304,Z2304⟩,⟨Z3341,(R (R Z6832 u68 68) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z665,(R Z4630 u109 109),(R (R Z7693 u28 28) u88 88),Z665⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5586 u93 93),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6332 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6931,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5005 u38 38) u102 102),Z7824,(R u20 Z877 20)⟩,⟨Z1855,Z5700,Z1855,Z1855⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6520 u88 88),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3775,(R Z7134 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7198 u80 80),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z5045,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5736 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6588,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4224 u109 109),(R (R Z7412 u80 80) u88 88),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5309 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z5960 u68 68),Z2185,Z2185⟩,⟨(R u62 Z3181 62),(R Z6757 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4466,(R Z7584 u88 88),(R u76 Z467 76)⟩,⟨(R Z1470 u30 30),(R Z5519 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2393 126),Z6180,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z6860 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z713 7),Z4691,(R Z7740 u28 28),(R u7 Z713 7)⟩,⟨Z1715,(R Z5613 u117 117),Z1715,Z1715⟩,⟨Z2629,Z6384,Z2629,Z2629⟩,⟨Z3619,(R Z6988 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7248 u28 28),(R u65 Z32 65)⟩,⟨Z1047,(R (R Z5227 u93 93) u109 109),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5766 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4339 u109 109),(R Z7458 u80 80),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5442,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2210 43),(R Z5996 u68 68),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3230,(R (R Z6787 u68 68) u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4516 u38 38) u102 102),Z7613,(R u76 Z576 76)⟩,⟨Z1566,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1566,Z1566⟩,⟨(R Z2452 u107 107),Z6232,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3469,Z6888,Z3469,Z3469⟩⟩,⟨⟨Z768,(R (R Z4955 u38 38) u102 102),(R Z7763 u28 28),Z768⟩,⟨(R u43 Z1779 43),(R Z5648 u117 117),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2665,Z6432,Z2665,Z2665⟩,⟨Z3690,Z7063,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R Z7298 u80 80),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z5247 u38 38) u102 102),Z1095,Z1095⟩,⟨(R Z2078 u102 102),(R Z5817 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3019 57),(R Z6714 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4376 u93 93),(R Z7502 u28 28),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5465 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),Z6040,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,(R Z6810 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z625,(R (R Z4548 u38 38) u102 102),(R Z7649 u28 28),Z625⟩,⟨Z1604,(R Z5567 u93 93),Z1604,Z1604⟩,⟨Z2491,(R Z6298 u80 80),Z2491,Z2491⟩,⟨Z3528,Z6918,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),Z4989,Z7798,(R u65 Z845 65)⟩,⟨Z1831,(R Z5681 u109 109),Z1831,Z1831⟩,⟨Z2731,Z6490,Z2731,Z2731⟩,⟨Z3737,Z7099,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4099,Z7340,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨Z2154,(R Z5839 u117 117),Z2154,Z2154⟩,⟨(R Z3069 u107 107),(R (R Z6737 u68 68) u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u93 93),Z7541,(R u65 Z418 65)⟩,⟨Z1388,Z5493,Z1388,Z1388⟩,⟨Z2313,(R Z6110 u80 80),Z2313,Z2313⟩,⟨Z3355,(R (R Z6839 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4646 u109 109),(R Z7705 u88 88),Z683⟩,⟨(R u1 Z1668 1),Z5592,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6340 u80 80),Z2560,Z2560⟩,⟨Z3579,(R Z6938 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z909,(R (R Z5010 u38 38) u102 102),Z7834,Z909⟩,⟨(R Z1866 u68 68),(R (R (R Z5709 u38 38) u102 102) u109 109),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2837,(R Z6532 u88 88),Z2837,Z2837⟩,⟨Z3782,Z7147,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,Z7210,(R u65 Z19 65)⟩,⟨Z969,(R Z5053 u117 117),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z5741 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6602,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4248,(R Z7419 u80 80),(R u7 Z302 7)⟩,⟨(R u20 Z1194 20),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u43 Z2191 43),(R Z5968 u68 68),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 Z3197 126),(R (R Z6764 u68 68) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4474,(R Z7591 u28 28),(R u76 Z479 76)⟩,⟨(R u126 Z1542 126),(R (R Z5524 u93 93) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R Z6192 u88 88),Z2404,Z2404⟩,⟨Z3427,(R Z6865 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4713 u117 117),(R Z7745 u28 28),(R u7 Z720 7)⟩,⟨Z1746,(R Z5627 u109 109),Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6400,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3641,Z7003,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7258,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5231 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2052 u38 38),Z5772,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2957 121),Z6670,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4346,(R Z7469 u80 80),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5448,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2243 43),(R Z6003 u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R Z6794 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R Z4526 u38 38) u102 102),Z7623,(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1579,(R Z5545 u93 93),Z1579,Z1579⟩,⟨Z2458,Z6248,Z2458,Z2458⟩,⟨Z3473,Z6892,Z3473,Z3473⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4971 u93 93) u109 109),Z7771,(R Z780 u12 12)⟩,⟨Z1814,(R (R Z5656 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6440,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3707,(R (R Z7072 u28 28) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4063,(R Z7303 u80 80),(R Z87 u68 68)⟩,⟨Z1107,(R Z5254 u117 117),Z1107,Z1107⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5822 u109 109),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3029 57),(R Z6718 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z4382 u93 93),(R Z7514 u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1368,(R Z5469 u117 117),Z1368,Z1368⟩,⟨Z2285,Z6052,Z2285,Z2285⟩,⟨Z3322,(R Z6815 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4566,Z7667,(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5572 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6308 u80 80) u88 88),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3546,(R Z6922 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),(R Z4994 u109 109),Z7808,(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),Z5687,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2740,(R Z6500 u88 88),Z2740,Z2740⟩,⟨Z3754,Z7115,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4120,(R Z7361 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5287 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u58 58),Z5846,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6741 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4422,Z7548,(R u65 Z427 65)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,⟨Z3375,(R (R Z6844 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z687,Z4654,(R Z7712 u88 88),Z687⟩,⟨(R u65 Z1689 65),Z5597,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6354,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3594,Z6955,Z3594,Z3594⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5016,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R (R (R Z5713 u38 38) u102 102) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2848 u56 56),(R Z6544 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3787,Z7154,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7222,(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R Z5214 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2010 71),(R (R Z5746 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2944 57),Z6620,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4318,(R (R Z7439 u80 80) u88 88),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5426 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2196 43),(R Z5976 u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3205 126),(R Z6772 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4494,(R Z7596 u28 28),Z493⟩,⟨Z1554,(R (R Z5528 u93 93) u117 117),Z1554,Z1554⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨Z3446,(R Z6875 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z728,Z4730,(R Z7750 u28 28),Z728⟩,⟨(R Z1760 u102 102),Z5632,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2643 116),(R Z6410 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7024,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7267,(R u1 Z40 1)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨(R (R Z2056 u38 38) u56 56),Z5777,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4355 u117 117),(R Z7483 u80 80),Z334⟩,⟨Z1341,(R (R Z5454 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u43 Z2248 43),(R Z6012 u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3256,(R Z6799 u68 68),Z3256,Z3256⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z4531 u38 38) u102 102),(R Z7636 u88 88),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1588,(R Z5550 u93 93),Z1588,Z1588⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,⟨Z3503,Z6896,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z4978 u93 93),Z7778,Z811⟩,⟨Z1818,(R (R Z5661 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6452 u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3713,(R Z7078 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4078 u38 38) u102 102),Z7320,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z5260 u38 38) u102 102) u109 109),Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z5827 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6724 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4392 u93 93) u109 109),(R Z7522 u28 28),(R u1 Z395 1)⟩,⟨Z1374,(R Z5483 u109 109),Z1374,Z1374⟩,⟨(R Z2289 u107 107),(R Z6060 u88 88),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3327,(R Z6822 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z654,Z4586,(R (R Z7689 u28 28) u88 88),Z654⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5579 u93 93),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6320 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6926,Z3566,Z3566⟩⟩,⟨⟨Z864,Z5000,Z7818,Z864⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),(R Z6512 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3760,(R Z7129 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z268,Z4206,Z7377,Z268⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,Z5855,Z2167,Z2167⟩,⟨(R u116 Z3117 116),(R Z6748 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z436,(R (R Z4428 u38 38) u102 102),Z7557,Z436⟩,⟨(R u76 Z1430 76),Z5508,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2354 62),Z6148,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z6849 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z700 u80 80),Z4667,(R Z7717 u88 88),(R Z700 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5602 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z6362 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩,⟨⟨(R u20 Z921 20),(R Z5030 u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5726 u38 38) u102 102) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u120 Z2856 120),(R Z6558 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3803,Z7167,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R (R Z7191 u80 80) u88 88),(R u1 Z12 1)⟩,⟨Z935,(R Z5038 u117 117),Z935,Z935⟩,⟨(R u7 Z1981 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u117 117),Z6580,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z287,(R Z4221 u109 109),(R (R Z7400 u80 80) u88 88),Z287⟩,⟨(R u71 Z1171 71),Z5305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z5871 u117 117),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z459 26),Z4447,(R (R Z7578 u28 28) u88 88),(R u26 Z459 26)⟩,⟨Z1461,(R Z5514 u93 93),Z1461,Z1461⟩,⟨(R Z2370 u38 38),(R Z6174 u80 80),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3412,(R Z6857 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z705,Z4686,(R Z7734 u28 28),Z705⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z3615,Z6978,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7244 u88 88),(R u65 Z29 65)⟩,⟨Z1032,(R Z5223 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5762 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4330,(R Z7455 u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),(R Z5435 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2207 43),(R (R Z5988 u68 68) u88 88),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4511,Z7608,(R u76 Z525 76)⟩,⟨Z1560,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1560,Z1560⟩,⟨(R (R Z2449 u107 107) u109 109),Z6218,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R Z7758 u28 28),(R u71 Z749 71)⟩,⟨Z1765,(R Z5643 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2648 116),Z6422,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3665,(R Z7058 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7294 u80 80),(R u1 Z45 1)⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨Z2074,(R Z5784 u117 117),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6700,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4371 u93 93),Z7497,(R u7 Z339 7)⟩,⟨Z1359,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1359,Z1359⟩,⟨Z2259,(R Z6028 u68 68),Z2259,Z2259⟩,⟨(R Z3261 u128 128),(R Z6806 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z620,(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7645 u28 28),Z620⟩,⟨(R Z1601 u93 93),(R (R Z5564 u93 93) u109 109),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2481,Z6284,Z2481,Z2481⟩,⟨Z3521,Z6905,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z828 1),Z4985,Z7788,(R u1 Z828 1)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨Z2722,Z6472,Z2722,Z2722⟩,⟨Z3722,Z7090,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4090 u109 109),Z7334,(R Z163 u12 12)⟩,⟨(R Z1126 u88 88),(R (R Z5266 u38 38) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2145,(R (R Z5834 u109 109) u117 117),Z2145,Z2145⟩,⟨(R u121 Z3055 121),(R (R Z6733 u68 68) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4407 u93 93) u117 117),(R Z7528 u28 28),(R u1 Z404 1)⟩,⟨Z1381,Z5489,Z1381,Z1381⟩,⟨Z2306,Z6092,Z2306,Z2306⟩,⟨Z3351,(R (R Z6834 u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4636 u109 109) u117 117),(R (R Z7694 u28 28) u88 88),(R Z676 u30 30)⟩,⟨Z1659,(R (R Z5587 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6334 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6932 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5006 u38 38) u102 102),Z7827,(R u26 (R u20 Z879 20) 26)⟩,⟨(R u116 Z1856 116),(R Z5703 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2816 126),(R Z6522 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,(R Z7136 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7199 u80 80),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z5046,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5737 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z6590,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),Z4227,(R (R Z7413 u28 28) u80 80),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2186,(R Z5962 u68 68),Z2186,Z2186⟩,⟨(R u62 Z3182 62),(R Z6759 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4467,(R Z7588 u28 28),(R u76 Z470 76)⟩,⟨(R Z1471 u30 30),(R Z5520 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6183,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3422,(R Z6862 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R Z7741 u28 28),(R u7 Z714 7)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨Z2632,Z6386,Z2632,Z2632⟩,⟨Z3620,(R Z6994 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R Z7250 u28 28),(R u65 Z33 65)⟩,⟨Z1049,(R Z5228 u93 93),Z1049,Z1049⟩,⟨Z2024,(R Z5767 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4340 u109 109),(R Z7461 u80 80),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5443 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2212 43),(R Z5998 u68 68),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3231,(R (R Z6788 u68 68) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4522 u38 38) u102 102) u109 109),Z7614,(R u76 Z582 76)⟩,⟨Z1574,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1574,Z1574⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6236 u80 80),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3470,Z6889,Z3470,Z3470⟩⟩,⟨⟨Z774,(R Z4958 u109 109),(R Z7765 u28 28),Z774⟩,⟨(R u43 Z1782 43),(R Z5649 u117 117),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6434,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3691,Z7064,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R Z7299 u80 80),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),(R Z5250 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,(R Z5818 u109 109),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6715 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4378 u38 38) u93 93) u102 102),Z7508,(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5466,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z6044 u80 80),Z2282,Z2282⟩,⟨Z3319,(R Z6811 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R Z4558 u109 109),Z7656,(R Z646 u93 93)⟩,⟨(R Z1605 u93 93),(R (R Z5568 u93 93) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2501 u128 128),(R Z6300 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3531,Z6919,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),Z4990,Z7799,(R u65 Z847 65)⟩,⟨Z1833,(R Z5682 u109 109),Z1833,Z1833⟩,⟨Z2732,Z6492,Z2732,Z2732⟩,⟨Z3739,Z7100,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,(R Z7355 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5276,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u58 58),Z5841,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3071,(R (R Z6738 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),Z7545,(R u65 Z421 65)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨Z2316,(R Z6112 u80 80),Z2316,Z2316⟩,⟨Z3359,(R (R Z6840 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z684,(R Z4647 u109 109),(R Z7707 u88 88),Z684⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2566,(R Z6348 u80 80),Z2566,Z2566⟩,⟨Z3589,(R Z6939 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5011 u38 38) u102 102),Z7837,(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5710 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2838,(R Z6536 u28 28),Z2838,Z2838⟩,⟨Z3783,Z7148,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R Z7216 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),Z5056,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),(R (R Z5742 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6610,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4251,(R Z7420 u80 80),(R u7 Z308 7)⟩,⟨(R u20 Z1199 20),(R (R Z5423 u93 93) u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2193 43),(R (R Z5970 u68 68) u80 80),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u126 Z3198 126),(R Z6767 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4482 u109 109),(R Z7592 u28 28),(R u76 Z481 76)⟩,⟨(R u126 Z1546 126),(R Z5525 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2407 43),(R Z6196 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3441,(R Z6866 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4714 u117 117),(R Z7747 u28 28),(R u7 Z722 7)⟩,⟨Z1752,(R (R Z5628 u109 109) u117 117),Z1752,Z1752⟩,⟨(R Z2638 u52 52),Z6404,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3642,Z7016,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7261,(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5773,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4347,(R Z7470 u80 80),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5449,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2244 43),(R Z6004 u68 68),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),(R (R Z6795 u68 68) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4527 u38 38) u102 102),Z7627,(R (R u76 Z595 76) u80 80)⟩,⟨Z1584,(R Z5546 u93 93),Z1584,Z1584⟩,⟨Z2459,(R Z6252 u88 88),Z2459,Z2459⟩,⟨Z3475,Z6893,Z3475,Z3475⟩⟩,⟨⟨(R Z781 u12 12),(R Z4973 u93 93),Z7772,(R Z781 u12 12)⟩,⟨(R Z1815 u107 107),(R (R Z5657 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6446,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3708,(R Z7074 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4067 u93 93),Z7313,Z88⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5823 u109 109),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6719 u68 68),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z387,(R Z4383 u93 93),(R Z7515 u88 88),Z387⟩,⟨Z1369,Z5471,Z1369,Z1369⟩,⟨(R u76 Z2286 76),Z6054,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3323,(R (R Z6818 u68 68) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4567,Z7672,(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5573 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6310 u28 28) u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4995,Z7809,(R u65 Z854 65)⟩,⟨(R Z1843 u52 52),(R Z5689 u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2741,(R Z6502 u88 88),Z2741,Z2741⟩,⟨Z3756,(R Z7120 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4195,Z7364,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u58 58),(R Z5848 u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6743 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4423,Z7549,(R u65 Z428 65)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨Z2321,(R Z6128 u88 88),Z2321,Z2321⟩,⟨Z3376,(R (R Z6845 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z695,(R Z4658 u117 117),(R Z7713 u88 88),Z695⟩,⟨(R u65 Z1692 65),(R (R Z5598 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6356,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3595,Z6959,Z3595,Z3595⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5017 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R (R Z5715 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2849 u56 56),(R Z6548 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3789,Z7155,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7223,(R u65 Z25 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5216,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4319,(R (R Z7445 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5427 u93 93) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2198 43),(R Z5978 u68 68),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3206 126),(R (R Z6779 u68 68) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4498 u117 117),Z7601,(R u43 Z509 43)⟩,⟨Z1555,(R Z5530 u93 93),Z1555,Z1555⟩,⟨Z2425,Z6208,Z2425,Z2425⟩,⟨Z3447,(R Z6878 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4926 u38 38) u102 102),(R Z7751 u28 28),(R u71 Z742 71)⟩,⟨(R Z1761 u102 102),Z5633,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2644 116),(R Z6411 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3656,Z7026,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7273,(R u1 Z41 1)⟩,⟨Z1077,(R Z5239 u109 109),Z1077,Z1077⟩,⟨Z2061,Z5778,Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z6688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,Z7489,(R u7 Z335 7)⟩,⟨Z1352,(R (R (R Z5456 u38 38) u102 102) u109 109),Z1352,Z1352⟩,⟨(R u43 Z2250 43),(R Z6014 u68 68),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3257,(R Z6801 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z599,(R (R Z4532 u38 38) u102 102),(R Z7637 u88 88),Z599⟩,⟨Z1589,(R (R Z5559 u93 93) u109 109),Z1589,Z1589⟩,⟨(R Z2475 u64 64),Z6268,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,Z6897,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),Z4979,Z7779,(R u1 Z814 1)⟩,⟨Z1819,(R (R Z5662 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u116 Z2706 116),(R Z6456 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3715,(R Z7079 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4079 u38 38) u102 102),(R Z7322 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5261 u38 38) u102 102),Z1121,Z1121⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5828 u109 109) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6726 u68 68),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4398 u93 93),(R Z7523 u28 28),(R u1 Z396 1)⟩,⟨Z1375,(R (R Z5484 u109 109) u117 117),Z1375,Z1375⟩,⟨Z2297,Z6068,Z2297,Z2297⟩,⟨Z3328,(R Z6824 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z656,Z4587,(R (R Z7690 u28 28) u88 88),Z656⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5580 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),(R Z6322 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,Z6927,Z3568,Z3568⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5001,Z7820,(R u26 (R u20 Z866 20) 26)⟩,⟨Z1849,(R Z5694 u117 117),Z1849,Z1849⟩,⟨(R u62 Z2781 62),(R Z6514 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3762,(R Z7130 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4211 u38 38) u102 102),Z7379,(R Z269 u38 38)⟩,⟨(R u7 Z1148 7),Z5297,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2169,(R Z5858 u117 117),Z2169,Z2169⟩,⟨(R Z3120 u128 128),(R (R Z6749 u68 68) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z440,Z4430,Z7561,Z440⟩,⟨(R u76 Z1439 76),(R Z5509 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),Z6152,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z6851 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z701 u80 80),Z4670,(R Z7723 u88 88),(R Z701 u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5603 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R Z6363 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3610,(R Z6972 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u20 Z922 20),(R Z5031 u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5727 u38 38) u102 102) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u120 Z2857 120),(R Z6560 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3805,(R Z7173 u80 80),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7193 u80 80),(R u1 Z13 1)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R Z5733 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6584,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z290,(R Z4222 u109 109),(R Z7404 u80 80),Z290⟩,⟨(R u71 Z1172 71),Z5306,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z5956 u68 68),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6755 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4455 u117 117),(R Z7581 u88 88),(R u26 Z460 26)⟩,⟨Z1464,(R Z5516 u93 93),Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z6176 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,(R Z6858 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4687,(R Z7735 u28 28),(R u7 Z707 7)⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2613,Z6380,Z2613,Z2613⟩,⟨Z3616,Z6979,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7245 u88 88),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5763 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4331,(R Z7456 u80 80),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),Z5438,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2208 43),(R (R Z5990 u28 28) u68 68),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3211,(R (R Z6785 u68 68) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4514 u38 38) u102 102),Z7609,(R Z545 u107 107)⟩,⟨Z1562,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1562,Z1562⟩,⟨(R (R Z2450 u107 107) u109 109),Z6222,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3458,(R Z6886 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),Z4936,(R Z7759 u28 28),(R u71 Z751 71)⟩,⟨(R u43 Z1770 43),Z5645,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 Z2649 116),Z6424,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3668,Z7060,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,(R Z7295 u80 80),(R u65 Z66 65)⟩,⟨Z1089,Z5245,Z1089,Z1089⟩,⟨(R u120 Z2075 120),(R Z5785 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4374 u93 93),Z7498,(R u7 Z340 7)⟩,⟨Z1360,(R (R Z5462 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2279,Z6030,Z2279,Z2279⟩,⟨Z3263,(R (R Z6808 u28 28) u68 68),Z3263,Z3263⟩⟩,⟨⟨Z621,(R (R Z4546 u38 38) u102 102),(R Z7646 u28 28),Z621⟩,⟨(R Z1602 u93 93),(R (R Z5565 u93 93) u109 109),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2482,Z6292,Z2482,Z2482⟩,⟨Z3525,Z6909,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),Z4986,Z7791,(R u65 Z840 65)⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨Z2723,Z6476,Z2723,Z2723⟩,⟨Z3733,(R Z7096 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R Z4091 u109 109),Z7337,Z194⟩,⟨Z1127,(R (R Z5267 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2147,(R Z5837 u109 109),Z2147,Z2147⟩,⟨(R u121 Z3057 121),(R Z6734 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4408 u93 93) u117 117),Z7535,(R u1 Z405 1)⟩,⟨Z1384,(R Z5490 u117 117),Z1384,Z1384⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,⟨Z3352,(R (R Z6835 u68 68) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z677 u30 30),(R Z4642 u109 109),(R (R Z7696 u28 28) u88 88),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6335 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z6933 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5007 u38 38) u102 102),Z7829,(R u26 Z882 26)⟩,⟨(R u116 Z1858 116),(R Z5704 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2825,(R Z6524 u88 88),Z2825,Z2825⟩,⟨Z3778,Z7139,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7202,(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z5047 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5738 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6592,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4229,(R Z7416 u80 80),(R Z297 u102 102)⟩,⟨(R u20 Z1187 20),(R Z5418 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2187,(R Z5963 u68 68),Z2187,Z2187⟩,⟨(R u62 Z3191 62),(R Z6760 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z473,(R (R Z4470 u38 38) u102 102),(R Z7589 u28 28),Z473⟩,⟨(R Z1472 u30 30),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3424,(R Z6863 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R Z7743 u28 28),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),(R Z5625 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2634 u52 52),Z6390,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3633,(R Z6995 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7253 u28 28),(R u65 Z34 65)⟩,⟨Z1050,(R Z5229 u93 93),Z1050,Z1050⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6660,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R Z7463 u80 80),(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5446 u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),(R Z6000 u68 68),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3232 u64 64),(R (R Z6789 u68 68) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4523 u38 38) u102 102) u109 109),Z7615,(R u76 Z588 76)⟩,⟨Z1577,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1577,Z1577⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3471,(R Z6890 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z778,Z4964,(R Z7767 u28 28),Z778⟩,⟨Z1788,(R (R Z5653 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u116 Z2694 116),Z6436,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3692,(R Z7068 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R Z7300 u80 80),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5819 u109 109) u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z6716 u68 68) u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7511,(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5467,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),Z6046,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3320,(R Z6813 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z647 u109 109),(R Z4559 u109 109),Z7657,(R Z647 u109 109)⟩,⟨Z1606,(R Z5570 u93 93),Z1606,Z1606⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6304 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4991 u38 38) u102 102),Z7800,(R u65 Z849 65)⟩,⟨Z1836,(R Z5685 u109 109),Z1836,Z1836⟩,⟨Z2735,(R (R Z6494 u28 28) u88 88),Z2735,Z2735⟩,⟨Z3741,Z7102,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4118,(R Z7356 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5285 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u58 58),Z5842,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6739 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4418 u93 93),Z7546,(R u65 Z422 65)⟩,⟨Z1390,(R Z5495 u117 117),Z1390,Z1390⟩,⟨Z2318,Z6116,Z2318,Z2318⟩,⟨Z3372,(R (R Z6841 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z685,Z4650,(R Z7708 u88 88),Z685⟩,⟨(R u1 Z1675 1),(R Z5594 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,Z6350,Z2570,Z2570⟩,⟨Z3591,(R Z6941 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5013 u109 109),Z7843,(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5711 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2839,(R Z6538 u28 28),Z2839,Z2839⟩,⟨Z3784,Z7149,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z5210,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6614,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4314 u93 93),(R Z7427 u80 80),(R u7 Z309 7)⟩,⟨(R Z1206 u56 56),(R Z5424 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2194 43),(R (R Z5972 u68 68) u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3199 126),(R (R Z6768 u68 68) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z484,Z4486,(R Z7593 u28 28),Z484⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5526 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u43 Z2408 43),Z6200,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3443,(R Z6868 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4715 u117 117),(R Z7748 u28 28),(R u7 Z723 7)⟩,⟨Z1758,(R Z5630 u109 109),Z1758,Z1758⟩,⟨(R u116 Z2640 116),(R Z6406 u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3645,Z7018,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7262,(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5234 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5774,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2959 121),Z6674,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4350,(R Z7471 u80 80),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5450 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u43 Z2245 43),(R Z6008 u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3254,(R (R Z6796 u28 28) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4528 u38 38) u102 102),Z7629,(R u76 (R Z596 u68 68) 76)⟩,⟨Z1585,(R (R Z5547 u93 93) u117 117),Z1585,Z1585⟩,⟨Z2461,(R Z6256 u28 28),Z2461,Z2461⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩,⟨⟨Z782,(R (R Z4975 u93 93) u117 117),Z7776,Z782⟩,⟨(R Z1816 u107 107),(R (R Z5658 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2700 116),Z6448,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3710,(R Z7075 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4068 u93 93),Z7315,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5824 u109 109) u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3031 57),(R (R Z6720 u68 68) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4390 u93 93) u109 109),(R Z7517 u88 88),(R u1 Z389 1)⟩,⟨Z1372,(R Z5481 u109 109),Z1372,Z1372⟩,⟨(R u76 Z2287 76),Z6056,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,(R (R Z6819 u28 28) u68 68),Z3324,Z3324⟩⟩,⟨⟨Z652,Z4570,Z7686,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5576 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z6312 u28 28) u80 80),Z2507,Z2507⟩,⟨Z3563,Z6924,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z4996,Z7812,(R u65 Z856 65)⟩,⟨Z1845,Z5691,Z1845,Z1845⟩,⟨Z2744,(R Z6506 u88 88),Z2744,Z2744⟩,⟨Z3758,(R Z7121 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u93 93),Z7366,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5290 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5849 u117 117),Z2164,Z2164⟩,⟨(R u116 Z3105 116),(R Z6744 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4426 u38 38) u102 102),Z7551,(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),(R Z5504 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨Z3380,(R (R Z6847 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z696,(R Z4659 u117 117),(R Z7714 u88 88),Z696⟩,⟨(R u65 Z1694 65),(R (R (R Z5600 u38 38) u102 102) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6358 u88 88),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3596,(R Z6961 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z917,Z5019,Z917,Z917⟩,⟨(R Z1895 u38 38),(R (R Z5716 u38 38) u102 102),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2850 u56 56),(R Z6550 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3792,Z7160,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7224,(R u65 Z26 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5218 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R (R Z7446 u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5429 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u43 Z2200 43),(R Z5980 u68 68),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3207 126),(R (R Z6780 u68 68) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u43 Z512 43),Z4506,Z7602,(R u43 Z512 43)⟩,⟨Z1557,(R Z5531 u93 93),Z1557,Z1557⟩,⟨Z2435,Z6212,Z2435,Z2435⟩,⟨Z3451,(R Z6880 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z745 71),(R Z4929 u109 109),(R Z7753 u28 28),(R u71 Z745 71)⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨(R u116 Z2645 116),(R Z6412 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3658,Z7031,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7275,(R u1 Z42 1)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨(R u120 Z2062 120),(R Z5779 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2963 121),Z6690,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4366,(R Z7491 u28 28),(R u7 Z336 7)⟩,⟨Z1353,(R (R Z5457 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2253,(R Z6016 u68 68),Z2253,Z2253⟩,⟨(R Z3258 u128 128),(R Z6802 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4534 u38 38) u102 102),(R Z7639 u88 88),Z609⟩,⟨Z1597,(R (R Z5560 u93 93) u109 109),Z1597,Z1597⟩,⟨(R Z2477 u64 64),Z6272,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,Z6898,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4980 u38 38) u102 102),Z7781,(R u1 Z823 1)⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6460,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3716,Z7082,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4080 u38 38) u102 102),Z7329,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u88 88),(R (R Z5262 u38 38) u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2136,(R Z5830 u109 109),Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R Z6727 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4399 u93 93),(R Z7524 u28 28),(R u1 Z398 1)⟩,⟨Z1376,(R Z5486 u109 109),Z1376,Z1376⟩,⟨Z2299,Z6074,Z2299,Z2299⟩,⟨Z3333,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4623 u109 109),(R (R Z7691 u28 28) u88 88),Z657⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5582 u93 93) u117 117),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6324 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z6928,Z3569,Z3569⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5002 u38 38) u102 102),Z7822,(R u26 Z873 26)⟩,⟨(R u116 Z1850 116),Z5696,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2790 62),(R Z6516 u88 88),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R Z7132 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4212 u38 38) u102 102),Z7385,(R Z270 u38 38)⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z5859 u117 117),Z2171,Z2171⟩,⟨Z3124,(R Z6750 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z446 26),Z4431,(R Z7567 u88 88),(R u26 Z446 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6154,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6852 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z702 u80 80),Z4671,(R Z7727 u88 88),(R Z702 u80 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2598 116),Z6366,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3611,Z6973,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5032 u109 109) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u120 Z2859 120),(R Z6568 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3806,Z7175,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37673 ok37673)
