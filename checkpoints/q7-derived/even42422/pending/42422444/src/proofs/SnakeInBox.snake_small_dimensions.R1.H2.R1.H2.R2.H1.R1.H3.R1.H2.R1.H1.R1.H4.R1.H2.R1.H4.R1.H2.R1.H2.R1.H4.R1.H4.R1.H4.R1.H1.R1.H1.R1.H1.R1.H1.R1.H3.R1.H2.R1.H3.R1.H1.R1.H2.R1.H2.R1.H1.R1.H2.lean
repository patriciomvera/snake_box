import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015860944044072) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 1130514566540247052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832853149) (lf 828753600833699860) (lf 14832853149) (lf 14832853149)) (lf 3522875)) (node (node (lf 647185) (lf 125356540198966) (lf 647185) (lf 647185)) (node (lf 105015911211163) (lf 122056931713062) (lf 105015911211163) (lf 105015911211163)) (node (lf 1071983720075411622) (lf 828759099465662500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)) (node (node (lf 85232590831888008332066826) (lf 837769593363054646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 6124949611188743929864) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 891809490222497840) (lf 1859795) (lf 1859795)) (lf 105560230330375)) (node (node (lf 1351717) (lf 9150611991234194735176) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 3326217) (lf 1116978477548781596))) (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 35737416605737) (lf 1130494776001740822) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101321433) (lf 828753600967917590) (lf 15101321433) (lf 15101321433)) (lf 3260743)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 138003608895536) (lf 4362592311) (lf 4362592311)) (node (lf 61030076801099) (lf 7453250308979743342630) (lf 61030076801099) (lf 61030076801099)) (lf 3219847)) (node (node (lf 18143888187405) (lf 8486511180285328752694) (lf 18143888187405) (lf 18143888187405)) (node (lf 126457260597442) (lf 6051252706886319079432) (lf 126457260597442) (lf 126457260597442)) (node (lf 974903) (lf 7969876249829001691198) (lf 974903) (lf 974903)) (lf 10469310492)) (node (node (lf 10847144912192706764806) (lf 9150611997831264501844) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002018649834406036) (lf 6051252709085342334988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211543) (lf 14630469672))) (node (node (node (lf 13221601413) (lf 8486367059599694495788) (lf 13221601413) (lf 13221601413)) (node (lf 34638307680295) (lf 1130514567479771162) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 954848892909928580) (lf 125358553464916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171361) (lf 1130514569895690302) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941677) (lf 999903582021468198) (lf 1941677) (lf 1941677)) (lf 954848888546885643)) (node (node (lf 8117414155484147122316) (lf 1116994970223034426) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512069) (lf 747672311913824264) (lf 13490512069) (lf 13490512069)) (node (lf 1121531563521802424) (lf 999917877686108228) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116558702215196)) (node (node (lf 1400875) (lf 8486529217773582450784) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 7969759128750899150860) (lf 66526963769417) (lf 66526963769417)) (lf 3211553) (lf 102260353220648))) (node (node (node (lf 13422895236) (lf 8486484153190006341676) (lf 13422895236) (lf 13422895236)) (node (lf 9076653868811560468630) (lf 1130500274499485732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731273252903) (lf 792721502327144480) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 12416360585) (lf 126458870415456) (lf 12416360585) (lf 12416360585)) (node (lf 15235342531) (lf 134703462809670) (lf 15235342531) (lf 15235342531)) (node (lf 974899) (lf 792726999885283370) (lf 974899) (lf 974899)) (lf 15301640203)) (node (node (lf 123708011454621) (lf 1026926275271098432) (lf 123708011454621) (lf 123708011454621)) (node (lf 14631395522) (lf 882780300735184904) (lf 14631395522) (lf 14631395522)) (lf 25636552814) (lf 7379562406379015110684)) (node (node (lf 11068262641749675245580) (lf 1130512367248523272) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 190221619183690) (lf 6051225691885624573972) (lf 190221619183690) (lf 190221619183690)) (lf 3391789) (lf 1117002666804314152)))) (node (node (node (node (lf 548869) (lf 126450951569448) (lf 548869) (lf 548869)) (node (lf 1450155) (lf 1130485979774369812) (lf 1450155) (lf 1450155)) (node (lf 1008927827197329564) (lf 7305766418486741418004) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3350935)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 1130500274902138922) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500755045) (lf 855785095276511268) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 120407060603027) (lf 864791189785149494) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 991349) (lf 909831590682116158) (lf 991349) (lf 991349)) (lf 981901273039798283)) (node (node (lf 125905692565637) (lf 1008922871206690900) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 7969660049559096819724) (lf 14698569923) (lf 14698569923)) (lf 3260685) (lf 900814488306286632))) (node (node (node (lf 1409359877) (lf 7084369473998944649260) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381381648) (lf 1130507970141470742) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101304993) (lf 7010555464011580047382) (lf 15101304993) (lf 15101304993)) (lf 3457353)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935570974) (lf 138001461477438) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 13355938164705535475754) (lf 7969786164642314584102) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3441021)) (node (node (lf 88521223397525) (lf 1035927976967716918) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130791) (lf 999907981678657598) (lf 16712130791) (lf 16712130791)) (lf 85767678656540)) (node (node (lf 126456052375714) (lf 1026943867054456918) (lf 126456052375714) (lf 126456052375714)) (node (lf 48934106488855) (lf 7231844329804901122060) (lf 48934106488855) (lf 48934106488855)) (lf 3326231) (lf 868392))) (node (node (node (lf 7231862348606289805445) (lf 8486403088396713525292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437512784544503480342) (lf 1130493677161185312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 107598678076773038304280612) (lf 999892586099720218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 12282159251) (lf 14630469718) (lf 12282159251) (lf 12282159251)) (node (lf 869299194305052832) (lf 138001460822078) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449960527) (lf 7453376409769309945894) (lf 7449960527) (lf 7449960527)) (lf 327691)) (node (node (lf 4228128799) (lf 1035930175990972474) (lf 4228128799) (lf 4228128799)) (node (lf 14564270277) (lf 7305703361494888349704) (lf 14564270277) (lf 14564270277)) (node (lf 25502318700) (lf 972886378143219782) (lf 25502318700) (lf 25502318700)) (lf 125354795368476)) (node (node (lf 10994736881380184383498) (lf 1117018059967381604) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709622493385) (lf 792710507210866700) (lf 123709622493385) (lf 123709622493385)) (lf 3162407) (lf 102261695397928))) (node (node (node (lf 614411) (lf 1026915280154820652) (lf 614411) (lf 614411)) (node (lf 16711688377) (lf 1103500666968145956) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798918) (lf 891800694129475616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 14563942537) (lf 15301689444) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 122059347632202) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 7453340383171314171946) (lf 2023669) (lf 2023669)) (lf 837769590141796363)) (node (node (lf 2617548835) (lf 8412670170690432434248) (lf 2617548835) (lf 2617548835)) (node (lf 182526178574404) (lf 909801898499457032) (lf 182526178574404) (lf 182526178574404)) (lf 3187075) (lf 7822320292945868685340)) (node (node (lf 97318390292645) (lf 138003608567816) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610379350219) (lf 7231817312605183361044) (lf 122610379350219) (lf 122610379350219)) (lf 3178801) (lf 1035944469373550632)))) (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (node (lf 1400999) (lf 1130496974890811412) (lf 1400999) (lf 1400999)) (node (lf 1835231) (lf 891794097059708948) (lf 1835231) (lf 1835231)) (lf 3473729)) (node (node (lf 3288604689) (lf 119859250413626) (lf 3288604689) (lf 3288604689)) (node (lf 12685107357) (lf 138003608846378) (lf 12685107357) (lf 12685107357)) (node (lf 66527500754985) (lf 999903581887250468) (lf 66527500754985) (lf 66527500754985)) (lf 3252619)) (node (node (lf 119857237680274) (lf 8486367065097252634678) (lf 119857237680274) (lf 119857237680274)) (node (lf 56630687899719) (lf 6051207670890045292552) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007269) (lf 107764488405060) (lf 2007269) (lf 2007269)) (lf 7114244107)) (node (node (lf 125355399856260) (lf 1117009263874195540) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308436063486623812) (lf 6051225687487578062860) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244303) (lf 1035922479140667432))) (node (node (node (lf 4630618117) (lf 8486322023603420708908) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1130534358420930582) (lf 1466419) (lf 1466419)) (node (lf 6913040483) (lf 891795196571336726) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 1243039678052057092) (lf 123158724870216) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105565935583414) (lf 134704671424600) (lf 105565935583414) (lf 105565935583414)) (node (lf 1941613) (lf 891813892429758502) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 103914386186381) (lf 8043645209526441345082) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166964745) (lf 999889286356828168) (lf 48933166964745) (lf 48933166964745)) (node (lf 2039929) (lf 909831585313407038) (lf 2039929) (lf 2039929)) (lf 85769020833820)) (node (node (lf 26940786663433) (lf 1035953265466703958) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3277083) (lf 900819985864507432))) (node (node (node (lf 581639) (lf 8265096202707324796972) (lf 581639) (lf 581639)) (node (lf 101717107859607) (lf 1130507970812559392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099008066820260036) (lf 972862188887408666) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490139)) (node (node (lf 12416376981) (lf 868438) (lf 12416376981) (lf 12416376981)) (node (lf 5033730115) (lf 1103500669115629636) (lf 5033730115) (lf 5033730115)) (node (lf 1941681) (lf 909818391173873702) (lf 1941681) (lf 1941681)) (lf 94563771711499)) (node (node (lf 1318945) (lf 8265096213702441074752) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 101164197412872) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 972888577166475338) (lf 2007277) (lf 2007277)) (lf 6863008536317934354460)) (node (node (lf 12550758563) (lf 1103472077786349576) (lf 12550758563) (lf 12550758563)) (node (lf 14564368585) (lf 855760901994168332) (lf 14564368585) (lf 14564368585)) (lf 3309863) (lf 1026926274868150312))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641803820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 1130496976098770982) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563297027211302) (lf 828753601907441700) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424615)) (node (node (lf 972865490509791368) (lf 16643981418) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6778691653) (lf 134704670769240) (lf 6778691653) (lf 6778691653)) (node (lf 2007219) (lf 855785096081817648) (lf 2007219) (lf 2007219)) (lf 954865381221548043)) (node (node (lf 6644129827) (lf 1008916274136924232) (lf 6644129827) (lf 6644129827)) (node (lf 5302214727) (lf 5534689831825006821388) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 8412670146501176623132)) (node (node (lf 130303739125901) (lf 1130484879725854732) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410684874907) (lf 6125039689778361270292) (lf 120410684874907) (lf 120410684874907)) (lf 3309873) (lf 125351037157416)))) (node (node (node (node (lf 1335429) (lf 11543429164) (lf 1335429) (lf 1335429)) (node (lf 1958055) (lf 1130514567077117972) (lf 1958055) (lf 1958055)) (node (lf 193520556769312) (lf 7010483406417541988374) (lf 193520556769312) (lf 193520556769312)) (lf 3178821)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (node (lf 864795044787617948) (lf 1130507971886301232) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 57731139051561) (lf 999910178957115428) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)) (node (node (lf 1286173) (lf 8043735279319965663286) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 675614717875765256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 118759604682840) (lf 8121147479) (lf 8121147479)) (lf 123152416636939)) (node (node (lf 56627600613411) (lf 8486511196778003169364) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510599237829) (lf 7231817308207136849932) (lf 121510599237829) (lf 121510599237829)) (lf 3178773) (lf 12885426216))) (node (node (node (lf 11074084997) (lf 837764095804915756) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1130500273828397082) (lf 12282388627) (lf 12282388627)) (node (lf 15369789635) (lf 6125039693076896153626) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 10537312389) (lf 136352864600136) (lf 10537312389) (lf 10537312389)) (node (lf 175926223028256) (lf 138004682702958) (lf 175926223028256) (lf 175926223028256)) (node (lf 893029) (lf 101166210678822) (lf 893029) (lf 893029)) (lf 3473791)) (node (node (lf 6936696433977169445004) (lf 864793390150582330) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 7010510420318724866056) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988130267224) (lf 1071961172301643838) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 8486276978811053899804)) (node (node (lf 57727649128485) (lf 9150593986731289870426) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526426882121) (lf 999890386136907788) (lf 66526426882121) (lf 66526426882121)) (lf 3473693) (lf 1026920777309929512))) (node (node (node (lf 79791760605864921497911300) (lf 1008900880974135340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322647) (lf 137999447556128) (lf 135802505322647) (lf 135802505322647)) (node (lf 1099008066820014244) (lf 828753601639006240) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408225)) (node (node (lf 12416376969) (lf 126458467762266) (lf 12416376969) (lf 12416376969)) (node (lf 14161584323) (lf 1130514570432561222) (lf 14161584323) (lf 14161584323)) (node (lf 958547) (lf 122056931606566) (lf 958547) (lf 958547)) (lf 13422362635)) (node (node (lf 87046201075363972919820304) (lf 9150566950839874437184) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385788735498) (lf 999903580008202248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941693) (lf 1071975465952804952) (lf 1941693) (lf 1941693)) (lf 8486322014807327686684)) (node (node (lf 26941055131661) (lf 1130507969201946632) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885001) (lf 999910177346502668) (lf 16711885001) (lf 16711885001)) (lf 3195179) (lf 981894675969933352))) (node (node (node (lf 11543879812) (lf 116560447045686) (lf 11543879812) (lf 11543879812)) (node (lf 105016045559963) (lf 138001058676774) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143297191) (lf 747687705076613156) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 1269787) (lf 8043618185729653817398) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 138004682096744) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 855780693203468336) (lf 2023603) (lf 2023603)) (lf 102261695397899)) (node (node (lf 15235063971) (lf 9150566955237920948296) (lf 15235063971) (lf 15235063971)) (node (lf 1835208) (lf 6124985642184786214924) (lf 1835208) (lf 1835208)) (lf 3211529) (lf 1116978477548617756)) (node (node (lf 103915460010125) (lf 1130494775330652172) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224362949183415074970) (lf 7305631310497920057364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803) (lf 119853881704488))))) (node (node (node (node (node (lf 90117) (lf 1035953265466703912) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 122055186882572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101305045) (lf 747678908983590932) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 647199) (lf 126456051843126) (lf 647199) (lf 647199)) (node (lf 9224227824150620029098) (lf 138003608813606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108012517094375590) (lf 7305703376888051138596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 9150422830154240180278) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026937276696404162) (lf 6493884492663606050824) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859763) (lf 7969903263730184568880) (lf 1859763) (lf 1859763)) (lf 954873077803057159)) (node (node (lf 55528357437477) (lf 9150620998433449492552) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (lf 3178765) (lf 11543085096))) (node (node (node (lf 106663500726404) (lf 11543593004) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055115281) (lf 1130496975025029142) (lf 26941055115281) (lf 26941055115281)) (node (lf 123710025179297) (lf 7010510428015306260502) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 138000521297968) (lf 4362592287) (lf 4362592287)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459)) (lf 3375485)) (node (node (lf 1279039888305635348) (lf 8486529194683838267446) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15436677319) (lf 6125039683181291503624) (lf 15436677319) (lf 15436677319)) (node (lf 7986798679) (lf 999906882167013438) (lf 7986798679) (lf 7986798679)) (lf 819740897712603164)) (node (node (lf 10847144912192639614982) (lf 1026940568519524438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9002984002601856041108) (lf 6125039685380314759180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227927) (lf 15033172008))) (node (node (node (lf 11074183301) (lf 864785693569187884) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 138003608715290) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 7969714100451206758426) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)) (node (node (lf 10256632915856606773254) (lf 126458065109076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288670369) (lf 1130522266477199422) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676909) (lf 855775195645329446) (lf 15906676909) (lf 15906676909)) (lf 85767678558219)) (node (node (lf 8117414157133615890572) (lf 8486484160886587736122) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119310502125765) (lf 765686710423339016) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905573990584) (lf 972885278631592004) (lf 136905573990584) (lf 136905573990584)) (lf 10469687324)) (node (node (lf 58827831877675) (lf 1117015860944126048) (lf 58827831877675) (lf 58827831877675)) (node (lf 103972048137830297584173128) (lf 765688909446594572) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3244321) (lf 981886979388424232))) (node (node (node (lf 106507) (lf 981879283881033772) (lf 106507) (lf 106507)) (node (lf 12953526455) (lf 138001058660388) (lf 12953526455) (lf 12953526455)) (node (lf 61029808365607) (lf 101165808025632) (lf 61029808365607) (lf 61029808365607)) (lf 3391845)) (node (node (lf 14563844233) (lf 15033253984) (lf 14563844233) (lf 14563844233)) (node (lf 14161633475) (lf 138001997692998) (lf 14161633475) (lf 14161633475)) (node (lf 811091) (lf 909828291207708714) (lf 811091) (lf 811091)) (lf 15435874315)) (node (node (lf 15101075617) (lf 1035933474525855808) (lf 15101075617) (lf 15101075617)) (node (lf 14631395522) (lf 7969885227341442498568) (lf 14631395522) (lf 14631395522)) (lf 210014640652350) (lf 8043645193033766928412)) (node (node (lf 11068532859376786292772) (lf 1130514566271811592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 190221619183642) (lf 6125012668180596998164) (lf 190221619183642) (lf 190221619183642)) (lf 3457325) (lf 116554004594728)))) (node (node (node (node (lf 155659) (lf 1117019159478976552) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 1103472078591655956) (lf 1450151) (lf 1450151)) (node (lf 15034212570) (lf 855765300040679444) (lf 15034212570) (lf 15034212570)) (lf 3375425)) (node (node (lf 3288473613) (lf 109963645616186) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 1130507971483648042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273498697) (lf 882806693040783396) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)) (node (node (lf 120409073885339) (lf 8043645207327418089526) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026937276696404100) (lf 6124985639985762959368) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 958565) (lf 122058542874686) (lf 958565) (lf 958565)) (lf 1026937269984591883)) (node (node (lf 94569074278532) (lf 1026937269984608340) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 999880490532110348) (lf 14698569875) (lf 14698569875)) (lf 3293453) (lf 954857684640038952))) (node (node (node (lf 2483101701) (lf 7379517379178834346028) (lf 2483101701) (lf 2483101701)) (node (lf 1450157) (lf 1130512368188047382) (lf 1450157) (lf 1450157)) (node (lf 15101272225) (lf 999895884366217238) (lf 15101272225) (lf 15101272225)) (lf 3162443)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 134703329247300) (lf 106115691405495) (lf 106115691405495)) (node (lf 13355938164705535279146) (lf 792724800862027814) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3473789)) (node (node (lf 88521223397517) (lf 7379562422871689527354) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259987013) (lf 6493992579054663139336) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130743) (lf 891817186803892286) (lf 16712130743) (lf 16712130743)) (lf 981870486713860124)) (node (node (lf 26940786663461) (lf 1035951066443415638) (lf 26940786663461) (lf 26940786663461)) (node (lf 12618104419557713788998) (lf 7305631306099873546252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162395) (lf 16643981352))) (node (node (node (lf 73735) (lf 900814490588217388) (lf 73735) (lf 73735)) (node (lf 105015777091763) (lf 1130494776672829472) (lf 105015777091763) (lf 105015777091763)) (node (lf 107598678076771388835266596) (lf 101165405372442) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835)) (node (node (lf 12215050386) (lf 15033172054) (lf 12215050386) (lf 12215050386)) (node (lf 869299194036617376) (lf 1130534361105285182) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1648378493627318350) (lf 999907980068044838) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 11543085067)) (node (node (lf 2080595991) (lf 8412616123096857378880) (lf 2080595991) (lf 2080595991)) (node (lf 13490495625) (lf 7969786148149640167432) (lf 13490495625) (lf 13490495625)) (node (lf 2056429) (lf 122059079090246) (lf 2056429) (lf 2056429)) (lf 126454307012636)) (node (node (lf 10994736881380117200906) (lf 137998105485324) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136904298930389) (lf 855785093665898508) (lf 136904298930389) (lf 136904298930389)) (lf 3211559) (lf 1116994970222805032))) (node (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 134705073913892) (lf 136352328261814) (lf 136352328261814)) (node (lf 108203214782563847118798886) (lf 972865487422292000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 14564139169) (lf 136354743648356) (lf 14564139169) (lf 14564139169)) (node (lf 5704851525) (lf 138003609108554) (lf 5704851525) (lf 5704851525)) (node (lf 2056437) (lf 999903582289903658) (lf 2056437) (lf 2056437)) (lf 864791188308672523)) (node (node (lf 2885984291) (lf 8486457146985404858440) (lf 2885984291) (lf 2885984291)) (node (lf 182526178574348) (lf 999917873659576328) (lf 182526178574348) (lf 182526178574348)) (lf 3195139) (lf 8486403079600620503068)) (node (node (lf 97318390292621) (lf 134699302060040) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610379350171) (lf 7305604288900155785236) (lf 122610379350171) (lf 122610379350171)) (lf 3211569) (lf 116555346772008)))) (node (node (node (node (lf 548899) (lf 105564659515436) (lf 548899) (lf 548899)) (node (lf 1564843) (lf 1103478675661520916) (lf 1564843) (lf 1564843)) (node (lf 1827034) (lf 972858890352525332) (lf 1827034) (lf 1827034)) (lf 3506497)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 138000118644778) (lf 12953559213) (lf 12953559213)) (node (lf 57731273269289) (lf 7305793448880598712356) (lf 57731273269289) (lf 57731273269289)) (lf 3375481)) (node (node (lf 119859250954395) (lf 9150449851752004452406) (lf 119859250954395) (lf 119859250954395)) (node (lf 56630687883331) (lf 6124994647185017716744) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007253) (lf 108864000032838) (lf 2007253) (lf 2007253)) (lf 1008926169741606923)) (node (node (lf 1026915284114751620) (lf 8265123246295321624660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308436063486623764) (lf 6125012663782550487052) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260687) (lf 94565113888808))) (node (node (node (lf 4630683653) (lf 819749697295401004) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 1130493676758532122) (lf 3959873587) (lf 3959873587)) (node (lf 7181475939) (lf 972859989864153110) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 16443490488) (lf 1581121) (lf 1581121)) (node (lf 7315742821) (lf 909828290939273254) (lf 7315742821) (lf 7315742821)) (lf 3383707)) (node (node (lf 121506572230797) (lf 8265006138411358617658) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 738665112659066888) (lf 57729259986953) (lf 57729259986953)) (node (lf 13872496543863466164312) (lf 999917877283455038) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116978477548240924)) (node (node (lf 57727649128487) (lf 125351439925334) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526426882133) (lf 738667311682322444) (lf 66526426882133) (lf 66526426882133)) (lf 3293467) (lf 954863182198259752))) (node (node (node (lf 1122313) (lf 8412670155297269645356) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 1130514567882424352) (lf 135802102669463) (lf 135802102669463)) (node (lf 1099008066820260004) (lf 6125057710773940551712) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539291)) (node (node (lf 14563860629) (lf 16643981398) (lf 14563860629) (lf 14563860629)) (node (lf 5033746499) (lf 134705074176068) (lf 5033746499) (lf 5033746499)) (node (lf 15973843120) (lf 8781559997477323096102) (lf 15973843120) (lf 15973843120)) (lf 12214255627)) (node (node (lf 53330676293661) (lf 9150539929242110165056) (lf 53330676293661) (lf 53330676293661)) (node (lf 7181295691) (lf 7231979435594699227144) (lf 7181295691) (lf 7181295691)) (node (lf 2007261) (lf 122059347525706) (lf 2007261) (lf 2007261)) (lf 7084369465202851627036)) (node (node (lf 102266125508770) (lf 1130494775062216712) (lf 102266125508770) (lf 102266125508770)) (node (lf 16711885013) (lf 7453367388276404027404) (lf 16711885013) (lf 16711885013)) (lf 3326247) (lf 1035933474257109032))) (node (node (node (lf 95118293049477) (lf 102266795671606) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371814629418) (lf 1130500274633703462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407143526599) (lf 7305658340891777351716) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 972878685320429716) (lf 7379535399074901999670) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 97926681115941660810297348) (lf 16443490408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056439) (lf 101166881767472) (lf 2056439) (lf 2056439)) (lf 981886979388424203)) (node (node (lf 11208532131) (lf 1026930672914841672) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (lf 3547567) (lf 8486457122796149047324)) (node (node (lf 103915728511141) (lf 720652914045222924) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224371956933029675210) (lf 828750302298767380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424567) (lf 126450683002920)))) (node (node (node (node (lf 1597573) (lf 119858310889516) (lf 1597573) (lf 1597573)) (node (lf 1958079) (lf 1130534358286712852) (lf 1958079) (lf 1958079)) (node (lf 23623114784) (lf 6125057705276382412822) (lf 23623114784) (lf 23623114784)) (lf 3162439)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1130512369932877872) (lf 1564735) (lf 1564735)) (node (lf 66527500509225) (lf 972867686445547556) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 18143888236565) (lf 8412670160794827784246) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 5903651732698609958920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147447) (lf 14899675240) (lf 8121147447) (lf 8121147447)) (lf 1117015860944044043)) (node (node (lf 56628540153895) (lf 9150593983432754987092) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701)) (lf 3195157) (lf 13422362664))) (node (node (node (lf 13221568645) (lf 7379562415175108132908) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 1130507970409906202) (lf 12550824099) (lf 12550824099)) (node (lf 15369789603) (lf 828750302701420570) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 14295474325) (lf 14227783764) (lf 14295474325) (lf 14295474325)) (node (lf 175926222913568) (lf 1130511271360757822) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315693613) (lf 1071957877524906022) (lf 7315693613) (lf 7315693613)) (lf 3506559)) (node (node (lf 8117288054694580748428) (lf 9150449853951027707962) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745161) (lf 7305658325498614562824) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905708437720) (lf 7453376426261984362564) (lf 136905708437720) (lf 136905708437720)) (lf 100066027552796)) (node (node (lf 57727112224777) (lf 9150612001129799385178) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287332425) (lf 747674510937079820) (lf 53332287332425) (lf 53332287332425)) (lf 3490077) (lf 1035927976698888232))) (node (node (node (lf 9740205152082650513412) (lf 1026915279752052780) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 1130534359092019232) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 7010510433512864399392) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 14564139159) (lf 14630600794) (lf 14564139159) (lf 14564139159)) (node (lf 15235326147) (lf 1103500669249847366) (lf 15235326147) (lf 15235326147)) (node (lf 958515) (lf 1071978768245833766) (lf 958515) (lf 958515)) (lf 14227767307)) (node (node (lf 10625756967207516225552) (lf 8412724209487914467392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14631395522) (lf 855758702970912776) (lf 14631395522) (lf 14631395522)) (node (lf 1810621) (lf 130856782774376) (lf 1810621) (lf 1810621)) (lf 819740901202378780)) (node (node (lf 24741897609229) (lf 1103489669972656136) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867454554312) (lf 972854492306014220) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244331) (lf 1026930672914726952))) (node (node (node (lf 11544002701) (lf 12214517814) (lf 11544002701) (lf 11544002701)) (node (lf 103916399648923) (lf 1130507971215212582) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805189808295) (lf 828755800930730020) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 50031738724379) (lf 8264979114614571089974) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 5460866824533992112136) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056419) (lf 7305793455477668479024) (lf 2056419) (lf 2056419)) (lf 105558888153099)) (node (node (lf 12013887651) (lf 9150593976835685220424) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 3227913) (lf 9150566931048665137180)) (node (node (lf 130303739076749) (lf 1130496974353940492) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956382669815962) (lf 7969714097152671875092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440955) (lf 1117012562409111592))))) (node (node (node (node (node (lf 155653) (lf 125351439925288) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 138003608600588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101304989) (lf 792714905257377812) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 9961593097067841011718) (lf 12214681654) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9224227824150620029082) (lf 137999850209318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720617126) (lf 7969786163542802956324) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 7379562420672666271798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954873085387358340) (lf 630578721601978376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1728691) (lf 999917876343930928) (lf 1728691) (lf 1728691)) (lf 981894675969933323)) (node (node (lf 10773096719422698307588) (lf 1117002666804592712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14295916739) (lf 7305577262904345001996) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 819749693805658152))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 1369121227708629008) (lf 1130500273559961622) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101321377) (lf 999890386807996438) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 1130534360165761072) (lf 4228341815) (lf 4228341815)) (node (lf 58830516477995) (lf 7010555472807673069606) (lf 58830516477995) (lf 58830516477995)) (lf 3391869)) (node (node (lf 1279039888305635340) (lf 1026920777712959542) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15436669122) (lf 6493974564656153624584) (lf 15436669122) (lf 15436669122)) (node (lf 7986798647) (lf 882809987549134910) (lf 7986798647) (lf 7986798647)) (lf 837755296490520604)) (node (node (lf 127005875298467) (lf 119853881704534) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 828750301761896460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079) (lf 15301640232))) (node (node (node (lf 13221666949) (lf 7822320301741961707564) (lf 13221666949) (lf 13221666949)) (node (lf 11437260579116744491030) (lf 1130534358689366042) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 59930162274341) (lf 828753601236353050) (lf 59930162274341) (lf 59930162274341)) (lf 3277145)) (node (node (lf 10256777031044682629126) (lf 14227947604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 869299194305118384) (lf 134705074126910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1957999) (lf 8781505954281794551846) (lf 1957999) (lf 1957999)) (lf 1026906483658555403)) (node (node (lf 2214846491) (lf 981886980462428218) (lf 2214846491) (lf 2214846491)) (node (lf 14564270279) (lf 828759097586614280) (lf 14564270279) (lf 14564270279)) (node (lf 2056411) (lf 909835983359918150) (lf 2056411) (lf 2056411)) (lf 119857237147676)) (node (node (lf 10994520700901422022666) (lf 1035953265735155812) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12691792317210438565960) (lf 828759097855049740) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277089) (lf 1026922976333217832))) (node (node (node (lf 221195) (lf 9150566939844758159404) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 1130507971080994852) (lf 136902151184567) (lf 136902151184567)) (node (lf 65428391780391) (lf 855771897110446112) (lf 65428391780391) (lf 65428391780391)) (lf 3424613)) (node (node (lf 14564139157) (lf 136354475212896) (lf 14564139157) (lf 14564139157)) (node (lf 15235375299) (lf 1130534361642156102) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 122058140106794) (lf 811059) (lf 811059)) (lf 868363)) (node (node (lf 123158188531868) (lf 954873077937373256) (lf 123158188531868) (lf 123158188531868)) (node (lf 5033730061) (lf 891787499989942280) (lf 5033730061) (lf 5033730061)) (lf 25636552766) (lf 8486367050803601473564)) (node (node (lf 11068532857727317475340) (lf 1103500665089097736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 190221619118106) (lf 828747003763834900) (lf 190221619118106) (lf 190221619118106)) (lf 3506477) (lf 1008922871206674472)))) (node (node (node (node (lf 286731) (lf 136347495776296) (lf 286731) (lf 286731)) (node (lf 1564849) (lf 1130493676355878932) (lf 1564849) (lf 1564849)) (node (lf 15034212570) (lf 7453367392674450538516) (lf 15034212570) (lf 15034212570)) (lf 3408193)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 1130512369530224682) (lf 12953559227) (lf 12953559227)) (node (lf 57731273498665) (lf 891813892295540772) (lf 57731273498665) (lf 57731273498665)) (lf 3391859)) (node (node (lf 120409073868947) (lf 8265006136212335362102) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 6493920521460625080328) (lf 1630279) (lf 1630279)) (node (lf 958549) (lf 104465953521726) (lf 958549) (lf 958549)) (lf 116555346771979)) (node (node (lf 125355869642914) (lf 1035944469373567060) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 666609717644263436) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 94563771711528))) (node (node (node (lf 4630585349) (lf 819749695953223724) (lf 4630585349) (lf 4630585349)) (node (lf 1581233) (lf 1130514567211335702) (lf 1581233) (lf 1581233)) (node (lf 1013431976714764448) (lf 999903580947726358) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)) (node (node (lf 1243008891726479364) (lf 13422477384) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953575611) (lf 134703463465030) (lf 12953575611) (lf 12953575611)) (node (lf 13355929156955920744490) (lf 855785095410728998) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506557)) (node (node (lf 86322065875085) (lf 7822284280641524072506) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 7305649318299359805448) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781943) (lf 8781541996272953114686) (lf 16577781943) (lf 16577781943)) (lf 1026906483658653724)) (node (node (lf 22542605918217) (lf 123152416637014) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 7969714092754625363980) (lf 1777753) (lf 1777753)) (lf 3195163) (lf 837769590141796392))) (node (node (node (lf 188423) (lf 9150485875051465343020) (lf 188423) (lf 188423)) (node (lf 101717107957911) (lf 1130496975696117792) (lf 101717107957911) (lf 101717107957911)) (node (lf 107598678076773038304034852) (lf 7453340374375221149722) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440987)) (node (node (lf 10805764245) (lf 15301640278) (lf 10805764245) (lf 10805764245)) (node (lf 869298094524989600) (lf 1103490773510832196) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958119) (lf 891803992664358950) (lf 1958119) (lf 1958119)) (lf 837764092583575563)) (node (node (lf 4228112411) (lf 954868679890862144) (lf 4228112411) (lf 4228112411)) (node (lf 14564270217) (lf 792708308187611144) (lf 14564270217) (lf 14564270217)) (node (lf 2056413) (lf 1071978770393317446) (lf 2056413) (lf 2056413)) (lf 10469851164)) (node (node (lf 12550774955) (lf 137999716098084) (lf 12550774955) (lf 12550774955)) (node (lf 15101272277) (lf 101164465848332) (lf 15101272277) (lf 15101272277)) (lf 3227943) (lf 900825483422728232))) (node (node (node (lf 1946263557) (lf 1035922479409578028) (lf 1946263557) (lf 1946263557)) (node (lf 1531963) (lf 138003608797220) (lf 1531963) (lf 1531963)) (node (lf 108203214755541699262988326) (lf 1071944679627227168) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079)) (node (node (lf 14564139145) (lf 15435907174) (lf 14564139145) (lf 14564139145)) (node (lf 6778593349) (lf 1130534361910591562) (lf 6778593349) (lf 6778593349)) (node (lf 2007267) (lf 891806191687614506) (lf 2007267) (lf 2007267)) (lf 864793387331960843)) (node (node (lf 2886000675) (lf 954873079279550536) (lf 2886000675) (lf 2886000675)) (node (lf 1495254454881517580) (lf 972852293282758664) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3252619) (lf 9150485866255372320796)) (node (node (lf 103915460059301) (lf 1130534357481406472) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610245066907) (lf 7969687075554907602964) (lf 122610245066907) (lf 122610245066907)) (lf 3244337) (lf 1117009263874179112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962706092076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958059) (lf 1130500273425743892) (lf 1958059) (lf 1958059)) (node (lf 1843297) (lf 5903651740395191353366) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 1543675923) (lf 12483117114) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1130534359763107882) (lf 12953559197) (lf 12953559197)) (node (lf 66527500738633) (lf 882795693897973796) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)) (node (node (lf 981886983818403986) (lf 7822320307239519846454) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 56630687948871) (lf 6493929528659879837704) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023543) (lf 1071965575314260038) (lf 2023543) (lf 2023543)) (lf 1026940568519524363)) (node (node (lf 125355869642884) (lf 981901274113589332) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308434414017740820) (lf 828747003226963980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293455) (lf 1116987273641295912))) (node (node (node (lf 9463472261) (lf 7084387488397454164012) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 1130494776270176282) (lf 12550856883) (lf 12550856883)) (node (lf 7181492323) (lf 122055857864726) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 14295408787) (lf 126457259802696) (lf 14295408787) (lf 14295408787)) (node (lf 35738356162593) (lf 16846143672) (lf 35738356162593) (lf 35738356162593)) (node (lf 893035) (lf 972878685722574886) (lf 893035) (lf 893035)) (lf 3408255)) (node (node (lf 103914654638221) (lf 8412580091001303466042) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745221) (lf 6494001586253917896712) (lf 57730333745221) (lf 57730333745221)) (node (lf 1693419988264583272) (lf 972881980096708670) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94568469331996)) (node (node (lf 57727112241161) (lf 1117018059967332438) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348809) (lf 6494001588452941152268) (lf 53332287348809) (lf 53332287348809)) (lf 3375389) (lf 100061329932328))) (node (node (node (lf 9740061023700435124228) (lf 954857686116761644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015642841239) (lf 134705073881120) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099004218327990436) (lf 738678306798600224) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 10805764233) (lf 123159932829786) (lf 10805764233) (lf 10805764233)) (node (lf 13356277955) (lf 138003609059396) (lf 13356277955) (lf 13356277955)) (node (lf 974965) (lf 999917875672842278) (lf 974965) (lf 974965)) (lf 12482723851)) (node (node (lf 10625612834976808796176) (lf 981890277923536960) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7181393995) (lf 7305766411889671651336) (lf 7181393995) (lf 7181393995)) (node (lf 2007229) (lf 1071967769371410506) (lf 2007229) (lf 2007229)) (lf 7379517370382741323804)) (node (node (lf 1417261) (lf 1130496974085505032) (lf 1417261) (lf 1417261)) (node (lf 136904298930377) (lf 999907978323214348) (lf 136904298930377) (lf 136904298930377)) (lf 3457321) (lf 954873077803057192))) (node (node (node (lf 94568470126724) (lf 105565330604086) (lf 94568470126724) (lf 94568470126724)) (node (lf 1414164371814629402) (lf 101166210785318) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 127008828350631) (lf 7969741127546529169444) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 972878685320429704) (lf 7822257256844736544822) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111478853827) (lf 16846143592) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023651) (lf 7305766433879904206896) (lf 2023651) (lf 2023651)) (lf 1026922976333217803)) (node (node (lf 11476967587) (lf 1035937872303800392) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 5903624713299868942348) (lf 7449731143) (lf 7449731143)) (lf 3383707) (lf 9150539909450900865052)) (node (node (lf 97318390243469) (lf 1103472078054785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956933029675162) (lf 7010483405318030360596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522871) (lf 7114244136)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (node (lf 1071961176731369638) (lf 1130491477466808342) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 193520556769312) (lf 6493992586751244533782) (lf 193520556769312) (lf 193520556769312)) (lf 3211591)) (node (node (lf 10403094675) (lf 12885606464) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1130514568956166192) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282128667113555558440) (lf 122056797388836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506553)) (node (node (lf 18143888236557) (lf 1026920777310191670) (lf 18143888236557) (lf 18143888236557)) (node (lf 13423403202) (lf 7969687068957837836296) (lf 13423403202) (lf 13423403202)) (node (lf 974951) (lf 130854232637544) (lf 974951) (lf 974951)) (lf 125351439925259)) (node (node (lf 10846928731713944436742) (lf 8486529211176512684116) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121510330671253) (lf 7969687071156861091852) (lf 121510330671253) (lf 121510330671253)) (lf 3227925) (lf 14227767336))) (node (node (node (lf 10000375941) (lf 864785692227010604) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 1130511268944838682) (lf 12550824083) (lf 12550824083)) (node (lf 15504007363) (lf 7010483408616565243930) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 14295408773) (lf 119860995244116) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421873) (lf 1130512370872401982) (lf 106115691421873) (lf 106115691421873)) (node (lf 892973) (lf 7305766428382346068006) (lf 892973) (lf 892973)) (lf 3539327)) (node (node (lf 8117414157133615939732) (lf 9150485882748046737466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101532535098123534404) (lf 7969741112153366380552) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905708437688) (lf 7969885260326791331908) (lf 136905708437688) (lf 136905708437688)) (lf 105563585773596)) (node (node (lf 57727649128457) (lf 1035947768177016922) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769429) (lf 828755799320117260) (lf 66526963769429) (lf 66526963769429)) (lf 3522845) (lf 864793387331960872))) (node (node (node (lf 9740205152083120300038) (lf 1116987273641639980) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9076653869361651925158) (lf 1130494776941264932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029942616135) (lf 747685506053357600) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 10805747849) (lf 136354072559706) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 138003609075782) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 828759099868315690) (lf 974947) (lf 974947)) (lf 704523)) (node (node (lf 12953329821) (lf 9150593972437638709312) (lf 12953329821) (lf 12953329821)) (node (lf 1663170) (lf 7305793433487435923464) (lf 1663170) (lf 1663170)) (lf 1126034063100707004) (lf 7084387479601361141788)) (node (node (lf 26941055082509) (lf 1130511267736879112) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 1071978766501003276) (lf 1794139) (lf 1794139)) (lf 3309867) (lf 1035937872303685672))) (node (node (node (lf 94568470126724) (lf 119858981978166) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916399583387) (lf 1130514568285077542) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108016365720846534) (lf 7969759141945038684196) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003)) (node (node (lf 50031738740763) (lf 8412553067204515938358) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853765) (lf 5682227753418909384712) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056403) (lf 7969885249331675054128) (lf 2056403) (lf 2056403)) (lf 981890277923356683)) (node (node (lf 15235113123) (lf 8486529204579442917448) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 3260681) (lf 8486529180390187106332)) (node (node (lf 6936768500368374268044) (lf 1130500272888872972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101305051) (lf 738671709728833556) (lf 15101305051) (lf 15101305051)) (lf 3473723) (lf 1026943867054456872))))) (node (node (node (node (node (lf 286725) (lf 1117018059967332392) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 1130534357749841932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832803997) (lf 101165002719252) (lf 14832803997) (lf 14832803997)) (lf 3309887)) (node (node (lf 1140957193) (lf 136351656640566) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 1130534359494672422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 792723701350400036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 102814874558611) (lf 7822284278442500816950) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026930679425286276) (lf 5682263782215928414216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224480056518695862450) (lf 972874283515314224) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116554004594699)) (node (node (lf 125905692565667) (lf 981901273039814740) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 864785690750451752))) (node (node (node (lf 872488965) (lf 6863008545114027376684) (lf 872488965) (lf 872488965)) (node (lf 1369129474381414416) (lf 138001058545686) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101305049) (lf 7453250300183650320406) (lf 15101305049) (lf 15101305049)) (lf 3408201)) (node (node (lf 14161240211) (lf 12885770304) (lf 14161240211) (lf 14161240211)) (node (lf 4228341791) (lf 104465953628222) (lf 4228341791) (lf 4228341791)) (node (lf 13355938164705535475786) (lf 7305703377987562766374) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 9150611981338590085174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 720650714149552136) (lf 1646665) (lf 1646665)) (node (lf 7986667575) (lf 7969885257028256448574) (lf 7986667575) (lf 7986667575)) (lf 900805692213231644)) (node (node (lf 15503646887) (lf 1117012562409111638) (lf 15503646887) (lf 15503646887)) (node (lf 9003002018649834291348) (lf 7010483400919983849484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293463) (lf 15435874344))) (node (node (node (lf 13221798021) (lf 900814489246040108) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 1103472079396962336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 107598678076773038304280644) (lf 7453250302382673575962) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342681)) (node (node (lf 84023517546408279781031942) (lf 136353669906516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194305118368) (lf 138003609010238) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449960551) (lf 7305793449980110340134) (lf 7449960551) (lf 7449960551)) (lf 85769020735499)) (node (node (lf 2214846487) (lf 9150566947541339553850) (lf 2214846487) (lf 2214846487)) (node (lf 13490512009) (lf 7010555456314998652936) (lf 13490512009) (lf 13490512009)) (node (lf 2056379) (lf 8781560015069509140550) (lf 2056379) (lf 2056379)) (lf 123155772080156)) (node (node (lf 10994736873683535806474) (lf 9150621013826612281444) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12691900403601495457864) (lf 7969786150348663422988) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227941) (lf 1035930175722176552))) (node (node (node (lf 352267) (lf 8486529189186280128556) (lf 352267) (lf 352267)) (node (lf 16711622839) (lf 1130514568150859812) (lf 16711622839) (lf 16711622839)) (node (lf 61029808136231) (lf 7453367399271520305184) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 12416458889) (lf 126459138850916) (lf 12416458889) (lf 12416458889)) (node (lf 8338874188302428700867) (lf 1130522267282505802) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13651122103079349665842) (lf 101166479114282) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 16643981323)) (node (node (lf 1335331) (lf 8265096218100487585864) (lf 1335331) (lf 1335331)) (node (lf 7315431437) (lf 7969903241739952013320) (lf 7315431437) (lf 7315431437)) (lf 25636487230) (lf 864776897476165660)) (node (node (lf 11068532859376786243596) (lf 134705073684488) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1558295504352788506) (lf 7010456383720266088468) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522861) (lf 1026937269984591912)))) (node (node (node (node (lf 548875) (lf 100067101294636) (lf 548875) (lf 548875)) (node (lf 1958065) (lf 1130494775867523092) (lf 1958065) (lf 1958065)) (node (lf 15034212570) (lf 882786897804951572) (lf 15034212570) (lf 15034212570)) (lf 3440961)) (node (node (lf 3288473609) (lf 12482953274) (lf 3288473609) (lf 3288473609)) (node (lf 12685107373) (lf 1130514568553513002) (lf 12685107373) (lf 12685107373)) (node (lf 66527500755017) (lf 101166076461092) (lf 66527500755017) (lf 66527500755017)) (lf 3424627)) (node (node (lf 102265051635858) (lf 8412580088802280210486) (lf 102265051635858) (lf 102265051635858)) (node (lf 56630151028807) (lf 666607518621007880) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040053) (lf 122058945527876) (lf 2040053) (lf 2040053)) (lf 119852807929867)) (node (node (lf 1026915284114751620) (lf 116555346788436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 1026915279751708712))) (node (node (node (lf 1409392645) (lf 8412535047308448284716) (lf 1409392645) (lf 1409392645)) (node (lf 12953460909) (lf 138003608682518) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 855766399552307222) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 10182981046450943836164) (lf 119860189937736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325111) (lf 138002266783818) (lf 12819325111) (lf 12819325111)) (node (lf 13355938164155175485482) (lf 882806693175001126) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539325)) (node (node (lf 103914386186389) (lf 864793388808405050) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745223) (lf 7969732104954111623176) (lf 57730333745223) (lf 57730333745223)) (node (lf 136356019617974) (lf 7969903271426765963326) (lf 136356019617974) (lf 136356019617974)) (lf 1035913683047612444)) (node (node (lf 57727112241189) (lf 1117015860944044118) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348821) (lf 828752500785184780) (lf 53332287348821) (lf 53332287348821)) (lf 3244315) (lf 864791188308672552))) (node (node (node (lf 319495) (lf 954857684774584364) (lf 319495) (lf 319495)) (node (lf 105015777091751) (lf 1130500274231050272) (lf 105015777091751) (lf 105015777091751)) (node (lf 125909316706469) (lf 891797395594592282) (lf 125909316706469) (lf 125909316706469)) (lf 3473755)) (node (node (lf 10134659209) (lf 15435874390) (lf 10134659209) (lf 10134659209)) (node (lf 4765294659) (lf 1130514570298343492) (lf 4765294659) (lf 4765294659)) (node (lf 1958065) (lf 7969903258232626429990) (lf 1958065) (lf 1958065)) (lf 864785690750451723)) (node (node (lf 4228112407) (lf 8043735284817523802176) (lf 4228112407) (lf 4228112407)) (node (lf 972888033719779464) (lf 855785093397463048) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056381) (lf 1071965570348154950) (lf 2056381) (lf 2056381)) (lf 136349911810076)) (node (node (lf 102815948431523) (lf 16846143605) (lf 102815948431523) (lf 102815948431523)) (node (lf 136903762026697) (lf 7453340366678639755276) (lf 136903762026697) (lf 136903762026697)) (lf 3260711) (lf 981890277923356712))) (node (node (node (lf 3020136461) (lf 9150620983040286703660) (lf 3020136461) (lf 3020136461)) (node (lf 34638576115739) (lf 1130534359360454692) (lf 34638576115739) (lf 34638576115739)) (node (lf 108203214782563847118569510) (lf 6494001601647080685604) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408231)) (node (node (lf 828750302433935496) (lf 136354877866086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 55531042054213) (lf 134705074339928) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 972870984980430890) (lf 2007251) (lf 2007251)) (lf 900822184887795723)) (node (node (lf 3422904355) (lf 9150539933640156676168) (lf 3422904355) (lf 3422904355)) (node (lf 182526178525196) (lf 1071931485487693832) (lf 182526178525196) (lf 182526178525196)) (lf 3285391) (lf 954848888681562140)) (node (node (lf 95119232770189) (lf 1103463281961631756) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245001371) (lf 6051252713483388846100) (lf 122610245001371) (lf 122610245001371)) (lf 3260721) (lf 123151745466408)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 1564839) (lf 1130507970007253012) (lf 1564839) (lf 1564839)) (node (lf 23623114840) (lf 7010456384819777716246) (lf 23623114840) (lf 23623114840)) (lf 3547567)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 138001058758704) (lf 12684992669) (lf 12684992669)) (node (lf 66527500738601) (lf 891802893152731172) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)) (node (node (lf 119859250946194) (lf 8412616117599299239990) (lf 119859250946194) (lf 119859250946194)) (node (lf 98530627489893313900199942) (lf 7305586267904576503816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991351) (lf 111063023288394) (lf 991351) (lf 991351)) (lf 119853881704459)) (node (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 119311307530437) (lf 7010456379322219577356) (lf 119311307530437) (lf 119311307530437)) (lf 3326223) (lf 12214255656))) (node (node (node (lf 10000343173) (lf 8486340038001930223660) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 1130496975293464602) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 6051252716781923729434) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 117108525670547) (lf 13422641224) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028272) (lf 16443179112) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742765) (lf 122058140074022) (lf 7315742765) (lf 7315742765)) (lf 3441023)) (node (node (lf 121506840682637) (lf 8486367067296275890234) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166948361) (lf 828753600028393480) (lf 48933166948361) (lf 48933166948361)) (node (lf 1693419988264583256) (lf 122058542219326) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 7822194192156302082076)) (node (node (lf 26940786647049) (lf 1117019159478976598) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526963769431) (lf 828753600296828940) (lf 66526963769431) (lf 66526963769431)) (lf 3391773) (lf 1008906378532012072))) (node (node (node (lf 9740205138888510980100) (lf 9150539918246993887276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015642742935) (lf 138003608764448) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003074083391570215076) (lf 6494001599448057430048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375457)) (node (node (lf 12416458903) (lf 125358956118106) (lf 12416458903) (lf 12416458903)) (node (lf 13624713411) (lf 134703328591940) (lf 13624713411) (lf 13624713411)) (node (lf 958563) (lf 972868785957175334) (lf 958563) (lf 958563)) (lf 12885426187)) (node (node (lf 10625756950164884652048) (lf 8412697187890150195264) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979639883) (lf 7969849198544423469064) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941725) (lf 122060287049816) (lf 1941725) (lf 1941725)) (lf 7822239228152575868956)) (node (node (lf 26941055131685) (lf 138001058430984) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950553) (lf 891789699013197836) (lf 16711950553) (lf 16711950553)) (lf 3162411) (lf 109956934729768))) (node (node (node (lf 10470137988) (lf 109963377180726) (lf 10470137988) (lf 10470137988)) (node (lf 1414164371814563866) (lf 134702523793446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805726941383) (lf 999890387747520548) (lf 135805726941383) (lf 135805726941383)) (lf 3342697)) (node (node (lf 972878685320413320) (lf 837769592020877366) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907571876035) (lf 138004683014254) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023635) (lf 7969849220534656024624) (lf 2023635) (lf 2023635)) (lf 102261695397895)) (node (node (lf 12013838499) (lf 109958277021768) (lf 12013838499) (lf 12013838499)) (node (lf 1843401) (lf 6051198665889813790732) (lf 1843401) (lf 1843401)) (lf 3178761) (lf 1026906483659030556)) (node (node (lf 130304007577741) (lf 1130493675819008012) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029609626) (lf 7231844334202947633172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035) (lf 136347495612456)))) (node (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1130493676490096662) (lf 1450033) (lf 1450033)) (node (lf 15101321437) (lf 6494001593950499291158) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 134705074012208) (lf 4362592315) (lf 4362592315)) (node (lf 61030211084363) (lf 828755801064947750) (lf 61030211084363) (lf 61030211084363)) (lf 3187075)) (node (node (lf 15944730714125) (lf 8412724203990356328502) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457260597442) (lf 693629116385280008) (lf 126457260597442) (lf 126457260597442)) (node (lf 974935) (lf 7305793463174249873470) (lf 974935) (lf 974935)) (lf 774704900767809564)) (node (node (lf 10847144904496058220550) (lf 1026937270387376212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406084) (lf 999883789067042828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391) (lf 704552))) (node (node (node (lf 11074117765) (lf 8265006130714777223212) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1130512368456482842) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 7231844337501482516506) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 909831586185822270) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941733) (lf 7969849215037097885734) (lf 1941733) (lf 1941733)) (lf 10469212171)) (node (node (lf 8117414157133615939724) (lf 9150539925943575281722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532535098123517960) (lf 999890385868472328) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1121531563521802424) (lf 891820485338775620) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 109961632350236)) (node (node (lf 10920940892388331929636) (lf 1117012562409242714) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 66526426865737) (lf 7453250294686092181516) (lf 66526426865737) (lf 66526426865737)) (lf 3178785) (lf 900822184887795752))) (node (node (node (lf 13490004101) (lf 8412697176895033917484) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 1130496975964553252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029942616103) (lf 7010555469509138186272) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 12416458901) (lf 125359358771296) (lf 12416458901) (lf 12416458901)) (node (lf 14161600707) (lf 108859503738950) (lf 14161600707) (lf 14161600707)) (node (lf 974931) (lf 7969786166841337839658) (lf 974931) (lf 974931)) (lf 14630469643)) (node (node (lf 15100813469) (lf 8486529200181396406336) (lf 15100813469) (lf 15100813469)) (node (lf 1786059) (lf 7969876220142187741192) (lf 1786059) (lf 1786059)) (lf 7986864191) (lf 9150422815860589019164)) (node (node (lf 59926672416805) (lf 1103490769484300296) (lf 59926672416805) (lf 59926672416805)) (node (lf 50033349713947) (lf 1071933684510949388) (lf 50033349713947) (lf 50033349713947)) (lf 3326251) (lf 109958276907048))) (node (node (node (lf 253969) (lf 123157516910646) (lf 253969) (lf 253969)) (node (lf 105015911276715) (lf 1103500667102363686) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108016365720846502) (lf 765702103586127908) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 8486340043499488362550) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056371) (lf 999907980739133488) (lf 2056371) (lf 2056371)) (lf 1008911876090232843)) (node (node (lf 8338730055520019054755) (lf 1026930673317609544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 828743704692031500) (lf 6107603027) (lf 6107603027)) (lf 3293449) (lf 1035913683316555804)) (node (node (lf 8707709976289488486564) (lf 891789699885613068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832853205) (lf 6494001592850987663380) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 1035951066443415592))))))
set_option maxRecDepth 524288 in
private def p23285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37742a784ff09e6152c0958dff04c2084410582028b3f142473642058ada39fc102812b1d1108162fc89cd1cfe377450f856d1cca08fc3d4804b00a6153c27f84f30a963a145248517011a051c5308261032e084410281ff025a087c0788a0d075a00a404a853701861a6c2cf86890d3e17542bb81bf0936015a530c54f0a9638122b6c5f91cfe39943d480531d1615b471f82631d1a377427f84f304c2299472f820b14c208844534a639b9202740a1456d9cfe37742fc8e8b1cae1ea4732854509fe13cc2a381130256298c0ae8e8d04c2299472f856d04162982746c20d049e29840d88a5c9d1739fc54b8e550315394611082ba952f15142a38017022d17e62fc85090f5206ec0db8e7f1cca014c2a38e6d0d2e1a643078a971c7e098c44a88a7053e0ada54bc7a9037617e42848e6d0d2e1a6430781b7030239fc6ee8e6500a6054454b812b1d12395c74582bb114e39441618a889d1739fc0c0812b1d12208a2fcc7a9036e39fc6ee8e6500a63a140a885f9152d3a262a7854b1d0f081c10482048bf339942a388f1112a099445382bb053e183430a86a70c2e17e435e827509c2159254bc4ff09e6097c1068a969d0b39fc73280531c7e099c4784e3f9bba38fc0774e838d6a3a0635385f89cff38745214e7d85aa0c722c5c5dd0caa162a73dc03500ed39e629a8e778a921a5435386a49ceb1a242ea4e73802e00d4738c143022939964428e71054a3994738c547112939be23f89489c9b39343494e659cca2212736c5170a6939ae10d8e3a9cd315142a381170226153c2a6801d002e02740c581f50285399e35a864b8d4e192a732cdb50d6a1a9c2fc8e4e9cc738442ed4e61898a134a51dc6990d2d16562ca8084945328ec6ee8a288c6f1a9c31b4e5f8a8e20e414f88428bd7072c2ed85d90d221a842e685eb1cbb378415082289cb7147c2b24e5995820dcc5654e578a8e074c72ac01d1b91394e19c802d00b139460e082c3025615b44fe81db14c104b62a28547013a04b408a4e4f84660a9413a4e4d8d661ac46dc459b8b361a842bc4e4b946e128c52040fd81fa290a724c1b714b938fe04e8dc894bf086c6eb49f782e6062a2ebc69f0bad15b652f89f713f515a602780850b2215b42e6858d0ad217a42a38e3f1bc1391e0b684670345391634885cc94bf07740ec8a5e9c871a442bd4e418a8a278c6cb89e09bb7013c0d88dda9c7f08fc15882b30451383e02680851c1e031a71ec54508262a0a2fbc6b30bed384e2ec8e13044938ee2a584d293ef075c4fb4ddb8052015256cca7d08ce2b622c2c6a10b0935ce6ed82248d17139c2a48d730d1538e62ba85649c6f14242ba8db89c6b00fc03a4e339c3a2a42718c5cb1c5f1a842ec4e2d809e3882715c0cf027938362a7854d006a00dc0a045c986e60dd456c45718b9217442b485710aee188c7064e298b220212713c0850b1a16442b4856d0aee187c706ce0d00b13896348861e9c47174432a86229c4305b40cf4e1f8a8a0d7a70ec5450825386e0958a4e9c3315141b9837515372a746cb8a9a9c2f365c56e4e1580aa00140614e138d4217aa2b7c56f0109384634885a29c1f168c34885908adf15bc2c945f18ae217c2706c0090631382e0328067146d382626388209c0f1a7c2cf4dd9810a37642bb45b18d0616c254bca97036e275a702c20d1c0915be2b785a50185381610981fe9bdb37b42e4412b825637ca701c69f0b91380635085ac9bff08346fec54f0a96084c101461b8d3e186a6fdc6a10b1d37e62df81569bef05540428df59bb216fa6f9c5470a8a044a6f8c5a50d06173a6f7c0c300aa167c6f6c69f0aed37ae350859a9bd315c42e84de78d6a19ee353867a9bcb04fc09e803d00f1378e2e880850ae216526eec5470a8a37720c6c18d003206526f0c16d0339377e2a285f49bbb027c08b4ddb810a17a46ecc69f0b19375e2a58dd5841a134a6e9c01b1ba300840c54dcf807636026e6c51d1b97158c2bac6b10aea1a8e35185489b93151c6e3c545022d17d62098af68ae715cc2fa4dc58a1e09a429e4dc387a6370628782690a7d36fe28783cf0a7536f6289855c9b7702ac0784db98a2e15926dbc52b1b5f143c133853c8757148c18883aa8837152420d8daf0d4905e60bc80229b6b14842b24db387b2369a6d8c4170c6e36be35386589b5b10640a880bb027936ae28485368d1f1a3c27346398d3218e26d4c6510cbe17fa31ac6350c931acc3244da78a1e14ea31fc3ab0c6a1acc31f4da5852a157232dc4170d2e1a6432d4da38a2211442ab839e9b43148415082469b3f14341d8837d0721367600b801f0609366e0bb81750511366614282130511365e16e83628003001c000819f1b2b08942e4869f0bd10a262a382889b270a4c2ae4d918d0616926c7c50b089a36362a486650d321aa20bcc17702f2141a6c5c53b0a520c922a0c5290a81150e28785429b1310a42ae4d87883e15721adc2d706b536161a08d8385aa0c7a6c0c34b00c135fe212840e9afb0d1c18e4d7b8a920adc35286a70c1935e614b855c9aef0d5425a83e11aeb15243248d738d661a8a6b8c5090a6a11246b7c6950cc71a9c3314d6d83c635ae2a485e30d121aaa6b4c35507cd359e2b18d658d26358e35986b09ac3029c0884d5f8a12146c29b4387870a0e1c0114d5d87020f82299c5090a65) (q (ReplayFast.packedGroup 6 0x131c5438103011a296c27f84f303362ae447c80d704c10716081808f011a07140e4c58715410716081808d039229920b8c103011e03f42a28547099e05c454c8271043229cc3e18103011e2a8a081c1031bae086c081c1030ad203f42a785450a8e071452c85ad152609c44a284c915ee35fc1648a5b056a24c2549c10314b2151472c8d9715e9296610c8545137a38742a3854501fa07141388e85150606c43e1490b94b2242a0e2c1030ad203f40e285ad0bb20dd41b98e1d0f9d297615a890a8f9f151470245d98a9e15145658a9515ee08446bf8a870592296c0d882b50f9d16b670c8aa4838b08547194171842a2a22081c1031bae086c081c1710432040c0b8c5691c75040e3e48e850ad201940258a9315aa02142c6869f0aee040c55e8a7b036205b40b88d851576394c564410380ca012c042858f0d4217642d68e8501fa09c40828103002204640e281d503b2075c52e804b010a164434885cd0b1a1a7c2f481b11cb92b5656a821515152b563e48e8501fa019402584ff09e602142c6869f0bd2085453881b104522a1452c8ad514991f260a681450f9237fa549ca931d0a03f4032804b010a163c35085ad0bb239bc53d8271020a040c0088119038a07540ec81d714bb27e471a8a5c9cdf164434885cd0b1a1a7c2f4804b03623784710823f08c208a452c8ac895273a1410a8a8b029a39bc1998a929d0b15a473ace1d15412a6e2a28a9a9cdf019402580850b221a442e6858f0d4216b42c6869f0bd215dc07e8a71151606c402c8005000e04140ce829d045139ae31283168ad3082c2b44e2784de127e250849f0d15281e2a2854715ba2a4457b8d97140d38561698e3e9bff05345634569841a15a4536c545137b104c5634861959629ec2a284fb09e6151c1868467090e26f44a18209151608ac0e188608ad315142b4841314d92bd62a2835f0b9129b62a284cf1c2a2bda2b4ce1d1506133c07e85450a8e29b46cb856914ca281e1388a0f128915a60a68065009602142c786a10bb216b407e856904e205b408181c500de04640ea807b140d29b607e854509f613cc2a3848715ba2bdc233894304e229961048a908c3b1874316c6a10c59293e02580850b1a1a7c2bb8059000e378a4e6c01f06c1272e57a8461150503f670e80fc8f9315146bf8a508bd715141b145878a8a35fc52741c98a8a35fc1048a4c82df16b42ec816e82e3012c22d8dff1bc505be138814d00ca0f7c25181cb039212f4008816b02e205bc0ea855f01fe0464037868b139638d44e645698b1a1a7c2bb8a9504222a1c015858688cb090c53244638486383a07ece1f0bd62bdc57580fd011e2a841068ac704122a44251827104162bdc541846308be2bd2231c4fb09e6151c73741df95062bdc27d84f30a8e2b742438467129103f62f58af715d60dcc0ef8ac704262a4425180fd042e2a0a07ec2131522019407c8547041a2a840d8856901fa1f220efc5eb15ee0dcc032804b029a02142c786a10bb2077c1088e271521077e2f58af706e601940a6804b010a163c35085d91506077c54884a304e205b40e541df950617ac57b837300ca053402583df04122a840d881de8483128434541df810a164434885cd139e151c6b981d503a6059c0ba8de3033a29b423284630482077c3454acb9bae2b2a0c7c441031d2b5613080d704b917ae2a2835f1cd601940258aeb041e086410d821515422a0c5638a91011e05b40d8814d1cea2b7456a83570bd52b5602580851bc6163422d869f1b0a15dc56a8e5315e939d61b88de308c22bd24fec08f010e27f2736c1b11bc539ae735821b158d39ae13882151521398e2cb80849c4f09c425183df0392072c4e7855f1c4d397e51883731459392e0df8e4b148938fe25183589c4f05c40b784bd0d152b960258e268b931724572837115d9385e2c680849c2b0dcc1ba8e059c2e2baa6f1cde3033d1a36150819c89cf1a9c34684e68f5b0a7c3d648f7854223da52cc2a114b1242e2a2854712160a944984dff83622a8e0da8aa28057012c0d6802b00a937ee11782c89beb09c41544def9c8617b2537c08d036229922c3ca950b0e29ba507c4a315d504b6013802913f204b45074a97809600b419c8056950b0ad41144a658096298432a85d1033a00440038dee94c3012c2bf85a71c2929662a28547053e23e2524c1b51591287e0428df502b5283600a80851bf615aa2eec6550bb9161e0ba85868d6305d410146258c12189234bc6550b6517e60ba818a8bab163c04245878a8e07a40e9456d8096021c03880571c86161a29bc2710389093e1c083e2840b019c0e241bf80a61ea47328e7f0ada08145068e3f04c6093c0df8e690baa06d453941bf8f5239942fc8e7f0ada081472a8a0d1d0a014c71f8263049e2a5c0c884eb0a9613ec22885170a1237740cb81bf09361a5c29b83ad01e2027401182f7116d1a5e34b86990c1e229c15b8547053e22520dfc59f037e39d434d424f837a06c45428a59049e2b2415a88a68bab39fc1028e650ada28346ee84ff09e639a42ea8e6b04c117562b682050f52399473f85f9141a153c2a28547022615346e4809d028607bc04980531c7e098c742859f114e1a6c34485d503aa377411f804b032e093c0df86b1143a29345288067029e0a7c0618e6303911ac62cf86930d661ac415a8db8941b) (ReplayFast.packedGroup 6 0x15142a38117002e00746f9812b01f239946ee84eb09f613cc2a58195058601840ae83df041e35fc6c0834708a211fc548819101fa3a245338aed14022b640ed883087bf164451342c3802a275a0cac2c301ce242c00a835513c5040e01581031582082407c8ddd09fe13cc1308e651516128c2678aca820708240158ddd09fe13cc13084cf0a9e040c163819486af0274011426f806e0d5a0cac0f907be3992081c26f09d613fc27d84f30a960384076819502fe0d5c6c084510a7609ac159822f02050d5e2a7854d0a8a151c739410381f239946ee854509f613f40308d81068e0ddc173840d0046040c0498a910abe29f4516824306ad157e54885690946157c1ab419584de038427584fb0a9600e46c084510a9e15342a285470322065400e81f51ce116461218a7886af13ec279848306ae030c2d186910c060aa40e188310f0a20bc4e5848d15c50f7e07e8aae86af01340278a2084df03e4732801513c6133c4f684a304122752015c02b04de086471d426f841600ae70e8a43005629b20b7c03900c100ae2a2802b1afe05ba0e2c3df0d1505be015801506ae27a2015c545005605bc73a8e1d02de071413781c914ae2a0c01a854f059213fc2798af70b5a05340328091009e0dcc04285910d22187c2a782c9056a164c1ef89cf06e6013c27d84f30a8e121c56e82d308ce0c6c49b89630a3e389a137c54f0592153409f8a570a8a151c15a8af7139e281408e87630eba09bc3b341c5842a07122c9c34700c107160e2858f8a8a00aa0e2c1c503be15146bf835781ce2ad20efc5451afe07220e2c16f0a9e15142a382c9038a29c45398a4b04e20ad449c8355126107162a28413009e153c0b782c9029a01942a381c9152209c4550858f14ae0ad4048893906ae02142c986830c0a37d40e281de8b1f153c16484ff09e6163c2d2890a8b5b29742c785a581b209822c7c54f09fe13cc12e82c51215161e4ec80e7155105be104816e893f0e046bb416f82de1f2473f416f8a8a05bc2678e7f1c6626f42a2802b09fe13cc130849e8abf090c543449f893e151420981de893f09c42a285471202128c2fa430d8ea20a843ae426f84de0f7c2af849e83bf2a0c1218a2e82df15ac06a8e33041e39fc0ef8e1d0ad62b1c70e830d1cfe382c6ef87cf04e238742a2854706e6128c37b894502de295c350858f010a02245028347037d077e2b580d509e613ec243856b0a9e15342a381df158229ec55e8acb10c2119c251894901f638ac3bf41df8a8a00ac2a2841315ee09c425181de8ad7005470e89e8839300544f441c581b22ad20dfc03500c103f61aa890a802b297c53680150a8a151c0e28025939a045a00ac0fd037e1a3401282110ff237742c38545002a00ae2098aea802b1a3401282110ff215142a38117013a007c4a1856b01fa06fc4fe8015009601a4015808506e617d2015c0fd037e0844025858d0d3e15dc01584a3151a28440148057025b0c9c18e402b8b1a1a7c2bb804b143600a402a81bd15f1009607e85450b9a250c3468015004a15ac6ee802b140e2a6a015c68d1286005401280fd037e00ac0e0812d0b5a0dcc1ab85d8825b395c0ea80690a8a151c08b80931be604642b58ddd009602142c685910d3e1a442c185770b4607242d2812d00e227e402a81ef1c9116960348a088393012c51281c914e500ae2d28dde804b03f452287f91472290451f8a3500d20dcc4fd808f009602142c6869f0aee17a40d8808f0a8e009400e81d303aa0892012c0fd009600ac02a8a33004a00b40ba802305aa28f200ac68d002a084470e88f8941f0ad40aa48f981fa23e40df45698ad228c24feca9d1512128c552401593fa15142098e3d0d1a250c0e28a0f0ad60c342e480151542395c504c1d51411283e0348aea941306c40258d72802b07142b5830d0b92012c00a8a9115ee2a74033816d15b239b2346c21913fa15142098a8312861a340e28ddd0ad615142a38117042a007c50781b11412288c50a8324944711945154a158096116c71085d1145e19541218a60941f250c5504a0988ca288a0e2c54508260712346c2190d1a37744fe89430ad6085400a8a9d140f29f451681b108c927f607e89fb8a8a173620981028ad702340478e1b13f90056169837100d2012c042858d0b1e164434f86a10d2215dc2b585cd13f638f42a28547022e02740498ddd009605b400a8029142a28240d882431bc127ee2a28547022e02745448a111bb629c2346c0fd148208644a180fd1472151420980fd146a06c410a8a3702da0dc4034808f0096040c042858d0b221a7c34885e90b9a1a3411445a58a8a151c08b80931bba03f40df804b00d20dcc2518a711446090c06185a50d06164c042808d010e293409589fa9287151420980fd0a8a250c1b1801f1b92290a4a1c4cf01fa06fc10488f99522283c57b47f981fa392a3e1c0671c1d161e0a78a31145a15a62518a228393090c06141c581fa290a0b8c61b0aed040e0a78a2f1bba290a07eca5f0206023c04681c90416071407e81710a8a15a45658a7b1c3e2b042518a490ff115a60e281c101fa040c0b8808d0a8a151c13889450ad20c346cb85870946281c6bf8a528b0f15142a380fd038a09c40b88a870f8605c40da8af88ad3151c2a280fd038a09c40b884fb09e6121c4a187c302e2151407e8547128a))) (q (ReplayFast.packedGroup 6 0x137626e856083ef07dc03c4a59855608d41414a57854a357c6b2856494a708341664a519ac61582526c3d70a85198621884488ba317443304a4386fa290a525ce5b0832292631886ba94870ebc72d83930c721ada51ec4030ab928e6201839e946702740874a318c9627f2517c383073d28b6319867c945712fc2ae4a298a1e0c2e14b84c10ab90c0e181801b0615289e0208a2585ae0c12511cda709ea114a510c61f0b2d28761ff83830741286e25989ca943318dc331844709c60e4250bc3830749285614f827689571a8c2ec84aa942318e41c84a098b22181c25642d98a02114c228804705b20c12503c161058d281614d8284940310044fd49fd8cb2105a4fdc10b07e927e617d8da293db187c34e8daa93d3145c6d549e3887610e401149e187060fca4eec28f0ab927661d689d781760e824eac3b31379274e3038590939f39dc29949cd8bea193a4e5c06900ce250a4dece771b55258e032806302a604924a4c24f128b193451d8daa928710cc256493986fe0f9a498c5f50b71242e02786231c4a37a4714800d033d240603483730c5523e600b818a90c3010403b482f808606422c1c31902e20162095c02f009a0224417812b1c0e160a417c12100e11fe615a82a88f9f00b404781bd067201623e4c40502851d8e04f810e8b8301c42e081568ebb053c12180c28b53051c04a83a9018a0f1c2e285a88ea3010403c447787ba102a239c47308ee141a380c4070ab90b8617082df0a0d1bde6f6819e8d6704dc03b46af85b60c12356c6450c9a0f82355c37f07c10afe15f855c8d5313442ae46a7884a0592350c271010a175c350801103951a9601e80768d3f00fc34f46a184e2053407f469f83ea01e234cc09b019517062c285c084b3096412a85068d2f117c26541fb8b2217d41b641f983f607e42ae469180420c1a347c50f0ab91a366ca819e8d1718ac6fc4689871e02ba343cd9b0315080622d832483fb08042ac81fc826b00fc0fc813500e91a166c6844a8d0700fc03b430985aa0c2233fc03d00f919e62a4861505710b6e16d82d90a0d171e0eb816b1c26071a0c2c1850b8e176a2bac5750ac119de2cb86758c62105a339c3690c12165a338ce23063119b60278de28ae301442b8453780ce14da333c0691c7d19960348e148cbf0144723456d80c615b232ec50f1b1519562a38d988257051c0954651828e29ba323c04303150166025805880ab012c02a405b8096016a02bc04b00ad0176025805c8897142c22540ff80ca03fa0cec04f0339071e03381c682030194080410580ca041218cc051063101c60318070862f014418b431b80a20c6a0d1c04f0345067e027819e8343013c0d040c7809a031a062c04d0189030e02680c2872b14341ca43938a1a0e4a0e5c06703950d6603483588a6b142429a45398a1214e21c8c50d07211136285844c888f142c22344498a161122322c6990d1d190634c86708c7b1a6432045f38d3217ca319c6990cc9164e35385928c5f1a9c31745e18d4e17822dbc6a70b6d171e34885c68b3b1a442ce462b8d3e385a30bc69f0c55185630b86148c03185c30045e78c2e179a2dec6170b7918c632f865c8c53197c328461f8cbe18f2304c65f0c6516ee32f85ba8c0f1a2433f46058d1219ca2fac6890c6117a634486288bc71a2433345d98d6619e22e8c6b30cd9173630486868b93182433b45c58c12191a2d6c6550d0916ae32a86748b4b1a0c32245a38d0617122a4c6af0a91165e35685488b271a942a445918d5615222c7c6a90a911636138814d0551097e0a2825e8a83143c2a044538a22114a142c54705090e8628983a087eb15141fa43f78a8a0fda1fcc54507f10fce2a283f288a3144422844598a22116222ac51108a9115e2888456874f144c1d343a38a260e8a1cfc513073d0e9628983a48a7b143c29e453f8a1e14fa145c54705150a1e2a382868507151c14143fb8a8a0fea2c3c0151c8115ee2948da68ad30b7418e455f802a27b229dc01513c513fe00a89e089d700544ee4423802a27521efc01513a509be00a89d884bf019404b811b01fd089e34485e2827715ec34885ed150904e609d855b0271077e15a8226832b108c20841558caa181a081c6970ba103f6106802a810b1a7c2d5402b810a2abc0158103010a03e427f84f31bba097c732854f058a03f45544085810a039c0ef4085802a06540aa89d901da2b0c01580f9145229440818a9901222b04034801513b209bc0a3804d00c236041a3832707be2aec55e808505a20ea4735859682ab163c0ca802b0ad609bc03083df02aa387452b43df84320d1c2e44155805637cc08c8155029e013403483df01220ad46fb43df820639d20aac0690206153c164802b1bba287451282b507be055410c8e5e87bf084438082190ad1065601580f9002a065451489d904de038407684eb0a9a13f41d08ac3142e29ec00a89d909f613cc0308d81068e2aec5648abd09060e3c23083a9131906560158ddd09fe13cc130854f02060b2400a854d09d613f40ca89e314fa2a745298a2d04de038412182b5143203b41d08ae7120e0e3c6c08ace832b00ac0818ddd09fe13cc130854f0592242c07c83551cc905566ee8a1d144a052404882b5010a163434f85bf02aa04646f9412b812a030a081c20b041200ac0818ddd09fe13cc13080150b0e) (q (ReplayFast.packedGroup 6 0x25143554e1b9c361ada4bbc3b3077e25da75ac09f02213ace15088849d630ef44de4eaf87662342756c4e314113aa621b8ea89d57054c20d4ea98a5211f24b2c3b707822592749ce930762232a31ac37f127218d41c84ea780360642752c4e90ab9160e2c180f49d4739346d54469862211a2257c435098e12ba750c2ef1b3d13be1fa84ef0a8a277274fc18908ad3a76284850d118d167e2c986950b3d3a6e34a85389d3318dc33d839109c612b274bc8c1118a3a562858e8c8247054c0914e9387760ebc4564e91842a134a747c34509012846508867c9d1b12cc745c43314113a2628b89bc9cef39dc29c4e5f91d612cc4784e3d82a639726f7c3bd075e234a6f1c3bb077a22e262bc3b713792b260a9868894af148452b45c1811217021f6cc5707d92a162488ac8926312f44984a6f896629ba522cde31bdd29060488a848ccf0dcc333466586e219922b6c0270ad928fe1ff8e3c946f0a846da4a3580ca15140348a411b2e28fc0338a37042228d410a8a4509f613cc72f41f183e23a1673980789ceb0d7c1ae838305ae0e924fdc35f06ba008417189fb03a539ce00d835c9ce3119c2b84e6f89c60f9a736c5590aae39ae08583f50a0a0a22732c02106b9397e23384870dc539762a485bd0249396603487111aba1c5a71ec10b1c79394e2c88e4b8bea0daa724c23504b9272e28f85608dcb12c403484bf0dca1b844e586810c52392436f8d5d0db939262ab84b10dca12fc37089cb0d021824034806306da0bb436c82f10db60ba433e8a3b07060e7c1d683cf0dce37dc36e4661891a060c25d86609c8f007400b81908d3305cc0d445838d3203da2b8c5830ae1310e0b681a2973b010c0604a6f85e229ba545cb9d1516310a720c4030741081605382049c7f0ff471ec38307e938ee28382db1c2b10fc0114c7398e606c470a495d87de103a4a9c7210e6a060c3a4430b880a0c2a12dc48108fa096c065495192a625441d9895c92a70ebc1db8952888f12e42234e3588ce067a719c57700a938ae1bf83909acb15846b28daa9bbb05a46ee4e27884211da711c3ef02213886213855c9c3f062c22b4e1d8a26143c1ed4b9d8242046c5ce460f8c1e386e51d859e9c3313dc6d34e1789ee14141304e139c260d6a69ec2ef076234f2566c3391599377e14f8dde9c2b06b46414e13943a0c12705c4f70741381612186509bff12fc5764df9852204426fbc5191b552d76197833516b937d62ae82c1085937be6f78d3d067634fa6f7c337067235226f2cde315b60cdc5664de3865a0ccc1988d429bc305b43364ddf9c9a167a5b0cb6506522d826eec1ab0cd9376e2108410988310dc2294b4d969a2d025d5c62d0b95121621884468903121427a848097370fcc0884b1b9636310408f8baa9637048408d8b9a961314445154b078a2e158257fc29f1b712bf657e8b0915f604745834afd95fa2bfc08f8b1a95fb048408d8afc8b07004c00385829baf12fc2284ac189762b021d5c37d07553736149822f0599368e29582650a793666261855c9b2b0df41c84c1b8752306a639cc73036e329a5a5c1ab035a2d2a66acdef0449309666a83a91849356e0d18df1018d336e6a68cd91996117466d4d4d9ab6352c22f8d4c9ab711842338d5a94a319d42b04657882e131452886569b17159433ac6750d7536061508db50d7b0adc30ac6150d792d360d58b4c9ae715742038304965706cc5954b25964606cc5924c57836a06f462b4ce9851a0b22602c4010ab92c366028b0d036a2ffa650c4c308b1309e21b84828ff305243fc45718ae2067a5fac2cf06520c5a5f9c169033d16c6203839e8b13006c010838707450fb663081b118b908161f6811681ff09c40ec858901fe001400882048b1316cc2d885dd0b1214dc003807097cf052c04c80c69553028c065422380d2128c0b68223033e177e55485d28447088c0e385df15531734265422384462aa42654be5825e28ca5dec2e506b92eb6303864e94b30a3452c4ba78a8e0a342ae4b97864a0d3a57cc433088d2bde2538de70ac12bd62ac85571bc92bb621b845095d718243344a2588a611440238a2495cf12f403785910bea0dba56ec2f705fe008a56cc4bb030608840f34ad585420ae2567c3cd14392b2e020807c9593066c65c4ac787a614fa37bc6f700b12b0e0ee8bbc9583060c2264abd8a5214f2344c68908312aee1eb853e9573187c1c84ab586aa3572557cbf317ca04745bf4aa98b5a1652552cbef023a2dda551c4bd13792a860e1835519d2309c1218ca0953b0d542564a9b8c0e17f254cc5910bc6111a548c6070951274e4e984a8951b2a445468bf5023e2e9a548ca9118792a560ae82c69527057c09f4a2194420e42548cbe702422e5a546c11b023a2e02545c11f17592a263f382ed0fa92a1e25b84c71b992a0e25b81c30d4617dc1394a7d82f605f42834a7b80ce165230ec079052e01da1acc37105a60c6c30e835894e70dcc1698467063507ae0f5807894e314742b1418f83aa063a29acd6f0a6929be219844a8b8b14242c5ce771abd160673383e2849317142c04245848a1384124420583b201c42c582048d1318c42cb459b80661a22057c337071e015c2cd80ae94db05ac0ed820494cf10f4532c52d0a0d29860b581d7038d29761ba845d0631296e04f80ca926301bc1b78931024d) (ReplayFast.packedGroup 6 0x1d344718ec111d212e42848597142216ec1d68eed0245277626089dc9d7b12fc770435786be01b41c183ff06ae3af41ae4ed984ce3922763c20b09a53ac624f88d2890f195427c84870422085c14349bd8a1226f21abc35706bd1f3624a87cc939f14244e74e9781f214d614d828686af01b4289835107060ffc51f83f501f20d5c5d384b1098212fc29a8ebb0e9e1cec412453580da0ffc1ab8513174e12fc51f85090a6a1d2474b83770e8e3ac476c8ec69d630edc3a14e978e9214247788ee70e7d14d61ab806d07060ffc1fa8513174e12fc26084b101f20d447798ef51d623bd4036851307fe2e9c26084bf06a20e0c1fa80f909623bcc2198e970a2e0f441cf82e90a693a5e7788815075a3a5a77ac35100da0e0c1ff83f501f2144c5d384b10a121cea773c3ad1dcd3bce2848ef51de535be6b785329de716442a485f50b7a3bda74bc4951d2d3bc61ff8383073e287471ec2d7008a0c1a1abc06d07fe38f41ab4ee193ba29b625f8a6c9d8312fc53684bf1de138f625f8a6d097e3b021abc06d147e3bcc1c183ff07ea0d5c75d8e5f104a1d3c45480f91dfa23940378e3c93530ee44d449ad83061e8a39dc59700de16ec3048ef686af3bcc0368a3f1dc23be43a4806d147e0d4439d874b08660d5a39dc5091db50d5e036850907060ffc1fa851306a20d74010801b135a0d5c1d6873a9df33bcc036838307fe0fd4770850901f20d4477e85970b76182477d8ef902a6048c05583a1075a1a2277ccef910253bf61ae802100360f341ab4efb903a3be60378ef786da049c17480ab07493bd6037881e9de71304778c06d07fe3b02777c3d107413bb60558a1c9b73011c02183a4940b36e407c8a049bcf0a846bd4a71844235ea0c2c4c7030a379c5384eeb902e230c25b8e6c9dd3098c7244ee7892a3b1a772c235051514d6259853515f13a5e1768e969cdb06146f38af69cbb12ec2c94ab995f22ae4334416b897e05aa729cd8d15f1392e2d686229c1312e41788a209b8b1ad457b4d71896e165a57bc4c70a3a158250cc37f144127ee34a82f11431250e0c18d708e8312e42c9473581f20a1a036c06d06bd19ce27484ed08f905ae339836080db05ac26089fb00da12fc25883511ca61d0233ec1c1128501b60b584c106a227ec036874d097e130472e42e387b2150a132c23514b20aac295826504220972036c06d02d613044fd83511d1a12fc3a4806f09620d44725867c80db05ac26089fb09620d44171852115ee3824409806d104a09b62948dc480db05ac260835104da12c425f873500da207a704c5210a1a2ef61508e3895ef130425f881f086612c47048af693f7155c4fd8e6c8cfb14342c842e3897e13042a8854706a2207c40782f1046a19f42968bbd06ba0b8c283467d898212fc40f84330962382441084a70cfa18cc223848d0f053b8e0c187a89dc312cc25b881e88d310d426384689cd7140c32a497187660efc4b84a218a1a288239dc58f141228ec0e08d5f1cd61cea76fc2111c913b7610f84d295d70db4575844a87ab0f546d341e99b2a23420b5ce911cd605ac3a0816b118a07a4536816b03d20d4425a8e53902e2304037850b1ca505ae7488e6b03d205ac39a8a6d0e9a0d443a48e8d85e212d428685970b1e3a34304863306da076c5374e6b88020a44735416b83d205ac76e41fb85e207ea76ec35114da397276dc5910c0e061270fc3b3077a26a20b5c1e902d629b61ae86738042006c70f4185886a131c253416b83d212d41a88edb096a1434339406d8a1a3a3417884330a1a165c2c786090c660db4537844700de01b40b58a6d092e061276dc50d06a2165c40f860900de0daa339c2f10ce521a625c84bd10d13b560b1842c9d63125c3c14e9184123a4272ec50d104623a425e82f100de07ea70fc2e505ae387a277c823097a01bc72e41e9851e13bc0f48eb08cf3054c33c4ed3877e0ddc4564ecf8766232a758c22b06ba080c00d80769d5f07fc34182029d37131c4524a11942223a274bc4471ade14e2255ca191d3507a62558e9103d22ef42294ac98a2e3ac24a8c2d706b912ae25581c106a23a5c286895105e212e433949518a1a08bc4748e611da512ae0e084ef051e151c1a88e9709561a3c1fe895094cf0bc46ca49518a1a254447188e90e9a229c4688153075e12e434449518a1a3a3445188df119a0ebc56444ab86a2070474b8ed11d9e25441fe89dd09d213b428684ab11d22344757837d05e212e451044ab8a1a12d474684ab098a131c23e88e69423145c25c89bc935b151c11a8a6692a30d440e084ef1d2e26b4451889d114e0bc44a1837d12a228424d6cecf1daa26b476b4ed9892e1c824d6c50d135a2b2276bc8e9092e1ea2564c4b51d1a1d2456488de9dab3b3c28689ad1daa23a425c8e769dab12d473b4ed3896a12aa768c2dd06b926b61de83b3135a3a344d44ecf91d63a5447844ef8802042c2774ecd84d603ba765c43309663b266c684489d8f12cc73b4ec59d2a1b82761c49b091e200a760c51313bb151c4ee4ebf8a3e38e21abc39f07420b5c1ab4ebd85ae0f4c1cf4ebb8a12142c4754c578a32315a75cc3b71315250e25989429cdf148415085629b5336a449c44d98c3e19a21f3ce6f09ae13642568bad07cd39be3518a090c9239ba75bc2e505ae11420bec17d02ea114a4a2c517077a)))) (q (q (ReplayFast.packedGroup 6 0xef442748178ace142c127881709c6250a40bc5670a16093c40b894390363c14494c4bb1d11205e2b3829102161004142829b1252206440b83b714963b7c78a49298522042c142829b097638da493cf051251159e2b3824f0a163ac44784567849e159c08588dc8acf071412789610a160a4414284e305363afc4d344e387062802243c3b71291090624b8942838b093c0b58291139a21ac4d089c9096e14340e285050462140c11a89270a42164c35a848713760dfc27182410acd121e493852113920a44085840107f22bdc2b089c7098a3b4424341c5939a093c0b589a10a1a272443584b70522164c35a8a6f1376138c2b384a1038a26d2537c29102160a1414d8e5b13690aae10882aa939b093c478824f12c23c5c148850b1dfe23724d9c505140125c608585348bc317843064961897612cc438495792e2399c6da49298976142c78449198912125c3ff48d58a16162c43f4735904a237439a88f090ab12ec25988548cfb13645374369939a0da2127c67d049e05ac46f467d849e19f4471481f853618e233ecf17049e2354465850b093d18e628f83810b02159229ac2910ca9099656087a8849f093c132816b052214d478f881f11d212dc134815d0c720b1c460829b0a1a38e231cc407125114d6285824f04ca143c0b582911e3a255c31c8407174e12c471c829b0a6918e6285829110d2163c31c891912c23c4c33e49618a163bfa4abc24f04ca3c74285850f0522042c2008a01174e14142588285053638e2494cdc309ee3c6a48cc8c9117a17661d78a668a6b09a454a44dd89ba12a2127cf1702d6093c4348291081a14d446b85d911d20d541ab8ae88bb30a442c98eff0d6a26cc51b8f231cb514d64b0895706aa3bfc1af8ae8849f05ac29a850b10d20a4474b8eff0b261ad451b88d10a161a8c32485930d6a0a4428f8e5b0bb235741278561053608440e280f9098a3b642178431050a24a427c847e838b1a8c32485930d6a147c72d824f123207126d7c5291b5d3a5e28582911dfe229a48cc29b01f208c4142453582d63c5c44f850b10d2164c35a8a370a1621a42c986b5123214d4746c4071dc23ba478d491991920ebc77c4535930e14d448c473586aa3a322ecc24f1d2e396a29ac5351cb5159e28685930ace1ad426e45678b261a8c35a86490bb2159c4b884a905361cd2791c29b1db22492790c51f0ae93c7e28f852112393c7628f852110f53c6e05d83d307413c6626388409e2f042c1488a010a0a1952500c4111401262e75f898a8cd7179c3354f1594862062548c59108662a42235c19b08d53c3e5d684a68cfb22dc46d8ead118918d61aa82f11c5618d431d80f90c0e19f41444ef991ae23244b3c2f112cd28661788a1890d312d44344eeb85c20c92765c50b1d95359e1788ab894571144023818a82d70a440b584010a8e3bcc5154a319ace36aa4a4c5191291218e1ec88b68d0f0c446a4423d8a123a220b5c16b11c605ac46d86871df20a4446288d1047a0ebc518416b82d623540b588631df222f428688c913ab0ebc33b416b852212d477f835502d6103457446878d0e2752749c3bb1e291a1e77c82911dd622c445f88d505d63a4c47183550d0e18d2775cf171e323ab446283551e1e3baa78cc991116e0d547368f0f11693c5e45e88af05d60eec4648f159b62367a756c2eb07763ab2343c0f90d0d3c4e1ec8a109e1f12fc2948dff1e1e3102788c2eb14413c3e02382d91dfa062a776c45308a239ae0238dd19ba20c12343ce6b097e3bb422980470d0d3c361108d80945727542008a2a95930bac6cf49d59df23a744c88ac911ba3be445e89d511912b2677c8ac9118e3a741bf8d7711e12b2677c8e9d1e1a26441488eff15922312786cef9117e26444ea88ca847b12fc32a8eed047608f456e4a3181f228c44b849d58a322752785c4bf18813c262c5887c9d5b36c47154de3897e11626bac35506da076c75683e094cb196c6d5499b9aea25c2355c3550d55264625a84bd1045262600c8021060925ee288843714c9218e25a886292e30dfc1f147e98fd2123c24887d48fd325ac24d87e8856f088415b496786fa28824b2c9671bc625944c841d19e020a0a0bfc1d102fd259e4b3897112f5259e4c4899b0772259a783c31d090125ee4bd83b1135d26464c883b512dd3c1646e83b7119113be20383ad09dd3c0e1428f01847608f40114eff86aa138a77ec5110a8e08ec21d85069dc3101c7704efb896a12f4438473583821cd277cc40714570a44288854714553bde1db8675160d218e25e88629deb0d547364ef3897e1a3a778c0f905093ba627b83971b4d1af635e856285570aac7744eed9cd61142773c31d090514d614d8ed889c71a8c32485910c0e0f941f080f909c6137c2568e39038214d276cc52b046a0a4476c4ee187a613ba76fc0ab02a204f215dc5930c1a0aea22ac43708a93b6614182111db138ee2a38023047638ea760ca5905563b7a75ec3ad074501b6036835e8e7712e42cb44ef81760e9a036c06d07fe13bc1c18efd07e913be036873b09de28fe1e98a1184d2150a277c06d0a260ffc4ee838307ea03e451f83571d7a229c3a688e311d2054c28584ee8e7701b41ff838307ea03e451f83570a260d445088ba70962130425f874d10463aec39d4a1180da0ffc1c183f501f228fc1ab88f1114e) (q (ReplayFast.packedGroup 6 0x12fc288894501662e9c2ae8177045e37f40ae82c882ef057414a813f028628c432340b98a0605dc51540b382ba108c0598295097e08bc52582028167251425f80b30172062c010843b060a1142059c401016625142118139022e039600e88f881670a5421184bf02d608bc6e682030592085c140813901c202cc072896508460a5425f822f040609fc14d8401128a0d7c0c381890a9a14442b1802308720b6428385151b16270c40089b906aa333c5b381b11a05158e25f851713d21a4c6b18e610ac5251614a8423097e14444a2855d02ba298e531813e94df0b5c011494582ba108c5378401097e114c22c84391b3a0c14022894494df12fc2118295132a05aa521c0950189265611782068847108c28884bf052a2654203855d0a8a0d7c2118511097e0a542038a430ab9297e10d84d2944f0d7c015499588460a5425f8995144e04dc6f18751045e07fc525c2130591289e25f82950a22157427d8457144e290e52f802a932b108c14a84bf0a220de42028845132a13ec22841c78946071a4cac9950ea128c600e8dc6943300fc03c46518ca209aa500c2210ff5108e2118547097e1444148884506f127360af842c8cd7147c33549778a1212f4744483984ba194606d82608abf31ac5b68d071866194466b4423940200fc21180788a770a7c15c44ff904a0adc3d54423907237fc0df84bf0a22075414b89cd06f2101442284fb0a8a115c1b081ef12ee14ec01584230abe0ac410b8321094608fc1ef84ff02da197c71881c6940b0cac5b14a019072378a4fdc4010716042431a49d986fa232a4e6c4bf087220e422849a3906e1e22424c4911091265651384bf0a2207d44d181f89227250448948f3853e23ca3dec4bd03cd1eb63de87ad0f5d21be44b81c311e120de41b849b091e1e4241bc86f09261e5211cc837127508de11b823892ef26542ae483992ee1d4241bc9cd1bbe20dc2638838939b3c6442149a5819203c24bbc95112ed08e611c802292ef25dc0fa8297097e14444d28378936b33e45ad81b1198526ce3fb87d7091e1fca3dec2a1054a1ef24d2c8451347134c4cac21b0055263e28b8a309277145c6b2491392760a94489498b860a10e42294277853e1594741827692ef01044bb49879d36229a4bbc297097e144422984fb087235ca4b8cb5119e606c465c4967891e1e6a0a0c117028124b644682eb111523de14f88f6920739bc4818562920f24b4152890692830a84481c29f120524f649f893d076225024abc4050d1d235646a8ca3036a2d124aac7e10fda0ec43fb4945822e04e2494c40107e5249e0cd8da091ab06cc0de8b3690bf21d41528888908f0a844ab4845880a157240dce1b160d162e1bb858a902f0ee4468467b8cf60efc1d988468cf7213c1dc88448b1725dc4b683b9131d137626e816b080a162c33d850513ad1cd608583f88cf705ac4b8858b02be05ac2028413085919ae28e89b68c6b0d741fc463389ee275a2c5c16b079a13722b3c433094d137631984dd046a159c2c588228c6726d42b3458b8a1612ec2c588848b030dfc1be89548acf13742c0854702d6101427882910aba159c39a88c68b0305ac1eb84f91b4d159e0b5810b02be2bd2273c3d70af51376434850b052214d408584dd09ce28642b3898e89cf26944b3899489bb14d4085829110d2137427386351175139e28582910acd1376464886912ce22f2252c66b03cd128630a856287ab14a41ea44878a3e0e042c0856087270f5c6e0424185da126456041c5975a35a20b5c1c502d6237c0b581c511d205ac1c984b50462141412081c51402121c20389d90a12235c46685171b560e0434a86930c9619ec2738d6309423572243c1c502d60e4c2828a010482121c46b8231118223341be85170a1236ac4a286950d2619ec2738d630943129425084dc89df164c6e24393848207140b582910726138c27784b710b6217c28b83b7102d13be1c984e3048214240e2816b0522112c77f89a2872709040e2816b0522121c1c9823d096e214c42d885f06fa145c319439382d6071412084870522042c200828505360e4c25b885310b6290c76f8a4a87270a440858285053628041bd840102d6071412084870a12165c4c5861f072602ac09e81510d11121e70f8eb88897142462b424f876e2332120c16b038a093c47541c58896238c2778505038a101c4ec8487139907160e2844b09de08d440e887f0a360902243c4b3089613bc11a88d4889713bc2828487080e2764225850b049e24a447844878896071424383bd1189121e22588c5038a208c25d816b1dae27ec29c444b930e26cc4e684ef046a0a44225881b10320edc243444b930e26cc4e684ef046a093c493844b14dd261e4e684b30a16093c4c38e88936726cc27749a7887a38522b3c3810b2e3afc314829b1de20f8a277c4ef11c613bc40e85670a2e090612087a2902f0e04319cdab0d2a1a4c3258d63140a0f8a120c43309660902277c567134e0edc40c88d1134e205c574844b886612cc28584ef05d235c42c786090c5218cc6ba844a95d3159c4d3824f130d269e2b3850b134e24a64948822952b145c75149a78966269c2b34487880e20644078d5f090e1a7407c86311b5929be2858a6f093e21ea537c4b30a16162a4dac4b3134f142c7444987876e37bc45d4949876e0ef44c34943876e) (ReplayFast.packedGroup 6 0x302592c1b5149d2c0e66e8aed8a1e144c57683af076e231a576c50f16062bb24dbc9b7092e1fca4b9c3b312e52c0e1d988e4960303b455b49718a22144c18145ef8bde25c458181b3160125c60da81bd176917be5e485ef1609235646a897087d70fac08943ed87da2c945934b3584c22c8e05c818c964303b45944b0d961a314c0da8b20961b06ec0d78b2291f70a7c15088fa96172c345858b0f0362300a585cbff03662c2a594cb4d166a2f8c5944d65888625a2479c2a111e52cd65a681b9037606bc59a4c6f868211425f6c37708212a2e5458bec8c2b185451b43e186aa12d478783e097ff06d40de8bfe986f14a46d94bef853e3afa5f0c4f90a0611f21b7c06f06dd2a965528be097432e8461b811f17dd2f8e0da81bd037631ba15dc15305752e8e08f8ba296372c6c5f14d5f96ee110c5c14b2b87fa0fe2594cb2b165135561528e389a8f04740ab4d0389821a3a67cc28f19f2073c0e84cf980460434781453b89860c0474f44a1853e128429d4cdf8f46237c0c1881c99bb33742878def11a63b4c4654cdd8a2622ea576c513117d05c60b88aec99a705842164cd188622a62667c4b31ca50c2601d830888d714942354cc984323b1a655ceb706b931e604e8e228e03144c14b87008d23006434844ab85d612e424a84aa969b31e45a68b3298f331e40d881ad190d31e663c81b719552c5e025804d00a22c5a63ec02100320a440e84c7b8a2615141ff855c98af0f341d34c518aae156c1014c41806a01e261dc045073d18fe6ca837d0c7d2f1e152823304e52e5661d8bc7172930fe20383a4987704845ca4b938242046c5c94937926e0a944884c1786ea39c25fdcbfb191e33cc0d58cb897f72fec0dc81af19452fee64081b318e12b5617684468c2b185456a4bf38796369a5d4cba919a235142338d5497532ea4664845d19a52ea6230845f1a8d2e665cc811f02362ea25cccb99024230fa5f1cbe317092e965d28b7897e30c7400d806097db2e245f6811d17f52fae5f4811d17ed2f8e5fc811d17d52e965f1811d17e105a65c18b79170a0dd40b482cf065219c25cacba502362e525e3c11f18752f060c188ea901f22040c1880e8bdf06c45dd4159837a0172062c1590b4617ba013c02700e1026604c80c497630a5409f4bad87ba044258fc149182d2c7658e8331065e2c7a58ecb1d066631425b6c1b508c215c25b3c3a907892d8e01380569553100c1e680f701e20e841318aa896bf005c00f830696a3130c228490b85ba0c922e4c45f17e6174c2e4849c801f242c18c800f002619b25a2ce4b09952aee0478cd500b1064e0238192834b011c77381a503151ae62a28aba8c0b181435c4aff852637ea537c04714dd2a462858a9093870ecc4e14af988ce117c6894af5839a05aa211c029012e046c04681010846015a058c5a11bd602c2576c37105a60c5a574c3411cf92b0e04f8e22815f00a40574ac1869a10841bc446f833611ba313c6370c4d2aee200868e8cb7196c6fb4aa78972106a551c10b0a0a0a12543c6150a75275e20389d694e321a44de4a63880e02ec7774a31898a24ea517c4071b4928ae17d8dd6940b0014062446d8ba211b24e6c4c1045e134a4e1c9e90d2a26ce31b8d94934712fc4c5c2fb15d9159e25985668e6b100439a4977880e3c6a4bac4b315f105de261817692830ffc517493d8a56099c55d456f809a15ba338c4670ce238d2481c50b1cb920fe0228304906f0f347204811879a3b5220cc153083119ee72685388cd729145af8a0516d918ce27b84f90151182e21c82f908a103fe04580fe8b17262c22c44d5853e222a211ce010af109fe14a81610f91061e1b0802a82ef10ec0c38452816702cc14b8423097e144413f837902be05da11cc0bb02be0f342168139040a0e82059c0b31bfe135417c84bf1882011c21b823904fe062c0b983ad0c663b9a26ac8f90167144425f8423016609fc11c83ad06f219ac26a858b0c623bec536860b102119ae74e80b30b16144425f83790c6208e449e866b1df622a414f8e388c170e0c50e812f07f1162e1bc858b0c1609fc11c83ad06f2104c4e644d5908a135427e8a388b170de411c858b0cf612dc2cf87e907660efc4d9849112e9167e284859e89ff018407844d589fa298c1d0856301be0b0a11cc0b3047210dc6ff84bf188239ac17c8047031605cc28884d51dce14b428a86311e0e131413582b112763bec454890312821ad45538592847302cc26a84ff0a2212fc31882391df6182c408c8a9112e0a7c46e88ef11e20d540c244ff89aa02cc25f85110c6208e44128e9d1152225c14f88ef150e23c211cc4d5016608e44bb88368473144425f86310a1213fc11c46318a8e0a44422460b81762b3a2b2c4bd14e113fe25e8e7689ab02cc0b584d502d6145c27f85650a122a8a2b2c9e90d26358c57f881089ff27a434a85090c6212f42c944d591523bec44b829f09fe183430585931ac613542b244ff853e13fa318c69d0c62105c41f496599ba2b0c63d4837906e21244d14945928a337c5e381db190925164a281d703ba2f024a2cbb103b231f2413c2a1053e209a13ac29f04e923e625f8dff1cd631022b1c03b00c10a06023845084ff10141bc40b3884612fc059840502c209fa059c423016612fc203815d04ff144414a817794c61572059c2950846))) (q (ReplayFast.packedGroup 6 0x554054419d809a2e141ba818f84322e3a096c3750153013c5b880650296024c2b740a7809e013407c82190c662f8423e8501015101360ce8afb0b56116c053804f16e2007c0268b7904862e040c7807f042608345bd8b7d02da06c40cf8e030aee04b20c7c04d16f2013c5b880a704862e042d5845b031e067457d80a3841a084c5be8b7b0b9206c4338404d833a2bec0c780a7009e2dc4026820b04222e345be8b7b042e17240de8b81029e028c53d829d0be208a20c7c18f15f6067600f8d7c831f063c5c681bd036a04ec5be418f831e020400f812c831f029c5c6810316fa06f42bf85f10aee380c04080a7031e2de410b821117022dec114829d0145063e2d5845b014e013c5b882431c5a24dc5c04103809e2dc41068b810416090c5bc40a7803e0c7419380a71b2215f41a38afb02062df42e48dec82b30d045c68a971705029e0278b71003e27c44f781591702063c04181470296040c5ba8b7316fa065c05280a715f6085c5bc81b1064a11cc70d8b8e831f013c5b88093018505660278b710126053c0614103809e2dc4049820f041608341048b8f16f22e045bd8b8d08be310c6f485a70eb9028e0518b7d020604ee1058b788207013c5b8824302da028c5be814f00ce013400f81030bb638a40e584c90213083c5c740a3809e2dc40a7801f01462dcc09d8b790486040c30182a90ff20acc5ba8b8b0d4e04246bf413b93de27c40518b73014a029c23a85aa820739141008c428147013c5b8814f0126028c08283dd08f6024c0278b71029e028c08283dd02062de4026801f064a116c11184cd171d040e0278b71029e01340818a7b0b5a007c09d8b8f0b56116c6cb8b870946132a0aac23f0351040e00f8103027711e41924103971e0dcc23d40a38b5e390c00f8b8d1afa0c7457d832702b1027e2d981550bba16bc722816d048614dc0ce82210b19013e00f809f1bee013c5c7820f16fa08645bc80a304362e042e48b7f01b22bec48780d700ba04ec5ba40a383621a5a04fc04f171e08645bc821516f605b41078b7d0b92086c5c0809f16e6028c05089f113de116c2398b85171a06cc70a8103033d013e0c78b7d0412082c5bd8b7904a2172c027845b1b8238b2027c251031e2df41058b79009e027c5b98de100ca37c42ea88ff16fe2bec0468dc28b57007c1924251813e2dcc0c78b7d041a2e041048b7b04e2082c5bc816d1bc2024c00f8e2f1c02072c08284a31bf9063e05180a1003e27c44f7818f16f209445c28475064909460c78b790b9223fc57d8375093a2dfc04f8b731bc2019400e82510352116c4878ae4893b06f45c6418f9aea063a15ac5c908ce37740078b768007000c5c6412d825a01720c7c5c9003e005c00e893306ea0dcc6f88b85170e116c18e8ae91b560c9c5c18afb171a1f3c15a857f0be216ac112818f093924ce02785c91bc2027c5b980650b2a17c46f48e31170224cc57d819714822dd2499cde1009e027c5b980651c52007c5278b85126635ca527c325063a116c1938a4e9c63084c5bd816d1c6a386c5c24de1813e2dcc03f8083028a05345c58b751702086c0cb820d042e2e3c57d8b7d16f206c470d8b85182e0c9c6f083789c37056c5c64dc19b821a5a70ac14d0126007c13886711c1f04141b88dfd87ba0d8c5c34df7864a2e126f8c37506e637da23dcd97170d11d623a847b0a0d370e06b8b749ab7023402b40098ba6380c31285770632002402d4be39bd2310a34bc8ff15f5000e0da80028b9b15dc02e45c98122023c5ba819715f5001e336862b000e38ca0adc213042e2dec5bc816d02b6067c2e985cd0d2e128c7688b86863f0d1c5f142b596ee357c2e441a3864e0ce418f82d51705056e22f8dc2801b08445bd806704162df4026862b0b7e2e2c2088415084a2dd415a815a8017053c0268243001638a47078e450022068a005c00b001a356a5f3c20b041a2de45c0816d0486068c6f88be684470dcc1114257828e05245b88257170137ee0eb82249bef2e1c4858b849bdb05645c64de1866210845c44ddf829218aa6e2c0671c5136b66e28dad1b8f035c5bf4dc581b62dfa6e1c21b171d37060da8b8c9b5b08fc0408b8913e227bc47f8afb01ee0944129824d16f236b45c28eeb05c2116c18e834117062e3454b81b50aee380c0d04dad81020cc41ba8b8f042a083c5bd8b7d02da06c40ce8ded00b936ae16e8d7c8f930a443e44da588c22e326d0cb7b16ee2df40fe81d703721e3a557c569170919c60338de0801f003c193816e801f003c0488b75032f039c5bf400f86ea119c6ba8d730bda087c007822905462e04557867105a6084c0cb8b869aeb06cc5c64d7388ce0dd47128e450632004c71a4b2581da2dfa0cbcb7d16f613140cb8b8d043a2e2c5928b9516ea05145b98d7187de0d7a592c4610366019c1ba8b250122314e5ba8b95884a1042592c66d155f05b449bc21316f5000e22f800316491bde0a68b8b07de2dca001c003001a1bda49ac05d15f511962328b7092672dfc487c0d901b62bec1988b8891ff03645bf431b88ce0b3c1ba831a818b0ad40a480c491fb2e545574835906a243c1528934906b0a8414f88fc905324dc150829f11fd209e4138829054a20d2486c90d054a24ca1f0c38107c12ffe1678a5c96072c0c5584be380c2006c18f4bb59166125c3cd4b4d808a) (q (ReplayFast.packedGroup 6 0x321a003c1dd03b231fa002c3270ad1000e004800d170a00140098b79001e2bec0d885c90096000c5c6821516f6019c0038e290ce2390c22d87cf1b0a2e0a003c00304360132001c003001a2e1402a800b170e2e3c003804d04262dec251801316f20024002800f15f606c42ef8e2c800f002c5c38069000e00345c2800300ab116c1914007801200140098b79001e2bec0d885c90096001a026cb810292314c5c54003971e00345c28009000a004c5bc800f15f606c42e4832700b6000c5c685ed02b608a41518b808017004c0068b85000a2e3c0058b8100122de40078afb0b92013419380030dee365a026c00d155d002e0068b850012003c57d800500262de40d88e1a801300345c2800500262de40078afb0362172400580091702084c5bd804d00b22e3c6c28b83005a01542bb8b8d1c06117c7164059801a2e140268b8f06e62e1c002801316f217240078afb0362002c0048b8104262dec22d8e2d0ad2380c2bb8158809b00140098b790b92003c57d81b10016002410d8b808017002c02c400d8016013400680599b5a032a026c01316f236940078afb000a06c42e48081171900360078b71009a2e3c5c58b95001901360078afb000a004c5bc81b10b92305c1988b891bb62e2a009c005001e2bec026849d04322e3c1088b7b042e2e0402c83270b92003c57d805d0b9a019c2e4800f15f6012c2eb86170c56377c0a68b75054e2e2c5b98425081e072c4ae83dd0026199c5c3405d84322e3c1088b7b042e2e0402c800f15f617241ba8373170a2e1c5c58341171a2e0c3e785770afe17c4520822916ea0acc21286a702321a844ae8b7280b3003c57d85c9064e019c02584a3170e25445c1802d00b215dc2bf85f114822dfc5ba80d716e2053c31583751da22e12026c21116f608645c780050b92003c57d8b8d037a01345bb85c71bf6128c2f68b871c8625443e78b82809b00145c6800f15f606f42e4800b02e601345378b830f9e15fc2f8822503aa374c1ae404d82e600140078afb037a08445bd8219171e002c5c384a3009a1f3c5c1804700460b545c283330fbd00165be8b8d0276001422f8108800b003c57d8005036a04ea002c20f001e2bec04f820b16f212041048b7b000a38b4701857700ba003c0498afa813f04ec1078b8f001e2bec1048b7b000a38b47018577013e2e141ba8080813f003c57d81a3001e24d2040c3330ae1003e053800f171e02041078b7c81032de45c681b301022e14230800f171e065c5ba821504362dec5c0809f1c59029e007818e813f39142f68a40801f2e34007845b08ba0c7c5c2400f971a02046e78b251712027c5bc800f16ee06bc0b4400f81022e141ba8b8d1b9e2e0c19582cf0632188c6f4809f16f2029c0078b7d11fe2dc4121820d1701029e5c681a1188606cc5bd820916f9027e04f86e301022e141ba8b8d1b9e2e0c19582cf06321894028819716ea029c12b81551cc5029e1088b7b171a082c34c8b7d03fa2ddc0dc81d70f21027e0408b8506ea2e346e78b8306560b3c18c8e2500a213140cb8b750016120404f803902e6008c21e825b16e2082c108814716fa2dec2e48dc4813f131404084811b9e11541088b8d1b9e357c1058da081030d1c5f8405b83621724721805c80132dc40a78464800b2bec2e48b7d0102083c1058209171e2de45bd845f036a38b40028b8506660022002cafb011a2dd46e38b710b922df41058b79041a2e0412181b5041e2e3c22f820916f638b470185770b9e364403f80c3000a016c049c327067239f45c1404f86662972026c57f0be215dc025820b0432085c5be8b8f170217240de8901054608a2006c20f16ea2bec5be821904362de47028b808017007c0268b85013e2dcc0058371014e2e2a005c0a9001a2de40268b85009e2dc40828093025a2e3c233800b170208341098b7d16f635d471685d30c4a29cc18d8b8706b62e0a049c0a9001a2de40268b85009e2dc4049807f0b922df4081820f0412031c5c78b7b0b4e119c5f1412d815200345bc804f16e2024c10d821517022dec0a782430f850416054800d16f22e2c04f8b73009e2dc404983ef170e01a4082812d171e086c5c0814f08c504b6082809f16e62e2c1f78b8707ba02a40068b79009a2e140278b7108ce002c1ac8b81094624da082c0a91716013c5b8809300fe17245be8103041e08240638b8f16f616843168104815300345bc8b8b009a2e140278b7107522e2405485c916fa1084081820f0412102c5c78b7b08ce310c5d58104815301345c2804f16e20ea45c48b8b0152051c0ca8b74815300345bc804d170a02a45c0820d0426086c5be8b7b171e019c0b684671aea19b2054c04f16e200345bc8243009e2dc404980a90add00361058b7d0b92013c5b882171702053c0064105813e2dcc0268b8507ba0fbc3328b8681532e2c04f8b73003e01a4053cb8701470fbc1b1409f813e028c084409f96fa17240518b8f014e2de40278b71029601345c28093003e086c10a8b8116f6090c138809f1c1e02a2051c0a716f2013c5b8814b00ca01345c2846706ea04145be85c9056a04b457d824301462e02082c04d170a029c5bc8467009e2dc40a58093041208345bd8b8117ce09c412183a90cbe2e2c5c485cb1c02389c082412d809a04b45c240a7814e05562e4820b16f9029e053819d003a) (ReplayFast.packedGroup 6 0x2d8a11dc4c1067d05fe11d817e883b12cc6b3441989662ae21b1c4b915d508e62028238867f0a4c4ca42e5892a3b0a0bac18d032205d462842a78a1223720bcc04302f10a160448d468133052c04c402783b2009a132c32b17fd056627a850309f6056209dc7eb092e267a009c13b11e2004c47182a711a204ec19f88f08483068c103413b84ca090400988e30276229c6d385150a563acc6c5426585ca2314142874d04ca218a142c2e5118a004c471850f050a0d8c46d83d91d5a22da142c86304820b9446282eb050a28821b1c4010a8a12c46bc899084cb004c47182410276229c0a9841d0cb218dc13242e59d1a1d34172835987a6369a18dc4c10e010b8624982e085cb04ec453801311c614ac1ac427394921062120c8d1075a004c47183af118a0ed445b813b114e36fc6db84f7110a275c18c874c8277234412088850a4204ec262801311c60d8c52842419b4623c409d84c50026238c77b88d082770b94474831b08aa23b428e87a90026238c4e68da3104623c4284849108c603941208dd7132214044f1813b139e010c75e88c484832734411831b1b4623c4284824104e61d32231c2e511d212fc120874d04e6116222acdff1e1610dc2968047139a27dc23f431b85ca23a425f831b089337fc223c4d304162ba4240431b910a0b9447487a9097e23b40cd8cc9139a004c47188d113220d8c4fe831b1502164a172c2e506c62342172c01311c6111c47882e51046240c4fe444784da23b478981e9116d090612088d085cb004c471851705c90906009836304820a6c471840b8a3e362a120c29502ba0b1c134836302ba2bfc478851904810f26260822f034626521b4c5291d52086461343638026238c1db83b511e23c4c45b43598632221219fc0130cb6238a18dc01308210c660a9861485cb195c4e642e18a4e0c4423742c5927a032a053c29514a6029a15ac3cd13ad0aa62028cd2854725044a889e0818b10c423540158a223662009c377116e0a8c4788013075a0f3400a88c5016612ac4744013854623c40628377116e004c216815f102e0052151c2a3118a0f5c2bd88ed127a22141bb88b703d223a446887a9097e0ec40cd84931992335a151c01304470f5c201842d04462fcc06f8e0a850b0df4468425b8982364a0f4c50b091610c425c8d8d15a9005628b82410e9a00544538013050a225414f81e9118a0a8c12d88da854738fc5198ace84cb2b24468425b81f618e446840c586ee22dc20183fd118a236c1df82eb1c56187c34e89e8802b0ddc45b801508060ff446288db077e0bac1bf8a21132208bc062401586ee22dc12d801509361ea212dc013075a3b5200ac01504b60994284853914760a8a00ac53106ee22dc00980b302c223a42168495075a0052151c58f132212e46c9851111d1005629c869b0bd209942988377116e0a5405988e905da12ac19f88c5002a09c2132c377116e004c2ab84bf098223a441182ed092a0a8c34a866304c90a9e1db88d08547145c284849505da14cc1d6842d02be2b9c3a6429d88062042142c54709820a3c0f488c504e3144c51e41e98456031626082710a721a5431b80c503d109c61bb84d3116e123c26688ec84b71d342a385451be639fc44a80fb11b503161758377116d004e00988c506ee22dc17580c511e2270c46840138842107c06288f10a12004c12d874d04e2208c209894104e70ba457342718a262774209894118f628741c1895117ca0fe212dc0c511e2234428c825b06ee22dc05988e9092a12e44e7425b86ee22dc062881711e109064c889bc818b10842bd88ed11a2004c1bb88b706460c4420f8241018a124c3d442419b4e14ac442857b11da0c4410c87a90327124c0cd8ccc818b143c2698da70a862b8c15f820d0a56229c7598d2a802712fc26088e91046096c468801311e20ddc45b82ed018a15ec26888ed0646122c1888d3f1a021d443488bd70326077464b40c587962314750863b0bc609043d4401391a2130441184bf11d212c40628013116e0f2446282f11385004e1d688d10a3e0bb47718012818b147c25f88e90a16130441184b1082a0ddc26888b705da0ee424a8ae7002619ec6838c6b03060244062425b82a212fc474850b0982208c2ac84b111a2147c2098163114e165c71c85bb05363acc14f8895046a0a1407c810b0e9a01bc092409f8526027a12bcdcf01e1029611a80a5021d09460378d6b03cd07f610a81fc8453084410b8282844b327c1388cac84470f2c2a141c586aa071425342018862030a0e5c5091cf10036006847e83770a7c72d41a3831a064426086b0818b031452041a1828e055a0cfc06b03b225920cec8b3032f0bc445541959512065417587da832b0bc4544417d897e05f20c7c097015d05b62548a9b04e505a610a821b0505056e04e811082b30b84190415591ee2422009c013092a35ba09dc3bd139d04b6252844882130b941b0410589662a42081c10318ee06d45984103837606bc59f40c787b214ac29f40c385e2111a054cdf90505001e0038bc91766075c5e140a7852a281a04fc22f0589024e25a835506d22ad2040c2fb074614046eb405d85120a0c07c881e80b7335c1218c3280b3070c5e34055892e1fba026c2a1056d004e24a844c801f14344cd400d8a0613d412e400b812238a2004c2950591001e0038ce103b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc101c387017b02f441b4179802e0c040bc8480834b1f0c298800d016612fc0648403034a080c1748de301ca05e2101c509091e137457388490f1105e6305851108a2140427d84f502f1069625f860b0a5a37fc7858437034903263ed8531001a02cc33d84bf05b21f9426984ab03121a0c06482e91b3a254428b87e9042a080c628828f08e61f741bf40c9897e114427a89e30436032423144ab895611623f2c22b0fb5123e284849b091e1e44573872e8fb7003447c87db0fbb1f74403849111691f7624d848f07721fca3edc99104791f2e11587348f870de400684bf0f86122617d83d109111f0e33d87c507231f2c1c883b70f851f2e1de83b3135612443f747c58ad208f23e1c99909221f921c8c98d09221f8a02ac5ed00a90dfe1c8837f06fa23221c8c9ed072119ee00681a7886e14b426681a708fd17b61de8ece8ad312d40094397872e141a231c4bf0a06118a244c60b08a2140421d85cc89031164229830113c502e628180b888c7332413040b98172114a04fc9cd0436027a225c43b017910fe2a384628273100c28980bb02be0f3409c8617052227743a8814287930bac25e8a20871712d41aa8eda85cb0ff42ae400d887e00341c582e5089612441e489c48897003440283c9896a112c1e4438b801a122424b880909660e2a21fc00d06ee08e221ec38b0792112c172438b9232112c1c542e585ca1ff21e4c7f1092226c21c5c531091226da172c491138108e6172867b05ca08e43ed436b806e01821a2c7c50f7d0c1e1c183ff04bb11cc04e83f8843b0a4c1e4404987721fc2006c00d060e012426683d10a5a069c106847f0e6a10f2006c4cd060e012429681a708fe12042b4800d0a0209840688e8f06820e8a006c52d001901261838bed0091079e4d986b48093069c024413b896a26f202ac7e3076e1f92024c30700920a6c1bb8a9500aa1f7471b4049809201ae266848080930124266856880930c1c2968ed106820d141a383770a2e097413080c901a2133423f8501085e10fc4d3804900d608ac538406b843a1f0c0e981d507150126284805502761f743e5821f045606342f6804900d601ec49485490b2e179c30481e706d6337c1aa89488f97142439a821d07e6070450483551292264a02ace1f07660ef402a47c395ea073403d818d009116862ac84d287172dac6a085a11a090e261c4838b06ba043c1fb43078fd613141838509160e24ec35a87c30d36164a21ec43f0a0210f405e83a0860f1f2c1e687cb060e1334296847d063a0e1416a8a38860f100c280843d0f9a0c1c51c47cb8fd613143a6893a8b6707fc2d982028e9b1f2c40384970e99201e3eb83b30fa91fae29681a70fd51fe6434823c8fd7120423f843d06391f1624a87c48fbb12d409d47cd98760e823e5c49b092a0efc3f3417982f20e923e1c3c1092a26a2128c4bd04a11ea625c85488ebb12e471c4753879a100c216474d92e625a239ac55709a500260b08008814f0584053470191e6241447982a512551bde53e81d28d63142c54c46a78a2628ba350c31b02d51a6e25c869a856b22c422588ac847312444be4205842a080a09cc40704720ad405d83cd02be185c2168041040a04e234ec37d1c111a6e25a897e88c70c2c23146979442137c4de467b892e12243ee456786aa159a03ec07d159600f41d2467185222a8c39a466d85b20fca26cc96f05e22602061c0c309b2299a333c30b00f119961ff8a168cbf06b460f465b97e60f2c27b8e408caf2c3462a8b27035a317231dc3ed024217ba31ccd39198a11846964139827a187409c41cb896a072a2e7c5cf185918ce25c8cd08c5b06dc59e462787063582312c6250c4e271c24c89828c4f124c24689808c4b1f84403848b1015188e119887e8c2f101c1d3460f89ea13dc1e789f88c0710ec0b984528bdb250c42c83b310a1159e4ba8a2d0acd17ae2f58aa4833b067417588c08bd72e84090811b172103fe08e80fe83af075c5d745e9851e0a0a2f1c173043200e40c8820b0316130c26945df80ce018c0348bbe8bbb100c1d345db99ee0ea467a45d3875233fa2e7cd29075234ca2e6c0bd07450bce1c0894e80670e3c01982f28b971514283838b0712008a2e4cc6d18d2119c62e45c784ce14ac56345b3807e06422d6c311163516ae2d5814b028e053c61e45ab8b5605140a68c188b572c7c60a40a981520a2a2d3c21104260972000c08f00022aea2d0c08f037a33543e7458f991606bc657458d97821f2a2b8cd4d19b1129626184a502ee2b72096c4bb0442060c09643eb840a28cc1f583a08adf372400f85ea8ad313e4281847e8a7f258443584b713910cf61d88d9f0c4e0cf229cc2970e9d14de44f873d01f62222299c50b199d132626488b509361e9a15cc29f057113763b584910e4d132e13580f2899312444b344ab90c207f215cc60f0571129625284508953007c00d80c0894f129c24b849b1295129e3e687d0894b278c0c48458893b12942e1430d893a0c32252ce110131127614f849c894336745a6449d854a1d4a23dc2a1053e21ca23cc153094109ce1398a3688eb0a7c54a40a18142032a239c10f07f111be1528db4817b02d405e8022850b051414242a387fe0a8a211c145084511960b18aa888c7110426e40ff829a03fa0acc4ed02b1031e13380c688ab107c1bc433f810e) (q (ReplayFast.packedGroup 6 0x18142344237870625043e682f9046e112a3f7c50d11551fae0ac8d8308a11fa628688c08fcb0d545ec478b86aa32623a0c50b0e8119f60c188148c7f2104188883c81f703ec46e43bb85de0eea1cac67d072918ce285863283cf079c4e543bb87761474188863e891f23946f788c6877f0bc43c543b3891e0ecc1df87d68fc73b2c00947dd89e63a92010c0211d4d1a1625d86848fb72eec2338bd68f8734ac2338cc28f7b007c08847b18d4a3a1a1cac2f107291e4e0378ad88f170bb44b5446d886211b2062c48d018902fe1ff80be8c1f183c6df47898a3e3552255c4c309551da60a1809d022d0aae1558a588a630bb4298474d803206a2350c121181d118e14a859e802b0a5c00a444b8a22141c22583a0816f140405b8c3e82f3118c50e894105ae05e2247c48f0fa917361e885cc8d2f0554380831110511a4e25e878a8d1b12e434643f587fa0fd2346c4bd0f1d1786175863e8b97278c2e5424384862d6a15bcc73167606ac5a441e383c6178415b466182ca03c21b1c35506c511b6292819b091a11b4330468b898208ac1098eae848f06ac1234685830614ea0dcc0fb070206e220ec37d075e1072319c2f10c65015602a88010fee0ebc3f6466b8622064a284c0eb01da142226cc55f09b1191e28586848c772e645f580028c6b23ec486462d8a163342312cd1f065e34822f6c3b10ee917ae69a832b1a4d1716186870102aa16b4414445f88be117465e42e789ee13d4173459f8a8a30120aac155054a23dc497458185da246a2afc2ed05d626822a7c907053e0a8447a42e58a8a0b9229dc50b1d9114c617589968a3724c43ca44979aa2125c677451780de1ef209dc13b15f911ae3358a4516ba11aa284c63b161513f658d8afd065a2e6400184fd023a2fa2058c0950162290a27ecbf7065a2fe202dcd3500b6157a09dc5eb035a04ea121cb1904862d02264c4c916962cbc0d88c84899332a43168c74894f022450f449b98e22edc0ed8c9e892f128c6ac449596d22d0c2518b6e88d729145b044659a9e35142518cec8893345465d84611a390cf6175833c802b15142008014817f0e0c05f82d707f110f621e8012888f0524345443d896a0fde000859e878306fc10343bd886a131c23543b786ee02ca1c8c76f0ee60c443b443878bda22ec1db88be82cf16040b340bf870618d205bc0bf016e278a183c7990306204a179c32105be0e7a12ac5470d4108e611c8624804f021c013424f803e27ea050c2550141050670680171be6153c2a685470a8a00d401b8140838b0ccc5b641b9896a07120cfc21f033d068e5908bfa82f30d74183416785e62532040c0bb0093373c2324001810201240bc84c1091201241bb800102cd064617d8de282cf0ef421e4001809202040bc8001052e101c0b384fd14c5059e2608dbc800301240bc80810982262c0008293045e27341c8801900ee0872000c081045600341e08081056205e426080491316093c298826b08b607541938cf103721a0c5e5808b0002156c2d084c5070e0eb40d1819102ce05cc65681b30d19068e17e8043074d00063418cf10982075475781a3042200e446a8000837300341e08081056205e426080491316093c298826b19e2116c1938c8903720fdc2ad85a1098a0e1c1d684470c3a07f2223c2fd03fa1a941d343f799e207547578207042239ec000c00119590f06024837702f2151c350808104560a3c26081cd1d5d0ef625c84b5100a12444e2439785421e5a1c8c2150b650e1e127898e800300045a7423d851e007c00b81cd03a105de03683f682772e945c98ba3187102060248377047a05dc024813b075a0e1c51582fb010210ec3238de2870f21a421e437f898e004a11ec37f027705dc28b823d017a124409d84bd0f250dfe0bb8390856b373c6f1424f801a1eb424b883483cb215442984b7133d05de0248177134605e628b8049002604ec0bc88bb076e0ddc45f417987660ef41bb88ca82ef21a4024817702f2125c1bb824f11bd05e602483770f460edc3cf41778b8a00343cb8497110102f625e84b510d9012602484c880b3089c0f2404980b205e421b837f02ee14ec1c384c30c1602f40248013096a0ad202cc04902f20ee46ff82e9097e14c40598059072e111c26285090d46358c7378898872f00341cb405982f201241bf83b91bfe0ba425f8513001a14241e08403174e01642244463860e287202cc6a30bee004c40a80591115112629880b3072f14241cb43c180920ad41dcc4bd096a212a1cbc82b15ce1d52101c4630d4505e65da804986fe0ee426083c1080601240bb860b02f2080a024c37f077201241e04345865e2d52024c4950a26100c4ee849b072e0d140248a5687830ee41e084cd098211221e0c49509360e5c3fe851b078229921dcc4a71bfe0ba429880b30936142434983b90f1a2b9c3944693897e37fc51884468cf7180c0c544dd81ca0442253c49509361e921bfc37f0f3a126c455437f86fe0efc1d988ac86ff0dfc6ff82e9002612d434b448f87721f8a240c3fd08e50dfe3a687f9091e0dfc2408396891f123c0068495092e12043d8448f86fe1fe2240c4a713d21a4c231cd63146d0e5e00687b90936245a1bfc4cd13990c06288844f072d069601f80430285032621b8c2705aa3b9a006c7c306ee1f0c00684bf0192100c3058179034a) (ReplayFast.packedGroup 6 0xd40fb8cb90066186430d826519620d1c0b7845518e211641d38d648067001465982d10062300401984430d3e31c2008c005196601a40a4802d166e00c46008e290baa24042ce8e2f0b7e0d945db80351cf6310408c81d5007a166c651801103d6071c64f402d80960cdc0468dd90059009e4118151006203dc013821b1975009e01382131046083464f80051966128c2628031180232d4657838f19720cd40278cb1068e1cd41d3896c809f099422e8b44804f034c4118cb5004e0cc44244027811a00c460080290426356c2bc8585004e2edc09080710936013c65c40278af237ac2bb85d7006230040148213193e0014659875110c2086c0ea81191976071c00880ac801739ec1858c40800b208c7398951195e00c46008129188a025c0028bb7196a01dc08c859b0b3202140058c5906be0f74080807f029602bc61080d5166d002e0188c01196a04a462280970b3616740054005996e00146b88c44800b001462c803118020484005859d0135002e2e1800a800b32d40188c0101622cdc043800519620cc419f80a3188a047c0c78027013232ba051ccb707de35fa002c0b1196e2cdc16e8005014502c66d58031018232c465a80d518420ca4658803118020e3c0a8802f14ea0ea40678bf5010602c2067c38f0c4216941e283670835013e069833f0ada15dc30d80cf1946133c65d89511966013c658834105aa3c1c6c2404f85a6013a067c1d5008e07642fc8c9e81470cfc6cb80a307ba3114013c0311802047c04b85770af202142c281010062300408f814d004d026e0188c010236025c65a809b0b362cdc060c0c1195d002e0188c010b5e097c0058ca304120834112400b8062300404b81450b5e04041ee80cd1976002c6cb8cb080170514032805106ea002a066c20f0436328c01e8cac81830b5c01d834b1c25026e0188c01011a063c6578ae906b632c41ee8331084502661ee835a807b02445074031813232c404d831d013232c401e88230062216416f8a390951026e1bb8858805b00b46ad4099807a32bc01886a5176e207c01886a5176e208c65a8859082a026461083a9196e109462c809b18f2311204dc49d050902664118cb5007a32bc01880cf166e32dc5618316807b208c0188859082a2ba4658805110c22edc031803d19660dc402280dd166e0cfc04385770afa168c65b842518b2160c1428c4514660abc6ef8cac808b2ba46588823196a0cc4069403d95d232c44118cb51b9e2cdc19888231b9e2cdc0188861176e2ba46588045196a0cfc2bb857d1c0e168c2d2803d071a030404d809d184231141d48098807b208c65a803110b210545b38c210136033465b8e23188a0a1462c403194f229dc42c8031176e00f433340d39b9e2cda018c1a1188a04bc07a8c5901c62cdc0188caf10b2101453c8157196a0e6c1a480d282af021c08c841515d232c4198833f0af215f42c285a302ae0524013ccad0426083464f80271945068607a8c5901c62cdc42c8415050a170c721833f104620dc65a40f590b2109465b40e3806232bc06ec0e30696033c06e80f481a72c2418140318062021c044883d166d00c642c8031196a034c61080e30232105459b842b18b206842e18e43152e32e2069c0d3006300c461082cf10aa0c5e6228859082a0cdc19f857d0b460a140668c58859f0d9465981299ae232da018c03107520b3a018c859023204a43108031059f32c41b28ed1196504a608c8859082a36442d18099034231140948c5880630b3c1948031082a0c5c65b808306ea109465d8c590b82133c65181d9042a327a1c3c387091d034e0698cb490b3104465b40f58ac603d242ac0cf166d214e1b28bb682e30cc40b8485186620ea40b8c171067d212e2678ca290932ba4658483d81ba316241bc33b1971208e6ed8cb6903f0d9465944c997fa2c3c0d68c0287570ec41d5423b8806315a10eca270ab902de05b80b283c70a7c0f141a582c2101414a823b034a08720d5c1ab099119d633a89ca902f36c46ca47e98a161fa2409c7ab178220922b5c01b00c215aa356c3810d5920466e9880d886e14a47738219063a3aa2405ca8703752026134809e82db0a940b645e9846a17a2403c50b116520061e9857a8ff7062467c47f3911a225c4e1888e89ab135444c47e7862206c23efcf0105151c9614c8b23051506d625f8caa836306d40d88b6503662cea0d8c1bd036233320dacd01169206d465341b7836e33f233ec9b50cfa06f40da8ca48cfb2d1c0d98b388b5b19f440587e10e6616b43fb467d82761d3a32fc2931d5d176e4c184c713090c1e18388a28ba7317c0d98c5a888b11146a145878cfa1e6a15bc32108d50716158802a817702ec62b408f811e07120dbc5d3185506ae2c381b70bb606ac15b83a91625176e59683a9162106de63981b70362306a2c3c7250752307432f8b1486a3176c61441e38442078a137c547056200ac1a8826f0d2e161a3ecc50b0a1a1f9a3ebccc116b206d469b47bf9c320e8a398c10f08220fea395c1110ca91c9615b8c8283731efc3eb87df0e4e06e43ec471f8e621c94395871f15421c8a3cac80b101a10d43f943c992aa1f843f687f70f2a0df41e447f98442094205bc2fb016e114231dc63b15160ca458d462781ca278a0adc62702b620da3f9c7f70ff60f844064469897e1222225c51f15ee))) (q (ReplayFast.packedGroup 6 0xec209809b0a22105406b82bf099e00f447e87270eda1d54542876a807b13f406d803d11dd036e00085710e95035e1598109097e3a442ef84371992056426982cb098a036c58b85ab01ae13f438f83ed0bde06c43a5830f094d035e21b815901b62c5c21788ad037214241f685ef03621dac18a84a6812312fc04882bd14bd024625f80cf09f614447104087813600ec06783d70a06005c02084bf08b206240218cc909f60edc0258e910a22021c14c8e20810f00ec04d808701963b32025ceb5022a03bc3958279051a1942020c0cf07ae0ddc0598040807b1ccc3c0877b0eda012c249803c8083033c1eb8437008e10f4477804108720ddc1e6883f002e00ec04d8111087a10dc0ac84bf19920244399876d092602b2067c4bf019e035427a8da7097e033c06a841306ee006c21b8321013610b420184050076035c21e8de310c220fc0788eb5199216b206bc4bf019e03541bb801b086e0c8401d8189008e11ac1dc83f7117103561408452819f0ddc25f8413013610b420184050a9a00ec288858b019e114406a84bf019e1144209809b085a100c1bb8d9d080a128416284fe81ab0c144c4818b094203c407b80d504d6094c12682da819f026c1bb803b082610b420184bf0b1613d421c8da7086e0c84227846b115a10bc6558cc9019e23bc4bc898506aa2ea426283e081ab273410d8afe819f004c28c8001039500ee1bb8413013612fc28880cf08a6378c27d850309ea00ec3a986ae819f0ddc0b740b197662eec0d68b04815f12dc1fb40a986220ec42f040a58386078a04dc42b0135028e00689ce8137109425f8cab0146026c10d84bf1956028c6ea809a814712fc2888d89015e086c07e84d28137058c0af84bf0ab60ddc06780b10136134c10481f309ba1c9204dc09b097e156c1bb80cf014602c426784c5087a05bc10c88d5099a1e52051c4bf0ab60ddc06780a9014610dc6ff8ae9099a11f2051c0a901ae0b04058809b097e028c10581f3166a09aa051c4bf06ee0c8c05482c10162026c26984c5043209ac06f80d702be039c09a8e1704c2390405280a28153037c0af82c10162039c2ad8377026a06d404d84bf09ee13d41f98e4108a203746ce8ae909a6044426284cd0a5e3324051c0d5015222e400680a281532c2c2f781b101522c7408f874281ab1e541d9800d1aad02a60d885ef16162c74188811f0e95026e05884bf0a2203542288377085610942148cab15d215ec2a18da701ce13dc279852b0fba0fcc6fa80dd09a6085410d82190152035c4ee809b105205543d687e70e01026e2e78d33013622b2054c4f90151037627c820903e60834054c0e502be02a414c40d589ea10ac6d340b1897e02c41eb8a2281a7176c2ba40b1897e10a4212842b06ee02c4067c2a30181033621c8456818332ac33640b1897e057c058837702b6044400b858a809f013c46e40b1887a3c2c477815f016223740098435098e0f8446940b1885210940bb838907e902be28884bf05ca10a410e40ad8eea1de4025833c812304ec0488b1a8147206c45c409b81360cec1988d2a81370d145ad4099875a08d404c86950d6a27a44698897037622a204cc2350462192c74083ad0132026c23a827501f61d3a04dc92d0fe502660b3853707c6227a04bcd0d1896318c6738cf301fe2f32048c8ef0fee0c443f040899a0233346188c691a5638145b24087855e3b92042c80f0f2d020e4a98cdf02a60c1a03fc06f0a2e049c2dd85e480eb0ebc286867680e302240458c60809f0e2c009404b8ef20c443b640458a02113c1d2403d86aa3512018c435098e00c2019c5291e1600cc408403584420a8435e40339b4e12fc7858dff086e0bfc1a1867b090500c625b81c3046605b2016c00500532be42244027981a319c0908bd28023174c6324005800a03d462c4005800a32cc00883711962009c5748cae804f208c0028cb300220dc465883731976009c0188c01005a2cdc0148d5b0afa168c2bb85d701060d941a98bb7042a083c64f80cd19460464530868318e100b64118005196600441b88cb1004e32d40188c01068e39f4657838f005a0c8c18e8541003e162465c896f001a032a016c03102a203ca013ccb5064e39f40138cae8023208c65a8011106e2cdc0168dcf195d00b64118cb50022009e19a8cb88023009c6568149000a32cc0348031180201c40088cbb006600b44118051196232d40188c0115d20d1c18e8caf0b120e3c38140338122212a016c0111976009c6568149000a32cc03485950c5617c42df8033176e00d4016811900ea075410781df194500b60a48005196601a431585bf005900ce0a4803118020484016c03d109500460138cad029200146598069006230040088caf005a2edc01780890066034c025804e806700440228cae805b00446578cb714ee29e401983270ea200b44304033804e32b40a48005196601a40188c01006601c659b804b00520234027cdd91ab500ce0088caf196e29dc53c875110c20d2c016c2970982361c1bc4011804e32b40a48823196a0014659806900623004174838f005a2cdc008805119620d945db80331cf6185c1a38702802300146598069104632d40138cad029200b459b801110a600ce19381be802300146598069104632d40138cad029200b459b803118020e3c1748cb7002202240488bb71946) (q (ReplayFast.packedGroup 6 0x13943078db3119622fc27a8dd705d2365400983a9098e11c2051c4910f4501fe03f80a1887a239204dc29b0bd101fe6db809b1162232c188887f0066130422d832300fe1e8a04dc8a1018e1e8c43f80998056004a048c4b5153900ce04888e50136238405080990a1600cc46f40a1812236bc47240998136238404888e50af602641e988be81330264449862310fe004c04d88e1103a070c04888e511960df4293803311be10cc32285fb178d026604d88e10132237c6ff82e90122239425f843701aa3c2c2a3857b075a14a440e8013096e143c0728b231ba638ec180837b144222fa04cc16b0136238440e874700de110404888e50a521e8c4d6818d01320bb424c8bb31596325204dc45b002620743d180a11162124c05184bf0136224c0e180ad0c160c84465831119da05f40e940ad802610d440e84b7117e143426389d2813712fc3d188b1092605ac04d40a38f46028445884930026237c66f8eca81431e8c00980a111be337c2468eca814302444728013103a12dc30788bf0a1a13ba04dc8b1103a1d1c037845b11961fac188807b17ad02666d988b0812f12fc05b4091903a02bc009408f8a5636fa03fccc9032501c62bd8dff06d20d0c035c2d51019013e3ed8bde808f2b841968ad6807710cc3234029818a1744242401f86ee00a425f803d036a0ff402785110076007c00d860b08e6162c4ee8dd2807700a41fe84bf007a06d41f9803b1656296c027809b0a221084048804713ba023a023c09b005206d41fe84bf007a0fcc01d8421012201ac18e8b2b14b603e4027843d00f601c4023846b107e095a023c8ad077236ec25f803d0a22011c174845908a2060427a8da70fc21db4426806f00fe087c2f740478a3e011a048c16f056901ae25f8cc8808f0244035804681232e9c047c25d01e1011e023808f043e134c26285610aea1adc28684db0be624543ea892712d501c6027807b00520ff425f803d036a0fcc210831d00762cac52d80f90a220b942a2809b082a05e41d08a390f9a0a3413d827d04f2043405582e91b9e177c4f180230b062c5c229850702e609ac28a857b012e134c26280710e7e24c440a4047808e20ea038c0710132158435b8641126202443c182e1103102662b086b50c5e26441b7882080e31c8403887650e7200d40504071836217bc1f6867d09260c3c0388446812f01ec10f84cf011e025c04c80a3015a24c439e40ad8f0e18fc249846481472104498876481331d9c4988842812f360404880990142025c3cb40a192621d6204bcba90926025a04cc9310eb5025e263844b08ca125c24a817117bd02464188833105a02443c2408f811e20ec6c0882a811f011c6c089310ea9011e4988760807712fc014803d008e0ff42888ba70a8a096c02783f30902005c072803b0b15011e01483fd097e00f402785110136011c4ee8cab07e6120412e8421002e01844d24047897e00a401e8545008e3c2c591897a808f12fc014803d009e10f41fe8cab07e62cac21080f9008e13d4295845301aa114447782e9011e02ac50e8dd0811f023c04b89310f021db40488778812f21c4426885d0123124c225408f8a361cca023c4bf00520ff401e8cab07e610842a28237011e12fc027807b00520ff401e843d0a220b9404d8cab01822cac2108cc9079223bc28e8efb0a8a144414c8e9d055e08d477e810d1c92141c13085cb0872036406880d309260adc0568047016213240908656811f00a41fe84bf1b4e2fcc21080c0809f144425f802905ca093c00a809b06ee02cc536803d12522cac21082c5025e288c0b780f0809734bc67b8b571a4e32fc1b8808e807f34c46178b5b17a234ac4288d34807b0e0c16c403b884205e2015c4c7077a18147374029819e00a41d687c4805300ac27984bf09ea033c1e6837708a2262406a8029007e0f5c13584f905b225ec74e804f11dd00a606783d706ee00ac01e80b309e612fc1e682d909ea114c2288d9d0076026c2888cc9005221840888091173a03bc47e8259042a1d3c0258001161207cc04b4091819e0ddc01583cd010f12fc020c4f51dd900a601e8377000a033c1eb802b09e613e425f83cd05b225ec27a845308a2035418282d50a2a0eb428884d3084e00a42ae88ef03e602f4051403d819e0f341eb8377097e00ac27a845308a2367401d809b01662e7406580ee80570ddc25f80cf079a00f422880d513120c14015856b007d00ae0678377097e00f4020802b079a0b641eb803b082607242888507049609aa015c0cf079a0ddc25f803d0082289401582d90a22141c06783d704d60f341bb80b30131010625f803d08a2033c1e6837701aa36744c48a2508a60f5c01d809b0a22010401580b3173a03bc75a818b00962c240fc81f303da23f404b80010a71012e21380ce808312fc01e8451019e0f341bb845305b20f5c1bb8d9d0076026c28883b7173a0b0c07780a10a0d00fe1e684bf0b1614440c582931c4100f606784fb0a22140c1e68377007a1abc21b8159021210f406783d711de0ddc45c80cf079a0f5c00988dd118e234c1aa82eb062234ea01ec503019e0f5c01d809b097e005c0208459008633241db804b010e00f41468654807b021c04d803b019e0f5c2818017008212fc22c81890086332401f83b70096024441c8427097e10dc6648377019e056408484fb07ae) (ReplayFast.packedGroup 6 0x2ea092cee912ed041e21e8069002a007c08381a7002a01a4135843d01420ac44898d0a820f049447740a1803e1042034c0bb00d22d4417b84c308a60a3c08380a10d161fea050c10700d2007c51580a0820f01a4261828f16a20bdc06a8f01094a041c0e68288824f007c307840880d30a3c2818169098601a2092c51d00fe1d3c454889706fe11e208fc3b508150286288840913b9005605d84a5139a086c00a829309861444050821c802b005407d82151399046e21e88ee8233117c3e140cd85f20332007c00f1419044e21f816a81e71a64079411185da065a01cc1bf007102f61e58a1080e726e415d895880d712fc10a80698456134a033c965033e076c64040659a36018400d806b037e158c0308017006e01940338c071a2201a41d6838f0652185c4554065980e34445e68119023e0192033c0610036019c035c31d1a2501966258e2300c9019e2b18d1100ce01a65608d1880cf0eb41948543087a1db2032c3651a2d018e0898111002e03f2026c74f00de2092012c3e900d9003e21e8025001e1b2c36480bd00ca018c02681250b76184c728404d817a1b9c0a98033009a060c00f86e0809b0884031806703c2089c308811b009a1b4a007c6e7001e00cc035806500d2019c03986810c52396400f812f00d601a40338e950e2901ce373806b00e6396400f806500d2019c50d84af0e2a1b8c49c852917e61c2a039c6e700d2019c314801f00e612bc27386e280e701cc38e400f801e1afc035806500d200944b185b50c920f9436f411b9b6e1b9a084c50b0f5102be1fe868e80d7004c057806b0212019403386d5142a1b5a084c5fd0bfe181c2dd8a1b001e01ac36b81090dc2045600f807e817b003c35f40af804a0a3c373800f015e02f43638d0307fa0ffc38c870d12c616dc38883af13f902f614780bd0dce003c0578d0307fa00ca05ec00f051e1b9c057806900ce12d405e86c31a0639b408d86e3075e27f431b8e990bb20ba46ff86c4817b01a403389630b7216f430380bc804b01ac36b400f8dce01ac093800f02d61b5c08a80250daa099c034806719c6084c14f8d08822b0094007806500d2018c08082b1022a04a437482a1189a2f3c55f8131026601a40338b090dea21a474586f88253009408a82b1020201940348063053e31345e78abf026204cc0328067142a18042a484b10d1d045603286ed0dd6393c741846e804b10440338025022a1bb409482b10dd20a84675412984ce339208ac06700ca045428f82770dad045637d800f00ce04a40328115142904a603280670d9e1b3413b851f0da104562fe86070c021c440348067096e02f625684d70a91009605e800f0a1e018c72b8211042a00941f886f70a52242c371812d001e00942008e5703e204c434740bd801e02f473281d2817b01940338c48801f003c0318069017a04a45ec40bd817a04540128129001e01940318b9e8253045420640bd822a103405e806900c6003c5ec40738a161cea007c129146a0a5c260831b0d7204d4039800f096a12e438e400f8276003a039ca3506361304039806500d2019c05e8c4703de288c2c58349194104ee285806900c604ec0fd870882770194034806307ca193c2fa860706da286c178870c801f019438a800f0e1504d614b84c10d7204a451a831b027604d40a087090a1a1a8c25a871682831b5c032806907ca18a435d86530c02019c50a8a370de21ba4756852b1b661bba09dc06500d2019c37f8713112622fc6d48a14826b019403385f7026a1bf450a86f2826b1924032806907c904be25a83e6825304cc0944127880a049c094c129145104b65dc8bdd08ce2f52094c5450252084c5134129946a01a4033856f151d049e035837707ae1b5c36c86cb00c6007c370857b0dc610c4245812d0d9101ae03586e701ef0f5c50840af9be628d2035c06b01ee1b9c0938a1107a61c241ec8705015e1c3a093ca1107a60f6413481270c9a18f436e86d90db60eac55e86e2824f019403489391aba1c1a07bc0330e3501ae373803301ee01aa08dc40107fe1b0207bc28d0dca31ec50886db07b21b7405786d880d7046c36a806b00d2019c762801280d703dc6d1806900261b4c1528f13030a01ac37140f7824e12c443489cd042a03da093c4b1024e08bc4e68cab0956085434185de824f1b2c25b80128237143c14a86e50b3d04562008545145104264b186be8203151c0e240ff816a03c207ec1d10f7a0a1a07dc4c101ef08bc32f40f58862123434240f38422082c0ff40ef8a46149c3dd40e38642360c2c44039840e00e40ba40dd87be050403040db8526340a06bc50b0f49034e10d82c8819f020414e8179082502c605887b6818f1dc41c887730eae11b439b40c1876a19da05ec547145210041af40a5896e029205dc01f06f102de1d78db081631ebc0a98722806b148401a40af85d63a4a056c4bd06dd020620280810175029e13480a681470ac42a2856b030d01ae6ff806b06d1028600b822f05262bfc359820480ff0284019c00d101200ca006c013096a00341fb88e4801b0034470857b075a01fc4588013096a028c45f89d91e21028e006880111c101fe00688e1186e0282006c07f0146003447287a30926031c45840a380fe028c47288a110fe0a842928a370d6a1adc31b85f30c821e8c249848d0336249c45888df048a)))) (q (q (ReplayFast.packedGroup 6 0x15443e893d000222443a086b503762322000c07f0002095445e88c9016e1762051c48d0c6502863d080a10056004a050c8d900aa139c00980550af614a4159800d1b660f4c03788c9117a126420e402b891a00aa043c2ed01410006000801f11ae00040198087087a142c46e893d040621f2050c37700dd021e21e8001010e00f425c88d6810f12e4043409b85de01ba043c01f137501ce00189dc8003000443e803300fe0c643a24001800200f446b807f0a56171c6d78db3117a236446483bb00dd000600080338066227a000c07f010e10f43bd8001128e00cc15389bf00d2219425b8072810f10f44dd89bf054e1dec2598eaa80e7280403940018e8a23740a98001057100ce0198055887a2372019ca1107ae3c4c0378a3f04d200cc46488bd007a2af446b83bb11b1014e01e88d6808f142c25c81091af61ac46c7857309ca091a001c0a500aa021c00180e101b2039c2f184e909e2086c130809a8007000c02a834d087a011c28885550a1e154405080a314d2014c409821103fd028e66e800306ee2bb2050c003068e0152029ca7f15e213b4274850f15b6120c029400380aa011c2aa855101420f0400140a182de0152001c055037e015404380e101da0284037843d0aa6155428785130286028c00180b9148e27d453481210bda337205cc43d0a22143c4094003808e282c50981dd0005028e28788248143021c07380548137015404380d901da011c2aa850f01a6132a043c055010e026c1a68b0281372adc043850f00de144c04d8aad065e028204dc0870a1e01bc289809b15560cd4050c3db1561026e02a85110a260c22043c5110a1e144c1bb806f156e0c0c55580010abd0156043837708220152043c0870142028a043c09b010e028e03785110a1e144c4b889db087a157a04dc09b13ca01542108e1c813701546ed809a814301bc28885130606379402a850f08420f6a04dc5110a260c0c03780a30141015602a89e715e601bc28885130672026a02acab313ce011c2a880550692134c54f8ad315e61f3c0de857f0be203ac52a8a4104362b12052c0470aa2134a02ac9e70a260ddc023850f153e2bbc57981bd00a9026e1818ad2810f01bc73e80a280a711844774047899e011c043806f0a22143c029823913d6158c0308ad700360c84570832916022bc2029c047010e1444287867317e227ac000822b031a204c4e84047808e021c27684e90646133c105847e808f021c03785110a260c0c029809b008d028e19d833715ad0286568833915e1026e04d8acd13bd026e195833313b5021e21e83770a2208ac0c6850f10261044535407183061fe2037c06f116a01c427380710066026c038803d1166142c043857b075a19da04dc0a10d35021e45a806f80e200f4009809b098e021c03788b3020a070407d409b802601c401e88b301461e6c246866f01360ef443b40a380e200f43a088b2813714740438071007a22cc403843106fe004c25989d3014a372c0e0809a80df0dfc04380a300e200f4459879b091a1474038803d100e22cc03782970d72004c45784b30172030c052815d1b99030e038803d116601bc287863104aa04442b340b984ce01c2052c4d51b95028e43b801301461e6c0388899005600f424688b2814701bc22d8087052e03cc3cd80710a1e118c0098877115e066c06e86a70fde0e2a043c071007a021a050c03d00e101be038803d00de22d42608087902a22cc07a879a80df01c42bd850f007a22cc26080a1075a044c0438899102a1cfc084806f0bce2b643cd40a18ab201c42a585571a06021c44c881500261e6c05088b30306029444540a18aae1564038854b1de5021e050879b014622d42ac85570a9601c42468086814709b403840a180e200f445985570a96036c2c3818d04d2323a043cef3116501c621e88b880d703b4032406787621a1a031c48d0185012e4b2806703ae2f12020c2950ed22ec201ec0a1008228fc01e8f1304d2021c29e40419b6e007c1bc84bf00e23324020803d041a0f646d981b5144613e427a8dd301ca0354228820f1d22197456e80cb0096018c66d882880c7288c6e98c7d0fbe0a0c2ad80628097173c46781190c710106020803d097e134c00f80b9042a05ac10d806d02d20a2c2ad804b00c7288c6d380e509ee2e6a020c03d097e018c1348a3f1e26010429e4063807a36dc15884bf09a60864262801f01760f646d98469144613d4072845118de032c174834b00c619f42e7879e80c704b431a403d803e00f427a8da700970f641bc403d8176130c229803d03e6134c2628b511b9e2ba4034801505d2045430783491b4e332429582b1036a012a01ec4c3002a2d44034810100c601ac01e8db3094a06d427b801f0692373c05180a107f5028e3b1809d0cc100f600f803d144a3674398406b80c6040400f8409098600540808db700d601a4051868e80d736cc09387dc80c7130c03187dd06b1018e2618b51073215ec08080690c1e373c1ce80e31992369c295801510c201ac1588c7b003e059403185c500d20054158801f081a2a343eb8720820301a45a881251b6e130c00a8115036a040458481290af6332405d82f70f960c94097412d825a0552097c4c505620ba46e784cf0097012c0aa867d0f3d012e158812d0cfa012c1d7879c8097012c69a412d8a9e0ebc0f3412987b2) (q (ReplayFast.packedGroup 6 0x19ac24980dd1a7d00662a180e11b9e369c27b83a3004e00dc18f80251b6e00f400c837700de05bc0ca83111926010418340199b6e009c6d384f709f210443d681690f5a0a6c262855b042a01b414583f301f2121c0004007804e00dc18f80251b6e001c0168da70a8613e400c8377009e0364018806100bd019644e82a10f69018610585a1045100c615887ad0822173c018404f804a369c27b8dcf06ee0c9c2a180e10746009c01b831f1b6e00f40c680e701b2018403282b1009e123441a84110b9e2332032c4f9082208a466d40618ab2332402fc41119b5013e158804f185e302c6958d351a4a31941c78158809f20d441386350a9e05540c1805e803336dc01b8007005a150c0708dcf004e0c7c012806102de06fc0738019013e0de40d4806f0926013c2e48da709ee0e8c01e806502121f240378493014e019c0638121054202145fe406780ce1d0c17586a080cb369c27b83a3007a1fa4037851500ca083426984b11c71029e44d80671139027e6db8037000e00b42a180e11b9e369c27b83a3007a1fa428a8027004a1a3471c806f1b4e145401e8041113602a444e4041854207a43dc402d863e0d3407680610e9a00b201bc57b01da2af2003c027000e1f4c01287911b6e1eec150803d100612ec28588cf01de38e2003c31f004e00946db8dcf007a233c0208377188201bc030816f07ae00dc2ee8821000e0194049895f0542248a049c06f09320efc0c18c94800f00f41068213000e251424c83b11339019609b8d351a560ca46924041919e00166e7803d000a01bc1a68db305c613dc07083a30fd2010425c88c313aa01fa02fc3af1935001618f8db71b9e00f4193806102de006401b81a9000a03b43df87e90082126403f83b50182111464d4041807a239a002c32700ca024c0024027804a36dc6e78a11069a03b4037806102de06fc1eb8abd00320c7c0d4802700d60014020802d119e017c049c58f035e0cac646405f8f8e1ffc3dd82a5023d01061d6803d098a133c10a81a3009600e4245878e8073233c33a87fe80631e343e087b500621fd2013ca1101da36dc1a6806100322af40d4831f007a05bc0748dcf051a0b3416384cf05360f5c1e9806f00d600b4467811f0a62163c3ff40258022027c0768a10802300941a684c100220a3c2a380b706f100962a180e11b9e369c27b83a31b6e13042bd8cc9063e0044039828f0a8e00f40738041037e00e4267802506f2107c05789570002017c049838100de18ec07c8cdb00260d546b480270c520efc35d80a68127233c5d483550025017e3a18cdb0efe1df41df8092808315ec6d384f91b9e0044147831f00e6130402f804102d23752020c28f09f20a0c11e81cf004a0b9c011401182460d342a180d901ce369c02f83771b9e13dc07083a31b6e13042bd8cc9068e0ac40ea803d0456034c07e8041052e104426984c51b4e145401e85cf113a01fc008872908f21f02008c01102a61dbc3bb82f11a45034e2608123069a150c06c805f01c2373c6d384f7074636dc2bd834706ee0ac401e8e7b0c3a1ae420680d31a6e173c467879f091a2332069c63502aa153c3d68829106a0ebc2468d56808318d40aa854f0f5a20a441a83af091a350c60980d30081048e0b781bf0456048a09bc625066a17aa091c4c103fa134a084c06f02aa1a5c2a78d3d1069041e0b8843102ce14ea012c02506bd00a6246802882032e5c0844055841a015207ec4c1048101562608a5e802b2734149822f0982086c57f8015042a3aba00ac293002a015409b821518a102fe060806e801b0acc00681071d76004c0b884b302020acc05f806f0182053205fc013020e3aec0b884b30202164430385490b7a10cc1e880bf000203f46bb801900360bf41bd85cc817f28744a080ab017e03e4091812e829b2274095c14d1d5604aa07ec0130b2e18a4147800102ee05f444e812b012219e40e0829b01f905f600081798026165c3148ab482ef2ad40a6417382ea052a080c1071d76004c0b884b30202052c0b9814902eb2fbc0a24173820e3aec009814b09c6127c0004107812e041a0b8c43d11d505b621e858c809b10f40264167887a204a0afc43d0a7d057621e886e82b710f477d4159887a16a20abc43d0785054621e83c6829b10f44d7414b887a234a0a4c43d1151051621e8896828710f44434141887a231a09fc43d10ad04ee21e893e826b10f43af4133887a1fda098c43d104904be21e874e825b10f43d5412b887a1de2094c43d0fd9049e21e87748093012411d4125891601ba08cc43d1cbd045621e801f05e223aa089c383000101060208c3280870bec6eb80430c4d042615b806e820b19940004101802a0c6a07dc3f30001034e11f82f10a9d029e4918a3712bd0106635812b17b5005614a854b002a08bc0ff815d149500562a6829502ba029c2a28081081e07240ae854d0a8a151c14a804103de0b342a580e1027a395400a85b2814f07d4734813e8103029c0408377002a034c079c43d09b1034e00a837701020c0c06981a5037e13aa075c3b100dd038e175806e81bb0bac2c0400b85da01ba001c0030015036e00182e481a7000c18540c3800618c205cc003108902de0018e20814b000c5d340a180061aa202ac0030ab9014e10586030422197c0c54033803e08e2000c0330002014c02a40018142) (ReplayFast.packedGroup 6 0xc402e4037802a00dc00f800300a200ec021837880a300dc0018191016612fc06683210076007c08d867f0296017c028805500fd014609884bd00fe01344ff8676809f1f94009403b806e000c01d804f05f602ea00ec28d014a0074018404f800612fc305801f020a004c027847706aa354a01dc11b000612fc24480a88073044c05e4037802a046c0b88ebb0026057c01b8015020d00de08d848d0266131c7904035804600e402840258062044c03c4003800601fc0a0856900ea052a001c0130282007c05c80250006052c1be839502e100960a48025006a01fc74e8569025e054c01b40258292009474e85690102051414f800d003e00ea040c00d0262007c0b8801b00e304bc2c88227012500960a48025006b00d40388e9d0ad205ca038c2910101009674e8569001a01c403f812f0262164c0a9802480e304540068e9d027e049c04188bf0252007c0b88e9d00e1020e2b485930c1a054c728812880e304fc44d8071024d02062a38b09003501e6519805080bb043c000405186ba000200ec01d175a366a024c307010a020c30a40418b4e05ec0e9403b8ad204c471c84e10162004a01ac569006a101c74e86a30c9200ec35580128077101c74e8557007600d409d889b053e38e426f8d77002500de03f83870d11006e00d8016804f0144216401b880a00341488027006e0104282800106ba006c03c8a92808300dc29a40278296004c1aa81710866142c14880271aba08c432786070122070402e403b8186005e006816a80070ddc001400981c62882001c03b000603dc096801f002a05c40b3813109760194079844d0cd21824056812e800702ac0b08405052a04f4040827f008208b400480170006108450c8a11042e2ca409640179b92005c03c4041880a02ac0b08295027a020413f8079002e01046e480a08083058420280ab04fe020403c801714323a141548295027a00241568041042e03ec0d184f7072604b201dc0ab009100ce01d8801006502f601880fa816305c421984b31d76191c541816c80770ba405880b902e2004c08c803a817300340b340b78c8e10cc00940b1803e00cc4d18378815f04bc026815313e5027e02a8674806700cc08d809f0153019c096409f8066046c17d8171091a04b2019c033013e029c1a480a900fe02bc18c8e8d0e4212343a540af942222942468a110f3102a60538349142200f404f80331d1a01fc45183190e91029e04f80330147001405180a7024a1ffc4678055147e1f4c1398e8d0e5d029e01e87fd0fe201540538a3f0fa1029e1398e8d0e59028e01e823f00ce01944e08a3f04de257c18c8f0d0efa0c6c433409f8b8e00f404f8a11079e025a04fc09f006600f4746807f1102142c24680b1154d027e01985c7124200f4491850b012e0d2450884b912223a347558758812b044c01883a080670ddc01980bd17e614542958095003e025e04b812500ce1ee204bc7bb00ca248a04ac01f012a0494033880501ae1f4425a8bbc812b239c03287a6810f007c043817081271e4c09640258c1a009202bc32700ad022e193815680df0c9c0a8406d865a01ba035c33100dd01a619b806e80cf124c0374065893201ba030c32900dd017e188806e80ab0ed4037405187ba104a027c3dd06c101061ee811680030fe40004039821a000201bc10b000100d6200800080630ffc000402f8a8a0002013c51f0d59003e01e8096801b00340a28569002a003c75d8149053e3afc0a5400f801a003c74e8569002a05cc0a4400f803e005403f81450292025c0978153001d0096728812c801f202c0a5400d802601a40b88ebb096610cc2c88607001e070400680910001003600a800d00d205c475d812f0292130414780db003301fc0a98aa6801f005475d81710966164c35a814900aa0a3c1418235146e050a006c0150292130402a828f0a8e02e40068141001e19c40008019050e0a0c07c8235108e050a00cc28f0a8e130405c8af4801f01541478547098202e4036895d15ea0a1a003c50d1246219c4af82a10ac900160138037004a36dc6e7803d000e13142678219001e233c00c8da70a8613dc28a80e1074600bc002803d1b6e009401b8027000e131400784cf043200646d385150a8603846e784f7074600bc1bb816f1042024c4af8035124500be3e988030f761e443ec82a10976372a00cc3ad069a03b41eb816f17f600e2007c0070432133c262803d001e0eb41a680ed00d60f5c037816f17f6122c00c86750ff9003e003800f004e22742a180e11b9e369c27b83a30a2a13140128db7007a00bc018885b0146213a018c03501ea2472017c7d900ca1a346e540198926122c3f8400f8a8603640038219001e006410d802d08c2308c1d48cbe805b34d41d48c2e803300f46e78db7006e0c7c01380070432150c06c80e11b4e13dc1d1800f003200946d384f7074600f43ec821b1a4e347c604838f11361a4c10187b28033133c016801904360d440d98cbc803310446a5400f807a373c6db8037063e08642a180e11b4e13dc1d18019005a03642678025188200c4007846108223092007c313062a01440208d071866335c6098bdb029e066404a802f0116003a020c3a9082230d2018c4f707461454262803100822b7c6a48c11071e07942ba4041882206dc0d98cca806334fc66381b319f500b61bb806f0622))) (q (q (ReplayFast.packedGroup 6 0xcc574807100d2133c00080048023009c008801b011e0122008c023002a003412a8019002201cc00f40198036006200fc02f0036007c010818d0049004600d8010804700b400a805f002201cc013839f05ea01b427a84f907421f3423486550ab202d40c68cc902fe008a016c05f0022009c1d0809d005a005412a8bac805b104401c890b005a017c1a782f506b900b62088039006239d4013802d00360e7a016c00d1c79009e27b801b00d900560178015082a104401380590076017c008806d1a6e13dc019839e804f006c03680610032004427b839f002a105402c8411006634dc03e808700aa352200ac0150102009c016804b080610b401a806d09ee018451c87cd010e00cc634813900ee01e41f58bd7023a313a016c01506ee0202013c0150102012c04840158052009c02c832300fe012c03d801506d600cc5ad8d3500d634aa013c059005a017c008838d00da13dc777839f001e020c019834b1a6a30bc5ad8c65011602340a38643004e381c502402d80b200f402f8011005a003c021402d80be004403684f7073e0d04019802c807b016400d801100da13dc030839f07420064019803c805b00b4695403d9a56003c016401586d6005201ac04b15d202141c28a388007006c048400180ea14840008061002e01bc1d6801b0fd2000c00382a10eb9001e01e805d01360df4009805100ca1062001c001006a005c00d806100de01d40018057007a017407180408007005c1d682a100fe102c466400186fe239c1bf8075000212e428584c500063b746f3400386fe014a000c4c100021e9c47380650fc6060c4104001898212c41bb88cf00021fa43d38003000e2672001c5970c3e230c2ec807e8003000c000407586fe024c4918925006a247c00b801b123a246c25a807481270dfc4418017006a006c009807f10f621e425980748123020c008804380860e82007c0d1001d023e070800e8107037c0074041875e205a007c00f0082020c1bc404980220e82010c0210091001e0108006810f008434b40039d1a000a042c65d0005020e52680028103008431a407d8042055203dc65b000501e6010830c80e32fcc001406f9b66000a036cda7000501a6295800280c314a4001405f879e000a02ec0211135016601082b080af00844ad405380422292028c0210f31013e01088a2809b008443a404b8796000a022cc37000501061ec8002807f0ebc43d403d8042227201dc02108f6217a000c0010e95009e02b824900dd009664d8b3300d6325a00dc3d3000500660088d8305e5000600180190052000401e801b0f3e233c466848d0015006e001803d00fe0154009809f082e131c32c874111cd00166a78d5900d62dba000c0030796000470c8a388003000c0228403079610940138003080600640148a4d127a001443080a7007a1a440d48b5f06460f2c01280950226034471e882f000200ec2b4803f09a2006c0208e38807f000c010801304de06a41e582711d2209e401f8041041e119424b806b092901060208b29072d01161118002808738640014041804222740d587988053200400140198006023c0018021079e00446df84f7073e0ba400c857b0c1e228c25c87990042229443a89870051006602080030c1e220428580190006183c440850b0972164c35a83d511062bdc0094041863200de1bb807e806b139c001402f9b6e000a012c51d0a3e233a010c0031e26000c01e8003004a008418180f704d210446874025804204440ce4021947e000a00fc003007a028c04b401d875e233a00ac015003a2d540348d26803b01840368b56802b34845a9806b1a3d004600180050006369c27b801d00220e7401e852b0806101c00f801501e2391c065401f800628440b2401d8006369c29584f90062101c201855b1422007c00e865514b62eb40b280fe803f000c0028557199200c420384030006369c2958a11056200f40c6804908ee327464881030f59007600280028037142c06b81ab1199005e2bd8002802b0044430855b0aae3a1a008c39f074616c4001800d0ab6155c5088011000615ec08080210f61003e2a18002801b00f4001c00d002a052400b801f0036003c00e80030062044c03e80150ad2052c03f80bf02ca02ba00ec0030062044c00b8a2b032210ec21c80451b7200d4012400f8006003c00b401b82b6005c001800f0036007400d8178803b000c00b800f003e04aa00dc017003e11dc026801b14062b2c6ff401b82363bd40094017829600bc00d8119003a005c0b8402f801a04c40b8850b023201c400e400b8972002a00ec0150291005e2858174802b005c0018403003a0a3400a802f0142005c00e8163055a33a200ec003002e0f340674015802a005c00f8171003a004c2198167010e01341b1401d8272000a00bc003002a00740b3818d002e004c01b84110f1600e201bc41106ad005e00b801d1d7601440274017803a00540b38017006e0144021852d0082087c15580131d7609446b681c30269010601b801d002a063400b80430a5a098c03d804b1d820102027c14b028a1e240a14017802a00740b38171002610cc00b8ebb00a2010c0ae8a090b2202dc1b28058803b00dc25f8003002a3c2c4d180b31bfe2b2c21b80d500a603940c580c9003a13dc4a8803b08ee01340274051802a056a021c0150261002e005862c8077) (ReplayFast.packedGroup 3 0x11a005c00b1105003e1bb806f0a2a00bc03f801308820004004850b000e12cc219800f00220a846e5401180060024441887900c621ea007c003000e003c015803f10f1003e001801d11850026030806f0006019400981110a65001e006804f0012014c0018061002e01bc1d680068013000c027805100ba0dfc246802f009a03143378663040100161be80eb0011000e014801106ee0044006807b0096009c51c80030d2220ba001c011002a01ec047807100d2003c001804b004e28e40198ae90032001410c821b1652022402d806b1632090c1d487b480330044006807100d2000200ac00d00f6023c02580271472)) (q (ReplayFast.packedGroup 2 0x1e7403f83af0ce900060008007000a003402288e6800b000c000800d118223342b48004800f002403f837700ce0004003800d013200bc44040098012000400688cd06fe19d2004c0030002003446088cd01d60ebc01b4001805e000c2208001000e003c032800900160a8473785210d6e190406288c30136) (ReplayFast.packedGroup 1 0x3001a0014000879d0f4a1e7c075869c800b000402287a706fe0ddc00180010f3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23285 : (runProg 6 (evenMask 217) (s23285,get4 s23285 0) p23285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h63 h64 h76 h79 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5176 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,Z6080,Z1125,Z1125⟩,⟨(R u126 Z2384 126),(R Z7097 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3596⟩,⟨⟨(R u7 Z306 7),(R (R Z5321 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1487,(R Z6437 u47 47),Z1487,Z1487⟩,⟨(R Z2662 u116 116),(R Z7512 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩,⟨⟨Z621,(R Z5427 u117 117),Z621,Z621⟩,⟨Z1758,Z6718,Z1758,Z1758⟩,⟨(R u121 Z2961 121),(R Z7716 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4453 u117 117)⟩,⟨⟨Z864,Z5696,Z864,Z864⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5203 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,Z6184,Z1193,Z1193⟩,⟨(R u104 Z2485 104),(R Z7217 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3647⟩,⟨⟨(R u65 Z427 65),(R (R Z5345 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1560 63),(R Z6524 u47 47),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2731,Z7572,Z2731,Z2731⟩,Z3868⟩,⟨⟨Z663,Z5489,Z663,Z663⟩,⟨(R (R Z1815 u67 67) u107 107),Z6779,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7772,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z942 u23 23),Z5777,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2185,Z6932,Z2185,Z2185⟩,Z3424,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5242,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1352,Z6272,Z1352,Z1352⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,Z3719⟩,⟨⟨(R Z491 u90 90),(R (R Z5376 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1644,Z6580,Z1644,Z1644⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7602 u47 47),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4083⟩,⟨⟨Z703,(R Z5557 u107 107),Z703,Z703⟩,⟨(R u104 Z1845 104),(R Z6816 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z3121 u116 116),(R Z7812 u47 47),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z1023,Z5838,Z1023,Z1023⟩,⟨Z2259,Z6978,Z2259,Z2259⟩,Z3470,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5287,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1393,Z6360,Z1393,Z1393⟩,⟨Z2623,(R Z7442 u116 116),Z2623,Z2623⟩,Z3775⟩,⟨⟨(R u76 Z586 76),(R (R Z5398 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1701 65),(R Z6646 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2941 57),(R Z7641 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z800,(R Z5639 u117 117),Z800,Z800⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6861 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z4979⟩,⟨⟨(R Z1097 u30 30),Z6004,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7054,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3528,(R Z5136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5183 u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z6104,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2396 u102 102),Z7138,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3613⟩,⟨⟨(R u7 Z336 7),(R (R Z5327 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1498,Z6452,Z1498,Z1498⟩,⟨Z2668,(R Z7522 u28 28),Z2668,Z2668⟩,Z3830⟩,⟨⟨Z632,(R Z5434 u107 107),Z632,Z632⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4559⟩,⟨⟨Z909,(R Z5754 u107 107),Z909,Z909⟩,⟨(R u121 Z2126 121),Z6897,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5209,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1207 u23 23) u56 56),Z6200,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u104 Z2495 104),Z7239,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3656⟩,⟨⟨Z436,(R (R Z5350 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1574 u23 23),(R Z6536 u28 28),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2741 u61 61),Z7584,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3876⟩,⟨⟨Z679,(R Z5499 u117 117),Z679,Z679⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨(R u121 Z3046 121),(R Z7779 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5796 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2198,Z6938,Z2198,Z2198⟩,Z3430,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨Z87,Z5253,Z87,Z87⟩,⟨(R Z1366 u28 28),Z6296,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2582,(R Z7340 u47 47),Z2582,Z2582⟩,Z3733⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1656 u128 128),(R Z6596 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u63 Z2839 63),Z7612,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5577 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1855 104),Z6832,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7828 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z1047 u23 23),(R Z5858 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2279,(R Z6990 u116 116),Z2279,Z2279⟩,Z3498,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1439 76),Z6386,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2634,(R Z7472 u116 116),Z2634,Z2634⟩,Z3782⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1712,(R Z6661 u47 47),Z1712,Z1712⟩,⟨(R u121 Z2949 121),Z7654,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4315⟩,⟨⟨(R u1 Z814 1),Z5666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6872 u116 116),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,Z3318,Z4992⟩,⟨⟨Z1103,(R Z6020 u47 47),Z1103,Z1103⟩,⟨Z2323,Z7060,Z2323,Z2323⟩,Z3545,(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5194 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6124,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7156 u116 116),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3617⟩,⟨⟨(R u7 Z342 7),(R (R Z5332 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1536 126),(R Z6484 u47 47),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2675,(R Z7536 u47 47),Z2675,Z2675⟩,Z3854⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5438,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1773,Z6750,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7746 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5759 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),Z6918,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3385,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5217,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z6232,Z1235,Z1235⟩,⟨(R u57 Z2509 57),(R Z7276 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5356 u26 26) u90 90),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6554 u28 28),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2772,(R Z7590 u28 28),Z2772,Z2772⟩,Z3880⟩,⟨⟨Z686,Z5513,Z686,Z686⟩,⟨Z1827,(R Z6803 u47 47),Z1827,Z1827⟩,⟨Z3071,(R Z7785 u116 116),Z3071,Z3071⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z976,(R Z5802 u107 107),Z976,Z976⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3446,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5270,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1375,Z6316,Z1375,Z1375⟩,⟨(R Z2607 u116 116),(R Z7393 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3739⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1666 1),Z6614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7621 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4219 u107 107)⟩,⟨⟨Z758,Z5610,Z758,Z758⟩,⟨Z1871,(R (R Z6846 u28 28) u116 116),Z1871,Z1871⟩,⟨(R u126 Z3204 126),(R Z7838 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4952⟩,⟨⟨(R u87 Z1060 87),Z5974,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u76 Z2283 76),(R Z7007 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3505,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5308 u117 117),Z268,Z268⟩,⟨Z1461,Z6404,Z1461,Z1461⟩,⟨Z2639,(R Z7491 u28 28),Z2639,Z2639⟩,Z3787⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u38 Z1729 38),(R Z6694 u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2953 121),(R Z7688 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4383⟩,⟨⟨(R u1 Z830 1),(R Z5673 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1990 7),Z6884,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,Z5015⟩,⟨⟨Z1112,Z6032,Z1112,Z1112⟩,⟨Z2339,Z7069,Z2339,Z2339⟩,Z3550,(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6148,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7193,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3632⟩,⟨⟨(R u1 Z398 1),(R (R Z5340 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1547 u90 90),Z6500,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2682,(R Z7554 u47 47),Z2682,Z2682⟩,Z3861⟩,⟨⟨Z652,Z5465,Z652,Z652⟩,⟨Z1788,(R Z6762 u116 116),Z1788,Z1788⟩,⟨(R u57 Z3021 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4659 u117 117)⟩,⟨⟨Z921,Z5769,Z921,Z921⟩,⟨Z2173,Z6924,Z2173,Z2173⟩,Z3412,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5231 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),Z6252,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2541 121),Z7294,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u76 Z477 76),(R (R Z5361 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6568 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z7595 u28 28) u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3884⟩,⟨⟨Z699,(R Z5517 u117 117),Z699,Z699⟩,⟨Z1834,Z6809,Z1834,Z1834⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7796 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4932⟩,⟨⟨Z983,Z5821,Z983,Z983⟩,⟨Z2250,(R Z6968 u47 47),Z2250,Z2250⟩,Z3455,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5278 u107 107),Z164,Z164⟩,⟨Z1386,(R Z6344 u116 116),Z1386,Z1386⟩,⟨(R Z2612 u116 116),(R Z7413 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3759⟩,⟨⟨(R u76 Z580 76),(R (R Z5392 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1694 65),Z6632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2936 57),(R (R Z7630 u47 47) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨Z782,Z5630,Z782,Z782⟩,⟨Z1897,(R Z6853 u47 47),Z1897,Z1897⟩,⟨(R u126 Z3208 126),(R Z7851 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4961⟩,⟨⟨Z1079,Z5996,Z1079,Z1079⟩,⟨(R u76 Z2288 76),(R Z7024 u47 47),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3519,(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5317 u26 26) u90 90),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1476,(R Z6412 u28 28),Z1476,Z1476⟩,⟨Z2658,(R Z7499 u116 116),Z2658,Z2658⟩,Z3801⟩,⟨⟨Z599,Z5423,Z599,Z599⟩,⟨Z1746,(R Z6712 u116 116),Z1746,Z1746⟩,⟨(R u121 Z2957 121),(R Z7703 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5685,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),Z6888,(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,Z3352,(R Z5027 u107 107)⟩,⟨⟨Z1119,Z6052,Z1119,Z1119⟩,⟨Z2346,Z7075,Z2346,Z2346⟩,Z3591,(R (R Z5168 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5178 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1126,(R Z6089 u47 47),Z1126,Z1126⟩,⟨(R u126 Z2386 126),(R Z7105 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨(R u7 Z315 7),(R (R Z5322 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1495,(R Z6440 u47 47),Z1495,Z1495⟩,⟨(R Z2663 u116 116),Z7515,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨Z623,Z5429,Z623,Z623⟩,⟨(R Z1759 u102 102),Z6720,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2962 121),Z7719,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4473⟩,⟨⟨Z877,Z5700,Z877,Z877⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1194,Z6188,Z1194,Z1194⟩,⟨Z2487,Z7218,Z2487,Z2487⟩,Z3649⟩,⟨⟨(R u65 Z428 65),(R (R Z5346 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1563 63),(R Z6528 u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩,Z3873⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5494,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6780,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3032 57),(R Z7773 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4906 u84 84)⟩,⟨⟨(R Z943 u23 23),(R Z5790 u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2186,Z6933,Z2186,Z2186⟩,Z3425,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5243 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z6284 u47 47),Z1358,Z1358⟩,⟨Z2576,Z7303,Z2576,Z2576⟩,Z3725⟩,⟨⟨(R Z514 u12 12),(R (R Z5377 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1649,Z6588,Z1649,Z1649⟩,⟨(R u126 Z2816 126),(R Z7603 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4087 u107 107)⟩,⟨⟨Z704,Z5561,Z704,Z704⟩,⟨Z1846,(R Z6827 u116 116),Z1846,Z1846⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7813 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z1032,(R Z5848 u117 117),Z1032,Z1032⟩,⟨Z2263,(R Z6980 u116 116),Z2263,Z2263⟩,Z3471,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5288 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1426 76),(R Z6364 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2626,(R (R Z7451 u28 28) u116 116),Z2626,Z2626⟩,Z3776⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1703 65),(R Z6648 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2945 57),(R Z7646 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u76 Z803 76),(R Z5643 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6865,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4983⟩,⟨⟨(R Z1098 u30 30),Z6008,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7055,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3531,(R (R Z5148 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5185 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z6114,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z7143 u116 116),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3614⟩,⟨⟨(R u7 Z337 7),(R (R Z5328 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1499,Z6460,Z1499,Z1499⟩,⟨Z2669,(R Z7523 u28 28),Z2669,Z2669⟩,Z3833⟩,⟨⟨Z635,Z5435,Z635,Z635⟩,⟨(R Z1764 u102 102),Z6735,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7738 u28 28) u47 47),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4567⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5755 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z6898 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5210,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z6208,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u104 Z2498 104),(R Z7245 u47 47),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3661⟩,⟨⟨Z440,(R (R Z5353 u26 26) u90 90),Z440,Z440⟩,⟨Z1580,(R Z6538 u28 28),Z1580,Z1580⟩,⟨(R Z2743 u61 61),(R Z7586 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3877⟩,⟨⟨Z680,Z5509,Z680,Z680⟩,⟨Z1821,Z6795,Z1821,Z1821⟩,⟨(R u121 Z3048 121),(R Z7780 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4913 u84 84)⟩,⟨⟨Z971,(R Z5797 u107 107),Z971,Z971⟩,⟨(R Z2210 u47 47),Z6939,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3441,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1368,Z6300,Z1368,Z1368⟩,⟨Z2585,(R (R Z7360 u28 28) u116 116),Z2585,Z2585⟩,Z3735⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z5383 u26 26) u90 90) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1657 u128 128),Z6600,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7615 u47 47),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z5592,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1857 104),Z6835,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3197 126),(R (R Z7830 u47 47) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z1049 u23 23),Z5878,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2280,(R Z6992 u28 28),Z2280,Z2280⟩,Z3500,(R Z5113 u84 84)⟩⟩,⟨⟨⟨Z247,Z5301,Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6390 u47 47),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2635,(R Z7484 u116 116),Z2635,Z2635⟩,Z3783⟩,⟨⟨(R u76 Z591 76),(R (R Z5406 u26 26) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u38 Z1723 38),(R Z6664 u47 47),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2950 121),(R Z7657 u47 47),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4319⟩,⟨⟨(R u1 Z817 1),Z5667,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6878 u47 47),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,Z3319,Z4997⟩,⟨⟨Z1105,(R Z6022 u116 116),Z1105,Z1105⟩,⟨Z2325,Z7061,Z2325,Z2325⟩,Z3546,(R (R Z5153 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5195 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6126,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z7168 u116 116),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3618⟩,⟨⟨Z387,(R (R Z5333 u26 26) u90 90),Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z6488 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2676,Z7539,Z2676,Z2676⟩,Z3858⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5441,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1779,Z6751,Z1779,Z1779⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4623⟩,⟨⟨(R Z915 u90 90),Z5761,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2159 u46 46),Z6919,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3386,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5218 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),Z6240,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2512 57),(R Z7288 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨(R u76 Z467 76),(R (R Z5357 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1606,(R (R Z6558 u28 28) u47 47),Z1606,Z1606⟩,⟨(R u62 Z2777 62),(R Z7591 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩,⟨⟨Z687,Z5514,Z687,Z687⟩,⟨Z1828,(R Z6804 u116 116),Z1828,Z1828⟩,⟨(R Z3092 u64 64),(R Z7791 u47 47),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4919 u84 84)⟩,⟨⟨Z977,(R (R Z5803 u107 107) u117 117),Z977,Z977⟩,⟨Z2245,(R Z6957 u116 116),Z2245,Z2245⟩,Z3447,(R Z5092 u84 84)⟩⟩,⟨⟨⟨Z141,Z5271,Z141,Z141⟩,⟨Z1377,Z6328,Z1377,Z1377⟩,⟨(R Z2608 u116 116),Z7398,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3741⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1672 1),(R Z6618 u47 47),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7622,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z774,Z5615,Z774,Z774⟩,⟨(R u38 Z1874 38),Z6848,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 Z3205 126),(R (R Z7840 u47 47) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4953⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5980,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u76 Z2284 76),Z7010,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3506,(R Z5122 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5313 u26 26) u90 90),Z290,Z290⟩,⟨(R (R Z1469 u30 30) u61 61),Z6408,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2651,Z7494,Z2651,Z2651⟩,Z3789⟩,⟨⟨(R u76 Z595 76),Z5419,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1736,(R (R Z6702 u47 47) u116 116),Z1736,Z1736⟩,⟨(R u121 Z2954 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4391⟩,⟨⟨(R u65 Z840 65),(R Z5674 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3339,Z5016⟩,⟨⟨Z1113,Z6041,Z1113,Z1113⟩,⟨Z2342,(R Z7072 u28 28),Z2342,Z2342⟩,Z3575,(R (R Z5160 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5200 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6168,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z7202,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3642⟩,⟨⟨(R u65 Z415 65),(R (R Z5342 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6508,Z1553,Z1553⟩,⟨Z2686,(R Z7562 u116 116),Z2686,Z2686⟩,Z3862⟩,⟨⟨Z653,Z5467,Z653,Z653⟩,⟨Z1791,Z6764,Z1791,Z1791⟩,⟨(R u57 Z3022 57),(R (R (R Z7766 u28 28) u47 47) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4667⟩,⟨⟨Z926,Z5772,Z926,Z926⟩,⟨Z2177,Z6925,Z2177,Z2177⟩,Z3413,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5235,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),Z6260,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2542 121),(R Z7297 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6572,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),(R Z7596 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩,⟨⟨Z700,Z5519,Z700,Z700⟩,⟨Z1838,Z6811,Z1838,Z1838⟩,⟨(R (R Z3118 u116 116) u128 128),Z7797,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z986,Z5826,Z986,Z986⟩,⟨Z2253,(R Z6969 u116 116),Z2253,Z2253⟩,Z3456,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5279 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1387,Z6348,Z1387,Z1387⟩,⟨Z2613,Z7414,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1695 65),Z6638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2937 57),(R Z7631 u47 47),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z783 u12 12),Z5632,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z6854 u116 116),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 Z3209 126),(R (R Z7852 u47 47) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4962 u117 117)⟩,⟨⟨Z1082,Z5998,Z1082,Z1082⟩,⟨(R Z2289 u107 107),(R Z7032 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3521,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1479,Z6416,Z1479,Z1479⟩,⟨Z2659,(R Z7502 u28 28),Z2659,Z2659⟩,Z3803⟩,⟨⟨Z609,Z5424,Z609,Z609⟩,⟨Z1752,Z6713,Z1752,Z1752⟩,⟨(R u121 Z2958 121),Z7705,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4435 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5691,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z3353,Z5034⟩,⟨⟨Z1121,Z6056,Z1121,Z1121⟩,⟨Z2347,Z7078,Z2347,Z2347⟩,Z3593,(R Z5170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5179 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,(R Z6092 u47 47),Z1127,Z1127⟩,⟨(R u126 Z2390 126),(R Z7126 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5323 u26 26) u90 90) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1496,(R Z6444 u116 116),Z1496,Z1496⟩,⟨(R Z2664 u116 116),Z7518,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3824⟩,⟨⟨Z625,Z5431,Z625,Z625⟩,⟨(R Z1760 u102 102),(R Z6729 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2963 121),(R Z7727 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4483⟩,⟨⟨(R Z885 u26 26),(R Z5703 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2117 121),Z6894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,(R Z5058 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5206 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z1205 u23 23) u56 56),Z6192,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u104 Z2489 104),(R Z7224 u47 47),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3651⟩,⟨⟨(R u65 Z430 65),(R (R Z5347 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1566 63),Z6532,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2738,Z7579,Z2738,Z2738⟩,Z3874⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5495 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6782,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3033 57),(R Z7774 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4907 u84 84)⟩,⟨⟨Z958,(R (R Z5792 u107 107) u117 117),Z958,Z958⟩,⟨Z2187,(R Z6936 u28 28),Z2187,Z2187⟩,Z3427,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1362 u28 28),Z6292,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2579,(R Z7322 u28 28),Z2579,Z2579⟩,Z3729⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1654 u128 128),(R Z6590 u47 47),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2825,Z7604,Z2825,Z2825⟩,Z4099⟩,⟨⟨(R u7 Z707 7),(R Z5562 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1849 104),(R Z6829 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7821 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z1044 u23 23),(R Z5853 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2264 u12 12),(R Z6982 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3472,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5290,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,Z6368,Z1427,Z1427⟩,⟨Z2631,(R Z7459 u116 116),Z2631,Z2631⟩,Z3778⟩,⟨⟨(R u76 Z588 76),(R (R Z5401 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),Z6652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),(R (R Z7649 u28 28) u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5663 u107 107),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u38 Z1931 38),(R Z6867 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4986⟩,⟨⟨(R Z1101 u30 30),Z6014,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7058 u28 28),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3533,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5188 u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z6116,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7146,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3615⟩,⟨⟨(R u7 Z339 7),(R (R Z5330 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),Z6468,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2670,(R Z7524 u28 28),Z2670,Z2670⟩,Z3835⟩,⟨⟨Z644,Z5436,Z644,Z644⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7739 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4575 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5756 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2136,(R Z6899 u116 116),Z2136,Z2136⟩,Z3382,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5213 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 (R u87 Z1217 87) 120),Z6212,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R Z2503 u128 128),(R Z7262 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3663⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u87 Z1581 87),(R Z6542 u28 28),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R Z2744 u61 61),(R Z7588 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3878⟩,⟨⟨Z683,Z5511,Z683,Z683⟩,⟨Z1822,Z6799,Z1822,Z1822⟩,⟨(R u121 Z3059 121),Z7781,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4915 u84 84)⟩,⟨⟨Z973,(R (R Z5798 u107 107) u117 117),Z973,Z973⟩,⟨Z2242,Z6942,Z2242,Z2242⟩,Z3443,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5256,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1370,Z6304,Z1370,Z1370⟩,⟨Z2586,Z7364,Z2586,Z2586⟩,Z3737⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1658 u128 128),Z6602,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z7616 u116 116),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z4199⟩,⟨⟨(R u7 Z719 7),(R Z5608 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1862 104),(R Z6837 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z3198 126),(R Z7831 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R u87 Z1051 87),Z5898,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u76 Z2281 76),(R (R Z6999 u28 28) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3501,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z5303 u117 117),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1447,(R Z6392 u47 47),Z1447,Z1447⟩,⟨Z2637,(R Z7488 u116 116),Z2637,Z2637⟩,Z3784⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u38 Z1724 38),Z6672,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2951 121),(R Z7671 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4371⟩,⟨⟨(R u1 Z823 1),(R Z5668 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6879 u116 116),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3322,Z5000⟩,⟨⟨Z1107,Z6028,Z1107,Z1107⟩,⟨Z2334,Z7064,Z2334,Z2334⟩,Z3547,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5196 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z6128,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2454,Z7173,Z2454,Z2454⟩,Z3619⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z6492,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2680,(R Z7544 u116 116),Z2680,Z2680⟩,Z3859⟩,⟨⟨(R Z650 u69 69),Z5444,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1782,Z6753,Z1782,Z1782⟩,⟨Z3018,(R Z7753 u28 28),Z3018,Z3018⟩,Z4627⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5764 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),(R Z6922 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3388,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5222,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),Z6244,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2518 57),(R (R Z7290 u47 47) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R u76 Z470 76),(R (R Z5358 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1614,(R (R Z6560 u28 28) u47 47),Z1614,Z1614⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7593 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3882⟩,⟨⟨Z692,Z5515,Z692,Z692⟩,⟨Z1832,Z6807,Z1832,Z1832⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7792 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z980,(R Z5805 u107 107),Z980,Z980⟩,⟨Z2247,Z6960,Z2247,Z2247⟩,Z3451,(R (R Z5093 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5273 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1379,(R Z6338 u47 47),Z1379,Z1379⟩,⟨(R Z2610 u116 116),(R Z7409 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3756⟩,⟨⟨(R u76 Z577 76),(R (R Z5390 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1689 65),(R Z6620 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2933 57),(R Z7627 u47 47),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z5617 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1879 38),Z6849,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3206 126),(R Z7842 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4954⟩,⟨⟨Z1076,Z5984,Z1076,Z1076⟩,⟨Z2285,(R Z7019 u47 47),Z2285,Z2285⟩,Z3512,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5314 u26 26) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6409 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2655,Z7497,Z2655,Z2655⟩,Z3799⟩,⟨⟨(R u76 Z597 76),Z5421,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1740,(R (R Z6704 u47 47) u116 116),Z1740,Z1740⟩,⟨(R u121 Z2955 121),Z7698,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4399⟩,⟨⟨(R u65 Z843 65),(R Z5675 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z6886,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341,Z5019⟩,⟨⟨Z1114,Z6046,Z1114,Z1114⟩,⟨Z2344,Z7073,Z2344,Z2344⟩,Z3579,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5201 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1177 87),Z6176,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7204,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z6512,Z1554,Z1554⟩,⟨(R Z2689 u56 56),(R (R Z7564 u47 47) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3863⟩,⟨⟨Z654,(R Z5475 u107 107),Z654,Z654⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6775,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7768 u28 28) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4679 u117 117)⟩,⟨⟨(R Z938 u23 23),Z5774,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2180,Z6928,Z2180,Z2180⟩,Z3415,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5238 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),Z6264,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2547 121),Z7298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u76 Z481 76),(R (R Z5374 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1634,Z6576,Z1634,Z1634⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7598,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3886⟩,⟨⟨Z701,Z5530,Z701,Z701⟩,⟨(R Z1839 u40 40),Z6814,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7799,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z989,(R Z5828 u117 117),Z989,Z989⟩,⟨Z2254,(R Z6972 u28 28),Z2254,Z2254⟩,Z3458,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5283 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1389,Z6352,Z1389,Z1389⟩,⟨Z2619,(R Z7421 u116 116),Z2619,Z2619⟩,Z3762⟩,⟨⟨(R u76 Z583 76),(R (R Z5395 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),(R Z6644 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),(R Z7633 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R u76 Z796 76),Z5636,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6856,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R (R u126 Z3210 126) u128 128),Z4966⟩,⟨⟨Z1088,Z6000,Z1088,Z1088⟩,⟨Z2295,(R Z7035 u47 47),Z2295,Z2295⟩,Z3524,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5319 u26 26) u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1481,Z6428,Z1481,Z1481⟩,⟨(R Z2660 u116 116),Z7508,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩,⟨⟨Z615,Z5425,Z615,Z615⟩,⟨Z1753,Z6715,Z1753,Z1753⟩,⟨(R u121 Z2959 121),Z7714,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4439⟩,⟨⟨(R u65 Z856 65),Z5693,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355,Z5042⟩,⟨⟨Z1123,Z6060,Z1123,Z1123⟩,⟨(R u126 Z2377 126),(R Z7093 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3594,(R Z5172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5181 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,Z6100,Z1128,Z1128⟩,⟨(R u126 Z2393 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611⟩,⟨⟨(R u7 Z335 7),(R (R Z5325 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1497,Z6448,Z1497,Z1497⟩,⟨Z2665,(R Z7520 u116 116),Z2665,Z2665⟩,Z3825⟩,⟨⟨Z631,Z5433,Z631,Z631⟩,⟨(R Z1761 u102 102),Z6732,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2964 121),(R Z7728 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4555 u107 107)⟩,⟨⟨Z897,(R Z5753 u107 107),Z897,Z897⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z6196 u28 28),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u104 Z2491 104),Z7232,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3653⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1569 63),(R Z6533 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2740 u61 61),Z7581,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5497,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,(R Z6791 u116 116),Z1818,Z1818⟩,⟨(R u57 Z3034 57),Z7778,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4909 u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5794 u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2188,Z6937,Z2188,Z2188⟩,Z3428,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5249 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),Z6294,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2581,Z7337,Z2581,Z2581⟩,Z3732⟩,⟨⟨Z519,(R (R Z5380 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1655 u128 128),(R Z6592 u47 47),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u63 Z2836 63),Z7605,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u7 Z710 7),Z5564,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1851 104),Z6830,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7822,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z1046 u23 23),Z5855,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2266 u12 12),Z6988,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3491,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5298,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u76 Z1430 76),Z6380,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2632,Z7462,Z2632,Z2632⟩,Z3780⟩,⟨⟨(R u76 Z589 76),(R (R Z5403 u26 26) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1706,Z6660,Z1706,Z1706⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7650 u28 28) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z811,Z5665,Z811,Z811⟩,⟨(R u38 Z1943 38),Z6870,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z4987 u117 117)⟩,⟨⟨(R Z1102 u30 30),(R Z6018 u47 47),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7059,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3534,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5193 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z6120,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7150 u116 116),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3616⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),Z6472,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2674,(R (R Z7529 u28 28) u116 116),Z2674,Z2674⟩,Z3837⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5437,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1771,(R Z6746 u116 116),Z1771,Z1771⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7745 u28 28) u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4591 u107 107)⟩,⟨⟨(R Z913 u84 84),(R (R Z5757 u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,Z3384,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1223 120),(R Z6224 u47 47),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2507,(R Z7263 u116 116),Z2507,Z2507⟩,Z3672⟩,⟨⟨(R Z462 u12 12),(R (R Z5355 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u87 Z1590 87),(R Z6548 u28 28),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2745 u61 61),(R Z7589 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3879⟩,⟨⟨Z684,(R Z5512 u107 107),Z684,Z684⟩,⟨Z1826,Z6802,Z1826,Z1826⟩,⟨(R (R Z3069 u107 107) u127 127),Z7783,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4916 u84 84)⟩,⟨⟨Z974,(R Z5800 u107 107),Z974,Z974⟩,⟨Z2243,(R Z6949 u28 28),Z2243,Z2243⟩,Z3445,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1372,Z6308,Z1372,Z1372⟩,⟨Z2596,(R Z7381 u116 116),Z2596,Z2596⟩,Z3738⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1663 1),Z6608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7619,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4203⟩,⟨⟨(R u7 Z722 7),Z5609,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1868 u116 116),(R Z6839 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z3199 126),(R Z7832 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1054,(R Z5942 u47 47),Z1054,Z1054⟩,⟨Z2282,Z7003,Z2282,Z2282⟩,Z3503,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5305,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1459,Z6400,Z1459,Z1459⟩,⟨Z2638,Z7490,Z2638,Z2638⟩,Z3786⟩,⟨⟨(R u76 Z593 76),(R (R Z5410 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1726,(R Z6690 u47 47),Z1726,Z1726⟩,⟨(R u121 Z2952 121),(R Z7683 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4375⟩,⟨⟨(R u1 Z828 1),Z5670,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6883 u116 116),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,Z3324,(R Z5012 u107 107)⟩,⟨⟨Z1108,Z6030,Z1108,Z1108⟩,⟨Z2336,Z7068,Z2336,Z2336⟩,Z3548,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5198 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z6136,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z7179,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3620⟩,⟨⟨(R u1 Z392 1),(R (R Z5338 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z6496 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2681,(R Z7550 u116 116),Z2681,Z2681⟩,Z3860⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5448,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1787,Z6757,Z1787,Z1787⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7757 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4635 u117 117)⟩,⟨⟨Z917,Z5768,Z917,Z917⟩,⟨Z2164,Z6923,Z2164,Z2164⟩,Z3390,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5230,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z6248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),Z7293,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨Z473,(R (R (R Z5359 u26 26) u90 90) u117 117),Z473,Z473⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),(R (R Z7594 u28 28) u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3883⟩,⟨⟨Z693,Z5516,Z693,Z693⟩,⟨Z1833,(R Z6808 u28 28),Z1833,Z1833⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7794 u47 47) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4927⟩,⟨⟨Z982,(R Z5809 u107 107),Z982,Z982⟩,⟨Z2248,(R Z6961 u28 28),Z2248,Z2248⟩,Z3452,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5275,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1384,(R Z6340 u47 47),Z1384,Z1384⟩,⟨Z2611,Z7412,Z2611,Z2611⟩,Z3758⟩,⟨⟨(R u76 Z578 76),(R (R Z5391 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1692 65),(R Z6622 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2935 57),(R Z7628 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R Z780 u12 12),Z5626,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1885,Z6852,Z1885,Z1885⟩,⟨(R u126 Z3207 126),(R (R Z7849 u47 47) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4956⟩,⟨⟨Z1077,(R Z5992 u28 28),Z1077,Z1077⟩,⟨(R u76 Z2287 76),(R Z7020 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3517,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5315 u26 26) u90 90),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6410 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2656,(R Z7498 u47 47),Z2656,Z2656⟩,Z3800⟩,⟨⟨(R u76 Z598 76),(R Z5422 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1741,(R Z6708 u47 47),Z1741,Z1741⟩,⟨(R u121 Z2956 121),Z7701,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5676 u107 107) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6887,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3351,(R Z5023 u107 107)⟩,⟨⟨Z1118,Z6048,Z1118,Z1118⟩,⟨Z2345,Z7074,Z2345,Z2345⟩,Z3589,(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5202 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z6180,Z1182,Z1182⟩,⟨(R u104 Z2482 104),Z7216,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3645⟩,⟨⟨(R u65 Z424 65),(R (R Z5344 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R Z6522 u47 47),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2722,(R Z7568 u28 28),Z2722,Z2722⟩,Z3866⟩,⟨⟨Z657,Z5488,Z657,Z657⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6777 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7769,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z940 u23 23),(R Z5775 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2183,(R Z6929 u47 47),Z2183,Z2183⟩,Z3422,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5240,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6268,Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z7299,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨Z484,(R (R Z5375 u26 26) u90 90),Z484,Z484⟩,⟨Z1643,Z6577,Z1643,Z1643⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7601,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z702,Z5549,Z702,Z702⟩,⟨(R Z1844 u40 40),(R Z6815 u47 47),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z3120 u128 128),(R Z7801 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R Z992 u28 28),(R Z5833 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2256,Z6976,Z2256,Z2256⟩,Z3469,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5286,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1390,Z6356,Z1390,Z1390⟩,⟨Z2620,Z7435,Z2620,Z2620⟩,Z3763⟩,⟨⟨(R u76 Z584 76),(R (R Z5397 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1700 65),(R Z6645 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2940 57),Z7639,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R u76 Z797 76),Z5638,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6859,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R u63 Z3229 63),Z4977⟩,⟨⟨Z1089,Z6002,Z1089,Z1089⟩,⟨Z2313,(R Z7036 u116 116),Z2313,Z2313⟩,Z3525,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5320 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1484,Z6434,Z1484,Z1484⟩,⟨(R Z2661 u116 116),(R Z7510 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨Z620,Z5426,Z620,Z620⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨(R u121 Z2960 121),(R Z7715 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4443⟩,⟨⟨Z859,(R Z5694 u117 117),Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z6891 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357,(R Z5047 u117 117)⟩,⟨⟨Z1124,Z6073,Z1124,Z1124⟩,⟨(R u126 Z2380 126),Z7096,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595,(R Z5173 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23285 ok23285)
