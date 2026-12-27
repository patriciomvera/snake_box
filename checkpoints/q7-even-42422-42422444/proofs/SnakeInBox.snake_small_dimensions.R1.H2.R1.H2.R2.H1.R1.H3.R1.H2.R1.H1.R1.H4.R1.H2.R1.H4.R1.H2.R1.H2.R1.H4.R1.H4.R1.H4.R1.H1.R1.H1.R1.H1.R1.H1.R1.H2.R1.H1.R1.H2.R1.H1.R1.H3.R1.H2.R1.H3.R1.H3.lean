import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29435 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112155958018059) (lf 90117) (lf 90117)) (node (lf 4228243499) (lf 125351439925300) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 138001058676774) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056429) (lf 1071957877390688292) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 15435874356) (lf 5436088337) (lf 5436088337)) (node (lf 12886466746) (lf 9150620994035402981440) (lf 12886466746) (lf 12886466746)) (node (lf 1585320401457315872) (lf 1103512763877933126) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473693) (lf 8191327243009885143088) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 774704904928591900) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878649893058) (lf 1026940568519524436) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288199) (lf 8191246158425383026700) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 8781695136252470034526) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 1008900880974135340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 108863999754262) (lf 909359) (lf 909359)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1026940568519524363) (lf 1089541) (lf 1089541)) (node (lf 12886352044) (lf 918836585679126586) (lf 12886352044) (lf 12886352044)) (node (lf 66526426882121) (lf 1130512369530224682) (lf 66526426882121) (lf 66526426882121)) (node (lf 25636487230) (lf 7969786164642314584102) (lf 25636487230) (lf 25636487230))) (node (node (lf 46731190509587) (lf 123158187999296) (lf 46731190509587) (lf 46731190509587)) (node (lf 141300197744825) (lf 1008916274136924232) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191840) (lf 1103512766159634536) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375413) (lf 972886383511928902) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 119853881704534) (lf 57729259987013) (lf 57729259987013)) (node (lf 860263) (lf 7231844334202947633172) (lf 860263) (lf 860263)) (lf 3539297)) (node (node (lf 860197) (lf 1035922479409578028) (lf 860197) (lf 860197)) (node (lf 114912724033677) (lf 137999715434518) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 7674611231267590848538) (lf 958563) (lf 958563)) (lf 16643981323))) (node (node (node (lf 145140366835716) (lf 109961632350236) (lf 145140366835716) (lf 145140366835716)) (node (lf 170428463464470) (lf 1035930175990972474) (lf 170428463464470) (lf 170428463464470)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7969885243834116915238) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 123158993305676) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602263833815416992) (lf 1008918473160163404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 8559955859918876213260) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 7969885257028256448574) (lf 3375425) (lf 3375425))) (node (node (lf 15033958561) (lf 94565113954348) (lf 15033958561) (lf 15033958561)) (node (lf 99135754527527676485877828) (lf 9150612001129799385178) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 7010555462912068419604) (lf 128108541542600) (lf 128108541542600)) (lf 3539307)) (node (node (lf 26941055131685) (lf 1008916274136809524) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827019) (lf 1130517866014703642) (lf 1827019) (lf 1827019)) (node (lf 1859795) (lf 882806692772347936) (lf 1859795) (lf 1859795)) (lf 1026915279751708683))) (node (node (node (lf 94568470126724) (lf 11543429164) (lf 94568470126724) (lf 94568470126724)) (node (lf 9224227824150620029082) (lf 1035933474257272896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 891813893100847152) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 868438) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 8781370831999322030092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457353) (lf 8560226107782356140102) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 900814490588217388) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766045380) (lf 138001997799494) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742765) (lf 7969930269934786052116) (lf 7315742765) (lf 7315742765)) (lf 3424633)) (node (node (lf 130304007577765) (lf 136347495596084) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 134702523777060) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956300009) (lf 8191102056431446442020) (lf 141303956300009) (lf 141303956300009)) (lf 102260353220619)))) (node (node (node (node (lf 548875) (lf 112157300195339) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 136347495776308) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1130512369261789222) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 7674737337554715590692) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 112162668904506) (lf 1812111379) (lf 1812111379)) (node (lf 1564858) (lf 8043699260418551283784) (lf 1564858) (lf 1564858)) (node (lf 123710025179345) (lf 999910175803162698) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 882809992917844030) (lf 3211553) (lf 3211553))) (node (node (lf 8117288054694580748428) (lf 8486421093999130017820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878649892996) (lf 1026943867054456916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 8781650055176219508748) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)) (node (node (lf 1368226) (lf 1116987273641639980) (lf 1368226) (lf 1368226)) (node (lf 12249124497688531386380) (lf 1103512759985618956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958118) (lf 130854232637462) (lf 1958118) (lf 1958118)) (lf 3539327))) (node (node (node (lf 565253) (lf 1035951066443415563) (lf 565253) (lf 565253)) (node (lf 483379) (lf 102261695610938) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 1130534359763107882) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 891813892429758502) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801122309) (lf 136352327729216) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115557171377) (lf 1117002666804428872) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 972891881070067792) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793629) (lf 1035913683316555804) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973286983) (lf 123152416637014) (lf 5973286983) (lf 5973286983)) (node (lf 7047258185) (lf 828752501322055700) (lf 7047258185) (lf 7047258185)) (lf 3457381)) (node (node (lf 58827831877675) (lf 918839882200645684) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 138001997414422) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 8560172040397571784730) (lf 679987) (lf 679987)) (lf 85767678558219))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (node (lf 2031801) (lf 900825484362317888) (lf 2031801) (lf 2031801)) (node (lf 1558295504352788506) (lf 1130534360165761072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 7969930279830390702118) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 136353133035596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1117004865827668044) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520101) (lf 7010456379322219577356) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506497) (lf 8191327250706466537534) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 7379562415175108132908) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013063) (lf 1026943867457142880) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076801099) (lf 882806691967041556) (lf 61030076801099) (lf 61030076801099)) (lf 3441009)) (node (node (lf 11068262641749675245580) (lf 981896874993221684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1958111) (lf 1103478676466827296) (lf 1958111) (lf 1958111)) (node (lf 991349) (lf 8560172043696106668064) (lf 991349) (lf 991349)) (lf 109955995041803))) (node (node (node (lf 918828892453707908) (lf 126455380754476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953559227) (lf 1035933474257289280) (lf 12953559227) (lf 12953559227)) (node (lf 6510338139) (lf 1130534361105285182) (lf 6510338139) (lf 6510338139)) (node (lf 3326229) (lf 1044936280431722544) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 126458467762266) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1026932872340865100) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8781650087062056714310) (lf 3375437) (lf 3375437))) (node (node (lf 29140078338083) (lf 8412634126500250615852) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 1103463281961631756) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 747682203089190934) (lf 7315693645) (lf 7315693645)) (lf 3539321)) (node (node (lf 130303739076749) (lf 126450683002932) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1103496268921569316) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 7231916400593078714404) (lf 141303956185305) (lf 141303956185305)) (lf 1116994970222805003)))) (node (node (node (node (lf 9518817198302440800260) (lf 125351037141003) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 4362477613) (lf 9150449853951027707962) (lf 4362477613) (lf 4362477613)) (node (lf 12617996333166656897094) (lf 1130517866820010022) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2007261) (lf 8191327236412815376420) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (node (lf 175926223028256) (lf 9150503904843137646664) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 1130525566220091472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424553) (lf 999903583229689918) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615890572) (lf 1026906483659014172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229558448218178) (lf 125351439925332) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076843046387410583718) (lf 999880487445118996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490139)) (node (node (lf 15436406946) (lf 9150566939844758159404) (lf 15436406946) (lf 15436406946)) (node (lf 121510062301387) (lf 1130496974890811412) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449944113) (lf 972885277557686294) (lf 7449944113) (lf 7449944113)) (lf 12482723851))) (node (node (node (lf 4630683653) (lf 1117018059967332363) (lf 4630683653) (lf 4630683653)) (node (lf 102266595197074) (lf 8265123232001670463546) (lf 102266595197074) (lf 102266595197074)) (node (lf 16644833497) (lf 1103489672657010736) (lf 16644833497) (lf 16644833497)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 123158724870216) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 8486511190180933402696) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 828743704692031500) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 999917876880851032) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293649) (lf 864785690750517292) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436416069) (lf 126450951569494) (lf 5436416069) (lf 5436416069)) (node (lf 8121032777) (lf 8560027921910960783380) (lf 8121032777) (lf 8121032777)) (lf 3408231)) (node (node (lf 90068884532267570048622602) (lf 1008911876090232884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 138004682096662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 8781587012478017601562) (lf 2007267) (lf 2007267)) (lf 1116978477548142603))) (node (node (node (lf 80999653353768227677749252) (lf 10469851164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1414164371814629418) (lf 8043699256020504772672) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 138001998348358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 8560262118987189125158) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 15301640276) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1035940071327055948) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 8191048000041778364428) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205))) (node (node (lf 6644129827) (lf 8412580083304722071596) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035269) (lf 1117015860944126048) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535475786) (lf 1044936278552674324) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359091)) (node (node (lf 11068532859376786243596) (lf 112157300195380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448841) (lf 936836691275677728) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 8560262115688654241824) (lf 2040053) (lf 2040053)) (lf 123151745187851))) (node (node (node (lf 139277) (lf 12885426228) (lf 139277) (lf 139277)) (node (lf 12953559197) (lf 8412697187890150195264) (lf 12953559197) (lf 12953559197)) (node (lf 15101321435) (lf 1130534361507938372) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 1117004865827848268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 8560036924712169029644) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 8560262142076933308496) (lf 3211601) (lf 3211601))) (node (node (lf 29140078338053) (lf 94563772039212) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175328519691862294538) (lf 1130491476795719692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 972867685371379734) (lf 15906676909) (lf 15906676909)) (lf 3391869)) (node (node (lf 8707709976289488486540) (lf 1026940568519524404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 1103509463061299236) (lf 5839151123) (lf 5839151123)) (node (lf 9445854497302812360888) (lf 8781442902787499622436) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981890277923356683)))) (node (node (node (node (lf 1335443) (lf 123151745466379) (lf 1335443) (lf 1335443)) (node (lf 401425) (lf 8265042167208377647162) (lf 401425) (lf 401425)) (node (lf 48934106603593) (lf 1130534359494672422) (lf 48934106603593) (lf 48934106603593)) (node (lf 1810621) (lf 828755801064947750) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421873) (lf 1035937872303784008) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709622460577) (lf 1130534362313244752) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 936856486981271620) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 1026906483659030556) (lf 6375612447) (lf 6375612447)) (node (lf 126457260597442) (lf 136347495776340) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274597) (lf 7231817312605183361044) (lf 7047274597) (lf 7047274597)) (lf 3408225)) (node (node (lf 401447) (lf 9150593961442522431532) (lf 401447) (lf 401447)) (node (lf 112713566560397) (lf 1130512368053829652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479568) (lf 6125039693076896153626) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 704523))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461588500) (lf 8412724206189379584058) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1103496269726875696) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 10470203524) (lf 136352864600136) (lf 10470203524) (lf 10470203524)) (node (lf 9445602264933595545776) (lf 9150611991234194735176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 1071984267011932264) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454621) (lf 94563771777068) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333810761) (lf 8486511200076538052698) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 7969741118750436147220) (lf 128108608659657) (lf 128108608659657)) (lf 3391851)) (node (node (lf 12483657899) (lf 918844280247222324) (lf 12483657899) (lf 12483657899)) (node (lf 1712327) (lf 1130500273828397082) (lf 1712327) (lf 1712327)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635)) (lf 94563637493771))) (node (node (node (lf 95118293049477) (lf 105564659515436) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015911276699) (lf 918839884214009920) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 134704671424600) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8191210146121038413866) (lf 3162383) (lf 3162383))) (node (node (lf 119857237680274) (lf 14630469718) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235342531) (lf 8412697194487219961932) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 6272613637970259607564) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 8560262135479863541828) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 900814489111822380) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211819716) (lf 1117019159479009382) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 7969876226739257507860) (lf 1941613) (lf 1941613)) (lf 3506547)) (node (node (lf 95119232770189) (lf 123151745450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 1103473179177041956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929)) (lf 136347495333899))) (node (node (node (lf 270353) (lf 704564) (lf 270353) (lf 270353)) (node (lf 532543) (lf 8486511185782886891584) (lf 532543) (lf 532543)) (node (lf 53332690018337) (lf 1130517868967493702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 8560181059691454447664) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 15301689444) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840344261) (lf 126450683002964) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643239) (lf 8191120057635816423436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 8781695128555888640080) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 1035922479140995116) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1130496974353940492) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 972868784883023894) (lf 7449960551) (lf 7449960551)) (lf 3506557)) (node (node (lf 3288719399) (lf 1026943867054456884) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1103478676869480486) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 936849888569327652) (lf 2056411) (lf 2056411)) (lf 105560230330379))))) (node (node (node (node (node (lf 155653) (lf 981896874993221643) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 1117018059967332404) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 1130507971215212582) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056413) (lf 7969849213937586257956) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 868404) (lf 5436219409) (lf 5436219409)) (node (lf 12886466746) (lf 1116998268758081600) (lf 12886466746) (lf 12886466746)) (node (lf 1585320401457250336) (lf 1130534361642156102) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 8560262124484747264048) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 8412553052910864777244) (lf 103914386137229) (lf 103914386137229)) (node (lf 918844288368394372) (lf 1035947767908483156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 7674755338759085572108) (lf 128108608413863) (lf 128108608413863)) (lf 3359063)) (node (node (lf 125355869642884) (lf 1026915279752052780) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 1130514566540247052) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 114361557975062) (lf 7449960551) (lf 7449960551)) (lf 3441023))) (node (node (node (lf 106501) (lf 1035947767908483083) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 1008908577555513402) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1130514568553513002) (lf 53332287332425) (lf 53332287332425)) (node (lf 25636356158) (lf 8560081975002093977638) (lf 25636356158) (lf 25636356158))) (node (node (lf 46732801122323) (lf 125357211287616) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691323553) (lf 1026930672914841672) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 666609712141336588) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391797) (lf 999907981276201030) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 1117012562409111638) (lf 4899528773) (lf 4899528773)) (node (lf 8121032807) (lf 7969714097152671875092) (lf 8121032807) (lf 8121032807)) (lf 3375461)) (node (node (lf 860209) (lf 9150620983040286703660) (lf 860209) (lf 860209)) (node (lf 121510062301325) (lf 137999849668630) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 7674638252865355120666) (lf 958547) (lf 958547)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 112160655638556) (lf 106507) (lf 106507)) (node (lf 170427658059798) (lf 9150620990736868098106) (lf 170427658059798) (lf 170427658059798)) (node (lf 1558297154224275530) (lf 1103509463866605616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 8191246172719034187814) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 125358016593996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1026932871938080844) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8191246185913173721150) (lf 3408193) (lf 3408193))) (node (node (lf 123158188531868) (lf 1116987273641361452) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455614661) (lf 1035947768177016922) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093896) (lf 7969786154746709934100) (lf 136355080093896) (lf 136355080093896)) (lf 3285391)) (node (node (lf 26941055131661) (lf 109958276907060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958091) (lf 1130525562596212762) (lf 1958091) (lf 1958091)) (node (lf 1859763) (lf 891813892027105312) (lf 1859763) (lf 1859763)) (lf 1035922479140667403))) (node (node (node (lf 112160656171140) (lf 119858310889516) (lf 112160656171140) (lf 112160656171140)) (node (lf 9224227824150619963546) (lf 105560230494272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 936849889374634032) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 16643981398) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1008918473831350348) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 6125057699778824273932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162443) (lf 8560262136579375169606) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 918828887621337132) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 138002668888144) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 8191291198819703324692) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 103915728511117) (lf 119852807929908) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329734856) (lf 1103490771363348516) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905775456473) (lf 8560036937906308562980) (lf 136905775456473) (lf 136905775456473)) (lf 981886979388424203)))) (node (node (node (node (lf 286739) (lf 1117004865827602443) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 864793388808405050) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1103492970520854566) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 7969885242734605287460) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 12482936890) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1130525565817438282) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939732) (lf 918820093004709916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 1035951066443415636) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 738671705165316116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835)) (node (node (lf 15436406946) (lf 8265123224305089069100) (lf 15436406946) (lf 15436406946)) (node (lf 12249124496039062568972) (lf 1130534357749841932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976937) (lf 891817184522125334) (lf 7449976937) (lf 7449976937)) (lf 10469212171))) (node (node (node (lf 1409392645) (lf 123152416636939) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 981886979388653626) (lf 417827) (lf 417827)) (node (lf 136904298930377) (lf 101166881873968) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 909828290939273254) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182836931262867980292) (lf 112163608428616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557171361) (lf 8265123239698251857992) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 999913478834339920) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293663) (lf 9150620974244193681436) (lf 53330676293663) (lf 53330676293663)) (node (lf 7047028807) (lf 1035953265466703958) (lf 7047028807) (lf 7047028807)) (node (lf 860261) (lf 7305649324896429572116) (lf 860261) (lf 860261)) (lf 3506533)) (node (node (lf 58827831894059) (lf 105558753935412) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132676) (lf 138002265882646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666395640378834994) (lf 7674755346455666966554) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 981870486713761803))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 900825485704495168) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 138001461477438) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 8560226090190170095654) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 704596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570650179) (lf 981896874993303628) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 7231817308207136849932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 8560262132181328658494) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 864785692092792876) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 9150612004428334268512) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076801067) (lf 891813891221798932) (lf 61030076801067) (lf 61030076801067)) (lf 3457393)) (node (node (lf 11068532859376786292772) (lf 1008918473160097844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071978771065159878) (lf 1130500274231050272) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958565) (lf 7969885240535582031904) (lf 958565) (lf 958565)) (lf 112155286732811))) (node (node (node (lf 253969) (lf 11543593004) (lf 253969) (lf 253969)) (node (lf 12685107373) (lf 105560230510656) (lf 12685107373) (lf 12685107373)) (node (lf 6510338135) (lf 1130512371275055172) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1071957878195994672) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 14630600794) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 8781695123058330501190) (lf 3457357) (lf 3457357))) (node (node (lf 3557138469) (lf 8486421102795223040044) (lf 3557138469) (lf 3557138469)) (node (lf 12175256454401242972170) (lf 1130484879725854732) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7315693613) (lf 747685501624123414) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 6936768500368374268044) (lf 7114244148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 1130517866685792292) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185273) (lf 7305703376888051138596) (lf 141303956185273) (lf 141303956185273)) (lf 918839882200645643)))) (node (node (node (node (lf 1204357) (lf 126450682986507) (lf 1204357) (lf 1204357)) (node (lf 401453) (lf 900822185693216826) (lf 401453) (lf 401453)) (node (lf 12617996333166656897046) (lf 1130525563401519142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2007229) (lf 8560262117887677497380) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047604256) (lf 109956934828104) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 1103509466014089296) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457321) (lf 1044939579503476798) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 85769021194268) (lf 2214846491) (lf 2214846491)) (node (lf 1468229559387750471) (lf 1117018059967332436) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9076870068535266164902) (lf 6051225691885624573972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539291)) (node (node (lf 3288653861) (lf 8412724198492798189612) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 134702523645972) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449747505) (lf 972891874627551254) (lf 7449747505) (lf 7449747505)) (lf 12885426187))) (node (node (node (lf 10000375941) (lf 126450951569419) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703204) (lf 8486484160886587736122) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16644776136) (lf 1103490772168654896) (lf 16644776136) (lf 16644776136)) (node (lf 3195139) (lf 1044936279760633894) (lf 3195139) (lf 3195139))) (node (node (lf 10470203538) (lf 125357748158536) (lf 10470203538) (lf 10470203538)) (node (lf 141300197695649) (lf 1008916274808094792) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 7010429357724455305228) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 1044953873154637912) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 900814488306352172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745221) (lf 1117019159478976598) (lf 57730333745221) (lf 57730333745221)) (node (lf 991337) (lf 6494001592850987663380) (lf 991337) (lf 991337)) (lf 3424615)) (node (node (lf 90068884532267569981440010) (lf 1026926274868150324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1130493676758532122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6125057710773940551712) (lf 2007219) (lf 2007219)) (lf 94561490010123))) (node (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1414164371814629402) (lf 8265060184905422045248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 138002266783818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 8560289140584953397286) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 15435874388) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 112157300277324) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 8781343810401557757964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 8560181070686570725444) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906181) (lf 1035953265735155812) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535475754) (lf 1071957876316946452) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391859)) (node (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 1130517866417356832) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 8560289137286418513952) (lf 2007269) (lf 2007269)) (lf 125351036878859))) (node (node (node (lf 2214731789) (lf 13422362676) (lf 2214731789) (lf 2214731789)) (node (lf 12684992669) (lf 8486484164185122619456) (lf 12684992669) (lf 12684992669)) (node (lf 15034212570) (lf 1130514570432561222) (lf 15034212570) (lf 15034212570)) (node (lf 3326231) (lf 7969876242132420296752) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 15033253984) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681115941660810297348) (lf 119852807929940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208364209916567371846) (lf 7010528436916257636364) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3244369) (lf 8781623070961850581072) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 981879282807242796) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1130493675819008012) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 792724797103849494) (lf 15906480301) (lf 15906480301)) (lf 3416479)) (node (node (lf 8707709974640019669132) (lf 1035947767908483124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 1103512761596231716) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 855785095276511268) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1008911876090232843)))) (node (node (node (node (lf 1597587) (lf 126450683002891) (lf 1597587) (lf 1597587)) (node (lf 1450156) (lf 8486403096093294919738) (lf 1450156) (lf 1450156)) (node (lf 66526426882133) (lf 1130500274902138922) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445858999802391134396) (lf 828759099599880230) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14161240211) (lf 12885590080) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421857) (lf 109958277005384) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 1103509466550960216) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 972885284000301124) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 85769021210652) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1008926169741606998) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 7969687075554907602964) (lf 7047274597) (lf 7047274597)) (lf 3440993)) (node (node (lf 860199) (lf 8486529189186280128556) (lf 860199) (lf 860199)) (node (lf 130305886871693) (lf 1130514567077117972) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479536) (lf 7231844337501482516506) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 14630469643))) (node (node (node (lf 13221666949) (lf 10469408796) (lf 13221666949) (lf 13221666949)) (node (lf 3422871575) (lf 8486511182484352008250) (lf 3422871575) (lf 3422871575)) (node (lf 52232909905995) (lf 1130517867491098672) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935))) (node (node (lf 5838659603) (lf 13690896460) (lf 5838659603) (lf 5838659603)) (node (lf 9445602264933595545760) (lf 1035937872572366920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 7305793463174249873470) (lf 3506491) (lf 3506491))) (node (node (lf 12886220956) (lf 981879282806980652) (lf 12886220956) (lf 12886220956)) (node (lf 5973352521) (lf 1008926170412744794) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 8191102047635353419796) (lf 136904835915977) (lf 136904835915977)) (lf 3441003)) (node (node (lf 102266125508770) (lf 109956800512052) (lf 102266125508770) (lf 102266125508770)) (node (lf 1827025) (lf 1130507970409906202) (lf 1827025) (lf 1827025)) (node (lf 2023603) (lf 8560036935707285307424) (lf 2023603) (lf 2023603)) (lf 94563771711499))) (node (node (node (lf 112710479093893) (lf 109962706092076) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911211163) (lf 105558888316992) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 138003608961118) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7969903260431649685546) (lf 3211535) (lf 3211535))) (node (node (lf 119859250954395) (lf 15033172054) (lf 119859250954395) (lf 119859250954395)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 7231844329804901122060) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 8560289157077627813956) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 900814489246040108) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 137998105485324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 893035) (lf 8560172037099036901396) (lf 893035) (lf 893035)) (lf 3252619)) (node (node (lf 130303739125925) (lf 125351037141044) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 1130494776941264932) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988130267224) (lf 7305658340891777351716) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 864793387331960843))) (node (node (node (lf 401425) (lf 14630469684) (lf 401425) (lf 401425)) (node (lf 4228341807) (lf 1008911876761583680) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 999907976779907142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 7969903263730184568880) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 136354743648356) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 7114244180) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726957799) (lf 8781415867995595816972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 8560289168072744091736) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 94565114216492) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 1103478675124649996) (lf 44535388921925) (lf 44535388921925)) (node (lf 909419) (lf 891809487940616214) (lf 909419) (lf 909419)) (lf 3539325)) (node (node (lf 4228259887) (lf 1035951066443415604) (lf 4228259887) (lf 4228259887)) (node (lf 119860928987282) (lf 1130500274633703462) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056379) (lf 972878685588357156) (lf 2056379) (lf 2056379)) (lf 1116998268757737483))))) (node (node (node (node (node (lf 548869) (lf 1008918473160097803) (lf 548869) (lf 548869)) (node (lf 4228243495) (lf 126450951569460) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1103489671985922086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056381) (lf 7969876235535350530084) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 16643981364) (lf 1204243) (lf 1204243)) (node (lf 12886466746) (lf 918844280784126024) (lf 12886466746) (lf 12886466746)) (node (lf 1585320401054597152) (lf 936859781019861066) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522845) (lf 8781623053369664536624) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 119853881704532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526567) (lf 8191264172823892541452) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 1368103) (lf 1035922479141011500) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 1130517865075179532) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076833839) (lf 118759604551702) (lf 61030076833839) (lf 61030076833839)) (lf 3473791))) (node (node (node (lf 172037) (lf 119853881704459) (lf 172037) (lf 172037)) (node (lf 434227) (lf 1026922976333430842) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 1130517867088445482) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014103650366) (lf 855785095410728998) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (node (lf 141300197744817) (lf 1035937872303800392) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397715736690848) (lf 5682263784414951669772) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424565) (lf 1044943977549987910) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 1008892085552283676) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 1026943867054456918) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274569) (lf 6125057704176870785044) (lf 7047274569) (lf 7047274569)) (lf 3391845)) (node (node (lf 1333122667527847972) (lf 1116987273641803820) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130306155323533) (lf 138000118136854) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091)) (lf 864776894657298443))) (node (node (node (lf 221195) (lf 10469670940) (lf 221195) (lf 221195)) (node (lf 1573049) (lf 7527172407557188288576) (lf 1573049) (lf 1573049)) (node (lf 1558297154224275482) (lf 1071953476190060592) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 8560181054193896308774) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 126457528238156) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1035940071327039564) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 6051225687487578062860) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440961) (lf 8560181067388035842110) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 9150621008329054142554) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355080077512) (lf 8560081965106489327636) (lf 136355080077512) (lf 136355080077512)) (lf 3375473)) (node (node (lf 24741897609229) (lf 1117002666804314164) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827015) (lf 1130534358689366042) (lf 1827015) (lf 1827015)) (node (lf 1728691) (lf 1044936279357980704) (lf 1728691) (lf 1728691)) (lf 1116987273641295883))) (node (node (node (lf 112161729912964) (lf 123156845821996) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224218816401005428890) (lf 1116998268757901376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1130517868430622782) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 972878686393663536) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 123159932829786) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 9150593979034708475980) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 7231862344203410636812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 8781623065464292442182) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 138003608412254) (lf 50032947060803) (lf 50032947060803)) (node (lf 893005) (lf 8560226080294565445652) (lf 893005) (lf 893005)) (lf 3473785)) (node (node (lf 130304007577741) (lf 123151745466420) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 8781397866791225835556) (lf 136905775456441) (lf 136905775456441)) (lf 1035930175722176523)))) (node (node (node (node (lf 548883) (lf 119852807913483) (lf 548883) (lf 548883)) (node (lf 401455) (lf 8412580091001303466042) (lf 401455) (lf 401455)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 7969930278730879074340) (lf 2105533) (lf 2105533))) (node (node (lf 5570224147) (lf 12482953274) (lf 5570224147) (lf 5570224147)) (node (lf 35738356162593) (lf 8486421118188385828936) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 1130534361910591562) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 936853188446388286) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939724) (lf 85767679016988) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687899719) (lf 123152416637012) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 101165002047508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987)) (node (node (lf 15436406946) (lf 8412697176895033917484) (lf 15436406946) (lf 15436406946)) (node (lf 12249124497688531337228) (lf 1103472078591655956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976913) (lf 972881979022753814) (lf 7449976913) (lf 7449976913)) (lf 11543085067))) (node (node (node (lf 4630618117) (lf 1117015860944044043) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 1026922976333447226) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 134702523875376) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303889002688) (lf 936849888703545382) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10182981059645083369476) (lf 13422461000) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557105825) (lf 981894677043822664) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 1044949475108126800) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777233) (lf 1116978477548781596) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 125351439925334) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032805) (lf 7969732111551181389844) (lf 8121032805) (lf 8121032805)) (lf 3539301)) (node (node (lf 90067113590792198824411146) (lf 105558888153140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 138002668584982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 8781559990880253329434) (lf 2023669) (lf 2023669)) (lf 1035913683047514123))) (node (node (node (lf 42334217707533) (lf 125354795368476) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576050203) (lf 918839882737614912) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 134703329247300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 8781587019075087368230) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 14630469716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 1008918473160179788) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280644) (lf 7453178237092054122508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8781623061066245931070) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 864785692227010604) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906183) (lf 1035951066711900256) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076604459) (lf 936849887495585812) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 11068532859376786292748) (lf 1026932871938015284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 134702523744288) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 8560181050895361425440) (lf 958549) (lf 958549)) (lf 5637570571))) (node (node (node (lf 385041) (lf 136350985551916) (lf 385041) (lf 385041)) (node (lf 12685107357) (lf 1116998268757917760) (lf 12685107357) (lf 12685107357)) (node (lf 6510338079) (lf 1103500669115629636) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 8560145030894435418160) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 136354072559706) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021381) (lf 1035940071595622476) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 7305658327697637818380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 8781623067663315697738) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 918828889097732140) (lf 6778363941) (lf 6778363941)) (node (lf 12175328511995280900106) (lf 693631316280950796) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315497005) (lf 747687700647411734) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 8707709976289488486564) (lf 136347495612468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 1103500666968145956) (lf 5704933395) (lf 5704933395)) (node (lf 136904835801273) (lf 7969786163542802956324) (lf 136904835801273) (lf 136904835801273)) (lf 105558753935371)))) (node (node (node (node (lf 1335429) (lf 7114227723) (lf 1335429) (lf 1335429)) (node (lf 4362477613) (lf 900822185827434554) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 1103509463195516966) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 8560289139485441769508) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 981894675970031688) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 1130531063778312272) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522857) (lf 1071961177267748926) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 981870486714236956) (lf 2214846487) (lf 2214846487)) (node (lf 1468229559387742274) (lf 126450951569492) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870067985174806694) (lf 6125012668180596998164) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 319525) (lf 8486511174787770613804) (lf 319525) (lf 319525)) (node (lf 114912724082829) (lf 138001058529300) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315726417) (lf 1044953867785797654) (lf 7315726417) (lf 7315726417)) (lf 13690830859))) (node (node (node (lf 11074117765) (lf 1117019159478976523) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703188) (lf 981886980462428218) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354476007624) (lf 1130512369932877872) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 1071957877524906022) (lf 3227907) (lf 3227907))) (node (node (lf 10000416900) (lf 126457259802696) (lf 10000416900) (lf 10000416900)) (node (lf 141300197630113) (lf 9150593976835685220424) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459523) (lf 7231790286609372577804) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 1071975470918910040) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652048) (lf 918828887084269612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973286981) (lf 136347495776342) (lf 5973286981) (lf 5973286981)) (node (lf 860233) (lf 828753600833699860) (lf 860233) (lf 860233)) (lf 3457383)) (node (node (lf 102815948431523) (lf 105560230330420) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 1130494776270176282) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 8560027928508030550048) (lf 2056439) (lf 2056439)) (lf 837764092583575563))) (node (node (node (lf 81000834017446539126980612) (lf 11543150636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814563866) (lf 8412634137495366893632) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 134704134553680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 8781650069469870669862) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 868436) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1117004865827684428) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 6051252709085342334988) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 864785693569187884) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 9150621013826612281444) (lf 128107668971721) (lf 128107668971721)) (node (lf 13355938164705535279146) (lf 7453367392674450538516) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3424627)) (node (node (lf 97318390292621) (lf 5772050484) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448785) (lf 1130525562998865952) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 8781695102167609573408) (lf 16712130791) (lf 16712130791)) (lf 126450682724363))) (node (node (node (lf 3288473613) (lf 13690830900) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 981890278997311552) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 936857581996605510) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 7969885249331675054128) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 123151745466452) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208364209916567371814) (lf 7453250294686092181516) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3342673) (lf 8560289163674697580624) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 1008900880974118956) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1103473177566429196) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 101166210138134) (lf 130307430383788) (lf 130307430383788)) (lf 3441021)) (node (node (lf 8707709976289488437388) (lf 119853881704500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 1130534359360454692) (lf 6107586579) (lf 6107586579)) (node (lf 9187586568371679461560) (lf 882806693040783396) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1026926274868150283)))) (node (node (node (node (lf 1597603) (lf 7114244107) (lf 1597603) (lf 1597603)) (node (lf 12886352044) (lf 8043699252721969889338) (lf 12886352044) (lf 12886352044)) (node (lf 53332287348809) (lf 138001058709546) (lf 53332287348809) (lf 53332287348809)) (node (lf 7449862207) (lf 7010555472807673069606) (lf 7449862207) (lf 7449862207))) (node (node (lf 945853788618653843) (lf 12885606464) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691389105) (lf 1117002666804412488) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 1071978764957499486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 1071964475802632260) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 8412697168098940895260) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1026940568519524438) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032807) (lf 6051252713483388846100) (lf 8121032807) (lf 8121032807)) (lf 3490145)) (node (node (lf 401445) (lf 1026915280154820652) (lf 401445) (lf 401445)) (node (lf 121510062301381) (lf 1130517865612050452) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260282928) (lf 7969714100451206758426) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 15033171979))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (node (lf 4228177943) (lf 1008908578226700346) (lf 4228177943) (lf 4228177943)) (node (lf 52232909905947) (lf 1103500667773452336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 7969876236634862157862) (lf 3416479) (lf 3416479))) (node (node (lf 1252047977422446610) (lf 13690912844) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9445602264933595480224) (lf 9150620998433449492552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 7969876249829001691198) (lf 3522875) (lf 3522875))) (node (node (lf 15033704604) (lf 1008900880973856812) (lf 15033704604) (lf 15033704604)) (node (lf 7047094345) (lf 9150593986731289870426) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 8560036929110215540756) (lf 136904835899593) (lf 136904835899593)) (lf 3457387)) (node (node (lf 12483649698) (lf 109956934729780) (lf 12483649698) (lf 12483649698)) (node (lf 1958097) (lf 1130512368456482842) (lf 1958097) (lf 1958097)) (node (lf 2056419) (lf 828759099197227040) (lf 2056419) (lf 2056419)) (lf 981879282806915083))) (node (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816351084699) (lf 981890277923520576) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 134705745166440) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 855785096081817648) (lf 3244303) (lf 3244303))) (node (node (lf 981886983818403986) (lf 15301640278) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235375299) (lf 981896876067078220) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 7453205258689818394636) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 8781695121958818873412) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 8043681230626878980140) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258756) (lf 137999716098084) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742821) (lf 8191246162823429537812) (lf 7315742821) (lf 7315742821)) (lf 3375481)) (node (node (lf 130303739125901) (lf 126450682986548) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 1103478676735262756) (lf 15101206733) (lf 15101206733)) (node (lf 206716307144808) (lf 7674593222366639472676) (lf 206716307144808) (lf 206716307144808)) (lf 918836583665713163))) (node (node (node (lf 663569) (lf 15033172020) (lf 663569) (lf 663569)) (node (lf 516155) (lf 1026926275271098432) (lf 516155) (lf 516155)) (node (lf 53332287299617) (lf 1130525565549002822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 7969930285327948841008) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 15435907174) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 136347495612500) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 8781650096957661364312) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 1116987273641623596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 1130500272888872972) (lf 59928820162635) (lf 59928820162635)) (node (lf 909415) (lf 999895880608120854) (lf 909415) (lf 909415)) (lf 3359103)) (node (node (lf 7449485359) (lf 123152416636980) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 101166210785318) (lf 46734814781461) (lf 46734814781461)) (node (lf 25502318700) (lf 999900283352629284) (lf 25502318700) (lf 25502318700)) (lf 109956800512011))))) (node (node (node (node (node (lf 155659) (lf 1035940071326973963) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 1117019159478976564) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 1103490771497566246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105589) (lf 8560172045895129923620) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (node (lf 1573055) (lf 918844280918343752) (lf 1573055) (lf 1573055)) (node (lf 123710025212113) (lf 1130517869235929162) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 8781695110963702595632) (lf 3178785) (lf 3178785))) (node (node (lf 6936696433977169445004) (lf 900805693153017884) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026932878448541828) (lf 1117012562409111636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 8781559983183671934988) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)) (node (node (lf 843815) (lf 94565114232876) (lf 843815) (lf 843815)) (node (lf 100344827885064449117683724) (lf 1130525561656688652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960495) (lf 127555697704982) (lf 7449960495) (lf 7449960495)) (lf 3506559))) (node (node (node (lf 303109) (lf 1117012562409111563) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 1035930175722389562) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 882806693175001126) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 12885770304) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744801) (lf 109958277021768) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746396616225063072) (lf 5903624713299868942348) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473717) (lf 1071965575314260038) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 1026906484061798428) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1035951066443415638) (lf 5436416071) (lf 5436416071)) (node (lf 8121032805) (lf 6493992585651732906004) (lf 8121032805) (lf 8121032805)) (lf 3424613)) (node (node (lf 1400875) (lf 900825483422728244) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 138001460477974) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7674701303260138422298) (lf 811059) (lf 811059)) (lf 918820090991050763))) (node (node (node (lf 352267) (lf 10469687324) (lf 352267) (lf 352267)) (node (lf 16644571321) (lf 900825484228100160) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224209946) (lf 1103512762401538096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 7969903258232626429990) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 13691076684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 112157300260940) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 6125012663782550487052) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473729) (lf 7969930293024530235454) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 837764095804915756) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 1117012562409242714) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564976683) (lf 855785094202769428) (lf 59930564976683) (lf 59930564976683)) (lf 3408241)) (node (node (lf 59926672416805) (lf 112155823800372) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958087) (lf 1130496975696117792) (lf 1958087) (lf 1958087)) (node (lf 9224480056518695862450) (lf 7305793446681575456800) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105557411659787))) (node (node (node (lf 112161730035853) (lf 125355869110316) (lf 112161730035853) (lf 112161730035853)) (node (lf 9224227823600260169882) (lf 981890277923536960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 999900284157935664) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 125358956118106) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 8560027917512914272268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 8560289158177139441734) (lf 3342667) (lf 3342667))) (node (node (lf 3557072931) (lf 8265060173910305767468) (lf 3557072931) (lf 3557072931)) (node (lf 58829979623499) (lf 138004682154094) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 8191327227616722354196) (lf 892973) (lf 892973)) (lf 3506553)) (node (node (lf 103915460010125) (lf 125351037157428) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1130514568150859812) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 828759099465662500) (lf 136905775325369) (lf 136905775325369)) (lf 102261695397899)))) (node (node (node (node (lf 548899) (lf 123151745449995) (lf 548899) (lf 548899)) (node (lf 4362477615) (lf 8486367067296275890234) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 1103496269055787046) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 8560226089090658467876) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 918844282260521032) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490593) (lf 999913474338046032) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326241) (lf 972881985465417790) (lf 3326241) (lf 3326241))) (node (node (lf 8117414155484147122316) (lf 981870486714220572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468220762355195970) (lf 1117015860944044116) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8781695141208057757862) (lf 972858889278242836) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473755)) (node (node (lf 1884327) (lf 981879283881033772) (lf 1884327) (lf 1884327)) (node (lf 114912724082885) (lf 1103473178103300116) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 999903577189629974) (lf 7449944145) (lf 7449944145)) (lf 425995))) (node (node (node (lf 2483200005) (lf 125351439925259) (lf 2483200005) (lf 2483200005)) (node (lf 12550824083) (lf 1035930175722405946) (lf 12550824083) (lf 12550824083)) (node (lf 15034163400) (lf 1130507971886301232) (lf 15034163400) (lf 15034163400)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 85771907383428) (lf 13422477384) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288670369) (lf 9150566955237920948296) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 1071971072872398928) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 837764092583641132) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 1117018059967332438) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 8191093040436098662420) (lf 7047258185) (lf 7047258185)) (lf 3359079)) (node (node (lf 90068884478223274941366282) (lf 981890277923356724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 138003608223766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 8560226083593100328986) (lf 2056437) (lf 2056437)) (lf 85769020735499))) (node (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439015923739) (lf 918839882871832640) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 134703463465030) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8191327237512327004198) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 15033172052) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1026932871938097228) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 7969687071156861091852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))) (node (node (lf 3422904355) (lf 8043645201829859950636) (lf 3422904355) (lf 3422904355)) (node (lf 119311039013061) (lf 9150621011627589025888) (lf 119311039013061) (lf 119311039013061)) (node (lf 58830516477995) (lf 999900282278887444) (lf 58830516477995) (lf 58830516477995)) (lf 3506545)) (node (node (lf 11068532857727317475340) (lf 1035940071326974004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 1130507970812559392) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 8560226086891635212320) (lf 958517) (lf 958517)) (lf 119852807651339))) (node (node (node (lf 1215997190170869770) (lf 12482723892) (lf 1215997190170869770) (lf 1215997190170869770)) (node (lf 12953559213) (lf 8265123235300205346880) (lf 12953559213) (lf 12953559213)) (node (lf 6376087639) (lf 1103512763743715396) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 125359358771296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926090784102505085681668) (lf 9150621000632472748108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 8191102043237306908684) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8191327260602071187536) (lf 3178833) (lf 3178833))) (node (node (lf 6778429477) (lf 9150503889449974857772) (lf 6778429477) (lf 6778429477)) (node (lf 12175328519691929477130) (lf 1130488178260787212) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15906676941) (lf 792723697592205334) (lf 15906676941) (lf 15906676941)) (lf 3375485)) (node (node (lf 8707655931444491223180) (lf 1008926169741606964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360920) (lf 8560081973902582349860) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 105558888153099)))) (node (node (node (node (lf 1597573) (lf 136347495596043) (lf 1597573) (lf 1597573)) (node (lf 532529) (lf 8043681238323460374586) (lf 532529) (lf 532529)) (node (lf 53332287348821) (lf 1103512761730449446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941693) (lf 8781695104366632828964) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 12483117114) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 1008916274136907848) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 1071971068376105040) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 891820490707484740) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1008892084881113116) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 1117019159478976596) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 6493947549655459119124) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 7046750245) (lf 1008900881645305900) (lf 7046750245) (lf 7046750245)) (node (lf 121509793849541) (lf 1130507970007253012) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047094321) (lf 6051252716781923729434) (lf 7047094321) (lf 7047094321)) (lf 688139))) (node (node (node (lf 13221601413) (lf 136347495776267) (lf 13221601413) (lf 13221601413)) (node (lf 11363716796102272647188) (lf 9150566947541339553850) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007624) (lf 1130514568956166192) (lf 136354476007624) (lf 136354476007624)) (node (lf 3252619) (lf 8560145025396877279270) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 13422641224) (lf 85771907383428) (lf 85771907383428)) (node (lf 7121298999747529801888) (lf 8486529204579442917448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181459491) (lf 7305577262904345001996) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 1071978769453793374) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225552) (lf 94563637559340) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7047028805) (lf 8412724223781565628506) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 7305658332095684329492) (lf 136904835916005) (lf 136904835916005)) (lf 3359083)) (node (node (lf 11544125602) (lf 1116998268757737524) (lf 11544125602) (lf 11544125602)) (node (lf 1712331) (lf 1130496975293464602) (lf 1712331) (lf 1712331)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651)) (lf 864785690750451723))) (node (node (node (lf 81000834017453136398098442) (lf 102266124582956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1414162721943142426) (lf 8486421113790339317824) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 138002669437008) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 8781695105466144456742) (lf 3326221) (lf 3326221))) (node (node (lf 102265051635858) (lf 16643981396) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 6125039685380314759180) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769540) (lf 1117018059967381604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13355929156955920744490) (lf 7674728321559367811092) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473779)) (node (node (lf 130304007577771) (lf 119852807913524) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 1130534359092019232) (lf 6510223433) (lf 6510223433)) (node (lf 16645021926) (lf 6494001601647080685604) (lf 16645021926) (lf 16645021926)) (lf 7113965579))) (node (node (node (lf 5435957261) (lf 688180) (lf 5435957261) (lf 5435957261)) (node (lf 4362592315) (lf 9150566950839874437184) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1103496271203270726) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 8191246178216592326704) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 125351037157460) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208337187768711561254) (lf 7674611223571009454092) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3375445) (lf 8781650092559614853200) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 1026915279752036396) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 1130494775330652172) (lf 119860459299010) (lf 119860459299010)) (node (lf 1957999) (lf 891803990382395414) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 3288719403) (lf 1117012562409111604) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 9445854496202495295672) (lf 891813892295540772) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1035933474257109003)))) (node (node (node (node (lf 106663500726404) (lf 1008926169741606923) (lf 106663500726404) (lf 106663500726404)) (node (lf 1573041) (lf 8486421110491804434490) (lf 1573041) (lf 1573041)) (node (lf 66526963769431) (lf 1130507971483648042) (lf 66526963769431) (lf 66526963769431)) (node (lf 25636487262) (lf 7305703377987562766374) (lf 25636487262) (lf 25636487262))) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 981894675970048072) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 1130534363252768862) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 936857586492899398) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 981870487788011548) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1035947767908483158) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 6125039689778361270292) (lf 7047274569) (lf 7047274569)) (lf 3514795)) (node (node (lf 7046832165) (lf 9150611975841031946284) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323589) (lf 1130534358286712852) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657384043480219696) (lf 828753601236353050) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 868363))) (node (node (node (lf 598033) (lf 105563585773596) (lf 598033) (lf 598033)) (node (lf 170428463464486) (lf 1026922976736215098) (lf 170428463464486) (lf 170428463464486)) (node (lf 52232909840411) (lf 1103503966308384816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7674737338654227218470) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 119860458373196) (lf 1269787) (lf 1269787)) (node (lf 9445602264933327044768) (lf 1117002666804592712) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 8560172060188781084734) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531868) (lf 1035922479140732972) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047159881) (lf 1026940568922259546) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093924) (lf 6494019607249497178132) (lf 136355080093924) (lf 136355080093924)) (lf 3506539)) (node (node (lf 1417261) (lf 981894675969933364) (lf 1417261) (lf 1417261)) (node (lf 1663175) (lf 1130514567479771162) (lf 1663175) (lf 1663175)) (node (lf 2056371) (lf 855785095008075808) (lf 2056371) (lf 2056371)) (lf 1008900880973791243))) (node (node (node (lf 112711552966797) (lf 11543412780) (lf 112711552966797) (lf 112711552966797)) (node (lf 9224227824150620029098) (lf 1008911876090396736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 138004682702958) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 882806693846089776) (lf 3260687) (lf 3260687))) (node (node (lf 119859250946194) (lf 15435874390) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 7969714092754625363980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408201) (lf 7969930297422576746566) (lf 3408201) (lf 3408201))) (node (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045382) (lf 138001460928574) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742797) (lf 7674755343157132083220) (lf 7315742797) (lf 7315742797)) (lf 3408249)) (node (node (lf 97318390243469) (lf 7114227764) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 1130500274499485732) (lf 15101206729) (lf 15101206729)) (node (lf 206716307144792) (lf 7969741127546529169444) (lf 206716307144792) (lf 206716307144792)) (lf 102260219002891))) (node (node (node (lf 3288604689) (lf 15301640244) (lf 3288604689) (lf 3288604689)) (node (lf 4228341807) (lf 1035933474525855808) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 1103509465343000646) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 8781587024572645507120) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 16643981418) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 1008926169741606996) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 7453340366678639755276) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 8781695132953935151192) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 981879282807259180) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 1130507969470382092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 104465953177622) (lf 7449927727) (lf 7449927727)) (lf 3383707)) (node (node (lf 3154468903) (lf 1117015860944044084) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 134702523793446) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105595) (lf 1044936279626416164) (lf 2105595) (lf 2105595)) (lf 1026930672914726923))))))
set_option maxRecDepth 524288 in
private def p29435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x934006800f019a0da40d950398c3a310281bc61d184d40d632c806ea0670edc6315031a04207ec60f502fa05e081c1048c02a05f30641028c6897df05540ca8bee8c630654318470b8e162ed2816c1bb032a2eca815c19516e540a62a68a348ea71dcc3a985aaa04f052c12681bf035940961678302a04730a40dd8bf49fbf180c2ff804700922f1c6118fdf076e103c2518c2508f62062810c20103ee30ba80fc54d191540761048c2897bf13a40c547158516087a34cc7150d3118c62fd8bdf0c62306a80dd01b178906ee0aa81baa0370934614501982aa07c280bc6bf0db940562fd81d50371404e7e0806ea02300d40ec900f82aa05e27cfc24d00de3e7c063500d9836093461741bb8bf6074c0dd500b80e2014402090098c92194a803c24d035940161f784670889400e02381ac8bbb17242ee500184ee0a3a7ffc7810d6b1dcc35a4ffd9f621a2a32bc6bf0cad3fee01c80b49ff311a431e4fc983be3f227fbc88310a3235405388509feb11d42394ff3975e18745d84ff183be086a7f6c5dd1fb317f43af87730ee11a4e353874d0d253e2e19386b780de3e2c02041978d6e09f40cb46b78bf6225a0cbc5fb112e3fb42fd8229032e059435b828316be3f644da46b78d6e3e4c62546b78bf60a2435b4fef8a6e1432385c19917711ade0cb8bbb0e1630bc15785f90bf6037c06d86050c06006400980930d6e05e2385c6050bf217fc30085fb04160af406f8fa30032004c0bc81bd03e11ade0ef81108d671e042d7c7730e15065e11481971fe2173c12986b30d6e1af43bf87630d9a1a843588789046608fc0b781870b5e3fbc31145af8c4616bc2de86011fea3fcc2fc8b4308de2cc27fac5f9167e11bc5964ff38a6e13827f8cff10c463fcc3c04ff18bf227d423789ea832f17240cb8ff10bba1d7c7f9c7730d6a3f927f8c5af0b7a180428b852d09c228020cbc5c90452065a7f6c2291fd93fbe2fc8b4708de2cd27f6c2530d661dfc3608217051d3dbe7b786b28ec31d8c3b046618cc201ba7f5c7070e3e1e1a37cc7730df13fa62e7822704693f9e2358622972f089c11940dd8bf217ec011802516fe2e5c04980f701b93f96114827d04a51df63bf877d0c453f8e5db854d177d2f6e0ce8bda9fc32f1c08a8ba49fbf308c1df8c209fbb1a2c324c75b0c913f6e2a68c0c9fb308cc7b282529faf1dfc3594fd58b9e08cc7b985dc9fa730342788c729fa31db43284f238b5617f479187509f9f17247e6c6430c453f2e78787229f1f16ac7c787229f9300d40304fc78eda1a5a7e2c13905813f0e03780531f8319643b5864e9f7f17ec2bd8a408c771b74037863b0cc53ef632e806e9f7701bc188865d1f731d6c36c4fb78592103c18a4fb5803206f25e5cfa317953ece61b83bf18693ec63ad866e9f5f19bc3ad865c9f5b164c5e04fab808a011c5db466b8ed619aa7c5cf8b0c8919e63a186789f5317ec7d3c15b03793e962fd829d05053e8e0798f949f431db433b46d583ea18c60aa81bc872b0de41df8399072a320c6388c99058a0c7431883c1193d18de3b586d48c63047c03786590cba18c431b86ef0db20f64233830e9f3f19dc3b6865a9f3b196c0374f9b8bf60a8c1424f998d0e04d27cbc07f026601bc7c586869f2b17ec2fc80da9f2717ec1444f918cd61dac3224f8f8efe1d427c6c5fb03711ce63c081838ee61ce20bdc17b002a060a7c5c76b0cb13e2664183bf19193e1e7c18c1898bf17ec1418c5f053a31240cc819d18322fd47c2c15303113e0e0cc8c488e97166c320c6410e953e0623284a29eff18847becf110bb53dee16783189ef3005c00e81789eef1884321c77d0c861dbe3b785fc9eeb0f341d5463d88520f5c2988f52832f094c35986b50c8618f4350875d0d5e08cc2ee8197047d3d967b286b282bf05740af85c69ee71d7c351c7730d4518fe3b0863f0d8a0a3a7b8c30d08213da62fe84831ed21dc238dc4810b9a0f9c38d86fb080505f60aa803502f93dbe32186c105213db636086ad8efe1ab27b5c47f0df23da63b987188d4b1a94148863f0d893d9e3be8f658efe1a827b1c2351abb17f46ae86a48eab1d542d546fb8ec61bea7b0c6f70e131dfc3844f5f8272129a381c4110dee1dfc3814f5d8bf60984131822d036d3d6e3b186a49e5716f42d88f2a9eb309c430d4f578c3e16647aac77d0efe1d127a9c5db08fe1d843b1871a9ea309e411f4f4f8b9a10641f384009e9b004c00d830282af055c0aa8f469e973d1c0aa81b68bef189c2fb4f49815e00640bf42658bf609ac1324f478bf609927a2c26f0c353d0e0028003064a103418780bd0db63d063a186709e7f158c79ec5cb09aa3cee2fe87271abb1d8c3ba415982ae05642e34d119ace34442068d5c9e7317542fa4f37803602da79ac42b0bed3cce2e885f69e630abc10f449b8936125430d4f2f8bfa0a3c3b887730d853cb623182730c353cae1388f2988c6186a793c3670abe110c792c5fd0e123c8e3bf876e9e43157c1b385549e3f17242ee84cf0ebe1c963b987249e3b15b40e58f1b8bfa1a743a687769e33117c30d4f1786ce112278ac0970136042a789c5dd0c423c463ae8f0f8efe1df22efc5c90bbd3c362b382150b3d06460ad81909e17119c1f784429e1315941c24f07842a159c0e545db8b92176a782c3d107ae2b92781c30d0681) (ReplayFast.packedGroup 6 0xf2463483c116f203045bb465180d2019c1e48c690782308c60680c1840e03020a8c02306fe014c328876d0de22f6a034c06702a201f4034904987760f1463c406980ce0f040344c8d877630ea5eac3bb17072e1480a8c2496bb30a480a8b8a80d3054403e807100f6019c1dd8ff5190e30ec5c282c9202a3094034876d0dae00fc2be831080d319dc34b86e500d1054603383c102a12d6e19883d882a32f54100811d00ce0114037865b0eda19dc34b86e502a22d6c034906296b7054403381b3878a0f24641415197aa0804022811d00de196c3b686770d2e1b9464680690cba1d6c36c824d00ce0eec6438327170606b40df821b186d01a61268201023a0114220903b0a9a0db40d981b106f215b4005814902a2053c0df80c701c2013c7918b5b16ba00d40344fd39fa63efa646c06720e632345ea8201008a0474037865d0eb61b6432d876d0d2e19643b586ef049a019c7fa907517b613a41bc836706fe41240d881bf079201945c5507380ce41cc646c3c9191941ce5ea8201008a0474037865b0eda1a5c32c876b0dde09340338ff517b60d9c0d9814b079230627fac3bb079232625edc5f9064e3fd41ec4bd580ce0f045ea8209023a019c022806f0cba1d6c36c8bdb1f52308c5f39022a0d341ec6124be79f520eec612904b20e92f6e5ea8209023a019c83080c117b62f9a831c3c518e52f9e0338be720ab0f146044be7878a41525edc209023a2f7c1b2c04506ca2fec5b9c5fb037a05545ed436580de19743ad86d909e241d41dd90688183011403780670bf606ec80a81b9037a06fc0a280c1078a31cc32d876d0c6619643b5864f008a2f945c0802706c90306022806f0cb61db431986590ed6193c5b98027032a30345bb82c901812dce32d876d0c6619643b5864f008a2f9c5b982c9004603060608050a0c30824022811d00de19743ad86d918462fdc7c19023878a30827c1c4f120ea0eec6124bd580ce0f246148fa918323e0c5b2cc291f5230640ca9022872b07ec1028bfa80cf019c1ca8b6517aa41cc62dd061008a04741268c5aa0c301f48314c5b877e327c63e820300de19743ad86d91882196c3b68697076e324462d902ba09641c262dc203001e15ec0d94c41982608f45d74bd5872a2fbc6134b65872a2d9403c807b17aa31047988c5a96cb0e54645907300ce0e5464f8045023a0824037865b0eda19dc34b86e520563ea45b28c26a057019c1ca8c9f008a0474104806f0cb61db434b8c132056309c2a6824d029606ca815c3951826019c64f8045023a0824037902b03323102819c5491e4540ae32d876d0c6619643b5864f072a01142fd9015037206f45c381bf028a008c1b2d07900a20d94060c0c100210e560339077072a4184815807d1f2640ca815c39500ce41dc8308c6920563e4c6178593206541fe2bc82c3864e17e483883130586119c8278376a057019c022811f072a41fc634820300de19743ad86d90cb21dac3779077076e42041df85fb205631466308285053a3142840c5fb0512319283fc06720ee0e54830c11f008a187483f807d20c141fe100806f0cb219743b5875b0dde1b641df8c8320c240ae19385f908de11a418783d905860de41bb43958bf60e548158fa90512307a83ecc0320bb0664617502ba0fa019c1ca8c6920ee17ec82e902b205e07f4103828517f60a74600502b8bf217ec0de801d06ee0de40aa81b9037e16d41df85bd0a2a047c022806f0cb21dac32790792056017c2bd857d1f7e030c4944c6998be31a283ec39520af3e4c60f4395a0ee019c82e83951f52415a83dc5931835417603d807100fa41741db8c3b202a2e121cac06704ea40bc83b811f008a01bc32c876b0c9e18741ca507980460152815d02b16ed0e5602285f90bf630a40dc81bd037e00740aa837717ea0de41ca802700aa2e2a83bc43f00ce17ec83b906e986f164c61b50778c3a3232033c3c3077a019a83ac2c920e30c9c188406780ce322c648907120e73e4c633507180ce0f1c63e8327059201f4022811d17de309c100806f0cba1d6c36c831120db13a42c44bef8bf62fba5bec07b00e22df2835cc1120d3066461d5055833230d25efcc3703323032033c067087e17ec1e1906e80cf0ef41e19069040210fc08f906b008a4154643808b00fa01bc32c865b0cba1dac3b6875b0dde19dc34b86d9018e321c03e83c718e60c9c5c1806703592e0e0a2800f02960c445ef8c0c80cf03843018601037e2e0c0308067006e0eaa5c1cc871706013c23483d8a0d741ac2fd906d0512319a835c3c320d610fc2fd906f8512318a836c5fb049a309c5f7cfa9037a2fbc609506b849a41a621f83c320cf17ec6118fa9037a30340aa9065832a2f9a831c3b7192141861db8c98a0bf40fc646503398ce319421f9032a0bb309c612843f076e308a82dc005008141667d28c1ca03f187480f5053a0a6307a82bc61d1851198e331806ea07f18746454b65849a153421f8441207606c40d9836d16ca40fa82acbaf087e2eaa7f9d01d183e080c6344fab9f564154066808b1fe5415680d824d206d414e81b8c28a0a3009c020504f86f20f62826c06f0cba1d6c36c8323058a0c44825c4e9031d412600a818aa08f065c7f18bc4a08b2e0c5c5843f208715341b8501d84024072820c6490de540fe0a8814f207b15b4791503b8402)) (q (ReplayFast.packedGroup 6 0xefc1269029191528c60338045193e309c62d837d191506ae2fd828903550df61649042859b2cec165c46b1641093e2fc85fb146211ac51541ab96ca06ac08e827f078a31820d5cb65001e3ea40d58ff300ce01142fc85fb00de196c3b686e5178e2d7c60f8c6118d20efc631854d170e28d41b782cb059a093c1be8f22978f003c7d481ab1fe601140378b6500ce17e42fd8f830c3a2f1c1268bcf8af628d25e3d023184d2d965b2811d02362e9a5b2c00f1f5206ac7f98067008a01bc5b2865b0eda1b945e38c6718d20f0463182c9170d2f1e0078fa903563fcc022806f0cba1d6c36c865b0eda19dc5b2806717420934066800d20552e867d48c27078219743ad86d91f522f9c6114b65864e06ac033804500de19743ad86d90a9e31a42fc8ba7081e2c842c183128a9f0114037865b0eda19dc00780670a9e093482680cb019a187463880e1010a02245cf803b0161153e30e8b648357003c7d48067008a17e42fd83c907860f1c13f81ab18c22d846108c730a8f0934100808f946a01bc2a3854f0cb61db433b808f019909fe08e811f18cd06ae022827f00de06ac5d0820118952e860078fa90356307213fc3c300d106ae1e183c9001e3ea402281ab00d201bc7988bcf04022f1a0d5c3cd001e3ea403380450c0617fc09384a300d201bc0d5847b18ce080461341ab8bf217ec5188b3b035609fc60f4069a0da19743ad86d90cb61db433b907520e201a4631400f9f26003a048c3bb18cd003e007809118ca300c03385f90b7a16d41dc83bd186e3182048c091001e019c2fc85bd0b6a0eec1e283c91fea41245f78c108123003c5d0902f0122314c1dc8b679922187464c40918b7a16d418585151f5e019c2fc85fb012213c413e8a3281230474022806f0cb61db433b80670bf217ec5b38c9916ca0edc82f824d146a03342a3854f011f02440478f2297430474007804507860ef41e38c871922304463c820500de19743ad86d9018341b47db8bac801f0304601800f00ce01141e283c9078231846348c6309e20b2483a8b8717031b5c5bfc76d0dc9030608e800f00ce01141e283c9078240bc03786590cb61dac3b686ef0dca03046048c0d18320b245d08bda8183011408e806f0cb61db437286970cee16d41e485bd078a14541e08067018231cc6288be506d50306022811d00de196c3b6867700ce17e42fd80c1049a0334519808b09e22ec2060c045023a01bc32e875b0db22d9483084f1037641d4832400f8182019c0228b8118ce2d7c630811f077e0f1c631902f18d201bc32c865b0ed61db432786770d2e1b945c38005001a003c16582cd019a2dfc60f824f0a9a06bc81e836e96ff17ec80a81b916fe06fc1bf8054970f410c1b58c1f06fe40545bf4b818182019c022811d170240bc037865b0eda1b9462983bf1f063efc5c39043207d2e1e30e8c8b184e0dac80a837f170d3efe06080671702011408e902f00de196c3b68677001a09f40664f838cb61db434b8677023a01147c48b6520763e0a7d7cc131f4b187460c4f838cb61db43728677023a019c0228f8916ca0dac126837906f60dfc0658c7117160384635c03700c5314e63e861d19052e0608e80450bf60f0c1e38c731812081403786590cb61dac3b6864f0cee1a5c3728c5106d6001481d8c21202a06e45c081bf00a93146102804506f20dec1bf8c6b1702405401b8c21204e01925f2c11d008a40ec610819503762f925d0d04306fe2dde5fb901516ed030618580670bf216f42da80c118ce300c08f8ba1186f31a45f7c51509e22e8e2bd8b429743019c02283c318c60b245d0906d20e92e8636b86d90eda1d6c372865d06d601bc1bf81ff0dbb2dfc80a8c1e8183011408e80c1205e01bc36e8045023a01bc32d876d0cee019c05f8fab17de06ec2078ba1032a2e8a36ec65d0eb61b6432c876b0c8a195e193905b061d030608e80450cae030403782051826103c5d146578786047419380450bf630dc0378201040a419c5fb82c9202a06e41878b77037e1b741bf865720f130de32d865d0eda1d6c33b86d900d20c3a060c3c30cb619743b6875b0cee1b64034906d20e101a608e8067008a003416480cd049a419a033c06700d2030403c807b00fa29046468f9b07762f4a5b8c06f1f5e02f2520c3bb18c9287e2fd811305122f3a328c3bb1f363192060c06900ce0f141e48c69018241243288593186919462fd806900ce0f1462880c180d2019c1dd80c121010d960cc8c10818301a403383c918d203040d8cf930b2630ba062c65d0eb61b643289074818301a403383c10182318c7d28c52818303140348067079231a40608203008a17ec2a681b10afa29020d8c4e920ea1b5c10d876d037e1a5c0d840c580ce0f0403485fb20de01140348067079231a40608203018a01bc32e875b0db215f483a40c180d203047d490568183019c1e483bb018201a463483c1078a16f42da851520d20d940628fbf0ca313c42c98bfa86cb05441b28c3682a307f41038bfa818301a40608fa920b2307a060c06900ce0f2463483c1078a0eec02285bd0b6a14540a88fd30ca2030480a8c1f17ee3e6c1038f831fc218ea060c06916fe03047cd811316e11946301860100960dfc1d885fb1442160c50f415180d2019c02285fb018a030c32881510182405460f8285053a3072060c06900ce) (ReplayFast.packedGroup 6 0x407403e82c3008e070a161cbf7047a2e9213fc00b032e2f141618fa904fd0b0e0058bc5032e2ed4161827f9fc60f0413f42c3801640b213fc61d1785070e03786590cba1dac3ad86ef0db20b0a048c3bd01820244632800b174e2eec06e83c307920f1c6318c6718c20b240e1409181220ef42fc85fb0ce209fc2a78631175919c61e38ba90cee08f4604427f87920f0c04885f90bf609fc6458bab0c63103c13e8a2a84ff09fc7d483c900d20ef406085f90bf618c406f8019010a062c2749075001e1b6c1008743184e2e9433883648c6309fc7d4800b079201a41de80c1176e0804033427f878605441e480690bf217ec13f80df003206f41be8201040a2fda1bec3bd0182019a13fc00b079201a41de80c1176a08140334091877a03040488c6500162e9c5dd80dd032e0f0c1e483c718c6319c13f8c6081230ef404880c1801601e4038807d17a62e147d18bc08123002c1e48069078e0f0c0488201008e0ef42fc85fb00de19743ad866f018219dc3188bc10a9e037c1be8bac8cef002c2fc85fb177a196e06f865180320622318c00b0bf217ec0338bbf1916037c5d5837d810a0d9620780bc818302440238201079201a4037865b0eda18cc1e383c3077a0df41b280c1190d0df6023800b032e17e42fd8bbd181231cc06f814b06d202140498011004a2e621b2c3c900d20f0c0338151981a08f45d54091877a05440488fa9184a002c5db8ba50bf217ec06f8093172200940cb83c307920f1c8338c27019609fe1b481c3864e103c0d8c041061e06b631b86448357002c2fc85fb1776023c60f409182a20f0c1e483c70122032c8338069040a03020a8c07100fa2e0a060c04900de19743ad86d900ce03042a740cb801617e42fd8bbd011e3082048c00b0bf217ec5da8bf7011f3ed406f4069824204945d74067a0da003e024863b20e9002e7c980670016023c007809118d201f403d807100d20edc631854d0bf223aa048c067001601ec038807d001e01a41db808f0bf217ec1268a350776407c033800b00f601c403e800f00d20eec64f800b00ce17e42fd803f142e0f7c127408f801601ec03e800f011e3234328408f801601c403e800f16ba2f5436e808f1f5240da047c00b00e22ddc03e8bd5001e2d74033800b00f601c403e800f00d216f42da83b90a2a314c27885f9174501a62fc85fb1876319464c8b83049a187451a8c910a9a0f04643400f877a002c03e807100f630ec6328b83049a019c2fc85fb111d002e7c9806900ce02447d4837d0362054403481ab008a023c00780911f5240c4037865b0eda1b940338b630362054403481ab008a023c00780911f5240c4037865b0eda1b9434b867700ce093406680cb001a002c04480e1035a06fc0e181c104fe01141dd83b71462411430e8061173e00e45fa427f8bf617e451a857b193106c60488fa900d2309460f815103560114047800f206201bc32d876d0cee019c05f83bb1f55054603481ab008a023c00780911f5240c4037865b0eda1a5c33b815103620ef463241b180d2019c022824d019a032c005808901c206b40df81c303820ef45ce8b8517d600e403041519f520ef461240c59fb63062048c08f012203140a881b11832415413f40c582a2023c1858365018a16d42de8515001e019c2fc85fb146a28cc2c18f8686cb023c0d88b7317ed09fe30e8c128363066404741ab823a290413f4151877a023c0348364811f3e4c007808f001e01a41de8c3a80d33e4c0a8859300d218c47d48ff3008a05440d8811d00de196c3b686970cee02fc0d5463182a201a450f41ab9852406c0d54151801e01a4047c06702a2003c7d48bfb034e18c2034c5fb051201a40078067008a17e42fd8b5f170e3ea481883c907860f1c13f8b6118e631840478c20970f01a45af83c716cb06646044b5f801e0f1c61a4a1f8b262d7a328cc2f0a8f40e462440c5849a02460cc8c0280d3003c03380c51f5201a47c98151012204740d8409180ce003c0628fa900d23e4c0a88ff3008a01bc32d876d0cee1a5c04881ab049a06c62c98c688357019c02280cd0016084c0d641518bf217ec8068bcf1891024660d8593185101a62fd83c90a8e17ec14483c3001e011404883c3018a3ea40078045183e306c0fd8068818b003c0d580c5023a06c463440c58bf60a2400781ab02a219440d3804500de0c2c2da85bd0a2a019c50f8b650332304c6018c19078209340628fd296cb0c2c2da85bd0a2a17e42fd8bfb201a31242788a32943f003c50f81991f4a300a50fcc2f0c3a31220a8d02f02a2317a328c00f0356287c3284b5f8332306250fc5931f0d19463188bfa835717ec1e481ab0a8f0a2413f41ab8bf60a241e1800f20fa003c022839500d10246810806980d201ba007c1ab001e047450f8f9b0ca209fa007c5fb051202440d5800f1f52019c1bed04906fa151c5b2861d16bd2d9663283b918c1151e1be8c990772320a1bec3bd078e31e2048c5fb051206ac0078fa9008a151c2a78ff300de0df40488c6486fb196c3b686e50356153c0078fa900ce01145d08a3107760f047fa837d190d153e1e483bd1921151e0d5800f1f52019c02285471fe601bc32d876d0dca153c60f8b6398ca31a41db837d18c5151e02285f90bf60f0c1de8c8718ca2d8c2a38c24811f09340474b5f8bf217ec63e8c27193e))) (q (q (ReplayFast.packedGroup 6 0x6b4020460b8c1639d419a8e6e8c170c8c1948e72894b15cc1d9449f894a182c24f405580ee00b41c1805496bf035c06d809b08a12d7601980b496b718742ce4a41853a0a1a260c4c10b8d0b6616c82d70b8d28ce02382011f3d28c624c83e29457040410f82ad856a0ab430d473d83ca1cf250fc4db0a890aa6154861a942f008c19883830eff01043bdd00900a51de61018fbc8eef0a8c10f4775858a0c3a3b9c01901691dc611382508edb00740bf476b84661a8c361828e8ec711f409a473589b61cd23adc0bd0eb33d0400841e98d6e110a0f3c1e903ce186a150c2a10c351d5e7eb876e8eab1b447cc475182ae05e202bc05700211d362fb86a08e870b14188473d874a01920f7c6cb0bf907ae0f7861703d51cde2b186308e6b0b3c1a383048e670be42b78f2b09bd1cbe1d080648e530b3c18247278bfa1c7e365829085ab0b5416985c68e3b00d40f483a900c91c46321861e8e1718cc383c6bf08fd1c1634686328dff005c79b40678086019a37ac047200d1bbe03e8b5a8ddb010c80546eb80723d22373c11501791b9602190788dc7174479a44d18b961342269c5cb09a5031e02280c680ab010c02a41af808e06ba064c0450191033602280cc80a3010c028436d80920db21b5c04906d50dbe024836e80a7010c02946e187a63c2211bc5cf046d08d62e782348473173c11c44078b9a101a202c5cd0809100e2e684028467173c119437180920dc2200c5cd080113562e584d4899b172c26644cf8b96133a36ec7630ea91b663b187328dab1d8c38246b18ec61ac2348c7630d211b4e3b187268c631dcc318469b8ee61a6a33ec7730cf917d63ad85f48ccb1d6c33246d18ed640d22f8c76b0be11b363b586e28d971b3436546bd8d9a1af2355c6cd0d551a7e366869e8d2b1b3434a46858d9a1a1235fc71f0e391ade38f87108d3b1c7c38346978e3e1bfa346c71f0dd91a0e38f86828cef1d3439e46758e9a1cd2338c74d0dd519be3a686e08ccf1d3439445f78efe17da32fc77f0e6d19763bf872e8cb71afc37a46598d7e1b4a31cc7430d1917ce3b685f28c6b1db436845fd8ef617f2319c7790bf918c63b885fc8c5f1ddc2fe46058eea17f22d5c7590b5518063ab85aa8bef1d442d540118c7200422fac635002117ce31980108be318bc00840af807202ba2f7c5cf172d153e2e885f68a8f174479c44e18ba61382130c5fb04c1139e2e885ee88a717e422944558bf2115222bc5f908ad11462fc845089bf174c26f44e58ba6139a271c5d309c511062e984e4872b17442f8437d8ba217d2161c5d10be5099e2fd826684c717ec131425f8bf6097a15fc56f0c350ade35381098e9a1a72083c1090c32041a13fc48b0279093e15f860d056d070e235897e83771afc37341b38ed619d20d5c01b060d05460b78f1e81bb007418340cb89fe1622062c15302fd03062208f2281230f1428a406f8c0a18042fd86d5037101a632f806e80cf404c02a40578e86199a005cf930016015c5dd85f90bf6037c00c80670312300a033c09120ba015e048806700ae3ea406e83c300d20efc1b180c11f123ecc1db859318f103062fc85fb0182037c065808501260edc1e08547018a0544037804700862e946138b791f463f7a0a8c65d0eb619bc2c98bad06ca3242062cc29173e326402380251f1503060058bc517720edc7d64069878201a202bc09100ce0efc1b1805716ca3eca02bc09100ce0f0c0608057076e2eb411e8c1080cf019c0a88fa9018a06ca0cbc28d026505460488067018217e42fd8150819701e403d8bcb16f90306005870a80cf02442fc85fb078e019c06f8019018230d40cc81891811030604885fb0bf2019c06f8019037a037404983c900d20ef4060818b09d213fc06540dda04240c460d40cb849e32540d18c3a818302441de906b17be02441ca83c900d20df2033c00b079201a41de80c1078e2ee45df8bc1177a07ec03340918016065c04880cb17762e9c63480dd0356011c101854d18c60efc63083b7078203046328c67064e048c35b41ab819606aa0d9c00b208d032e06581b301223ea4062800b032e2f045e283b71fc506ce06581b30016065c2fc85fb07763fd41e08bc1190e037c2a68019037a30920d9c091019606cc1db8b66836702442fc85fb0366054606f8019037a05420d9c00b032e2f145da902d1fc5032e04885f90bf6070c065806903663ea480e865b037506ce0e180cb00d20244817827e8197002c0cb81b3078a0f04065854d18e509fe2fc85fb0376037c00c81bd02a20efc604823d175105460058197058618c42a68150837701f400581970bf62ef45e283bf1fc62efc0dd9015037201245d98b6f037e01bc013837f1f820152127c32700fa003c8338b9b008e009435b41c3812209fc02b80c58bf217ec32d40578bf617e406f8019037a002c0cb8057078203140908bb1175615345d240c5a03a002c0cb81c30a9e0314278823d1761070e03e800f02a1015e2da830b0b7a14542fd85f901be00640de901d00363e54070832700fa0f34005819700d20f2c1bb83791882070c829804700de19643b5864f0dde0f6423a847b049e06a402b86710af22f5c7d18b8a8ce317e42358b1e8387407403e800b032e070c2a7804700de196432e876b0eb61bbc36c907f0c632ec411e8c188a9f30a42788bf68387) (ReplayFast.packedGroup 6 0x186a846cd45033634ca6eec19b1bb9422e0cc81951bcd422625c8510a10f066473044d389a62faa32bc64b0db6195a842c45d02210c7e162831f061d420e2818f82a103057c0c44f2984da3ca2066c43f019941fe14f82ab04bd0b7616e85c6a0fb00ec183507b86c6115283cc62f0cee154283bc6770e1d41ce32f86a0a0e321fc42680a711a134ae6958d2d081a342a837c5fb04d2186a7a2c62b1e890d861ae83b906c141b6174906b895a1332834c461094530be2ad8469185e1694833c55120cb1ce430f4c2f88d230ec82e44d38ac6108c29482e9185d0ff62d283fd09a5418e30b8615021a042c0198064a07f12e481f50618d1a1caa82fc62f0ce20e32630c5630af612b46308550a0bb11a422147058e0a1b8282dc579095e154282cc2730ae6017c0f8505785ea0bf400f41ab802606aa82ac279052140262e79008a0a7389c1918e28a09b3864715854d1c6941263698748a08f17543148394a08b18147ad8232a08710a45cb503f8a72137a81ec4af1e4540ee0b684d4a0730f442cc503784360ae2606c2e1181940d61e9870aa06331e4240502f87c2129a816cf0f0c4140ae04f8404a05316ac813c6970801408e05a810ea0431a5c2d5501f88c60ec280ec5271e3d406e33386a6a02b089411a5013813e043a3b4c2250ed208ca806cd1d01ca32a2805c5c904fa3c4a631cc630bf940266ae85eea00f1d7c35185ee8ed31aac3b48ff29feb12b42674fd98b923f647f9c5330bb93f8e2e48fe1884a2e5a7efc52b099d3f6e1b384429fa70fa42014fc1846a3efe35587009f6f11942224fb38c5e19042cc4faf8ac206a412b85530cee1ae23a5c74b0c5d3eb65d485529f5718bc320859c9f4b149c2674f9f8aca18ca7c4c6ab1f1117ce16485f29f37089c7b14f9988d21112372c023008240243724f958dba1e0a7c9c6410c5d2f3e5e786049f1731042004f898ed2177266fc0e719bd3e1e2b085831eed05860b081630b8d3e0e0a9818a9edf0b2418a8f4997020dc279cc2c909e20c52102c205024a3ef279bc1d500c93cd674d83311d513cae6a683311a913c262b18b6c8efb1df43ae4e7587d21112737c4ad09a536b61bf837b1969364610a8f2e99332e642a94c958b3632463208764991b1acc2224c8b848a0b0a643c02306fe014a641c33b0662364263ec11b0116031a63cc6bf0c65026604c80de98e70b3c01b83a900ca15c418345f38be6191a638c03d09b605fa633c55318cb09d40d3825e98771adc3c38c278af6187a60dc1e500c9300e7ad86c49767118c02f811097570dec23f4ba78afa2e861eb8f56971709d45c54b918776129a5b6c4ab099d20d61f38417080520ce27a88298cba1c8a3fbc3e70fed208e235881b9fce204e24088078d7e1e1a3fbc4171fce100c37d8782817318a430d40b38172004c05947c38af618823d6cc3b0e7e1a0c02187c30f5a01145d347c38f86208c0228049008e20cc5fd873f0d6e2e823f2c5630edd1f0e601883508ba1f0c2e885f91026186c3fb88070fc91fde60188350c521fdc3138829008a011c13b82550d7a1e247f3881a900f300c41a845d0f8617442fc88130c36189c41488071722011402180d316da01240238bab184e18ba3eac67717f51f0e022804704e609b43e187d50fca089c12b86b90212159c5d9480788ba17e460188350ba2011402388130c3618a440387f7021e044406981270fca09dc7b7825490271564024804710662fec33b8813173f17343174807980620d402480470c4e20a45cf87c300be201c2b28c1a973f300c41a86290fee010c0238567042a073434f8b9e97230114024804701ee20cc2ad8bfb0af61cfc3468b91100e0dcc2c48dac98c71a14076438785ce0e1a630c4cd18bf1b4c39d4c278cee309a1c3c3d117362fd41c343098b9e18ba180c301002e0c2262dc62f0c82167a629c7410d3e3c1a628c03707320b441814c4b89ce16dc2704c49844a1aac1194c418d2e18ca61dc049008e309a61bc671071530d62ae8b9a985f1be439284cd0b4a1002225c46f089530a61f386f90801300e024804718061d7c0c18c2790662fee2ad8bfa984b09dc12a4c218aca2e4260fc0d3021d30762b0876f0cbe155260dc83317222fd45fd4c198c561272609c4650c3d304611282790481303637d8400981318bc33b855685a7170427084df007a0b4c1814c038bbe204c20d881a97f715ec2aa4bf782720aea5f3c45d17cd2fd632f86e897df1be42358beb8e3211fa5f3c0d308a52f9625e801e97bf163c30f4bdb88d2111a5ebc6970ece177a5eac04500922e0c1f48bd38e1a2f3e37d840297970f4c5e3c56507112f0e25e84bb003d2f0621284030802027c1708111076a049c1e684849777010c023821303992ee6135861a9767010c023827104e61fdc3e18bb1842a07325d7c0a701d92eb620d8b969757156c4194ba98cee18ba5d3c0ed0faa029c4094ba58ede089c7eb825697473f642ed4ba19706204a5cfc5fd0b9a204a5cec22704ad2e46024804317212e6e024804717092e663b0873a972f3f642ef4b9187a60e22075c045008604bc0754b87970e1c325c5c12705752e1e3b085de970b12b42ab4b8387d211225bec25b05112dde338868096e7004c0bc4b6f88b6115a5b3c4f50c0319d43004b658ba605fa5b1c46102212d8601483230622)) (q (ReplayFast.packedGroup 6 0x2e1e2128b8722d1450e28e909b22861e0a8c8c425084e2aca8c7c41b1651463617c903ea317177c8c4c75f0d461be488a518782ca0b8422046a58d4a40528c2d17f168d2f4e8b483e9084a2f4a8c1c5370972142a8c0c46f1651436e29b90daa2ff3c948b4517d830645ee3a38598a2f30f5c2cc517788d245a4359909a8a1f14dc2875175985e27628b9c4ad0f912ef65de859b032613d2287c1890a1d142e2ea850aa2e315f453f516f8afa2c528b6cf5b047145ae7858afa9def11a41eb8ef6a2d30fa482e44118802104418e847ea247448c20c89e4a2cf0fa45c18f61080145962378b26a18b09d48625163814e20fa8b0cf0f176d054629681509ecb005c0bf42938b5a186a05cc5d1017107be0f78292973b2e747b285eea2bf0554220481b88d6105c13b812f103545761748f4ea2b70f84215849ca2b314ec286515785f211027bfc57b1efd455601e83b4a2a7108c20b8aa6a2a30bec1da514f8e021aac80a514d9fce27aa8a5cbfb0af6452633b91478f0a18828a2c2ff02ee11028a1c7610bb9450605383e7123544fe05385fd18121aac2d38234a27b1b7439d513b8b9217344f051398afa188289bc6051eb6405289ac2ff076944ce0b28238a263029c425512f882e2cd2896c423084a2afa5d4cbfb0ab62ea2895c21718b544a605384071f7e08e2893c5cb22153ea62948fa8a24b107457d51238846105c4de5121812602da88fc423084a105c554511d8846105c457511b91ae446620f88caa227156c88951178cee2efa885c55d2215445620185a90469444e2b18926a21712b46044c638b9a029c63151038ac62d5a87bc423084a271281ec3e7207943ce21288849dd314647744a33823a28ca419c5191065195e03e8656a19b01e409a400f80fa003a3e4c5630f91432e2ae90f6a15f0f34879506da1964332617c57b185d033608f80cc9f531574836444b87de112a50bc077142d1bd610086f48ddb008c3764f138b923c4a784c45d221539be23190ae978b15747374bbf8ab6416a5dec5191e112ede13c86228dc7189c3714bb5808a01245df83bf177a011c5db8fa9176a0f0c5e285bd0b6a440a888c065221f00540db510d8b4a1122885c0d308a94426069910788a617147a35105808a011c5ce510389e214543d6479f8f3e0e1a87fc0ed014e20527efc3d308fd3076024881d1e1620925cdc5bb04bd1ffe10582bc8faf05cc0e7479f8fae1e7a3fec13920d11f5e024804717f615642e78ba88fa310ac3ff82eb0ff90e26317867107111f2e5d48bfa8f9305bc7ef4387a1fe441c3e887c90ab2012402185710ae61f4c3eb83870f951f4687f87d10f9615cc88347d18fa244243e985590092010c1c486e90cbe2e6a3e8d1090fa615640248043183a1f2c1e987d1220a19c48814c1da1fe164c2e58049008e15cc3d98c1d0fad44163c2876521fe164c2cb83cd0c2a18248825109a1fe15c4883c2130f654416609849d082a10ac2ed87d8a20744141c54b9b97361f5a87fc7d70af643fc88187b2a20b0bac3e651038ab2010c02391010e821a7c0e651018092011c5fd50ff8ab215c43e987d7173614ac0c187470b3543f628d816d0ad62db287dc019002605fa87cc56309992e665cc85dea1ef0bac7374d9d8ab615942b18ae899bf159c4bd4ccf999e337c6ce50f58a52147c2988b54a1e70c9c76750c98afa15ec55d50bfa19242fa55cc5350a662ae2878cb1705d62bba877c5190a52149c55e4ab79572147455b44bfa092166a033c07700cd0b562e382d5097e007a7becf7d0c3d43b6144828704d23d1a6f5c15b036d376e6ed81991bd543ae2be86210f061ac436c823f0b4e13d2419c4ab1e1215f441950e983aa00dc030463b808a102408f863b063d439e2b484cca1cb089479150e388c60442870c0f300c5437e1f484009e23187c63ccf110bbd125e63c84848923124424b50dd822a01fc5b84ee182f2110224bc4970c35333e07480e3199d0d9609183649da706647224ecf9d9e0cc419b8ee09d9f3b3c19e8ed29da33b4419d83351d9d3b4676883311dbd32466488598a1b712e426f4d258332067469242b19a66065469342a985620aa286cc57d09e5435e13c8620a1ab09b406c50d38d5608e2868c329066a3a5a7b9c5dd1ee608d2867ce2f03323992866d0cd1da20cfc76950cd866a0cdc77150cb86460cac1948ed8a1930ca4193832b1de1431e80d84d49bd706546f550c58efa1772861cf89202943060ca8df89c7f0cec71f50bfa17e0cec19e8ee2a17f3b7c19f8ee0a17b1b6c7dc8f411f7a001c05e50bb895a157426750b98972138285bc5450a8612e422050b589561332289c6a30471143e28985b70a1d42ce08a8d98a1630c8c74c50af8ae6017c1da50ad85920daa855c75f21531a8c11950a782de17ba848c26d212118d6014804105e218d4323503b8ad640ea852c32706623a5a851c5710c3542861f384008ed708943b54d6d881a35b25b0c2c516c1376e6ed819d1c3d427e3a682329dd33c24773d01b046538867108dde9cab39240cc8e7c9c43067471042ef8c6a0bba721cee71ca6390c2758e549dcf427c77384ed1dd1427e27784f11e013a8e75184f11d6d42763838622a13715f430f50998c3e1c1e3838786a12f09e43119095851e424e3658788976709cc5d9509188ba034c085508f88ba) (ReplayFast.packedGroup 6 0xf5c2118469234e45a238dc3c3077e174c2b78f2907320be413685cf06c61c6c4968629225a46145e08ba30a622ab2496c3c3077e174c2b78f29071e0be41b1862d23062aec496917e957729d452591711ded24b61cc82e10b9e0d8c10a892d013e18143b786fb0e12101c8b48423155924b613690e3024e173c48dc6310d860a5238dca9b24223fe4582438981de0b441ea85cf07110f561bb845d204644221c4c9970ace2c3413682e106c60e5c1cc837316760fa4302876f0df61c248cb840481df2e1c2e7836307aa03bc027c04f12da173c3028f5b059618cc35f890b07a6246c0f4c41708d611fa027c96d12f62b1c48983d3009e0e22077c3d503d22e1c2fd845b0ade03bc66f892d0ace26948e98901014e25540978987082e1c6a496ccdf084a159c8c5890081df2e1c0f483d508b615bc55d8bd30b9e17ec30286fb01de09a405c892d014e4792077c3d5170e07a422d8abb17a6173c31887470c661a0c3b78f0f0c0a1bec2b78cb521b6469441a891b14d604bc077804b076a2cc44c383cd23cf15f410a859ca34b029c4949251213532d649680a723cd2f4e2b785cf1632436c3b78b151e1e47cc84d463ba3a6298a1eacb87161a24942e789970ace18141abcf5b0597029c80a41e9970e0efc0f4837712da0edc1e1801b002e018405b83d506ae0b2a1eac96d0b9e2c3459d8997124a2b8c1f480a7009e181465a8c63197632fc6618cb70df60f542c0863b080507a61b1856f03d2495466f8bd30ace263c4d2846922d2436c35b91a513412f4e66f85671202029c5e952558ade07a41b18abb0b9e496492a9184a4b3495458c516b8ede1c248b54b87970e45de22e910906e6408a5c3c1e9170e45dc4b683c3059548462e7864324210b2e1df83630b9e1dbc7879211230a460c16552119632460c925517783d209b42e985fb0ade118c30d921119be45dc31492578ace26928bbc62d21b60d8c2b3898f22ee2682908c36324ae18a458c9211168d495e1b1862d24ab436c165c5cf0ede3c3c384924b22d22d0c165909aa4972c149258b14970f07a45c38357877e173c4b68356970f2aec66f8567170e263a55dc5cf0ade3fb45cb851d157610948c68b1486af0edc1ab8b9683d3173c1b18b3b132e159c0f442d58bf6007c11682d4a4a705cc79e525188d6246a927c5271e3d493623589869577145c298851d09be12e455d41e983d22ca24b6c5650ace25b2925c4692135490e36a870c83d30fbc319846f03d126762b3856313390d5e1ab9242a49329d44c78b3f0ed708540b9876a9e3f177478f875f0b4e42a2923c03300c149160b98c48a487107c2148aa6963b11a458e524184f23f9a91fd1dd132148f613c8a76a47711a45db523982e6489a91bc0bf1eb948d613c8fcca46706dc7a352318b760982917c1991c5948b62e48ba2a45709d413152298b922e5a913c5cf1891489613c8f2ea2bf457c0db52238b9e18c2910c3ef12e118fe31f85dc9e173c2c57e521f82e6487613c876aa4370fbc57e50fd9e16275282dd05b0e724822813c66721f91cae83590270e5548662e68630a42f03ec0f94f3b9e7641aa8bfc5cd131e45fc4cb52158b9a2b8c8bf8adca427173459f917f1691457e25e915e970f0d8c5c352118b9a2e1c8c2520f8ad248361758f8a9e5317ec79451fd8e12197c8fe520b807a0c12904c5830c3d481e1f48f8aa40b11bc592520382da3c7a1fec3fd1e451a9609786a497a7263c5e98996a40305cc8d951ff8c3a3cba8fed05b13e645a44fd51fb834e2e127e0cfc1080d475e3028f5b23ad47e6235861ea3ef19743ae51f5844a17da8f9c46b15f52f9627284e105fe2f928f8d01b04711a7684a90d688231afc34e869707ce11ac20851ef8b863d2a8f6d14f106947ae21784e69f1717347c551e982e642ae85585dea3cf17345a886050df6479641a8b34a3c720d44c34c6598ca18828f0c58313f50d5e2e786310ebe46e42ee84150a2e0d5a8efc425237147760b991db844a08ca865c2eb0abe1734319860522161a34369838b038a432a884c45d04da442216ec2db05b9434e86985fca3b318bc33b905aa3a709a405c510f8836109459249698aba25a249ac5610abe24d2811d1d3221e444413680d32045312662485fca3af05cc11c51d5a3aa15ac2b4896ca3ab26742b68ae892d315842af8968a3a700640db51d1809e18cc346838aa39f10948c5c0a72315473601a8062a39709e439351c9a03608da8e3c20b03d94716212918a8d4b09e43524d5d814e18cc6ae82350d2e470e2d48404a3830f3424e51bf82ca08ca8dec3f901aa114a5b6c16f16d946ee41a8b2ca373173c5cb471b88d61c6a8dbc46b20611c7e38f8788a36b08941f78f22a36712b42ae8f3b099d42ae11290aaa0f312b42ae9078977317ec5dc51b188de3f328d7c3b7076946b6477842911652c762358b1ca35709bc05c51a98b92172c50150b7a16e13928d3c5af17d546963c3909aa347006c00b80b4a343299452e919d185e297a8cfc3d70a6a16628cec5d10c4e186a8cdc41f15ed2e162ae8b84a333197c3a251979706027c05f810e97830fa423191690e1a16bc37d871917813e6e2e78f9aa32b1a5c39551939f123fa2886d10d0b42168c2ab9077089144363b78c090e1244320b1c16302aa13828bac9d722ea277a5cccb99177d)))) (q (q (q (ReplayFast.packedGroup 6 0x45d64ef836722e949765728b9b167a3c5c5a8525b80ca043a92cc3e91e2d495e2bd8598a4ab005400e83029e97446c7a584e0a4a32e5c2148a85152a45ac54d4f9987d23e62926d24d0abe15844b3524d95c615b44cb522b9582157c58651bb897a12ec8dd518b9cbe164c74e415784da446c2b784df09c20bdc0ab91baa2f3337c4ec91791375326664c85dc99bf156c66f513588c615bc02d9134a2bf118c2b7805b05fe460a8a0c57b233d403e8078179045a097a88fc225047d0f561e083d4a237170c25e9232a1ef160c5304f7f84da098411691ba9e2b02d48c54ee184220a3a5cdcb3d07d22c3a2a1c405161d145628a89c5249a27fa28ac51521ee10a44dd45159382109c4ec401784da005c06982d508c615bc1b983c5079213ec5b782f705f20bfc2dc85c10b8a0fe400f8f471bd6058c28a854289f70eec1b983aa85ab0dcc784404f87ce3e2a00bc017009e0bfc13682d509f648cc06780b489f708bc05a42d585fe1dca027c04f002e0bfc17b8bc10ade09b416a8dd109f60a9c5cd8f1489f7005c16a856f08e60be421682ff05ee3c547be85bb0b6e13ec2704dd182c646ea27dc26d08c60bfc17c82f702220e848dd815504be09d427d85d70a6614d445c45d79de2374423d8efa89f7494429988f485ab09b4231804f08e6005c17f82f905ee2f0427d82b305a913ee00b826d009e0be417f82f717823df427d82a70bae3b8278ad1bb00320fec8a045d79bd614068cb825e89f70be4136846308e60bfc17b82d582163c5408880cf18a20e842eb82d509f614041e542d58ba60b522ebc5d722353df67bf92569dc3005c17c842d22bd013e3168bc0802f15bc88f856f002e013c2b792551dc248ac8f985b709be145c4418f7d1109457e6c28e2f047a3a3a027c56f009e447e77b80170bae3b86231856f23063b8402d911ba28246ea027c04f0ade005a027d259009e3dfe88f911a809f15bc231918300b646ec25e84df0a2e457c13691971e8e02fc12f827524b2013c1d583cd1efe23b48d388e29eff176c3b38f7f116e238420888d4809f11cc1b183d5009e3dfc47688e31706119c61d52598ade005c92ac4630ade09b48c1805b22be46ec92a9257a34223d292ac22d097a097c26f82750a2e494647a8f7f11e53b8613685c10b8a0fec22080cf1e95005e00e801709763b8278acf1507f548ae9158429249b10744f6522b938a107c4de51a7a00a119c8d34e7f927627d44d789bf13e608541eb85791cfd485623389eca42727d423389eaa42315ec7ab51f388d611a44f151ef90fa107c43c51e584da48cc087801500c9462e136918a9efb15ec7be51e38ada27428ebd19704c147461128f62a37b107c21488aea37709b48cb91af803e46960679232a34322c421088daa32f08b4117801e9ec7173c7b1518d87ae3c32527c76f0e1240142248a4f06ce29aa8c5c1410215460e8d783b2a2ff25b44cb8d9114f542662bd9098a06b42542e7903515e145ae1b38b86a283174c2fd822d097a171a899c367185d44b62358c26992332442ed51178ab6159c4c750958ab6495a82ed05d0abe15844b7505d934a15b4578437d8a6e0df24b6c55b12d9408e235841f2131404e2358a669ff302fc1304fd58af60d9c79087c30aa2069c13a85a504c602fc78b4a53a1ae294a79ec4df23de13926b1cc950bb9357604f913296173c3c904450f8a220f1c286433986720e121eac04f06c645dc1ea8973185e25d21eac04f161635741df856104da173c1b18b870af632d452e862917820f5400e83c30a1e18bc88b8b029abb013c585856104da173c1b18b87160e15ec6ae84b91ac62a5429c8ef707aa007400b82d102f2138a77bc56f2319358e1eb8531192217726aecb030a3a3fb25e0c5d30ade3ca2585c56104da173c2fd83630af62f042b78463161602e42ec91a1196b08545e9d0d704f242525e0c57b15fe0d8c560862f0ede19dc78787090aa21f0c2d28275246e3c5a585cb0f0af615842e7856f044a4764585918d152e14c42ee875f0eca1a8c0c1864104662fec0e0859a974705948ed4b878ede1c24317867708d22f6c82e80bf0b4a155c7e681a7245524b6235841f1ef918ee0b28fd4872f02fc22440ef8ade436a027c0ef009e26741cb863b125a173c48080a70c0a1bec8f1492d809e03bc1cb863b133a173c922892c96b71a9c33387c8925b173c49380a70c0a1bec8dd463b933a173c4cb89251692029c8eb4397933a173c4bd924516210b6e22e810f06e644420e7c5cf0c0a18bc7ad8109046e0b6c0e743898096043a16dc04b202507be04f8127021503be02780ef03de0e5c1ea82db17ce013c4ce83630712484c1759214872f0dcc1b1804f133a03bc0f7917f0b9e49149094389809e26741b1917f06c6484c0b9852b1e7907be4ce85cf22ee0d8c8b58b0481df013c4ce899724722d22027c38901de0b842e7836303de25b40278997124a474457141ef871203bc17083630ade0e5c17c838f05fe2e1c0f7863b125a46f405b85671202258405383d7249a358a31dc1ef22a6173c30286fb05c23e2c8a0840683df173c2fd897b19be244c54d83d70c6618c435f874720862c6431d85cf025e08540f78b5b09052e1e2e78b0d132e24942b38d5c8e3705ac8ed438981de0b441b183d505f20dcc1c4871b125b337c2b38961131e) (ReplayFast.packedGroup 6 0x8948ed8295046a0594093809f09c2185408541cd8bbe49342e781cd0c6218cc3b787810d6e197c4b7880f0a2925be136924d0af6294c7ea896e92c7493400b826d0a2e14dc2bd86310c661dbc3a387810d6e197c4b1851508ca482453c899512cf08442cd49638af6166c10989671faa262a0e6c5df249a05a42e78017132e2b8c53d86310bfa18143c0869f0df608544b181cd0a2a138e2328bb6839b265c53d8215161a2b8c926826d2236173c59d83e912ea069c78e81cd02ca012c27084e30c2a0b84815810e92eb173c131827522fd258e28b853d18b60f44559480f88ca309a2efd15f002e05a42e785df04da15bc2ad86310f02446c3a8857b08820bdc7bf82750c41177e4cb8a7b042a055c2b385170a6e18c45a687470afa166a0abc56f04da3cf417f815682e3084484b4169802e02fc06981710c522f0492681690bbe02fc47286cf8b9e18cc35b89628bbf173c31986b7101d05a62e7816882e3034c05f85cf02e2493431986b70bbe1b3c407496387d23c5c222846f15991b3e2e785fd0d5618c435786cf14de089413c91db1ea2064c79746cf8b9e18cc35b86310f020fa45c18f170d9e294a407caff15823c5c1f78af48bbf173c92681698c661adc5868b3b07d205a20b8c1710bbe156c2bd880f12c525be86b8a6e92c715ec2e7826d0ade156c318878122be46ec31084e104ea403a407c5cf0c621d1c40743d58af6118c10a91bb07a9203e28b859b1142084443246cf8a9243922efc46301a6457c05f85cf1676265c53d83e9237608542b386310bfa18cc3a3869f0d6e1124222836323fe0f562b3856f0b3a166c1e6851707621384025816503a105c62e78975161a297c1ea8cdf042a15ec7c984630ade05c225ac4b50e8905c62ce859b079a0eac17c8535152d005e00b801112da0fcc89d817113a627844ff83d321e617c20b8c1710022005c1f9913b0a2a11944b68fe3096e277a0b8c01707e6276489d817087e7005c008851508ca0fcc2ef85cf12da1b3c3188781184e44bc81a46cf896e2c622efc5cf12da12dc5a843f380221454232801707e609b4069896d08ba177c45d85cf07a608943678f6887e7004400b896d101e173c28a8465096e0fca407c0110b9e005c4b68b0d0a2a119425b46cf83de3d8a2f8c6310e32034c22e826d092e11fc0938465021a44448834587850e3d722b6c2e51e9d1456069845d22ee11521fac4651e11004600b80112276478c1fa89f713ae2eb44f143f580220fd44f0801713a627fc89d83e91412485479343f5802e004489d83f50a2a15b421291e3172d15b68f189c706ce18cc35b90fc8a2b478c7f089de80af08ac02b80aa896f15ec38844b59e1e187a1fac9d902e3478c5d689e4811327f44e591e3009b18cc3b786b71e1e197c7ea4011802e013482e80110b9e047c4c84011a0ba173c319868d01120fa40b883f5002212d41b38f2708ee0e141ff91d0896b173c82e86051eb61c6c4b74011811205c41fa83e90b9e41743028f5b0c661adc070824b15ca20b4008899887eb44bc5a841718112173c82e86330ede197c78786b704da05c41fa8f9922d22e6a1facfd515c905c690386330d7e2d44578918508d22eaa044c5cf20ba18cc35b8b0f16322b241b38f0a809b005c026896d0112477c0b84333929e0714539417192da173c08f897281132bfc2e78bad1635013600b804d02e20222178c5f10d9e0bc20b8c33302e10ce625c84e282e30fd492685cf06722eb44c085cf0c661adc1f48f17008a18147ad80e1049600461128f2304663d8c25b817100210ce62e7924d06710fd692683f3a31e46e219cc6051eb61c6c4b341c59f0e160c2578c6682d34604222408982d2022419c83f306ce07121f9c5cf023e25ea0e2c5cf04da2e1a0b4c3390b9e258c08fc6051eb61c6a063c469184d022619c85cf06360384261824b101e25d45868ac106ce18cc302868d0d6e3d6c1128235046605c40b480110b4a0fcc1fa8c090be2071436782f30715004679386dd1e2e047c25a80890021013600b804d23c61454063858713a627144f089f714120fa41b3856c8beb0fa417283cf0ada437c1b386f924262faa2c3c04d002e478c28a913b172d031e28a89cb138227fc4ec80c713dd013600b804c8adb0b941e78401070a150e33886fc866710948ef85590ad9031e1728542809b09b419980c70b9e09b42ef905d0c6617f43b786970d7e1aac32f8abf155e2d1c413899115be108c17283cf044a3e2c203905f08fe16941f583ed01520134236823302d207142fa85530b0e3ef255fc5cf0ede3c3c31986b71f322e6c55f842324c12afe8b48abe9737173c5788b8708d2089406085490c3d177e4b691de8adb0fa42e782250bbe1d7c35186f90ea608cc86f84a9230d031e136833301c24934063454397ae437a063c5cf049618cc34686970d6e15b45728ab5105a2e6c59e8b5124ba08941728f271e460d9c1c58543023e12dc25a802b014600460638679002115b62e7876f0cbe3c3c31986b72372109c8c88a8b1faa2aaa199c5cf06660ce42b68a9520862c1a2b6c3390b9e494458c916b15910ce619c856d0abe25ea19ccac70ac2258a199c5cf15822c3c54b8aff161a48ac1b38b970c663fb434683330671498e7928e74a2d30d9c8b451e3926a478c4a0526185ca481a92fc9c713ae)) (q (ReplayFast.packedGroup 6 0x445c1eb857b14f708547d5496f87d225bc21184010dee1c247cc80bf02ad25be2e681691266270c0ab856108d202fc931404d809a05a44b789ca94bb1c24222496f809a05a44e3804d02d227242e6804d0ee605a48f189a908d248d2026c16904da01324abc41911b517d620e88ca8823108c5f78f4e809b0de48f1841113fa27644f785cd009910461bc91e3082205e68ba837923c617d40bc89c28823275c4df85cd084618cc20889e28ee705a413686291782478c3b989c1139627644f782e5224627f486f86fd0dee19dc78787091fa91dce3b989b91392271c4e8846908460f5c84c4773a3c61dcc4ab91750beb108c2fa4957a266270a3b9c9d7137e0b941e7842313c647cc7b58f4e87e710bc799417986ce17345c3416984da0fcc0bc8629178205a4069833388ba1454199923323ca17c600a877286671174069833283df02d492d41e985ca0f3c2118f6b21bd05a64ab83f302f218a45e085f102d225bc4b688d50b9e18c438c81e9044a07ba0f4cb2107a607a2529c70d0df6437a4b7c95702d2173c136855f0ede17f478787090cbe1aac5298fd512dd294e8b48a4da25a1c6c4bf496f8e3625ca4abc3f302f217c40b486291782255c5638add044a25b40f7c46907d2173c1368f231f9a1dbc25482750e123e6405f923103dd255e3148bc112ae25b42e7876f1e1e15ec4b78acb15b62716235909a92df173c3b78f0f08d2187a4abc5cf0c522f044b685fd0d561dbc38484b90baa255c45d8f99017e07ba2f8c01702f218a45e081690b9e145c29e853712de145423289c512da17c4318874714a517c64b683d30be2316c109897a938b173c4b68a4d0c621d1c3c089c50be20f5c9048a8c8be318c43a385f10b32108c8644a4d951e2e9c576474f8d7e1d3a4b7c629178214f429b851712da173c31887470f0225bc5268a5387a6495a526c5cf0c621e043a3924b07a61664864842305ca481c475496f92de29341eb9256949b031c54449c58af6467c542496f951e25bc57641cd81a6117413681cc92cb00dc08749578e3625922efc6310e8e177c5268957138a25aa526c2151e1a166c1eb85791519177e1e9912a82f309b40bc858388ba034c367851482f305e40b485df0b06294c5264a5185ca3e2a526c5cf12da18c43c08747149a15ec86b894f14a20f4c109859c94af25cc52e857b196929362e7896d0ea318c43c080c68b07177c0b48a4d0b9e25b43b7865f0c621e041368a5714f6160c25786210aa609d40d38263017e1d42556d05709bd29ee5398a618af6435a52bcb8708d20d9c9048bb714ad29362ef81790ab625d417b856f14c2170c52684e094c315bc8af8dd104da0a1c12f4a4d82ca489a4bad15f0ade297a3a8c5cf0c661adc31887810ea225d41128a4d14e640f45334a4d84f2435c7f38583163d25d64b98b0314ba257613c8f868ea32e1c7cc846906ce2edc52645df82f205a400b897514a625b42e786330d6e17f435586310f021b0c2ea84b904da1d444ae80bf03de29d42ef898e83df173c30286fb0bfa1aac13683e908d22984304861509ce105420181ef206129867a584e1044646fa529c4b904da15bc8af84e1050e403a4bac5cf12ea25b431885fd0c661b0c3a387810d561adc925826d14f6294c05f8a75131e446c2efc2150bbd294e2348a5292eb15bc8af8157017e2ab45308974955b337c88b84691f321acc5294a7b92da3e6456e8b4314ea263c1e991e694c30be452fd1bb09bd25d631886330e8e1e0435b924b1f322d0c53a8aad131e147c4aa495d8ea23e6453a924116411d46582923b14c51b3e0e283338b8a08b61e0845682f3005c0bc86cf0a6e14f428b81690b9e25b431887470af616641e983d7148a25544ab417984da15bc0bc80d305aa446c116875108820bdc8cb81c4845b0eec89a41c5850e09820bcc17922be15bc136911b0ea2110417b919708c609b44ba923282f305a48af80170a7a15bc36785370a2e09b405f81c50b8608b40bc844105ee465a0e2c55b0b9e071431886330e8e1adc1998f9922822572199c5cf066527162bc919e92ab0854786859b07ae4322199c76f0cbe18cc35b86310e8e3e64199857b12cd07162e786310e8e07144a5857b042e166a0e2c76f0cbe18c43a381c50af6259c53046cf802e14dc2e786cf12da255428a846514bd255600b853d0d9e0f8c4b685370a2e05a42e7863112a925d600c8f1492ab1e044e2858914a6119413c8aba8d9f005c11085370a7a05a42e78bc10bd217ac367897505aa119453c856712aa258421182171cc929e629b8a5f8c621e04529cbb722e2187a4bac169002e14dc5e085eb0d9e15bc29e85170b9e09b48af8975017e446c3a8844105c20bdc7bf8275138a1be431891170ace437c2118960938b1e044e2898f247625524e2c7810e8e18848b8918d2191262e00c801d07f525d62e78975222e3e6423486b70f0e159c84d89a092eb18c431987470d6e3e645a18aad12df15f48cf46cf8b120884531897b162a08542be8e6a823f173c08f41cd8b8a0fe491980151e2905a61368017039a18a45e0896f249a173c31886330ede1e0435b865f0af605a47ea88e5182614520b4c26d002e05a40e68629178225bc2bd85cf249a18c43c08ac1184e188423282750a2a098c56b81a70d9e10fc5d4496fa49a173c08f89968bbf) (ReplayFast.packedGroup 6 0x27943a6893c93cb070c25689ef13ca08940b98a4b96b608ca4f7c1c3039a15744c0846f13de05cc50049ef838607344c0816d14952606256855d13de2c6c11285cb1e460f9c57f474d8e9a2602525c55d13ca11bc500496984da00648d24751895a15743c087850e4a1a6c0c18641178a07442a88b0b0b391d361f7846f149d1896112874c839b1174069855d0ba2004413681cd0c5241bc54785750b8a09847a38275034e0dcc78484650af6189216dc6310f02188c79182751495070e0e186290ba20044136875105b621fc2e78969167e2cb45a88b2092d300440e1875105b621fc2e8862915da156479489688ea3070c0088ac114e218a42e88751149a2d462ac8f2923a929363a885cb04da18147ad8a4d11c22c86318878108d2188c13a876f0e1248dc8024a4da3ba263a3a8c5cb0aba18c43c086050ea23d6c5264af5844a1b72560c01114e247cc2e5899d0c621e0430f8a7f8af6220a538c1c3002209b40698a8f0b8a098413a85d10c52117483785590b9615d41b98f0914d711947e64a5b817e042a527c225149d134e21184d294ab05bc50049cd82da280216dc1c3151e16e42e283f904da034c919801504c209d47a3845d0c52005c4e680b5024e0b0c16d84151e121194409c8130c45293e7ca8c26940315ec295861f1f963fd24e6c26d04c248cc14f8019002d189655787390c49070e0e6801114b6070c4998a4f14d62c744e692350b9e44cc50049cd926629544e64a6b963a27c452ac5cf2469293e53e8a55226629c2060c76f0e1218c43c08fe7200a030413a80bf1497088c13045e986ce432a0e1c01114b624cc0e685e9038611a42e59234838700440e68a5b0bd224cc2e58a4b03862c82525c5cb149615ec91c89f4949718c43c090d68bd324cc13685cb15822bd42e5875114d617a41f78631149e3f3438c8781017e09d423f909b0c3e0984131841d14fe15dc2dd85c31bd645645254b0f87a6125a52dc011133a296a55fc46914f7173438847518b961d424f9c363042a172c2fe869f03a2012c783862f0cce2f142a682e113e629ea52dca5b039a2afc05f8b0f00222c745a88b2d15da279a5a8d0050d6e1e1c319861f0b9e15ec5004b0f80222c7459f89f10af6173c3884a5b957e02fc0e68a5b0b962c3c0e19234964312dc4c74b0f8b962c3c23486310ede1e0438490051f32187c2bd8afa961f172c23186310f022edc2e5862f0212199c10a846b23e62c840b9857b03a22f1483c8a7b1617012c170836313e5296e2e58ac115ea1dbc38490051f32296a57ac643184e29d2576c5cf163a12da0e1c46903852b965db8f6723b52b8e0b981ce959b11a423588d8958311a48094abf84da161a55dc57b22922abe2568552866705bc52f41cd839a034c1368332951f1174069822d17cd26762ad899c839b0734069837316dd29e61cd810c94bf476c80d8ff494a70894502c17313f73b9c7fa4089842a3c34044828e89a70f5c26949f3879a0eb24eec2e90a520fa439549d188ca005c0939030939712bc2bc89c3830e13d24e0d243082526d65c189b1a0ee15424d4c173208925d65298e74870b0d9c1c2496f92c249144e1496385d2481a4aec36705d6437c8b386fd017e19dc8fd8f4692af05bc1128ee892ab0bac02749358b964802499c96923a905862fd92331e8e006400e83fb02c11b3e17590df0a2b465426a42d585d61caa0f7c015003207ba0b4c3d10709055e61b870e802f042c5ae810c80230b5400880d302d2005c4ef85150d9e11940ab857b0a2e14dc29e917913ba2c2c3a245f58bea22b216ac01101a605a42e682d5002e27f449e86cf1782055c3148537136225744fd43d592ae22c216ac5cd0022034c0b483d5002e25042b3893317820b540ab862908ca29e22f4c3d314b10f5600880d302d2005c4998bc10c52055c28b85eb0a6e17a429e858907aa108c2bd8eb492670044367c26d01a6117428a86cf0a2a005c22e85fb04da02e431480d307823d748318457053e16e41ca82c30a7a10ba044c6410d8d01361b18f74802300440b48882802300440b4887a80230134008893302d209b44ec85cd011124ce026893300230be48af856f002214f452f493382d2497c2e689350ea1013602680108ee7084c2cd44b58af6358a0f4c5331ac505e638480bf24b101360b4804d0a2e14dc0bc8629178225b41f1925f03d2272c4fe89ef13820d9c8f083d123fa1d142cc41e9896a484c4e889c303d227d225ac96d0b1212d44e489bf13e60f3c2bd8187031e393225ac57b08d22e8489989b882f3013429b851702d205e45e085e9096a27f44d889d9127a156c8f085cd0bbf08543a544b58442162425a89ab19be24dc4ef89bb0af60f5c10a8c4518b512d61108589096a26fc4d789f51276108c2bd82151d0912d6110858908d212d44a089c3136a281421182150afa3a1225ac5890af60f542118efd07760f5c77943d58b9a24cc4d385611f2625520bcc04d0a6e145c0b4826d02f227f44ec85cd12c505e61f1896d0442162473f81791352271c4e885cd0bbd01360b48773009a457c25a89fd1362276449e89ef0ab617340ab876f0c6217f405f87090e8e1a7c5c1836307a912d63b9816912de24dc4ef89bb13ae26ac66f83d70af6085423484b50b3925be3b9804d12ea0b840b485cd12de27d449d89bf135e))) (q (q (ReplayFast.packedGroup 6 0x1c7e4ba801108c209b453b8991042a15ec4fb81730ea2188413a825f034e314c55744cb93023e2c26581c08e1b00442308afd12fa29941b98b0708de05b44c7436b84f21c7c86b40838af6189c230915b078a0f241e083e108560c6c1bc84750e1a3bb47798ee501060b241ec836b16fe1bc2386c62708c210ac8ad83c9043a3a12171c5d515c503060088461133a24ec17181391352030446a8963116d0306008893b05c604e423089a901810586008813904da118400b40c1933a09b438681610baa0fa4576857b0a92256c0608aa482c31c3421c85d104da058405f891b87d22bb42bd89fd115d1c361368abf087217441368161017e15ec4fe8971152614a40e042e392762674171826d0b96004448d870d0b96258c02b8aa69237015c57d42e3933a0b8c49d470d87d2189c230826d07c2456c4d48465038a02fc07983c1088a0eb4606870c85c72a3c1f4801104da118457682e30baa16242bd8549123625344ad842b04f20a1c766491b8c4e172c0608aa514d2456c13c8a6a8e57049c48d42e3951e0fa457684ad08721744008846104da058405f82e30af626d44fe8a4912b627cc0e084cb240d0b8e313846108560f848ad89a909ce03cc28b83c105c61caa576c2e90a521caa571c62708562b0629d84e6951f09b45478abf8baa15ec2a4897101822be22a4c46f13fa187c05f87810a923d1a547c4390022189c2e8826d02c202fc2bd89fd12e2070428b852909ce10ac54949fd88de0fbc646861e927726741b9893a9353189c215902e927723ac25685cb04da27044b9897f0af60f9c49d8af50e761e0c6328aae86e700441b984711e11255613680d30389250625682378b9608da3a6c2e90a5e40ea312c5cb0c4a48fa296cb19241a2bc21facb2312aa2b7a0e7c26d002211842fd85752339070e1f4922082a30fa490d40c18a3215e40e0405788de2502008c1510182004402b81c31696443c58441518182004402b8b49132615840e18b4b237227e202bc0110182015c0a8899d24510546887919a818303040a88a8f13f905460a880570182073c49e40c18182015c3a6842513be2b0491c897a8183030402b855d07ea088c4d4852d237126a62ae86dd8b9626a2060c05703861b74060498f8af608543a8861e92830fbc31991b10d6e09d47fc844487eb25041fa898f151f265c0b9856b249e015a4cfc1730c0a3d6c3698aec931f25040a8c0570aba05424a0c3f513fa0fd449e81cf07ea070c4ff43fd9fd6104a1fac26d00ae0fd41fe874d083e263c23489870b9615ac4a0498f80ae1d341fe83f504da11a4296855d0b9625060b98fcd0c0a18cc13a8f5b0d6e098411980bf101f16a4222474d87fa015c008899d237115260d38183155d073e256855d039d0ff602b83fd03861b721fec0570b960ff44a0856b172d0ff62ae8a8b00ad0fd602b83f507fa15243a691e9131d1d362a480c087fb47cc4fa854918f2309a1fac0570b9609b40698a8f04c23d1c1f283f507fa107c212852d15f605cc256874c87fb09d41fe880f130e266663c8fe6901f00444ce8151895a05421fec1a707f90fd60698011133a069c1fa46dd883e43cc4ea43f584ea11741fa4549883e1094579452d883e10944b843fd82e615ac22e80d30b9609b457186050b4e1b4c7d243f58b9618c43178fcf0f0219dc232914d20f62e12176cee7178908de0b9874c839f14b490140c18b9215745cb40578386004413680571696267c5898b570ac2173406085c5044618c43c081cf16820fa45c39033157d073e5ab880f17cd030602b81c300222d2c58985cd16ae267c2b0826d0c621e040e78b41170e2afc2a480c1165d073e13680d304c209d47f38b2e80af070c4ba8057133248e44ff4057838625d417685cb00ae250c4d284ad046e1714547899107d22bd40e74237838609b411b899107d211a41fa80bf1f322bd438643f584c209d411282db9f2a188a11bc1c304da034c547898907ca11ac16d405785da015c11185c5038625d42e589a90386172c50484ad151e27dc1f486dd039f1e0c063405785da070c4ba85cb04da073c02b8b4708d218c43b787810e123e6405f826104ea188a02bc4ad038625d42e5805702e617f431786ab0cce08941fe823680af070c4ba826d01c227dc1fa80bf00ad0fd623484ad1e8e069c39c41cf92ea172c13680d304c209d41fa8a0902e6073a1fac26d01a63d1c0d3826104ea25d42e5863122161e041b183f50c452c2e2e583e915cb12b479149c18af614ac0e049758ad615744d241cf88ba034c112826d039e3f340d38465220d1ce62bd8c270e72154a176c1c305da2782233c1730b9647741128ae50d4217dc23283e517cd0bb64be81731582489a171c2e1075907062b585cb0c621dbc8d987470cbe166c0e08aae80af172c4f689f70fb2282487983e708ce4014256897513821c3417182ed01761bec36e805710692bfe1f384ad0aba172c8724aed978a0ffc11c4ac18ad615744bd4a8b8b962e5a538c41b11b527be2e58f24839b0bac0e649c1938211120e6c2e91515070e0e681c300222c240e681c30022264c4f78b48949b40b43a249ef8ac217343028f5b0e3627e234ec2790af61a720e6c1c3039a27f44cb81730ad608942e5904493cb408420249818aba172c4f990788e9b089484f41cd839a12b42e581c31302) (ReplayFast.packedGroup 6 0x187475a40d187f20344116845d08a6034400f475184f21d424a1c025008125060b58b9c8b07160c8458dd8927746f48d0493782d60692214c429142524ce0b585ee8e731ce4755472f806e1cba2c1c19d0b05246e77f8ecb0c3a3bea3b5ce6d033238da3a8c27d14211d2e13b86231ffe095239cceaf0c3a3a3238fce310332399a041c08311511c361f7846f1ee11bde73481991c651b7602f901e8d3f173c5d2462590f611bc43c45f587a23c0a2f4cacd11ca11bc46d4587a23a17d22c1d08b1c35152601d80b48a271ac43c144cb88c2467204ac095012e171a252c1a30336386a247c4630949122e22e845088e3401c2ee443b842e425a1cdc5650bf90e4e289874686e715947ec436b87ae0f4c5444215842e1d2a041c89b0836227202bc08300ae004423084150c5604e41ee84a683df0f141af41cf91aa106c47041618dba2352044c5e911ad015e02b8083133a02220a8c42711950226044885f08362182044c151011212b446a41518836238443c852714a5022643b81732039015e4ce80830112015c0b08150838b17145f3415180ae0044230826d0bf605444aa85c50b6615d40e1c3930c35015e2a484ad04da015c0e7822503dd015e2e589ed13ee070c111805682c30044230826d01a607142e28be7091e160a0a8c41500221184136849d08ca058447681510b0e02fc21d41618022118413685fb01a607142e282230b6615d4265861b0736043c04f8f6281130224041899d02c225ec2e58987042a10644b041c185d23cea0b0c4ad0b9605840e08625126e25c48da897282c30044313841512aa16ec27383730a2e189437b4089933a020c2e5816101121b7410ac0110c4e09b4230899d06e6456c2dd846508e2255405f821524c6122a10ac9eb00ae27d2044c1610022189c20a84610382085411185bb09ce145c502893b083202244d6421582c2070413689550b96267c10a823700ae26f211bc41910f108564df841913c50706008862704da11841b9915b0b761194143825f034e12b439c41618022189c20a8461042a070411185bb09ce145c502816083830dac10a895514ae08dc0e089ba846f070411b436b842a0044313826d08c20f841b989a922b616ec2ea812708e203cc1e08287075a097c17081a706d605cc5e287230e5a197c34f8aaf1e0e43da1b5c9ab0af60daa37bc333126d1b764708419116d1896430841910b517a645c841911c516ae86382328aeb034c22b4549950609e44d28a090ed62a0a238c26d03890b7e16f919688cf12b42a8443b93de1112041c083133a2a2a060c57b192a176a041c0c1010625d42d982230b960044230826d0bf6119c2ba861b0c5611c421d85ab0a920fa490382eb15ca2bc22d5c9d31412250c2f489f688e300442e2847117cd10ee4ba85cb16322c1c2568f230af6172c31890790f0210ec613454994ee264491e876a88cf16cc11185c50022118413685fb08ce04e4315861b0c4a1b7447f80110c5604e42e5846104da12b42a481510bee16ac37b86b70806027c871810b074a02fc7db87fc8dbb09b40698a7908ad1896008813908c22bf458c8583160e0544237871e8b0708bc136852d81a6005a233c9750446132c0e7846703de12b44d28b35168e2a0c237817083df172c0f781511e45119e1368582839f25f458c8a65039e12b423344cb8b9626dc4f08a0913da12b42bd83e70a5907be59183e70c49073e57e897d16322c1c1f789408387172c4fb8a0902a22b92041c083039d05864d58089126d020e008862704da11842fd919d0ab208bc04181c3027205844d480bf04b2034c15e820b11aa23ac1f488b705d2437c37e86f70c821c2422284650ffa0f34294859e8387020c008826d08c217ec8ce85590b760dcc10a81c3099607bc245ca7504f2492210aca6312f6277c10a921e83df0fa40f741c393d60f9c0f74083802209b423085fb233a15641178223010604e40b089a9017e034c0e1848b02de12b4525448b92361c320e1c1c30dba25cc4b8846f14a9070e4ea893713ae11bc4e64083802209b423085fb233a156411181c309162c2c04143738c4e10ac6454083895a172c4a480830ea225fc1b983e712652526041870c927702244d3475182e62bfc52f8529153d1c3625685cb13c626fc1f38f8f1f51070e256801104da11842fd919d0ab216ec11185cb0996295c38687510386252c499caf50af61e0c86b47518b9612b452b870d0c4e294c28b84e7085614a411b470d93aa26ac2bd83ef0a5b3e5486b4237895a2a4c1f7823689970044245c62704da11842fd919d0b7617140698be708ae0e6c086848b19150fd6392917a838314a42bd81c086e7253c4ee894883df172c7c582e912dd022610a8279212e022423291c08183030449981cf04da0dcc0f783f502a2172c265895d0a59132e02b8ad483df09b40699233002211840f743738b9609b457e837300ae2c1a1b9cb1904da034c1308f4704ea069c55d40c181820dcc4ba85cb04da132c59a8057168d132e26580110c5604e44ba89690b961184136870d02a21d4457e8aed15520f843fe8465002e02fc52e876e8ea325d42e5826d00ad1c7e25685cb149e2782386c3730a9327044c843fd87fa187a265c9750b9609b42658b3500ae0dcc5a344cb92ea0044230826d0e1a0dcc38f81510af615244c484cb14d9)) (q (ReplayFast.packedGroup 6 0x194683a8cb88a0f328c3288cab196208f46598199148232ba066c24b0199141628285069b37081c1de8cc29b2f08247de4d159a2a32ca6abc079008104966ab81251966347410f4d578406011c6cd8d5709e2365a6abc047040601f43319017064e355a6cdc07d0cc6405c19384e91aaf355c65141af840606ba6cbc18f1955364685e830e9b0f061c65540038102000a6afc1991955355e20783129a67074c10d4d23878232fa690cf851951347e2078ca29a371c5409b454d8246328a0aec15d02b6054c0f5826b04be1ddc0ad815304d607cc30a815d04ca32b427480190222036421c8d1b19760eec1db8cbf19720ef46618ca30a9a103c7b74d1b82b6329c0df8cad049605140408d1f1986080c68d4d1f82a632a406581a11981347614e8cb09a37011c8018fc71f3a04546514d19855e32c268ac1211945344e0ce8ca899fb077c3974c5986460c9c76a4a0d84f209f45064a0f84f2283a41cc85f1072029c42a4bad9b5a355a5a5cb4b1abe0e0465d4b4b87060dec65c4b138ba60312218c43118b127fe01e83068dcb01c437249e1806e174c1688bac93b32cbc2e88b1313b2105c20f89e093b32c4c2e889ff13b12c4e2e985d11626276420d816f16952c4e2e985d1082e107c58949ff883627fa394c0370e5133a65b890bd19b700341874cd799ae37fc0ca8e3299af066c0d08dd895772aec0cd81a319d12aee55d8cfc996b066c6d94c79a11a32d40cc8d3c96a331e45a84a6d860a00745364cd5814e470c7b14ccf84ee3cba665c3d30909331e1f3841b08052bb60538f6295c7333c57149b195da2eda221c3670abe26c42214cbd867a0cdc6ab4cb58336068c6994c998ae63cb264ac5671b2132368068d12991733546cb80e71a3931e60cd81a30342375a633c0e719ad31960b28c4898c309f47e64c5381ca04d25f2c56f17c908c600e801b046131162b784de866715741994c37876a0ec4170836318c1035613580d5036a140206ac01f01aa475a51ac5fb0bf228d2606c55b24512f5e2e98bd697d72fac6494bef91ea0f4c4644beb864e31fa2d3d0a90b4e13420a6c07d00f630e20a3c147029a08ca589c16f162527e67c491da927b27e40b6893c8edb00f43b68304932705bc0b5899297bf15a41c6906109a92f5e0ef817a978b169c1194b098ba617442a249d98ba62c240b789d8965f17444718879178a05bc59785631e3d2f162e988dc835b06b45274bbd827212825d6c399060d2eae1d08c6a836301f40d84ba78ac6159456747298ba61ca2597c5d30ba214cc2958b2e974b21e442380a71195095e11381a904ad2e867198d87047a3a4a49bc4af0af2147464c46938d2624da5cdc65d0d41277610589dc972f0ca47044b878ae213825b9c3311ce524ee18d893a96b70d0436f90de96a32d440cc81951bdd2d466f1819d1c4507de03d81f700d12cd600e801504da1402590c45908c2036258dc6150c3207c24a2c03500c924be4a2816f125d1c0e85083e70e052c2e13e822904a12bfe2e685cf10ed2bf62b784e495f314642be8f5695e703a40718cc6941f09f450745518ab6451c33b85510f8616843214aeda1264152572cae501ce038c66d4ae5999603a46cd4acd959a32aa571ccbd1a3603946914ad59a3203946904acd9a2a039468f4abf8a662afa501c16b02da280a55fc52b0a422d5255dc19919e12abe04580bc951f022c0644a8b84e20432127c21b049d2a2616483109507008c0204a7990fa11ac43c42df85be097a3b1c0810ec5299625c853709c11d660ad818883031d6453240dd807a03740c04a6d807a06024ccc41f133129a62e0822d845a114a532c23f0486048405e4a638afa14748054a398af60fd485d460184fa28e2279c60109e5297e2e48fec93bb12b4333867713ba133a4b1c57b12c60af41058d6294bb45f42a84a57807a255237bc7190f022f7c23f44a5894a1bda52ac4f109da3a92529c0f701b1293e164830e8eff0cd41c0877e949711e408c90cc85370a9c14d861a8dbf1be436f4a239fd23efc41a4a1982de3ba2382c5650e09284e06985c504c1104e849894a87e3021c1f8841294233a542788e8a9413034c4fac26d04c127ce2b28f6293df030c802408d811a021c20149ed844e094a4f5c07902663f7402049e39d9e42bc19583231dad277e11385f693bb27340b281a703d9275e25585630f021e0c3c287250db219045de49d588be456a247c05f091d26a622f89a888cf1574233457588ba15d24e6c55d155d1ff631587fc938315cc8a249bf8aba41aa4c3c571130d0ebe2e791a8875b0ebc30a83ac936f04544a741b1866200a402040038cae0c9c7a086e7001a000c0d849b580763d3405849ad9e9a15224d5c0a71fd1269e01d8302934b156c2b28af08efb1df42ed499f837a07ca2e3c4690c4502762dc85bb0139141e28385c6931f09c409c8b6293130fa42024987897a05d4270416382c606f24c0c111021a024c7fd497f832a38924bec01f019e475a4bace13032a3942385c46b0e15072e0d481ca92e741cc2a949718c3a37ca4b7c1a70ee125a61dd845492c709d4789496180322dca4aece47033239ea4aac2d1003d10a62148a19084e288a214c4250851253e04380bc835f15340d742df8b8a170c16f443d8d6a1d4c21e8252929709dc14840d188ba03424a4ce8f1d62) (ReplayFast.packedGroup 6 0x3ad67508e2f09e23ad2776c62b04e23f12708ce11032a393a774cf410cad3abe13e88129ae7061c29090ea97b32f640cc8bdc9adf35bc0ca8d729af3103c6bc4d8f9d5e363a773c27300be15cc0fa4ee184e615c4265406b80d60102768cf9105493b3e08c81349d9b17541614ecb8ab615e42cc4ec98956172c3e491f50e4512ce25884b29b1b3abc6c64ec3895614642664965807625922dfc5c30b7616fc2e290810a213a166f385ed1bd9374e17c8c44998b159481c4c8d897a054c27049bf937e119e62f8466927b264c49e4c8b991632322cbc58f0b2e3a12645cc8b01d2038c6624ab98a562ae26c8cdd308fa3bd2674cce900123642666c04300923332133c26701bd15462bd85509d8309ac12f4e77881a102c73b4eaf9d5e103c2058ec09d5f3b0c2068ec89d2b10246c04e9387f20fdc00f4e7f9d6a164c7324e5b808e012472d4443895e15e42214e7b874e31aa6b5c03502fd35a66b48113023635aa6b4d0b31ad12ade2e780a721a5099e55b82669ceb102c1524e73951a2b141748ae69cdb09a412f4dcf9cda373c23b85d69cdb11e42eb4a559d7229547194e699de6164473e4e538442398a062c03d01892e068568b81149d362e204840b1b1539362dd85c30a191b7e02f857323050d0620c8f4f0dbe0d0265dc563197516ae0b7852b0b55391e2b2876e997714ac65d4cbf997e0a42722c2e915e938de7df8fd29c2712a47094e238a7242e270ac4b90d31384e17086989c1f12bc4e14e0985c2059434c4dff8ab6220a6f7c56319752ab64c38aac8e6b00f439a4de1919a029c43d486f9bc221ba6f5c8d710a6029c442494b825e252a6f2c22702de27ea6f1c55b158d07ae0f5819116a1378641e80a71115377651282cb12052be62b1855b11f12abe13e8fe68c4709f4311496782262aba2d8c56712cd072e2b081ca83ef158c57c40d1808e07da00cc01901a1015e26180568b5b16c42d64bbd8c562ef2092c45f024905f60ec817c950701c454149d58c4e27526ebc0fd1951036607880d895eb1734814497d84da25f24cfc26f133d27ee2ae89fa85ab157416a4a018aba2802068c01301a128162b08a048d9f15a436747d78b9e2bd20a8c56b0fad02260a8808889f7116c27d4aab953e11ac55543b1877e0ee41d84b1b82f605fc0aa8b1a98a717242e789f6955f01cc62942a582362aba14cc299054a186a62cced1065231626e8d0a51d3d16b62db85c30b7a16b26ddc46b213936d60088db38ae63ca2259c4ab09660bc26d6c57d1f65366e2e4863098c311ac6304d878baa42247c290b8852b164c14a4d5f8a76411a653c565194d275e2be89d721352e4631584611721348e2308f5e888b0fa47e9844514b7027c52d4d218c423d542ce4d1f8ae6002c8d54d1d8ace297a68cc2e1207d2ef62308bbc977315cc5dc4d158956270a689c5670c0929362b9800b1e5922be2e990a28efb14940c38e448183156c06046dd8af615f45ac43b388b615bc1ba82f70765161e08c81170ef90fd62b1857b07ea26fa210ca4d0b310f562be86dc82a30f54210815087ab22b420d88ae85b3161c1ea88ce846308c416c4cc38a42272a660d1f10f912f3e2e68bce997f3db411f4cbb82de133a65cc7490db2270a5e2c59f0c821a9a411c4171045133e2e7862f0bfa199c3558bc5099d32de2bd9064996b09dc7f34cb3822a04d22d5c2270b5507062ae81c095fb0be457e480f8f02094e35a85af101e094a182c03b23460c12658c9b905d626ea657c84f11a6029c4404cad877e0edc1ac4cab821a00cc08540d981260362654c03300c516b616c8318829743d40a541258b5a16d409244d182de134411c4ca787a61662652c5cf1e5d2fde5fb8e57032a385a5fbc19b034237925b5cb6b034232d45fb847b1bb92fde0cd8de096d72dac6da8e1508f6383a5b5cb6b032a36ec23d8e5296d706547254b6985d6439a58fc2730215134680d84d094a315945284ab7a1aa097a538cb1f08d62ce2529ca4111ea235c20b88e29483290453888ce9483109488c46f58c5609c45fb444786ce30ec22346dd8ac6146425585992092133234cc5710881198613980cf1e8e076408342418482102c311465185c20d8c247454d84f23b82283c3e705d6100207ac0f501390eb62b98010840b15cc36e42018126294a0ffc2710579075e04086d0835f0efc1d6414ba1de2ada0a4c1d50435003e0078d5f1482003e6578d211982003c0a48cab0a06063a0a4c1d7195a052c0ff8149197601f4657800f078a0efc1e38cbf1972330c2a680470cc21a640d741d7832a348a0a4ccaf0772003a092c5731e89003e65b8149043e086c6c381d71956346465380790a0e32ec0078cc307920f0c1008cbf19723ee402482051a3a32ca007c207032a32a465881d3053a32b468a8125001e344a283cd19194e01e41de83bb076e366c6618cbf197204640248fbd1f72347c79c4201877a0f0c3288cba83af086c30c861502bb1d647c281f2829332dc10d8507037e2da430b821f03ae07846568ca9008e05240ca8cab19623cc414e8ca7022232cc03c8117040219840c781890d32057437a8ca496d3087c5b58b69055232c26c3d04b1b0d34860cd81a11a4232aa691ccaf1a6632a20d7c21b037e06ba689cd231971329606b8ca48e870c743a14ca38ae6086a520cf851a25))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24524b2ceef0a663bc478b845d04e63ed42b880830bb20bf415985dd0ebe1ad4861809f163e02fc7f28fd9181a0ad62b28a20856709cc15a81ed1f4e0aca17ec45d0ae209cc06982fd216e49544b28e9304590ace15a82b30b053c7e778845d0bf215c42e98f4501053c5e4b68fd885fb117400c80d314d21a6417e82f520ae03548cb81b521d93c1692c8a5b1fa53bf605391890bb53bc62998ef11bc6297a778c5330bba1d7c3518eef05963f64485c55b0aca242a777cf6d110514e67ca8882867314e419c4ed79bf606747324b15879a3e024e1ce8d1bc6154c4e18b149dab18ac71e497f92fe37ca766c55b1f953b2e2b1899a82bf262c0af4d9991da0d9c4644a3d91e6148c47849cd939a42ea260c159098128ee51d8523147928a601a8d98944f15945704915944e148c514490f86ce3b1a486c915121a0fbc4874ec7977e3c7c661491587d20f9c48a4ccb88323bf21b8c37119952d9e257857916cd1b7e23186de899b14a426645df8ace177a572c55b22052b5617288c291572b9456a800e8c5f18bc4554b998cba1dba026cecb009a2e62453c8a707552bc62bd8af09d7f15ec47f4ebb9d7e0cdc1958eba9d7b22b478b88b29d1b15ec8b74e718bf2423a505c27d04f2282a55acf051569393e2b2856315d538f62fc8f549c773d9c4524b1d88ca450a54bca9714e2146458e4a9794e214647a741cd839a2a5a6c1cd831d1a08f47164d939c7638f25b9cb73066a0cec73844a18942129a6aad0c90b122fda645cec706623af219fcd93067e322a5d6c187109d2d2e5a58bad1aa9364e645833506763b5a641cc831b25322e76a8331066e3bc255aca9107a62ad2458c19b0312393a455c8ab07a622c2566cc8b032a2b32331c4730c5e17a477741bb8376198a317c3d707a22302277c6291d9913b6868862e89d713ac27684ef1d4d13ae71484eb1c6938ee19d83351c753f6e71483271c593f560c38acc9dab3b6419e8ed49c4338840ca81991bd9383670683271c1539f626d8c5896e72dcc73e4e3d9c7a0cc47244a6d89b629b271fc3291c7d3f3e72083271c913f2e2b3886a8c17182c0cc8fc79c7a0c8c720446788ce42ea7e2c0250046003a250c3bb094110862bd84209ba3374485290b08b2f165c77f8e830b263bc27c5c33b1d5518be3178e9a9c8b14dc8234b29895a39120e0c5cb03812c36235866095672c4420b8b2c95372c345538a9b082e2aca586cb0d22a610645944b0da24a2c32317c3231d411696174851522b913362e6862f0cce0ba426685a51f153efe14482ba9f6b17e422e88ae9cdf47dc2ee4a579dce4164737820502aa00f41688a5712fa3ed27dcc41f24593ede48080a712f53e5e13e9138880b169420241fd87a615946538ccb1fbe167c0fe81191f2d0e5e7e990df013e0e5a7d5c96d14bd3ea603e8040998b15ec66248a7877e0d6231fc55b0c61020e299863f0bba1d7478780828c7f303445388830a66176c3ae86ad0ebe1a8c13c863e9f4b05bc8ed4f998b9218127cac55b24593e464788f8f87a6231231fd1db0c7e064c88f494d842625327c4c3550a893db62ad8fd88a5b00642964f15a2c6226a6dec1991b793b160cc8e5c92ab39bc4aa8204926305bc0b689308eff01c43bf49df8b9e277a761c4631e2924de2ad89368a47156c2914be5999a2f92691c62b1a45361e2b18ec296d311745b4401980360062666c4bb1ed903fe0228ccc81eb03fc07a4a5d8ab629723bfc02d0efd275e29b8d868cc314ac4eb422f845e19820ebc11903ad28e62b18a388a47148c52f4ebf9d8a0c8c75f40838bb2073c53080829f0f0ba417388ba9cd310542538a528b2f165c7344f7f827211844c7809315150e5e17083968a27144c3e14e4d8c1218340f64d9983be0192663c7fd069e2ef2633c0a7198d2bce2e285bb210239322dfcb1d1e9d16ce2d985be959b2b345798c671b3129c6538846922c93dd61f48fda8a87150c1c54f718d421ab47a84f6f84e622ba7b6c2f71889378e2b28de29ed712e428746438c8647e24b5c5670aca25aa7acc4610c563d62556c5711e8926862ad856713410a862b88aac852f0a5c1504f69855a128a7b3c84f025e23c237bc6f711b93d7e2af836723b13d760538bce9eab116430d4f4fa40a2cda7a5c27121093d1e61487809e7b07b46b581f09807109c439441b90ee106c43c46f7883623422cac5ef180640022c5c46b0b921bdc31885950b16408a788c46b083e3c4279cc20b1e7118ee112863a9d6709247594f3b8af6329a79cc2751e51203e13e85c708d2030c4074aab955611a42378aa09e63017c231810c9e5b038c7f24f298c5604e40ff49dd8af627725c8c13917222ef21cbc463072d2736391865f13993c9e1138a049e4b092437a4f1d81be043a783c2731e0d210678e88409e4709d46524f1f83061cc278ec0a710e53c5e17588aa8e5718147ad91db202a059404f8ee71766082c3954b0f8aca2c3a78acbb900ad3c4e293856314bd3c362b991aa872f09cc02f848f021e0d8c1cb4f0b8a560cca784c22515d93c1e2b9805f03e52776320856313ba166a6d4c5630d3d32e621f8da8942709b45098574983f034c1314b6984da307a283cb69232a141a3a7ccb9194d0dc63a78ca6837706ec1b84f03a2122f9c0da8e929dfb0f9c5e74ef584923bb2779c4652189) (ReplayFast.packedGroup 6 0x2e6e50384ad02de33045034af380163dba554c55b24212a9e90888f8954b002c7b3817a954741c47898dea9543136c1804a9f9ada3882549cd8b1b191c1e235870723f12a1e21589d507c207ba52dc41710f929262e590008ef3011c3bc4a159c7e3f3a045c6891f42022c06489bd887211ca226c44d08e5256e2b38f5c86fb17541be47738ace1dca483c1b522be0f744aa47498baa40aa349c21102d64872287c4b90a6e17547c2850e8d2343245fb4413882632d210ac2151379166e0b28a3c8a1b148410981870d261c6a10ac90715262a844ad8215154e00442cd421588c20854524813912b618a4138850d154a15f43488aa30b9e2a9c2578749142a2f045438f5f153e424404f8b9a8e93089c3a48a5b1f5d2a8654989070a1a2a942be869115462a8477085fb0b12285413e8c68954308545248a930c521a44551890712ca2a7c2868aa50afa174c5508aab08e62aa45439133154d2aa63148c990b12327a549c50d154a2aa42918aa6920f241c54949738aca1c42483c9070a1a2a940538b9b154d1d262b081a912e63fa210acaa70ab6143455285790b9e148410a469182de1434552863b830e20ca286c50d154632ec4de459b942a0ade10982b68a1b14344ad8567023e26f2286c59b0a6e2aa47f9875f0d4614340b291db137914362cd853715523fcc3af86a30ae2143415989bd15260b2c483805f077a0f0c80f459b89722e1c4c38165137a1da455485d503123daa289c2172439143655389bd15e6144c105821312b614341998aa28a1b143455484b90ab626f42ee875f0df218ec15986991dce0b845498cd5120d143625c85d50a6e40bc7c2850c8a272bcc553855b137a144c2bd84b50b362aa43a385d50e4a45cc55184b91fdd144e5798e1f149226f40c28759044a2a9c2ad857b096a144c2cd8aa904ea09f43a38749142a1c9435186911cda45cc38d81a50b862a8c4ad8165205d2bce70f8a49154e26f428b85330a562aa455185d10baa12e42868225030a1d64005851304ea09f450a8af31cd9144e289823e9c3f2a9c2ad8217137a173c91244b58ab614cc25a42b782d6072c15b89329b2b10242078d949c1b0c9c6bb4951842e25425cbce0d06762e5a4a8c21312a138760bb8175003d35de7e28040936726cc0d18ed2936739e40cd8e1e8ed739042058d768b671dac0d1819b1c3914160c7850509fe16ca498c931136605ac4a841ff8c5207fa817c537170d276e4bb816b13b506e600881b8a0530cfc1dc906c9b8f0cdc6e34595842e1652528c3e7083229424f9c0a713e53a060b590089cef15bc8ab4df5877e0ee47bd83aa9b1f18ac6bec5d31be935ee43681a911312e6e6618b9b202913de28d84ab09ed35be1bd86ee99b719ac31b840f19b60d920acc98b02b10e466b78e8083870e440e148598426085c42c4d6f9cee35f42048d7a9adb35bc6ed819d033235b2450c279114135be6ed840d1add362e6c58d8e9e330ee4814494d842e25326e3c32b1b8d37d62b78f18947728ec6fa422d88ba08b2501ca0310d902461e48090a05b15f4657502b8a6e0e52814c3c50945408e20a8b9114a5408629e8394a03b087c0fa501b930e007c0bb8be49f7315c425e8175088124b67dc892d083e16347a950138bf2116c786500f88ca3d5a16bc3c5077e0c6416b84509fd73fac84d4b33957a2ccc58b856d15dd01362ed87650c820132806c46520cd40162b385210afa4012803c567200b3e4c3b9500388d6201a2d6c5ad1ef6137a403c47f100e426a15fc463057d40062e685cf13b53f3658b80a7125519461fa865114b927362bd89cc971711ac8db8b8b1f9924fe0b7893e9ff305b40b788549feb0b741bb46178c12185c16049c785d2271a7f1c57d0e2113362b184cc9fc30f5c6dd4f479e8e47e2777c57d0c850f3e1e784109ce7130c73982eb1ddd3f762b59252966b06d459a4e93877206ba398c7310f023a4a02dc46300b645527e5c05f04e6118c5d98f8102193976231805b22a137ce72e819d1be53ed61cf8fa780163d627cac3b9078a1ff27c0c0930a913da62a49182852716d41494f65803a3d924f6cfe914b627b20e2c1c514113d9e0f389809eab05ec51e47ff8ffe166a480c9011dfa25ea7a7c5cb0e6d3c862358fde9e3f18ec51e4ef1814e2bda120cf0f0d5a09022b4c5691e112ba67ef8ae89ddf0b9c54c4ebd98d60d62749d09b08124362601cc0310ed378e46188d105ca22ca6e7cf871d79345628d8d149ac718ac7b449638ab6258a2d5c5630b5521be070886e963f11946e74acb834e3c8251ec533147914b622e852c947b0acc6ce8a5e94770c8c6fb41d184260742510c27104920ae24e1c2711ce125961398fb4922b156c2b288c689c3156c25a43739a6206746a242fd8ba613842de861a856b156c15a42b388523bc40418f170ae2174c0058f59056617642128a3d1c463df2159cf1705fa1a6425c84a90a66176c3b286750ebe060c2b88ef104e60acc6f189c31d1a069c8e38d62856714cc2ed875f0b923bbc1128f1705fa1a64254875309720acc1f4837315ba148c56d42fd85fa10a66f18fd885fb0b8415985330bb61d7c37c90a121be0dcc56542b39e2e15c477882731dde14cc2ec845d1f6a17743af86a30d6a3c7c04182fd056625942148fe9013e2c7c05f8fe4885310a47118a3b084a)) (q (ReplayFast.packedGroup 6 0xc6c7a1800d0c8a3ea2006c6370cd60c3c00680bc800b38b46db80971c620214713803b0bfe0c6c0458005016233aa002c081248e32a41bc83991c560f6437986f10c922dfc6ab9051000a37641b681d907924132045ce2d1b6e025c71880031c5e17fc18d80e1019233ac07b8d9f02261d8c0458d748193020454186471fa2321c1f940b1a2420f744254097800638bc7168d75081611dc46d4085810a36dc7168705027902166ba8e2d000638bc23e80810362192c32686390cb632cc07080850ddd000e716827f000602ca042c379070632a467540038006389c6db85ff0636038450b8ceb01ee367c02281130db9000e6db80851aea17fc1a28e2906a60c6c001840f1c621c9c2398439022a038433c8a8f1f02367a042c5ff068a38a41a9803b1b6e0c6c0589121010a025c6cf8d691aea000c2078e3108e610e43938679019203946758c6b07322dba393c64b150633ac2528ff119ad09fe71685ff06361c9c713803b068a38a43a8827f016238c40428d75081e3ba41b247519c5a01f471480e101fa33ac54186450c8e3f446438e2b0e6735d466d872b878238c2393c0b30e0b038407e8a1719d51b760408029036227ac322828b0da21946107821f1c3518b61128f71202917fe21782d91c5d17868908d9e8aeb37640ce821b1c350fd60d8864d0cb635bc28940d98cae0fd47a08db7054a03646cf4513877e38aa177c1b106f60b1c17786468937375c675448f854a367a156c329081a06b60d68a8285370ee4714417d80fa2ffc600848f05360ab47128a331c3212942c184db02f9123e01b871d0752306c2c144378b1e38d21fac40d00050fce1e08e2a87bb03946cf43db8b26386a1d9c4db0ed90e161e38e2886cf32340c442fd8b961f9217bc4ad00be30dc1e68650857f174c15f42dd8c5214f439942a78b123ae2131c5ed05b2388212fc16f0a25091e7dc89870a7a49520adc5d5086502660058d7d0ae2174c30d801301be026425c84df073a056c1e3842f217d056e7fb857b01be10bc0ad85331bd6058e2ea84e682b73be419d8efe81bf21044564099802632bc7fb8579001635f406f858923d6026206fc013001635f47fb8caf0af21624657809907e6179c16c85211dfd02667be84371bd614cc77f40938ae2261c00990b90126062c2c4902d17ed024e00980b30ae242e44c3818b1aaa14d469881951a7901be6f58caf126e3fda009c5d3149a01bc5d982731e62024c0098ffb1e0d004e06f85ff00de2ecc1398f310126017c2e980131c3a0bdc1d9848f05ba097404c40139dce004c10f40df80de2ecc1398f310126004c2db89c102c6037c5f286990bc20bdc00f81b502b62df40418751048e25fa06fc06f176609cc798809300be38741d980df00de2ecc1398f310126387466685e102c6004c483862c82c7004c10f905880df01bc13985710ba6058c005849a82c7004c10f828714ad01be0a08013802601bc26d86de80df118c773806f176609cc798809300be118c2b88f6880df15c42e981628027017c23182730ae2261c666901b00de004c4cf84e505fa25f41538fca80df3334139901b00de2ecc0498f3080df118c2e9857100de41640b1c00b055901be02f8ccd02ee261c231857103a6174c0378163053625f20a5cd8b0296281c7e691d08297335452183db02960042102c2750a01052e503825f16aa158c2e583db169e3354521814b15de098c1e98b5920be1c140258367168a2c5c5b4809f0409098e12f90f116a9097e1ed8b4f07ba2bbc1e9826319aa290c008825f036a069c6b68b590ab6181437d8385168a11740698a6900321a6482b8b32870b18cc3468367070a384c60443dd99aa290c1ed8011029735b45ac855b02962a043958a0684c7281c0b28d6d16b2156c624425f99aa290c1ed80111ada2d642ad8a0704be3194783425f8296281c1318b590ab62a04791825e84c7052c10b8a8084bf0f6c5778cd5148600446b68b590ab62d3c136825f04c6281c2e180d31f3e17f45a2868d0d56476c1b38e090dc10f6e50383db029609e454043db82962a042e7846119aa290c13683dd168a034c64a89a307b62bbc2b28727024e32ac78185cf14d50f761ed8aef16b20d9c2a843db8b9e052c5408c951346362c2e78727194a17f4093820b0d562ecc6ae8ee684a7159c740422d88d2030c12942058b9a44da0a5ca07029624ac1128d8b1735052e36e8b591e4a08142e2814b169e08b41b18574840b052c36e8cd514863304137825f04c228240da80cf168a0f6c5778367040a18ac11643db8ae60f6c72e8954840b1b7466a8a4314122d14660826f04c202fc0a58367088e08b4232813907be41a20a5cb59157a0814660822d0272052c5798bb2845b1b7466a8a43169e30bc5a28a0901a61714116414b957a2bbc1e88cd5148617ec660826f0c5611844578b55029639cc1fa42058dba33545218cc106c6284c5ac8b4506ce2bbc10283cd07ba2d3c29a855b08d2484236ec27516b21b742ad8d8c8aeb33545218cc10aea2d148998aef07b608126c6ca070b9e3dda6c5c55b16b1335650385cf16b2156c66a41d18ace07426b6c5cf140d101634b840483a31c6c0b586a70212074266ac27d0dba3dda660c9a316b2158408f8a06993f173c3024c69824e2c3a5cdcaed162d2bce5ac809f0c5611845cd8af316a9) (ReplayFast.packedGroup 6 0x34d401c81d71f7a1d543438fb101c2038c09b8d9f012e00ac0028ceb005a389c73d803700c238b401d80d108ca2ff41678d7500da38d42c9858d1c363cbc5af90e903c6081201cc0391ae9025e0158fdb0c9200ac71680810046250c69a403980560344716847b0102046401c8e1b012e38d40368fb10d16346a036c0231a6a021c03680d0812f00ac0028ceb005a389c01b8bff180208241018e251c323cdc0ea83a9074e0a6410e4039805638b42c980391c6901b61b283848073008c69a808701a200ac716847b010204641078137078e1a2c7148fb106c900b601d8e2b01a200ac716847b005900ae03c8d750056008c69a803b1c56034408c8049010e03c45b8402b80da008c69a80dd1c4e00c4068802b0636010432283b9016238a2015c0dd00720374015806d004634d471380310082192c31c842f012e038406f402b9c4e008c69a802b1c5d03760688119004634d406e8d7501e226dc7d8868b01ee01b407240f781a235d407880231a6a021c01d8e2b0232012403c8b7081e3103c14d40e582660a2c32840dd804634d407080e9175633aa06cc6590cd1034671883c501a2022c7ed40d1804634d4718802500f2010432283c51c5235d408a803b1c560b2431b8311009203443684005804634d4074800481a315fc064c3c91c6902f629586348157008c05e8d3480770edc6ba83c11c62008c69a80870076389c71680d9063a01de1b2840f0ce6405c3ba403b804600ec67583bf1c520edc71680771fb635dc3998644807702ac6288353069e38b401d8e3281571cac1b183b71c5a01f47178e2b004634d401283b71c5a0cec02086450c6e38ac1df83c31c5238d4204857d062500ae19a83ff115900160118d35017a032471680231a6a00ac0558e2f01a20b4407280050dda0de40df80f701e200f406e830309b60d7a07bc3bf01a103c60df821b0b05039619280d9877e38a2068c0ab1c5e38b40118d35005638ac1bf833b000902ae0648e2d00ee008c69a802b01a238ac1bf8c87000a194c18d8fdb067a199416783c51c6602ac71880290e6a0c642168dd90b0614dc0b7821b043e16fc809830081a338b403b802300960efc7148e0d0c8a19ac1e08e3106ca35d2064ce2d142e389a05ec0871ae9025e24c80971b6d02c666d8d74812f11d42448135023238c2019c07f032d00a6716803300521cd471682cf00a60efc7158097078e38d47bd83c517fe30042c98e1b016202f418082b30a6e2bc205ec45f19460ec2058c2cf006e31cc181845f1ac6087a04bc37906fe0c0c01b8cea80a738b41a380339c66163c1e38e34805b06c48208d6e8053389c716847507e9008e059800308ea03840118ceb01fa03dc6db8d9f022600b471380291c5a020409a868b0c9206c2014c02d1c4e008c67580fd1b6e03dc6cf81130006038423a802900f204d4345864900720102016c02319d603f46db80f71b3e044c081803301c2000c01683b91c5211d45ff8c0100f204d434586390c92014c6ec9051033a0ca470d8e2f0e7a1242029c72f19fa076470d80d11c3100b60118ceb01fa36dc07b8d9f02260114070800308ea38b404081350d161a3c324865b005a1d547ed9051209e08346ec8a291c3500b60118ceb01fa36dc07b8d9f0226000c23a80e11c5a020409a868f0cb61a2c324810308c2300401690511bb21c748ce904f145212941a38a1e805b0b3c0118ceb01fa03dc716810306360cf471989a70e6a3cc42ba4023800611840708475009600b471380971b6e008c7168053063602c47ed8609059e0ec44d3405380e22a0c064864b1c6218e476740238046367c07c80971b6e00b4713800317fe30040298e2f069e12441cf830109b2137466b405381c20ee471483291506192c31c8a4b0115008e04b8db7004601c40168e270006038423a89670d161a243248fd11506014c18d8379135902c683483c51fb5025e070800301e204e46cf8d750236025c24684991c6238bc73a866d1f422a3c21f83b71c55025e0388043010a38b4038864f0c8a321c5418e2b077e3f6a042c11b03661b4463e827b04960a04712403b878610da016c071000600b47178d7505c2038423a8a171c5a12646db8cb30d16192454180398772414a016cd75005a103420580b11c5100b601680e100721b6c32a831f00a638a41c085128073038400184751e8218e41528cb31b3e03c46db4005950601c43bd400380060edc71580030bfe0c6c6ba800506aa0d2c7178e29081a00ec0d68a4f19d61b6c6548f4106f20a945c08d9f08720802002cd751c56001471780850072335a002c0030bfe0c6c1a48e29012e06b45278ceb0db6129466b8f41000a3f2204bc0030bfe0d24714840f011502166ba8003010a102c045c3bb1c6102166ba8e2b0bfe0c6c01d80850c8a19ac15285e0810b2a0c2528cd71f9233aa01dc03b1c4e00a42ff831b01c21dfc67580fd01ee36dc6cf8ed11aad00ee00185ff06360d3c1a18e2f1c5235d420683b71c5606b45278ceb0db62eac7a0800581ee123a001cd751c5a000c717800508fa36dc04b8e310bfe0c6c05e8e29081a036432b84391e820a946cf844f1c562e040d68379093500166ba80971c62000c7178005081a0f147144005800a0214713803b017a38a4045811b1b3e03c489040bd812e02c61e28e308117000c7178e2d0bfe))) (q (q (ReplayFast.packedGroup 6 0x6f616d8781098e30a20dbc26d235d06ce0978412835b173c689816b22d9065e0c7800c82fb162472b40858df216bc042415185ea40fa08ec563144d039e2b3863280eb05cc2568561044e06a42f78b9d05da1a9c3508031021219dc7eb81510396154c2ab877100ea039c1c08209023a3f0a0b1cd650662356a0a7c5630a5605bc8e484d4826f35342f68d6082670b9c297816f1e7d04666e683231b9103062bd8706817705bc47d406f91de237479088c2809b046405d887f1e26221443b80c110ea0bac2b2852b009a0b8c440857d00dd046643980bb026d044e10b8cce8177044c08c8c030176221208cc11910e2085c06088750aca04cc4428a7f03d104ce29e813300990466026814f02322bfc0b1885501760b8c440857d200d02ee08c80ba82c715c40be88730a6a058a0bec8770ba6053c314826f0ae238f443d83e9018221d417186251102110c4414163829e030403b81631101053e06088750aca3f64442411b9a462ef41e6900e8227053c08d8113017702ec0b1c0c110ea21cc1e8856515fe36b20a7c11b022614f402682e3085622040c38149831e394208dc113023314d44398521009a0b8c4404113910a14cc29c888481830464442841b0226176c789887f15fe1d8468988550ade174c026845f00163d1443882170182220a08cc04d023221cc08d813790fe21dc11b84cc823721dc026811910e608dc22f8879023622042be830d026e053c16b81490bda1624772414f90f221ec3128feb0e190526439887905ae2204186857d0b123a9a09bc879023221cc08d8881061a147c2be856f0b5a1624775411988be0b8c1f089d508562204232866110fe15bc17c88a6809b21dc43c8a5b14f221f409b887f009a21cc1eb863d100e221405dc11b1101013609b887f0176046429e8379009a221209bca7910ee21f478984d3110a21cc05d853b0cc2220205dc11910ee21e452d8a7915fe21f405d87370f0244b444140bb86f20c6c1f3878f10fe3bdc6e98881095215f44e288831e8e0ff43c0855b20b602ec37c8753058e20d4115803105e1046643b887914b621f443a83d3023104ce12286e282470bac25585191b0e141c3928730823721cc43c811510ea2bfc43b8565188215b208cca7f0e0d04562b7850f14c9029629b81628143117c5dc406f9a2a20a485a404d90ea15bc0898ef705f2220408a806f009a220a037c87502263bdc44081150bb61d7c0c186f90636130c2ec85c90f1e116c231887b10ee20ec1f48fd321be029405084b30ea6220c0378bbf06d2053c1784115882a0be42b791ef08be0f8445341138a621474293887311023bdc43f410388c22bfc22c845f014e210c42388490206117c23086190c0618542e884150856124406f82e50ada1bf4337811320e20b4c29a83d10bea3ab45ad8caf0bce0c2c25c8f6b0a0a142a089c52f02de1b3a081c4610c4e139c2ea846f205a25ca080c0df195e0c345d240fd9b3223fa07ccce7032a33c207bcffd196503ce4b88dfc81e339ac0ce8e0081cb06543b540e389d62952020cff9008103762bd84630ae60bda068c3e713c903362fb84c5080103262e98aac817b15bc2fc85d3002600447ac80828163156c2bd8c908157061c00640979a5e065469d408b814e248a042c3e9072d020673784f480fb06647354077a1b629944eb803d204901c686d834513ad01b60618fe480d7159c08f4067868e3dea029c16d12710106433816b10fd00ee2ad8567132d00e65f88037833a310a016cb510b0614ec13140298052068c0ce8e1680533a1c0d08df0804b086c30b4023963e36442eb400d8046389c00680290686014a011c02d1c5e00a418d80231a6a0094006803b1c560ffc17783b91c5900b6014831b001a00ec7158349069a0d147168e331c4e01f41bd82c7017900a60068029078e02ac00683c51c620ee47168e351aea00dc01683da806f048c03e8e35007638ac02480231a6a38648268779040619247ce894316fe11bc1e8836e805b00341e28e311aea048c03e8e35000a36dc01d8e2b009200b432286490366365c71282a316fa0a040668d9e805b00341e28e311aea048c03e80231a6a00940028db712861ddc712820907a2086c0a481bf00ce33aa014c029005a38b410a833b085e38ba014c02d00520032016c3b9001900ae12d81bc801b35d4714803b1c56008c69a8025005600340168a4e801b00ac0118d35004a00346ba8087007638ac71482c900923f6c1de8e35077638c409183650eb619b4339814516fe405c1b68315209a16145b8807b00e2386c67581d5036d00ae0068d751c52103c718802b07763f6a015c0231a6a009401d8e2b1c520b241dd8e2d00fa010432286370d9a2a241b68579019100360118d351aea021c714802b1c5a0034713905300ee022a016c6db202e3d04326806b129d00366ba802b1c5a0de4714800d19d600ec715802d055a38ba016c005006e36da006cd75005638b41bc8e29000a36dc0118d3517fe30045d580f31b3e046c0168e1b004a01ec0068e2f006f0d3c518400d86521034020800d0c8900b65d580370e7a28aa015c379007638ac0028db706fe0dec6758e27006e31ac87080e10202367c03e83cd004634d4043803b1c5600146db80491fb60094020817d010a1912002c0d1005638b423d8081007638ac08c80490046) (ReplayFast.packedGroup 6 0x11ac75483bb1d61083646988f1041a22d2187c4ef0562237a181c0a7108d0b2629e88dc856313bc0cbc187032d092e05990711acd08ee2bd8e9c839f05ac4c141c19eda073a0ddc493019106ce10b88a282933494158412d833a37da094c8f71faa2132061c0c30aca3184061856507a606cc2c0847508d605240e08473077610e411d812d02520f041e28c8518ea012416481ba847711d40e080c307760f4c070813d17a1070606183790aca0f4c0d985810afa11d42358149191e0f8c18d81c109061c641dc83b70b5e31ec64489ef05923d2454441c188ea0f8c18d812d02520ee41db8c7b19120b240248fba836711ac8fc8f570f0a19040d1859c829315ec388814907760f2464b4149993a0ef464740c3836608ec0a481b30382158c59f8ab30186469c2c689fc8383292463041498292172c2b1846b0e2215ec65d8882829306cc0a4820108d6070411d8b1115660f9c40d8a7d202626747ae8882847711ac2ad857b14921c420e0cb5715ca0ebc25b41b3829215bc0d982f91dee08ec2c4824b060627143c087870d6a1be435f81c111aa15f4235855b061e3bba181cef70b120be42b7846b060647e43c088fd0ab618c4187c4fb19390c0e77b857b1d1a173440d917120262684630424b8366052477b846b0496203c5a18b030ab615ec53d424b88ea11cc0a481b31dee1624235857d138a32743c087871e1e1dbc35a86f90b5e1afc2ad89ef03822c1211dc14903663bdc100814b138a1e043c386b50df21afc0e08ef70402052c4e287830db2330c58c41b3829209f40d98dbb045b0f5c15641b39fce1e243658781045a080420b841d1296291c4dd8a95153a488c809856712b1052611d81b3029108ee23586230f023d3c4614237883a1c2a0a4c23b01c208dc0a48a4507ae10740608a58829305242ea853708ea18a48f54237846e231418188ba8477080411d824b046e052c564830388d6105c18187810c450c0e37c92192142156468c424b840211ac23a8a91156a107423f87190d46274c4d58ac8847708045758e4f0b963182100c46b040224b211bc9c50f021ad437c87870d7e22ec0e0c46b082e0f9c2018f2d090105260e08149151a27143c086a3137226ac5424149838211ac1eb8149083a11fc38c86a3139e26ac56241c1921224140a4c41d046d040e1398615242d03be2bd8b4c809f33347b24031809a00c465d88928063040c448803111120f4c2b2804d0b9e052420a870b111900c6027801310ae00c444585cd1dee0ab408188910ace3e4c077404f80620bc429b888b0292105441e856f2172059425c824b188900c644a810311220c0c2be8149082a040c448804f0f22426c3c087830f0a1be436a86d90c82329c0e0888b111a173441a83e721420fc401883fd09661d4c11d84f483830f5c403414991160bc40e088870c52040c448804f061e139c2ea8895111a061c20b8148861f0c3c167889302062244178853d0a6e0ab444a83d70846201a187c10311220c0e235888c85ef175456042cf997601320e0c88d02062244027846b059e070415683d71552225a0e0c2f10a7a070444942cf8206085c448804f0e2a3a0c20b888a83830bc429d86611129040e17881c105c622540c381030a7a224c167883282070bc40e082f705c6225421581870c4e013c2e884e70b6a0134112850d1432215c44985711e8a261c770888b016606340818d3c85ef0bc40e082e3112a0bdc44984ab009a221c02785630afa1f2410b84be85ef0bc421586270a7a091479941c185e2189c2e882f7112e0c0c0e0856f0626270c443830f12ca215a187c57b061d0c4e44b855b11160ab441e886f19962232187caff009e177a0e0c89711160ab402781c111250c0e181883d009a223c44b82ad15fe013c445886f07d2156c2bd86051eba3ecc37d832d13110c0e17b8897055a2bfc027888b0382224c00988570af6401a17bc2ad11122bfc02788970abe15ec1e88fb285df364c7bd8a1481df0f5c02782130b3d013e02688970ab6222c44683e70b9a145c17882ef1122189c07782e1009e105427385d5112a0bdc302404f8ab6013a077c8970ab6222c44683e70b9a0bc430280ef055a0b8c44a82f7895e1f5a077c88d0a56224c44582f10a3e294444a80ef11110bbe44b852b112614d429082ad112a3bdc17742f5882e3d1a178c8971eda2262177c04d0b9e22242bd855f0c862232176c5c90c7d0b4e16d845f0ba2189c5dc8563055a347c0058c9905a6221c41f822715da226a169c5630a52085c16985ab214e0cc45e242d38a520b4a16dcff9055a14a4261899d05b61354174885e85b7130c4ce86d3193d0b4e445883d05d2029c163c16f0472134420286a8855b0ab445b41ed8b9e329480485fd0416059435e896f03d90ab615682c710b50ab602682d30b9e156c15682d7116a2e6466142d78a1e0812169c04d1e1622ca168c72d0d563e92167c16f00990b1e2b0811f823e0132156cf6d11710a9613e862085371c940b785a6853341c418d8dce850315ac804427f88c23dba13dc53d150d098e2db8dd284970b84894804c846f0f5c80141199b8e0462115c6092039087671b90148067045c019420f81960d9a106c2e5079d081625c902e840717ec8e94201883e162a0f4c5210e9d05a62b2816883c7159c5d841d98ab610820ebc03d14d9)) (q (ReplayFast.packedGroup 6 0x336314809701be0bdc02780cd05de008c02080db02ff08548ed84170d4e234442f902711a5037e2b7853d1895036e0bf816b1072350c0c9818f1a71025e02780cd05de008c31482d9012e036c0d781c31a5a32bc06f830d030e382c0778dde838705ac41c819d1a8506be052804102ff34b46f68101842620e206dc04f0435025e10d8f790c5205ec05283191f060b64156809903ae182a027c2ef1a3e025c0bf80db009d02664d9810118f1013e809862909ce11cc2ea804f05b209bc0d7920b073a02640d28aab1acd06be81482ac81b705fc1778d1f012e180c809826f019a000c31485d103ee02940bb84db1f0606bc157829d03be074c74982ad09b639f409281c305be036c0ff41af855a06bc1dc8d9303322dca0d7c2d9035d07de066817f2026145c16c84730bd237bc12541af8c160ab20bfc2670a76025c68f86032026174400185e502b214f4638817f006a06bc17780cd03ed06be1a581ae83ef008c2398359079a17a4688907103ee32ba133c2ef1a3e025c809826f019a000c31484e7009e16ec2db85d51ba63e0c1b090fb05c20e9c17d801f16360554157829d0a02099c01885ab0251098e83882631d9232ba04bc573202603341778473012d057e0af8188812f18a404b80a5189614f416c818f0bd23842131c3ef1bc2243204bc2810baa025c83880f50a3632ba04bc5d504c605bc0c785bf012d0a0631484e70a2e03d4131816f0b7e359c04b82d90a76063a131c5e91a5d03d683883331fed033617780030c52174413884631b6a03d40668bb32026017c1578f1d21f63b9a066c0f5004617443148db505de173c15880410062089c2f786a10d523f5c34b9105062a0f9c131886510ce21ac20b80cd13f5098e018828104c50c56468885f00ea2352187cb971c160e7c1918e04856305ec1588d2d1a56342c20583c51a5d0bbe05980f50572027c4ce91d0857318a42e88a4c856305ac0b78993125e288c4bb42a181663fec526896084c70adc47c421591e2143443240f584e218a400582be8047008c31485d509ce14ec28b8215009a03d40b782250ac608cc353866709aa0ba446540f5804618a42ea84e70a6e2372011c0f50046013442388bd119608944f94121995e40b429081871cad03d6090862901ea091e29e826309cd03d6090831b11be237428d804d11be03d446e424384fa35ca10cccaf0c7641c2030c035239a01841d191aa83ff0ab45d688ab066a2b8a090c04d02424054353867511be085429289cb11c104860118ba4823709f40184105827226a2011c0230c52041408d82f713d1046e082802303fe048428b853d0a762cac0b7811b15a203745984121804618a4090411b966215942bd8a3902360f4c59341ff804618a40ff84e70baa01ac4c241ff820a008c28b853d0a762cac4c28225140a2cc2082c0230c520414090c4e70baa237a082c517020a04840ff4053839e014c4f341cf82de073a0ffc27108c602e600580b8824315cc2b7804d10c2237449a88e0820b18a40ff85170046237c29b804d11ba18bc470816f1471008e2e884e90046085408282190a82004c2b8800b1eb2091c0c68120843318a42e884e70b6a32640d283e303ff11840f5c1390941069685f8f7b067d04861f18187055a13a4177402380460416026850d10c102764b08ffa8047013401185170a7a0c6c07a809d095e2cb204ec04d0afa18a42e88d7301ea09f45168db3174e2b3c08d809c81eb061c11284ab02de1f24391872d0d5a197434a823f048613d427b81a50242082410c8ce8813b07a45924023809a008c2b8895711b9008e31485d109ce16d427482710006270c2658473013a0abc14e818f0a4215f446d8023077a0ee47218dd508f2246a04ec62909ce16d413884cb0ba2270c05c8c990b6e13a404e81eb01f60a8407a81ff04ea35ca07dcf6513fe0d8204ec5b701f6041404e82a111ba17a433041d993fe0d62001c2b1000506b687d8ffa829f0e4c3b941259f8e0cd41948e3881df0c6400e818a800718a479984ef024a000c18a853d029e2ac459384ed078a0ee41e38f3501de3e2c2058d88829f053c3148f3309de0c3c00183150a7a0b0c2db85bb042a076413a827d035a286a0ecc7f71531053e3148f3309de000c18a8517058616dc2dd83d7029e0ae40ec8b30857309d413e8a2f035b09a473682b9043634cc34c414f87ae053c20e870704ea15dc75483bb1291053e20e8fe08007000c026830f0c523ccc277831d0a7a0b840d6899b044a053a18ec003024a01343148f3309de3dec2a084db063a2ac418f8994863b18a479984ef0a8213bc7bd8003009a0c3c18e81ad12bd0c763148f3309b6000c170804d0b9e13bc18e8985063f05ac6fb83291bf50c761eb841d08221c2c2b389788007000c18ac04d09de32ec47b40038c523ccc277818f024a0c3c29e84db00060c54809847314e2025a18ac3e305b218bc6b04003862a11cc5388002862b18a44b290131369000e0018313832a37f2092c04d061e13bc3148f330586174418985590aca159c2b18315024a2b9c568896b0a7a09bc5468ed50832087456d412589de18a4161812510d10c56562812512f10c4e02691d1061f01342e7830f056218a416185b509de17446578b91062636d464c89a111e2318444a4313856213bc6578b91061e234c4788f91082e) (ReplayFast.packedGroup 6 0x19fc7ad86fb009a029c88a40f9808a010c077cbaf0099018e07780630f6103be41b80ef04ea0124023914a81df1f6404e8461008e03bc3f485fb01f20324418852b02de273441b40f9813a03d610d8f2881df441435c80e98cee011c0248bfb106d02965c18816813b02743ce80a50f41037e88287d8814b1e6c052879681b710bc00140a5809a01240228b830e261af43878671000610545ea86290ba2010c05391050f221e2c6da8bcb0f29027604e879d0c521744052879f13861e2a052c04d0f2e011402180a7175e19fc37d88350f31027602480470fb220dc04e87e9220a1f5435c409d906e018c3d8882d0022034c02280490086011c2bd80992296202c13a805f14260f0c66940998092010c0238bcb17ea2fea031c7d9102e01140218c630ab620da030c831186a20da027d01903e900b611c8dfe80532cd4008401f95ca26940099094801f2e4c5ca861a8007007c31485d509ce000c281804f001e0bdc1f180a5060200a2011c1531ad5000e00f804f001e18a417b83e305b200b40018a290c5e3952001c0030c52007c17b85d509ce145c027800f07c6008c16c80a50c5e026472a82af0c52007c17b804f001e0f8c03082d91e96198c156402d8c52007c027800f05ee0f8c052830100060b640164061800618a400f80a5035a0bdc027800f07c60c0416c8061005b00b414e82ad1916320c11e8d9280c318a400f800b0baa139c2e884f9012a02d400a8188803f18a4011804f001e007c030853d05b20f8c156862f00c608344624063830e0c3472480631dbd0186026809d12ae0274011804f001e007c28b8061118623441e984172005027647b804f001e007c28b8541063605bc46988c51f220bac2b48bdf1fba1bb2030c04d11e2047447782d116d9007e007804f004618a427385b9003e063c04e80fb01be0f341dd83bd076e0ee4030835d05c206ac2a480e9020225d470880db152e122c81640e991de0f5447840df8006008c027800f003e063c04e80fb16a20abc524835f03de0c2c5b580e90099027616c830107c60cfc459852b1db207345868e72803f063c011804f01be007c10d80f506362d4404e8961009a31e41b09057028a055407c83b9077625144d983bd01de040455d83b70152028c4ae8e5b0be62a0a07cc35f03de0f1c07784170b2d03d600f800f042a013200fc62909ce16dc0078023170e261c7c180f507720eec1de80f9020223c40c3857d003d040620b88d308d6390a07cc0f90202365477d4101833635e445840f99dc6066c72040f58ae218a427385b701be2bfc02684df05c2003c011835f03de0c2c1e380e901de105c235870281df234c746852108d63c02074c8cf11e623c41f382250af612bc29084f281cb11ac46740df801e013c1f180cd834a0ab2031c18f0baa140c273400f801e118431481ea801f003c02780230c52018c2ea80a509ce145c04cc301016601341568d9d0132033420c8d591f0e2b52066c8bb0266234204cc04d20e205bc2d281331175018e007804f0046018c0778f7b0772026415681871b25018e007804f0046018c04cccaf009a0ab446288d3044a0b9420c8fc080c7000c059800f009e008c04c83cd00c60ab4066830d0a4a0b8492a8341031a061c3be88451a6e33b45508ddb01d20abc6dc40cd801e0ab40c3818f0249018e0278bab00c600540c682ad030e049204cc00f009e026463580288133000c059800f009e008c31480991e9a49540c682ad034a0c3450a8aa11bb62eb415784a116422b3204cc00f00533164156400f800600a423080b308b2180c171804f004617440078099019a121c0f785e50a7a057c1e28ebd06b206ac5908acd0252210c42781231089033604c80cc81b734ac072840f0812343a04cc00f0052116423082e3031e000c01182af01662d440a4853d04c60132007c00300521184059845905c6013c7c18099055e1254007835f18f20f1c090401f8a42395a007c1650166180c18d85d10bca14f40ac8f6502f643ec4ff801f037e32b401a8219001e2d2c37240998052013c04c80cd87be127a04cc48703de14f41e28f6503b100a631480290941025e07c81a10336338a030c18f17ed00a604b86290006018409c82ab0a7a139c2da88af05260abc14f802305c60d7c2468a9301b6162429e836109ba1874014406185c6063c0018023055e025c0308a9e812f0f141ef8c1880c3013c7b289ff07be0d62027c04d009e117c68f8023009e018404b8099019a27541f08041078a02cc1af8d2b0a2e03d206dc0b31a2204041c840cd809e036c04c809700c2008c05980411a560ab483882250a6a033206dc04f08be0ee41e28c18819b08cc3538667055a0b6c4fd874d11a902660278f950c52013c0308097020a2ef469185d11f6a02642ea84e70a2e26741e6846500163d6402082ad154e0c3c76182db02c23c9c0184099831e15041e2906d077a1a4204bc003009e01842b7862908be09ec01180a51bea174400582a9031e2a7a030c5d102f625842b7800b1eb2000c057809709b6117c2b7820304f618a40528df51f06363c15580d7094e018415681ff0249025e001827b0ade117c31480a51bea3e0c2e884e70b6a0a847ac82a90131013e314804f012e0334123817a819b18a404b82f7009e037c0668003031e0a74011804102fe380c6ef823d1ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x11c02d8bfb00bb011402488250896207202dc049008e1c2402d8bfb05fa20ba02dc7130d7a1c2403086270016018c022804722021fe461287e704d635f4404809d102900ae0158049008e016c387867717f61eba02dc00700561eac022804908961ea2004c0070056018c00487a500b61eaa004c007008a012400480eb0cf61c245ed87cf101a029c3524009800e018c022804900861f1c3f88bdb0e261a145d787ec800f002402e8049008e2fec3a086bd000e018c094405d80c6002401580450086011c3d787e70ff2309435d868321fe220a004c0610056002c135805d011e0264003882b08b21e7c8ce40078092011c09240018ab600240038001008a0124021804707162e7c5e38309224e03b41e882f301b202b204cc0cf0ab6026405287a6819f1ebc40480eb16ee3082052c049008e03ac34086850cee03e2047c05d04d6018c3fc87eb00c6157c030800b0092010c0238bfb0af6026439f87f30d1a189c22c8bc7071622bc1e683d10fa21fd424e84ad201901760318049008e01743fc855b17f619dc18487c680bb018422d802b001609ac2b9919d00ba17041fb80a510562074235808e814b01240238bfb0cbe156c2a891270ede09d42e680d51382204202ec05d08ca018422d800b04d615cc8ce802b011f012402380a5196e2fea02ec06108b600ac005826b0ae64674228808f00ba02963d7882b025e03ac33d86850d063c3c39086c90c3e0a54241408f88b61144030800b04d615cc8ce805d105611ac40e405d86ea116c02480470ab62fec8a5857b0306197c13a874701aa0184015800b04d615cc8ce805d00c6010c04783b505fe29243b7408f879a04fc1de859d051a3382030c8370092011c2ad87cb0b9e1f6202cc55b221900ae0308109005601643e28567173e205a030c02b00b21f14031811d0ff5016601580450086018404780d3106e016407f83c30af6334a02cc02b00c2018c0478837220219dc3c287fb00b2138c781408f8056209c04780e90e1d018601587e901be1ae433b80a51016004c03040a58056037c7eb8817013b1734723408f8056011402480a48057018c04e802a80b709e4022804917b61acc2e3402b80560044022805b08ca023c3ed8fe51ffe188a047c02b00b61194047810d0201023e022804701f5016e02380cf011e016c3ed828304f2396202dc02b011e011c08280450e96016a086c2770219041602280470f6e03ee3a587b4811f00ac04787bf08d61eea047c08f112211ac3f0408f811e011402382550d7219dc08486bd01f60412086c045008e095435c81090086078a082c043008e078c3fc40fb8092011c2b080f98aae16842fe408f80560514235808e819f00ac0dc408f808a010c02387f311221efc07c8c2480b725043e3402b821a00ac07d805b01fe01240218047011e33d202dc02b021a0f0c14280cf00560a0c02180fb008e33ec02d8148819f023c02d80fb008a010c66880cf19a5016e0868472805703ec082802b078203ec082802b008a010c02d8cd10786334c14380cf8c3a332202dc287166a033c07d810504e617446da83ad0242255402d822a824300ac1c786de80570eb40248043008e407c67a80ff036a00ac1de8cff1a0e0eec0ac41058266048407d8043008e0f04082815f19f203ec0218047076e050467b8cd908f61e720afc25b0282041a082c0fb021a04cc1e083bf008604842fd85d107860504083815f04ba3fd42ea87ad032217a4082415f8086011c67d814999f21874679413381f6010c090810d04e601240238cf501fe096c67f814102223374099844d1a0904ce02280490086011c30e8d07077a340c23d8805103e05244154121824204ca0acc61d1a0904ce07d810d0092010c23985e91a09048608691a306ed043607d827308ba04840698141021904860908013149204840098133008a011c41787e71b52220a099c049008e2ea2090c0fb008a010c0b0815902660a146648121032504ce0b0813302b3011402388051122233c2b28c250b9a1d5a0a2c7ef04ee1f82094c7db220a1f1a07dc0fb00be04a440f815908de2062094c049028a200c617880881f703ec22e812902e2016402f804502be05840bf81a5050a369a0d2c045008e0f4c3ee8c250d7a1e2465a880082ff017c0bf83d3032709dc3ee417f84e617440228049008e36ac6d081dd03aa0f0c7388da31b6216446d285eb1b5d05c61db896882c3011402387eb0fb6159434f87c682bf3c0c232815f0fd602643fc415f8092011c0af81251011057e61091610dd1056602288051056111c40f40fb80be04a407d8133028905262b2910c828b01240218bcb01321ba43848c1c826703ec06981208253012402387f3105604965fd86770f0a2982090c0450092010c0238bcb0dd23f5c04c87e7184a1fe207dc0450092011c3f5880917f630bc3a088030d7a034c61287dc813b0274005827301f504166778d0909e2340204ec6270092010c023809d176a3e345bc8c231f460edc1e09068813b018c04e87c70f6604143e6409d813a03ea08ec043008e078a080c1710fb50276136810104da0272080c1010f8e1ecc082c5cd0086011c0f185671e35040602180470f261e343c8910501f31ae408481e2813b011402387b912821f7a031c09d00c61e5c001841501f21e2c138800b01f71e7c26540f981f2) (ReplayFast.packedGroup 6 0x17ec06a40f381e63802084c27713d90416315800b04fd040613882be81ff0b2c49240fd8a6610948e7853881f7159c2ad894681f337fc2f782b480bb01744f140ef8c5e48bc731403b8076109466f40ed9bfe156c0b5890081d714cc4ce8a5e81d3077c51e40e78a663c7a06fd0ab1bfd03662ec8eb281ab09b48ce406182e60182034cf630b522f3a019c11703f600cc31c806881a3156c7db40cf9dfa303457d40c984e2002c6c740bf88be02f600580c8800300043ad40bb800207f2056c0010301029600090dc813b00045b84069800201a204cc0011f39015e2b285cf07a6015a047c27d0452172c1f3846b1fce105c0de8c6080eb32c417389c680c70b8417a40618ad6133a02ec5ed1ba10166580891d014e3dca025cb3b123e473c58240498c2a07b2023cb410a560ccc5a340439bc22122002c005208e063c0cd800c800b411c0c78005008e1292002d047031e37140028187208e010a023c2a31741010e47e857b054d006673b82b2802f32ec58040098086012c47f8047002235ec018886d0ac2013400488a904e201241b188d711ea173c073869f0d2e1adc05f801708c60064476843f00b2049c529844480b3013402388ff009621b42b08011006235ec47a869f0092173c1b18009115209c405f801708c60064476843f01ce1afc52984808033115c22a8a5307f2274200bc04d008e012c43688f50092173c46480fd08ba006400b8a5318d1012e0258ebf008e23d402685cf0c86238a02bd00924463ecc3a3819f0b39012e47f855d0abe23ec00988c88093012c0d3804911ae23fc02685cf0ab6015c89f885280af013447f81a700b223ec009805680b32e1462f917280af23fc2ad81a7008e23d44648bef00ae052c75f855500b21cfc29585350d1a23ec45c86e10ae2346202cc55b0aaa46646534057895e15e42908a5c8097013402b80bb008e23d400488a90092015c0b288ff0ab609bc46b857103e6012c02c801311922f2c3388b9e80b3235c02688531bd62bb46318f9b044602fc13282f080af012446b88ff009a015c02c88530ab62ada02cc8ff002623242af8009115209bc02388f5009a4024178805904162fbc75f8d21185e09d460f88ec80b300244548013119215c4137804711ea23fc0f8804b1d7e2f2c61786e911da3c3c609910880af23fc47d852b1d7e119a024c86d009a05ac0268049006223fc43685612011012647f886d0ac2013402385cf002237ac8694047808a010e429804d11ae0d5c0214045808e232400488a90c56118409c8049008a259400c886d002f013400488a904e223fc2af88d7002e001c05f80d30d7a095c01840458092011c464804511fe0024454804d11da03f446b805700b2052c19c8e15055a21b4172821302d6086c6f4405987d204e42308271177e110c39d873f08ca1bec35b8bbd082a3c1202bc8ed11ae011c07e8009115204e42308271119223fc02b8cc708ca30ec7ba405785c20ab47a68169002e05e437440498092027c47d8009115204e42308047119223fc46b82eb00ae012c54580bf00b223b44c48f6124b1016600488a90272118402b804b151623ec02388c911ae0bac024809f11fe12b402685cf01a600c411380d111c5015e0248047234641f447d88c911ae0bac04f8045009a015c00c8b5d02de339202bc8c911fe157c47680fd0a862622024c8ff11f612b400488a9008e23244c7804b0092235c1758031008e232446b804d044e0024454813908c223fc2af862b11c60f9c57a89df1cd21ba41e6838c80930024454827108c204e408580bf131e012c02388c911fe424447680fd11ae157c175815724b1011e0008009115223fc026805900b621b402388fb00ba015c024404791fe0024454804500b2016c436856104e218ac2e982bf0ade39c42de88ed0882235c1708fb5008e481a02ec04d001222a402c805b10da23fc47d8a0300ae08e40188d7b0d4e1a8411381091fae072c79c825080b704e422f857300be2ecc7bf8f6880b3117c0228009115218ac0268deb00b60bc42fd82691b1e23ec02e8bb90166016202ec8ff00b60bc42fd8009115209a46c788fb0aba01344298a03156e235a02dcdeb00b621b447f85611f36013202dcdeb08be15cc059800911520114026800b01923d1447d805982de2e32024c0750061011e20a8d22808b01147ad8042808b2e8c0264043809a23fc2ad8c9e8057159c08f4009842e1a7447f40078b9a17f2000c0011fe61d7c00480011e2620bc003875f0012220c3af80470cfa01140218565005643fc3d740478ec23e64000402b80262022004c55b1b360002003c04500023c4c3af85af0d6a19f40248043000e1f0400482b30f661ee48828baf17061ed43d180bd0f7900263af86a302ca476c3d940078ace1d7c34d8bba8003001c03187c700021edc02181d0800f001c000878c800f0184003816502d605b402483870fa629943d68ec71105001e1088043008e072408486c70a99000600480010056001c467881f008a01240218b830e261a140774001800e0114024804700b61cfc35b805d000201640038049008e449c4104001800e00ac030862700b61cfc35b805d0d1a1d0435e86850cee002c0318045008e023c3f88c2500021f8c401826b1af9023e003805b0e7e1adc02e865f008a012422485a30ab61dba02dc0070092)) (q (ReplayFast.packedGroup 6 0x4c409582250d8a1b043588f0f18223d4486b9241040e0272000d0150146476c01781650ab209e4112801f136232fc411829108da051c36286b1182200041f587d7099212c44738a6511d1007e02f8083003d017e00f8f1300be007c29985dd0ec2018c2e491170c09018e00f803900260acc0b28533009a11c400f85330ae200e4031800f04e218ac09c8f5912c628d2031c01f0a6617743ae8f0f0eca190401c8013056605dc0ba857100c62b5c50e8add0a46156c3e1925715b609d403c836a80c7007c29985dd0eba3c3c3b286410072004c159817702ea15c40318b3b1122148c3e18cc5167209d4156807982a225f2031c01f0a6617743b2864107a63cec1668a411ea501867e8809880bf007c01c827100be18ac09c853312c62cfa02fc05f131a007c7f9875f0d461c6c4f8405f966e007c7f985330eca1d743208f0f003e00e459f855b1e7613843e1925715b2011e1058275079a295a00fc9f7008e003c030803900f22d1c02f8adf0ae217ec03d8f59167a0f4c00f806324ae1d14787912d1645018e0078061007201e45a3857b0ae217ec03d8f59167a148429a814b055a40fc5918063160d01ee53b8b470af6085c5e9407980be2b7c2b2800f146e2d1c4fb8c5300c215c401c805f15be044c53b857b00ae2cf4230800b1e8901864c8806b13ed017e02f8b4100f20be41568535001e00e402f8b41002615bc03085fb00223d6453b8b070b9a2d1c2bd85df132101864c88b4700c228da03ccb470af600e402f8b4122be004c4c8856700f212a42e184bb097a06dc5838a370b9a06a47d64079801e017c5a0856f09be145c5a3857b0072004c4c880790bf600447ac8a770b621d147878a6080f328dc01c805f1682004c4c88b4700c30adc4fb405f8a5600e402f899100c227da02fc0dd168d01661e882ac807321246f088cd0072227c026810d11b1015617482ac809f156c034404b882a01a2021c00f014100f665d88e6807300f401c8043168232ec4fb4043807200f44fb8921008626442b38f09160d010e01c803d13ee24840218039007a012c56f856523a227da025c039007a27dc4908043017e2cf458391ed1645010e0538b06807b013401e8533009d00f6021803d017e14cc52f855b0095013e51e816514be15944fc89c8808714cc43185670072314c7f6403d9e2614cc4f8822500b100e60018039055a105402688d9007a005c26688e6807b233401e8039055a29441f38003082a013445f80bf1092256c431403d81b600e6001842b009a2364472804323da233201bc4b10101009e46791310099003e01e804f0072009c01b811d0c1e003c30985d302f63cf400a81f11eca43ec2e8814d034606646078c150a8a0c6c60a84e900aa30140d886450c6e1d0c60384fd0b26305a02ac5d30e6a27844ff8c071816017c83a80b7202e2e3c3268942807b009c00785d300aa05ec0aa9011037e2d9401e807b18722dec03c8c3080f701540aa8b65007a174c0bd81bf202200e40138199181e2dd4602807987060cc43724055807200da027c039001e174c2e8853f157e01e201cc00f0ba6174401c853f157e06446218089001e174c309860f02a601ea01cc03900aa013c08e80270ba605ec09084ff011104862e9817b0241015608e8039004e140c2848c930b263282027c11d0072009c0278c7718fe13fc2c98c80809f047401c802700aa13fc5f582ad06b6013c0444055837e047427480270ba60494094812f18de1d0c36b8fd100aa06745c4802317e504be2c9811c825317441248c54824b013c090c121033a2fa2090c593033a2fca08ec00f025e30b201cc00f0346009c61c833d055a145c2c78c470a120d6c0078039009f00f45894027809e009c00781a3007306845ee4037801e2f64007819d032a2fe2013c027001e00e408e8355006d047601c8b09024100e6013804f0ba617447c48bf0804f013c092811d001e04cc094800f004e0d4401b4027807204a409a800f004e06746184027804e0c6c274800f058a067418890170c9a355c5e489d9165e12342048c3e826b003c0ce8c3c8253047402785d30ba20ab409481350a8a326a09ac2ad001e0ca4099c19d186504a65f1832917d90476027811d0ba617441a585448243003c01b4039809e003c01c85d30ba214fa08ec00f007102260ce8bf080f73cf40bd40799886066460a404f825e01e4626803d001e174c309860f02f63d945b283070742013a03cc5d30ba201e462e85450a7e0d2c2748c4f001e30b403d8b6080f3003c0d18c2c801f01e41dc800f00f20efc308860f011204841d84089823a003c2e98301011101e600782ad0ba22c2403c8c7f065210cc64d4089801e0ab42e88089086631b419b8c9a82431ca41d5411d801e2c2203cc00f0ba6174455c400f801e01e409d82af023901e6007821f0ba20abc094400f801e048409980e10a2e0c6c2e882490ba617445e68079001201345f0905102de192c37b88d10c72161c57c91df026904ce308861317ae2602007c0b30c22184c30385d10c1e04cc124800e8267174c2e88aa2825304e48118430824304a4090812f8ba20922094c5d1001104962e8824917c104862998c5c823b18442e986130c0e174430780b30239047e2bd8b52823b2a8c00740d588c20352086c279044a0f9c11a86a10d52090434b840281ab) (ReplayFast.packedGroup 6 0x42ac4414037805e0594299808514bd004e29980370026268452f4013806e011c01480170a661724009805d0bba1d7c31f892901fa2d3201bc047007600a400b85330092004c02e85dd0ebe0bb4441803714c62242024c0490a46298c4a340498a663472023c03b002e14cc2ee875f0b921a8c023403b802e14cc01d804900260acc0b28fd913f237fa024c533005217743af86a30092172431f888301fe00de29985dd0eba1ab47878425238a473c05480a3125215f48558187044a27140b38037015900ee01485330bba1d7c00885330b9218c401d80ed0109012629985c90bba1d7c0248533005217743b286410cea233c00b8e8d00ba004c6538ac51c1e2b1a02ec5330bba1d9433a85891d1a14cc2ec80b30492354c65789cb1fed011e159816501f218c2016c6a323b500a6041802d005214cc2ee875f0d46011c52f80fb1bfe24cc0689192808f00b400b85330bf609a46c78faa805b00a429985dd0ebe1a8c00b8083017e0acc0b2842914be00b46ff80a7121500a6014801b010500a678b80170192020a00bc0170a6617743af8f6d1e26249c7898b1111061be47898c671659005e04185330bb2005c014801b1eaa0f8412487fd1de61bd2014c0eb1e2614cc2ee87670d7e1d7c0238b49005200042348b111e2610940398ae880533c4c0238b49012e28fc02e8275141200a42e28b53163a2f9a02ecf1313322cb2023c5330bba1d7478780a50002011c05a4029941200a42e285bb0b8606240488be6808f14cc2ee875d1e1e1d9432084b50ab6495c3e1804700b902d67898c270f86119413a81c50c01029629985dd0eba3c3c3b286410ebe060c04182711e261764052855b096a495c2bd87c304160f3413a86011442295c014860915c22b2c79e40a58a6617743ae8f0f018d0176789805c812f14cc2ee875d1e1e3c4c5578b2c810b00ec06f4073884a0212030c0a50001016e15683c507763742028c5350559011617282ac8037041400d804500423bd2022c00b0036118403181e10042016c02240218856000a00dc46104e2006c028802103ca02e2010c00b1e520144001813908c209c431580b7003600842f385ed051214b45a880e90311014600d824900431184776800b03ca018a00dc98f1efe02d400a818900b611841388f950c5604e41568301016e006c51d81950019006e02d846104e2263c06c80031f2a18ac09c8f7f055a0c0400d80b5004202dc0df80e10bda04645a88097077a0a740398bf71d760144104811700c1036602d827108c204e431580b7008b28f402240b188320ab202ec57b0a663c440e08acf07a602c200ec57308be018a00dc05d0636189c07a84a308be1854834801b06320f1c86d801d0bda02cc7958ff7053208ea00ec62701ea128c30a90db08be41a405980d91fee41c414c85290af63b7200dc01b0c4e03d483486ff003a128c22c800108be185418b818b164203742f68f2b015632ba06ec31b0b5a036481680dc81eb0f1402e40e993160222073cc5906b20ab206ed07105323fdc29489bf19723b6a06cccbd02c5033e1698866801f003c15040bd801e08c205bc00f1549029600789c28143003c260409d801e0a5a04cc00f1eb102560078ec2811f003c6da408d801e2ee2044c00f210102060078c9880f7003c04a4079801e1242036c00f0551018e0078f4480bf003c30d403982de276a017c017056600bc0098533055a00e449d8ecd2459012666f86308073003c04182b30ade3e9a017c017055a1764159856f216e0b847b68083056614cc44185dd0ebe1a8c01789130e3625ec05f893b119e0804067402f8a6617743ae86ad0ebe1be4213822521421004203876907da0fac0548167032a02b200fc45b0001005e04180eb002e3c4c2ec91ad1572151421a80d8802f005c02d8533009a17743af86a3005e00e404f801e8073003c23085fb00b604e4315826f16c6079c51e402f802e016c09c826f005e027c5b180e905123ca2017c0170a6617743af86a300b6013400fc59b0471005e00785330c5609bc0268f13002e039c2b980431daa00042ee875f0d461ad40368ddc802f14cc7898927044a17743af875d1e1e3c7c00786b50c5609bc2e4857300863b5448180012016188c13e8b0b0a9610f2000c001113e005c01780db003d00be017801f0006105400b8039055a118402688cd11b208942b683e70e021aac38d886311d62ca405e88e6805f00bc45f800f003e00e431480491d862f04473404980920a2407a404988c2347a01ecdd1055900be00f8003085e005e00f8039002e00bc16e8003082a10ac47288d9117e0f4c06088ea805f000444f4017803e005c2158003000226bc1718a7312ae239a00bc04d005e239c46c88e5003e000c20a8629002e00f40478030807b003c1f380391d86483c45f402f91ce00044d7800114ce29bc235800102de280453a400180020132003c51f05590006000869310c5000601c81bf000222fc009803c8003218c1bc88eb117e157c2e78001024e472a000c049119a157c00386bd0d5600e400f802f0062035400040498ae200f2017c27304ee01240844001844a09e447288cd00021abc361878118223d441478291176e49040fc8479014a0234043914e800309e42e780390d4618c48ed90150002027c0518127005e0a3c0e38863176622fc2af88ea805f))) (q (q (ReplayFast.packedGroup 6 0x233c11680c1162100b6004804d004a05bc722802f11a20024026816f1c8a17ec6af8003082a18a41129015043a3f0435480450d2e100c1f3805b127a00b4570405b801201340b7807f039e3c34567402f805e1c643519015009900be0048e451abe08b413490470a2e000c20a862908fe121409382c10416002402685cf08d2316c2ac8203003e3672012c04d19760092016c01f011900960048025208e39146af8001016634a43b6803509fa354c2bd88f8804b002482385171c8a357c000804d000610540098025119e029c49189170ac6015428a90a0804b00247228001009a009465d801980320132012c0091abe08b40268003082a11ac23f802d0e310016002800900061264000813c800b00243148fbf051209bc12740018012009409c8003085e009409c802f11b600240128139000a357c017805b00e61194467862908de23c404180850246000447785b9204101ce002802f00b600242b280250272357c02685cf1fc623c202dc009004a04e4314808f118100be0048d5f000a18a40128139011e00bc0938271009a173c0018415044a016c232846b08d2237c0418085000202242be83e50b720d8c1ca80970a2e0dc4569405b824e1204409871704ea3c3c84d805b1f1e3aaa02dc3c1137a020c0428261006f171404840058012009409c8127009a173c0018415000a15dc01b8b0f0aca22443188781054900de002857700b6009409c81271182002402685cf00061054314803104fa00dc0398f7680b70024138862902260a2481b4005801200140178025027209c4314809b0a7a39140c7800b001a0afc31780ef21820a8c550805b0e71026e004804d004a04e409385cf0006105457c800b197602844778d5f236e026a050c009009a173c0018415197623bc11684968137002402680310006105431488df013600dc084409b8b9e18c43c08f97006100160028008805f0024001802f06aa0012017c009004a04e406d402580120094001802f003610ba017c02f001100960048025005f09c4314821b05810096004809b04e218a4005802f004a2a2a017c009010609c431482c1000a14f404d8d5f00420134050810703be16244de80ed1bfa3adc0b7802e814300240108083000a14f46af85f1031600340d689bd01da0c4a04dc0091abe09c431482bb000604642fd808504b2096c08e80050bc614f405181031eca026c05040a38012000c1388629000a0d541a68021023202144de85fb1abe045c012858902220f2c8d180a2823b002408c802100210466004862904e23efa08bc00904e218a4160811304350186004862900c104562bc81e882270ae400440d7822a0022064c45f1a3e002204ec0d91a9501b6004800b000602740368203235610bc01880c9016631e406b811303460dca089cf8302f625840a99057207d035e63c87591a8a350469f81a1049a349c68b896101ad03260188839045209f42d98185047e1abc35189330099031e7bd80c701923a92039c0730213156402f4105810a27d2027c04f169103fe00485d5072a18242a384b921b60d14288820f0a1503f60068eb51d46102c74a40ed88de03b207dc61d1ccd03e620688de81eb087c6f940c981923a7a076c46911b5029674d80dd1d41026e04d80a480bf09c4041805e81d33cf40a98e4c818f031c07440eb81a2036474b4035806a352205bc0910782000205ace8901ba3a2a04cce9901ba3a7a04bc4af227a2efa044c0850106025a031c07300fe018a03ac0b31a5101966c280d31b01017602e8de2802b00546a8403581ba352a00ac0151a923dec0638d4a802b02dc05a8d4d0772352a009c015006a00840094035802a002c01a8065107201447fb857b0ee61d1c351871b0099019600a8013000606ec8388ff700a20ccc0264035802a3fdc00a8065107200d413480510c5615ec3b987451e1e1f0c13a80ea80cb0054009803504d20144001862b00ca32bc81681871ae609d415d818f0bda05f2032c00b003a0054009803504d218ac16b907100ea3fdc2b180510af612b44ee80650f0a1c943e1874704ea1ffa03ac56300a218547fb857b095a019439187251e1e1d1c6138b150b31019602887c900ea43e201ac01500a2004c01a8031048632bc16b90711fee37940264035802a00ae0158838802b002c04f8035003618ac09c846104e2263c2518bbd013200941d28065128a005400485ed043606245a84035813e03b400482710272263c230862b006a002c012403588c22e4409c83c90036263c315829d0bda179c0058099006a2d440c780890b823c64285403582f600d42b7806481db04e4138801b0c5603ae10d82bc804b0b0402f81e5004903a606c8eac81bf10cc0ad839481bb0c8c15640d9864e0ab2069c3290559034619882ac807f00fc15640c9867a0ab2063c32b055902e619a82ac816f0cbc15640b586420ab2056c33b055902a620e82ac814b10e41fd40a388720dda000c4530001025e22a80008123115c000408581a60002041c45d000101fe22c800080e717e4000405d8986373a024c2e1240d011e6e185ed1b9500ee08c82ac806f11a47574033846e0ab2009c0131bd500260098008805f15f408f402980fe00ca00ccef11231005e109821712a5004e00b801300323db42b8803b1c4600ba00cc017002600a47b680370972006401dc1c102ca) (ReplayFast.packedGroup 6 0x39fc00283b9014a433c0628ed681130204025802b09fa3a841de80d90009020600d807fa19e3e0c76b406780fe036403380ad1d4101fe05680d11d3501ee06980b91d2d01e6056800480ef02c405488ce8003000407a40178002005a004c0d5001101d60008e3a80e700044a6407180022162037c00112a101b600088a080d70df400440698e920022031c001050d01860008a0a80bf000478a405d800204ea02dce85001101660008a0c80af00045074055800224c2028d19d0011013e2a780088097151c004404988560022023c627001101162f1800880771754004403980020a0a019c001028500c600088a2805f0004452402b8a760022013c0010441008629e8008803f0e54004401d8586002200dc001043d006600082448027000444e400780fe1272002c009000a004c6fc80190a7a01340b7800680333ab400981a11bf1004e0048005002614ec756819b1f0a0032009c0011f060062003c0010366001a002c0051d52004c00d80051d5202e47bd8e98803700240028ea90a8e0df405c80d31d323a7c281800d0eda4302009c0d31d3d0016002842e8023152418280090bc6135c03d40058012189c00980111a9a001416185d50002063c00cc2871b05004e00088591ca5004600480b308c2468c3138c5704fe020483e8e9900ba10ac24e83c501cd0016004800108560014003c21f1cc500160008c5710b248bc0d1819d1d5a37e40028009000201343138043010200c42ca8f14800b420c55080988007002420a803b0bda011c06e8dc080030064008804d0b9e006c45d8565000218148e886d9005623546618571000e234a000c0090022006c45d801900160134314800102ca05ac42f88d51ede0814041890f11a500060048011003622ec00088cf0006105400286a90d7e3f7c00988ca800b00240268011003622ec2b290090062006438d823910be027c16b800511a6243c46a401b8032004402685cf00d6217c019816523b61aac2fe855b11a9006600882cf11a1004e00880e5000300240008019003602cc010801d003e0c0400980030bda014402e8d5a80330024010801d003e0c040088001000617b40bd801900a20174703401f8012007401080130022013445d805100b2007c42f816b029e15ec46a401f8012004c00180010bda002c137801b0ae202cc03c8d64803b002c00e801f01ae0044026885f0a1a234a00fc00900160074010804d00d6033a00cc039009900460048001000617b402680190026029c00f8011005e15c4003818f008a009c4218bad109e0f4c2908e4b07c60d3c26f8ff709520452022c011005e15c400f8019013e0184024804b05c22454022404b801215c400388c5009a08941f48003082a2bd425788c680930024008802f0ae2018400c809f000610542b28049008b00242b88003000217b44c3804d09ca137c0b28177097640240188bc312fa0a7c117402f805e002400f804d0032004c0538003082a0a2c013884320e20bac295829b0e321d1c05d402f8012007c02680191b3a004c0018415005e488c38c806e800b0024005862900be18541378001010a0014085810f0b8a077483f402f8012007c02680190026000c20a816f0a564024018802f11821b3c00283e505aa23ca017c009009a00640b79009006214ac008826f003e027c0018415005e22f42358a01118d00be17586cf07a60214041838917bd004600f8019002600ac026802f04a60042017c86510ba00bc008c011006100be02680570af621aa00fc0090032002c314802f003e0114080802a808b0024009804d0c5201048048031011e012a00fc00900320134053800b02263c3400f83e9008a012e65d9070808b00240268113044a173c16b8ff7175a213c2908b66805f01342b3855b005e044c428402f8012002c31488390202267200cc019005e01140048559000600042f6800b009a1054314821d00be25b400f806c808b00242b2855b0ab2000c005804d082a46ac10e801f118d00ce0048001000617b457e8092805f00242ac8003009a1054766821d00c50066004800300960132003c00900ee00240388002800b020c04280b6800300140008007195e02ac002818e800f0024003801907ce0014000804d0006105420187010d56063c00682cb175900b60338025877235240688d4c803300140cb88d2800f232c000804d06060024002800711be0004059804d0a4232ec1648d50800f0024002804d0b9e000c20a842f11be004c003801911ba401403488610aca02fc45e401980aa0b1a002c0091c8a357c0008025000a00b401782cf003200cc1168df9001211ac7558e451abe1db41e280988067004c026808b119d00be004802d1abe00940028e45000200bc01990fb0eda02bc0688d488067000403a402f8012411c7228001000610546fc86eb026d00b60048d5f004a00147228001009a05ac0b7802d005e00cc116804500b2219c06488c2808b00240268003082a013a019c009208e00040018415016604da017c04d0b9e289448889db1fd21aac1cd8ac30192233c0618af6805b0024026816f004a39140008013003200b405388cf01862892016c009000201340b78e45002600646af85cf124608b48898032804b00247228d5f000201342e78003082a18a4134802502de00b40098019005e029c4919113171500be0048003082a)) (q (ReplayFast.packedGroup 5 0x18c6a34003800e000405980490006005401680070002000c05980491a1a352c04e80050912353c207804d002608f4316400384f2017c0264001800e012402380010006004400480070092011c20a83b309b20c040218095194601bc020805a8007000c0038049007a0f1c00d8007000a0124068918a8007001c07080490932006c1dc800300c602d2001c0070092000c00580291cc1002e06e80291cbd000607080010016046c01c800700923a2406e83b91d15002e0038499091200e4005804908ea0ee4007811b1afe3a446a38e8b1b7e00fc043840f01ee1b9a000c039000e012400680170766046c0004017800e012402380df018d00360038049008e0034008c0df031e006c252400d800e012400280eb0072002c02280bd0632140c00d800d02363b12007c0070be2012402389ad060a00440078069031a335a003c01d004e008c0198517004205ec01b80cb01e2009c0358007079a008c2be80171856316c2b38eca806f008c00e8033004205ec01385828067009c035818f0949009e0118026803b001c03583b90046009c032807f006e00742068032806f001c0118027077201c47304033804601ca00ec0d31cc9001e01180070076012c015801d004e01e2003c00500ce00cc0278021006e001c0284037804605ec013805300e6379a003c04708ca11bc0034033800a00dc019802106bd00ce01b803300a3008c0bd802700a201bc6f3843b00a9014601180270cc2005c6f3816d127d00de1e383c500c6063c0118027006e008425240378102008c0bd80f300aa24f413c84771d2100ce011817b0102009c23b893d1bee02246f3402380c601ec019802300360ee41e28005129200dc006871f1d8a11dc0364037878a0ee4023849f093a118402e403380460034035808d0036016400d802300d601dc02b83bb07820d7c073802100a226f40198105010a020c01b4033801a00cc0308dbc80a309ac0058047008600742dd8ec104c201f403a805080fb008c0ed858280eb06ac5904061811601d202cc07d033203ea02bc00d011a018402b80e301fa0084232866100b102366bf8a111d1603e4747407b80d6162203bc01b00d6019c00283b900f601dc2a084db0046160a03bc04f00ed019e1e6806680d7006c0464023811e1d6400d818f007601ac00e80231c99023e0c7803b003a1824306815c80f701ec052408d8076012c015801d00f3011c03c408b801a01f4278908680f301e403bc077000a019e03380cc80ef02041dc807711be162454d857901a63a9a03cc08101160ee403c408b80d6020403d876d01a604b47304089881201ca040c08100d6012c01580890036) (q (ReplayFast.packedGroup 2 0x1824252875901d2000a002c005032e00ba002c43b000200140cb88f0800b11ac0cb88de800705ec02080711bcd0006003804700920004059800300d2037c002804d001234a40b7803111ba043446840098766009401a40058006011c034800120e2013412f805e800700040018197195d000e00080b30006) (ReplayFast.packedGroup 0 0xc8007000210bc002803b0056007c07f801b0c1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29435 : (runProg 6 (evenMask 217) (s29435,get4 s29435 0) p29435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h90 h91 h103 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29435 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4519 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1143 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z6412 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3197 126),(R Z7530 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z5645,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6650,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3455,Z7727,Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z4933 u117 117),Z693,Z693⟩,⟨(R Z1759 u106 106),(R Z5762 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,Z7019,Z2647,Z2647⟩,⟨Z3715,Z7852,Z3715,Z3715⟩⟩,⟨⟨(R Z915 u90 90),(R Z5278 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7250 u28 28) u75 75),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4627,Z35,Z35⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5538 u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2250,Z6468,Z2250,Z2250⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7584,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4831 u12 12) u76 76),Z447,Z447⟩,⟨Z1639,(R Z5673 u107 107),Z1639,Z1639⟩,⟨Z2503,Z6710,Z2503,Z2503⟩,⟨Z3563,(R Z7750 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R (R Z5792 u107 107) u117 117),Z1821,Z1821⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7074,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3764⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R Z5303 u117 117),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1963,(R Z6180 u75 75),Z1963,Z1963⟩,⟨(R u57 Z2935 57),Z7338,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z4739 u12 12) u76 76),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5577 u117 117),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3335,Z7614,Z3335,Z3335⟩⟩,⟨⟨Z606,(R (R Z4852 u12 12) u76 76),Z606,Z606⟩,⟨Z1658,(R Z5710 u106 106),Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z6899,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,Z7778,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5204 u90 90) u117 117),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1839,Z5826,Z1839,Z1839⟩,⟨(R (R Z2715 u84 84) u120 120),Z7119,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3809⟩,⟨⟨Z1077,(R Z5356 u90 90),Z1077,Z1077⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6276,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z2961 121),(R Z7445 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4231⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1496,(R Z5612 u106 106),Z1496,Z1496⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z7690 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z652,Z652⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2608,Z6945,Z2608,Z2608⟩,⟨Z3656,Z7825,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),(R Z5254 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u68 68),Z5926,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u62 Z2781 62),Z7163,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩,⟨⟨Z1115,(R (R Z5380 u90 90) u106 106),Z1115,Z1115⟩,⟨Z2067,(R Z6362 u28 28),Z2067,Z2067⟩,⟨Z3102,Z7498,Z3102,Z3102⟩,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4539 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6424,Z2194,Z2194⟩,⟨(R u126 Z3201 126),Z7547,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4815 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z5655,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2485,Z6661,Z2485,Z2485⟩,⟨Z3470,(R Z7733 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z700,Z5007,Z700,Z700⟩,⟨(R Z1764 u106 106),(R Z5768 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z7035,Z2658,Z2658⟩,Z3733⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5283 u107 107),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R Z1948 u46 46),Z6098,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z7256 u28 28) u75 75),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4655,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5547 u106 106) u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2259,Z6492,Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z7590 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z460,(R (R Z4836 u12 12) u76 76),Z460,Z460⟩,⟨Z1643,(R Z5678 u107 107),Z1643,Z1643⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,⟨Z3569,(R Z7759 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z762,(R Z5047 u117 117),Z762,Z762⟩,⟨(R u4 Z1827 4),(R (R Z5798 u107 107) u117 117),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 Z2678 56),(R Z7085 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3780⟩,⟨⟨Z1032,(R Z5341 u90 90),Z1032,Z1032⟩,⟨Z1969,(R Z6208 u75 75),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z7375,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4743 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5589 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6532,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩,⟨⟨Z621,(R (R Z4857 u12 12) u76 76),Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5715 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2567,Z6923,Z2567,Z2567⟩,⟨Z3618,Z7791,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),Z5235,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1849,(R Z5839 u117 117),Z1849,Z1849⟩,⟨Z2731,(R Z7129 u28 28),Z2731,Z2731⟩,Z3828⟩,⟨⟨(R Z1097 u30 30),(R Z5365 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6306,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7466,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4779 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 Z1530 126),(R Z5620 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2404 63),Z6600,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3420,(R Z7695 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z663,(R (R Z4878 u12 12) u76 76),Z663,Z663⟩,⟨Z1726,(R Z5739 u117 117),Z1726,Z1726⟩,⟨Z2613,Z6960,Z2613,Z2613⟩,⟨Z3671,Z7831,Z3671,Z3671⟩⟩,⟨⟨Z869,Z5262,Z869,Z869⟩,⟨Z1888,Z6030,Z1888,Z1888⟩,⟨(R u62 Z2789 62),(R Z7175 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3864⟩,⟨⟨Z1121,(R (R Z5385 u90 90) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,Z7514,Z3114,Z3114⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4567 u106 106),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 Z1193 20),Z5519,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2210 u59 59),Z6432,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u126 Z3205 126),Z7561,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4819 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5661,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6680,Z2491,Z2491⟩,⟨Z3510,(R Z7738 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z704,(R Z5015 u106 106),Z704,Z704⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5775 u106 106) u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2663,(R Z7050 u75 75),Z2663,Z2663⟩,Z3739⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5290,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1952,Z6124,Z1952,Z1952⟩,⟨(R u56 Z2885 56),(R Z7268 u75 75),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4687,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5559,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6502,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4842 u12 12) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1650,Z5688,Z1650,Z1650⟩,⟨(R u57 Z2521 57),(R Z6891 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R Z7763 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z778,(R Z5195 u90 90),Z778,Z778⟩,⟨(R u4 Z1831 4),(R (R Z5807 u107 107) u117 117),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 Z2683 56),Z7093,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3786⟩,⟨⟨Z1047,(R Z5345 u90 90),Z1047,Z1047⟩,⟨Z1974,(R Z6232 u75 75),Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z7391,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4115⟩⟩,⟨⟨⟨Z268,(R (R (R Z4747 u12 12) u76 76) u117 117),Z268,Z268⟩,⟨(R (R Z1469 u30 30) u61 61),Z5600,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,(R Z6544 u28 28),Z2342,Z2342⟩,⟨Z3373,Z7628,Z3373,Z3373⟩⟩,⟨⟨Z632,(R (R (R Z4862 u12 12) u76 76) u106 106),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5720 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6929,Z2584,Z2584⟩,⟨Z3633,Z7799,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z830 1),Z5241,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1856,(R Z5848 u117 117),Z1856,Z1856⟩,⟨(R Z2740 u61 61),(R Z7135 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3833⟩,⟨⟨(R Z1102 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2042 56),Z6329,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7484,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u126 Z1542 126),Z5626,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u103 Z2429 103),Z6628,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩,⟨⟨Z679,(R (R Z4884 u12 12) u76 76),Z679,Z679⟩,⟨Z1735,(R Z5748 u117 117),Z1735,Z1735⟩,⟨Z2632,Z6969,Z2632,Z2632⟩,⟨Z3690,Z7844,Z3690,Z3690⟩⟩,⟨⟨Z881,(R (R Z5268 u106 106) u107 107),Z881,Z881⟩,⟨(R Z1897 u39 39),Z6044,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z2816 126),(R Z7211 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩,⟨⟨Z1126,(R Z5391 u90 90),Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z6394,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3119,Z7521,Z3119,Z3119⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4595 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5525,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2244,Z6448,Z2244,Z2244⟩,⟨(R u126 Z3209 126),(R Z7568 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4824 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1634,(R Z5667 u106 106),Z1634,Z1634⟩,⟨Z2498,Z6688,Z2498,Z2498⟩,⟨Z3524,(R Z7743 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z5023 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 Z2667 56),Z7060,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3759⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z5296,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1957,Z6144,Z1957,Z1957⟩,⟨(R (R u56 Z2899 56) u64 64),Z7294,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4734 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5566,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4847 u12 12) u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1654,Z5696,Z1654,Z1654⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7768 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z800,(R (R Z5199 u90 90) u107 107),Z800,Z800⟩,⟨Z1835,Z5818,Z1835,Z1835⟩,⟨Z2695,Z7103,Z2695,Z2695⟩,Z3803⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5352 u90 90),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6252,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z4771 u12 12) u76 76),Z290,Z290⟩,⟨Z1485,(R Z5604 u117 117),Z1485,Z1485⟩,⟨(R u126 Z2377 126),(R Z6554 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7657,Z3382,Z3382⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z5726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,Z6934,Z2598,Z2598⟩,⟨Z3645,Z7813,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R Z5248 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u68 68),(R Z5864 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2772,Z7148,Z2772,Z2772⟩,Z3840⟩,⟨⟨Z1108,(R (R Z5375 u90 90) u106 106),Z1108,Z1108⟩,⟨(R Z2052 u39 39),Z6350,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5633,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2461,Z6636,Z2461,Z2461⟩,⟨Z3446,Z7716,Z3446,Z3446⟩⟩,⟨⟨Z684,(R (R (R Z4890 u12 12) u76 76) u117 117),Z684,Z684⟩,⟨Z1750,(R (R Z5756 u106 106) u107 107),Z1750,Z1750⟩,⟨Z2643,Z6979,Z2643,Z2643⟩,⟨Z3708,Z7848,Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5272 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R Z7223 u75 75),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3878⟩,⟨⟨(R u7 Z1135 7),(R Z5397 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4523,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R Z5406 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),Z6416,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3198 126),Z7535,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5648 u117 117),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6652,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3456,Z7728,Z3456,Z3456⟩⟩,⟨⟨Z695,Z4973,Z695,Z695⟩,⟨(R Z1760 u106 106),(R Z5763 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z7022,Z2649,Z2649⟩,Z3716⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5279 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨(R u63 Z2836 63),(R (R Z7252 u28 28) u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4631,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1235,(R Z5544 u106 106),Z1235,Z1235⟩,⟨Z2253,Z6472,Z2253,Z2253⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7586,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4832 u12 12) u76 76),Z450,Z450⟩,⟨Z1640,(R Z5674 u107 107),Z1640,Z1640⟩,⟨Z2504,(R Z6884 u75 75),Z2504,Z2504⟩,⟨Z3564,(R Z7751 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1822 4),(R Z5794 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u20 Z2675 20),Z7078,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3775⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z5305,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1965,(R Z6184 u75 75),Z1965,Z1965⟩,⟨(R u57 Z2936 57),Z7348,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4740 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5579,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6526,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z7615,Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R Z4853 u12 12) u76 76),Z609,Z609⟩,⟨Z1659,(R Z5711 u106 106),Z1659,Z1659⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,⟨Z3615,Z7779,Z3615,Z3615⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5206 u90 90),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1845,(R Z5828 u117 117),Z1845,Z1845⟩,⟨(R (R Z2717 u84 84) u120 120),Z7124,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3823⟩,⟨⟨Z1079,(R (R Z5359 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6284,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z2962 121),(R Z7446 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4235⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4776 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1497,(R (R Z5613 u106 106) u117 117),Z1497,Z1497⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,(R Z7692 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R (R Z4874 u12 12) u76 76) u107 107),Z653,Z653⟩,⟨Z1720,(R Z5734 u117 117),Z1720,Z1720⟩,⟨Z2610,Z6946,Z2610,Z2610⟩,⟨Z3661,Z7828,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R Z5258 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5934,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7164,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3861⟩,⟨⟨Z1116,(R (R Z5382 u90 90) u107 107),Z1116,Z1116⟩,⟨(R (R Z2082 u72 72) u120 120),Z6374,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3105,Z7499,Z3105,Z3105⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R Z5512 u107 107),Z1182,Z1182⟩,⟨Z2196,Z6426,Z2196,Z2196⟩,⟨(R u126 Z3202 126),Z7548,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨Z2487,Z6664,Z2487,Z2487⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z701,(R Z5008 u117 117),Z701,Z701⟩,⟨Z1765,(R Z5769 u106 106),Z1765,Z1765⟩,⟨Z2660,(R Z7039 u75 75),Z2660,Z2660⟩,Z3735⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5285,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1949 u46 46),Z6100,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2879 56),(R Z7258 u75 75),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5551 u107 107),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2285,(R Z6493 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3306 126),(R Z7591 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4838 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1644,Z5680,Z1644,Z1644⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7760 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z768,Z5049,Z768,Z768⟩,⟨(R u4 Z1828 4),(R Z5802 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7088,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3782⟩,⟨⟨Z1038,(R (R Z5342 u90 90) u106 106),Z1038,Z1038⟩,⟨Z1971,(R Z6212 u75 75),Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7383,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z4091⟩⟩,⟨⟨⟨Z247,(R (R Z4744 u12 12) u76 76),Z247,Z247⟩,⟨Z1447,(R Z5594 u117 117),Z1447,Z1447⟩,⟨(R Z2321 u61 61),(R Z6536 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z7625,Z3355,Z3355⟩⟩,⟨⟨Z623,(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),Z623,Z623⟩,⟨(R u1 Z1677 1),(R Z5717 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,Z6924,Z2576,Z2576⟩,⟨Z3619,Z7792,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R Z5237 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z5841,Z1850,Z1850⟩,⟨Z2732,(R Z7130 u28 28),Z2732,Z2732⟩,Z3829⟩,⟨⟨(R Z1098 u30 30),(R Z5366 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2024 103),Z6308,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7470,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1535 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2407 63),Z6604,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,(R Z7696 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩,⟨Z3675,Z7832,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z875 20),Z5263,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1893 u39 39),Z6032,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 Z2790 62),(R Z7189 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩,⟨⟨Z1123,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1123,Z1123⟩,⟨(R u57 Z2091 57),Z6384,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3115,Z7515,Z3115,Z3115⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4571 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5522 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2212 u59 59),Z6440,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u126 Z3206 126),Z7562,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4820 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5663 u106 106) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,Z6682,Z2493,Z2493⟩,⟨Z3512,(R Z7739 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5017 u106 106) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5777 u106 106),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2664,Z7054,Z2664,Z2664⟩,Z3741⟩,⟨⟨(R u20 Z971 20),Z5292,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,(R Z6130 u28 28),Z1953,Z1953⟩,⟨(R u56 Z2888 56),(R Z7283 u75 75),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4695 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5561,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6506,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3319,(R Z7595 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4843 u12 12) u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1651,(R Z5689 u117 117),Z1651,Z1651⟩,⟨(R u57 Z2522 57),Z6892,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,(R Z7764 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R Z5196 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1832,(R Z5809 u107 107),Z1832,Z1832⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7096,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3787⟩,⟨⟨Z1049,(R Z5346 u90 90),Z1049,Z1049⟩,⟨Z1975,Z6240,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z7398,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z4749 u12 12) u76 76),Z269,Z269⟩,⟨(R (R Z1470 u30 30) u61 61),Z5601,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,(R Z6548 u28 28),Z2344,Z2344⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩,⟨⟨Z635,(R (R (R Z4863 u12 12) u76 76) u106 106),Z635,Z635⟩,⟨(R u65 Z1694 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6931,Z2585,Z2585⟩,⟨Z3641,Z7801,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1858,(R Z5853 u117 117),Z1858,Z1858⟩,⟨(R Z2741 u61 61),(R Z7136 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3835⟩,⟨⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨(R u56 Z2044 56),Z6332,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7486,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1546 126),Z5627,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6632,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3430,Z7708,Z3430,Z3430⟩⟩,⟨⟨Z680,(R (R (R Z4885 u12 12) u76 76) u117 117),Z680,Z680⟩,⟨Z1736,(R (R Z5753 u106 106) u107 107),Z1736,Z1736⟩,⟨(R Z2634 u59 59),Z6973,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3691,Z7845,Z3691,Z3691⟩⟩,⟨⟨Z882,(R Z5269 u106 106),Z882,Z882⟩,⟨(R u103 Z1899 103),Z6048,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u126 Z2818 126),(R Z7216 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩,⟨⟨Z1127,(R Z5392 u90 90),Z1127,Z1127⟩,⟨(R u57 Z2100 57),Z6398,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3120,(R Z7522 u28 28),Z3120,Z3120⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4603 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5527,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2245,Z6452,Z2245,Z2245⟩,⟨(R u126 Z3210 126),(R Z7578 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1635,(R (R Z5668 u106 106) u117 117),Z1635,Z1635⟩,⟨Z2500,Z6694,Z2500,Z2500⟩,⟨Z3528,(R Z7744 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u107 107) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z5789 u107 107),Z1818,Z1818⟩,⟨(R u20 Z2670 20),Z7064,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3760⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z5298,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1960,Z6148,Z1960,Z1960⟩,⟨(R (R u56 Z2900 56) u64 64),Z7299,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1355 27),Z5567,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2306,Z6516,Z2306,Z2306⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩,⟨⟨(R u27 Z509 27),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1655,(R Z5698 u117 117),Z1655,Z1655⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7769,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5200 u90 90),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u4 Z1836 4),(R Z5819 u117 117),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z7104,Z2700,Z2700⟩,Z3805⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5353 u90 90) u106 106),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6260,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u121 Z2957 121),Z7421,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z4772 u12 12) u76 76),Z291,Z291⟩,⟨Z1487,(R (R Z5608 u106 106) u107 107),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R Z6560 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7674,Z3384,Z3384⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z5727,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6938,Z2602,Z2602⟩,⟨Z3647,Z7815,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z5249 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u68 68),Z5878,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7150,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3854⟩,⟨⟨Z1109,(R (R Z5376 u90 90) u106 106),Z1109,Z1109⟩,⟨(R u103 Z2057 103),Z6352,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7494,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u27 Z1564 27),(R Z5634 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z6641,Z2463,Z2463⟩,⟨Z3451,Z7719,Z3451,Z3451⟩⟩,⟨⟨Z687,(R (R Z4892 u12 12) u76 76),Z687,Z687⟩,⟨Z1751,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1751,Z1751⟩,⟨Z2644,Z6981,Z2644,Z2644⟩,⟨Z3710,Z7849,Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5273 u106 106) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7241 u75 75),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3879⟩,⟨⟨(R u7 Z1137 7),(R Z5398 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6408,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7527 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4527,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1146 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z6418,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3199 126),Z7542,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R (R (R Z4797 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5653 u106 106),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6653,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3458,Z7729,Z3458,Z3458⟩⟩,⟨⟨Z696,Z4991,Z696,Z696⟩,⟨(R Z1762 u106 106),(R (R Z5764 u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,Z7024,Z2652,Z2652⟩,Z3719⟩,⟨⟨Z917,(R Z5280 u107 107),Z917,Z917⟩,⟨(R Z1945 u46 46),Z6084,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2838,(R (R Z7253 u28 28) u75 75),Z2838,Z2838⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4635 u117 117),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5545 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2254,Z6476,Z2254,Z2254⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4833 u12 12) u76 76),Z458,Z458⟩,⟨Z1641,(R Z5675 u107 107),Z1641,Z1641⟩,⟨Z2505,Z6885,Z2505,Z2505⟩,⟨Z3566,(R Z7752 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R Z5038 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,(R Z5796 u107 107),Z1823,Z1823⟩,⟨(R u20 Z2676 20),Z7082,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3776⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5308 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1966,(R Z6188 u75 75),Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5587,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6529,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,Z7616,Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R Z4854 u12 12) u76 76),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5712 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,Z6918,Z2563,Z2563⟩,⟨Z3616,Z7780,Z3616,Z3616⟩⟩,⟨⟨Z811,Z5229,Z811,Z811⟩,⟨Z1846,Z5830,Z1846,Z1846⟩,⟨(R (R Z2718 u84 84) u120 120),Z7126,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3826⟩,⟨⟨Z1082,(R Z5361 u90 90),Z1082,Z1082⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6292,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z2963 121),(R Z7451 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4247⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4777 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1498,(R Z5615 u106 106),Z1498,Z1498⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3415,(R Z7693 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z654,(R (R Z4876 u12 12) u76 76),Z654,Z654⟩,⟨Z1723,Z5736,Z1723,Z1723⟩,⟨Z2611,Z6951,Z2611,Z2611⟩,⟨Z3663,Z7829,Z3663,Z3663⟩⟩,⟨⟨Z864,Z5260,Z864,Z864⟩,⟨Z1876,Z5942,Z1876,Z1876⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7165,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3862⟩,⟨⟨Z1118,(R (R Z5383 u90 90) u107 107),Z1118,Z1118⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨Z3106,Z7500,Z3106,Z3106⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4559 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5515,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u126 Z3203 126),Z7557,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1614,Z5658,Z1614,Z1614⟩,⟨Z2489,Z6672,Z2489,Z2489⟩,⟨Z3472,(R Z7736 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z702,(R (R Z5012 u106 106) u107 107),Z702,Z702⟩,⟨Z1773,(R (R Z5770 u106 106) u117 117),Z1773,Z1773⟩,⟨Z2661,(R (R Z7043 u28 28) u75 75),Z2661,Z2661⟩,Z3737⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5286,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1950 u46 46),Z6114,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2881 56),(R Z7261 u75 75),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4667,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),(R Z5553 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6494 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7592 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4839 u12 12) u76 76) u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1646,(R Z5683 u117 117),Z1646,Z1646⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7761 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z773,(R Z5052 u117 117),Z773,Z773⟩,⟨Z1829,(R (R Z5803 u107 107) u117 117),Z1829,Z1829⟩,⟨(R u20 Z2681 20),Z7091,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3783⟩,⟨⟨Z1044,(R (R Z5343 u90 90) u107 107),Z1044,Z1044⟩,⟨Z1972,(R Z6216 u75 75),Z1972,Z1972⟩,⟨(R u121 Z2949 121),Z7387,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4103⟩⟩,⟨⟨⟨Z263,(R (R Z4745 u12 12) u76 76),Z263,Z263⟩,⟨Z1461,(R Z5598 u106 106),Z1461,Z1461⟩,⟨Z2325,(R Z6538 u28 28),Z2325,Z2325⟩,⟨Z3359,Z7626,Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R (R Z4860 u12 12) u76 76) u106 106),Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z5718 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2581,Z6926,Z2581,Z2581⟩,⟨Z3620,Z7793,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R Z5238 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1852,(R Z5843 u117 117),Z1852,Z1852⟩,⟨Z2735,(R Z7132 u28 28),Z2735,Z2735⟩,Z3830⟩,⟨⟨(R Z1100 u30 30),(R Z5367 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R Z6310 u28 28),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7472,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4782 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1536 126),(R Z5623 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 Z2411 63),Z6614,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4881 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1732,(R Z5743 u117 117),Z1732,Z1732⟩,⟨Z2620,Z6964,Z2620,Z2620⟩,⟨Z3677,Z7839,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z877 20),(R Z5264 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1894 u39 39),Z6037,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2792 62),(R Z7202 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩,⟨⟨Z1124,(R (R Z5388 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u57 Z2093 57),Z6386,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3117,Z7518,Z3117,Z3117⟩,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4575 u106 106) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1197 56),(R Z5523 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u126 Z3207 126),Z7564,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4821 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5664 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6684,Z2495,Z2495⟩,⟨Z3515,(R Z7740 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z5021 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5779 u106 106) u117 117),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2665,Z7055,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z5293,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1954,(R Z6132 u28 28),Z1954,Z1954⟩,⟨(R u56 Z2890 56),(R Z7288 u75 75),(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5562 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6508,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3321,(R Z7596 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4844 u12 12) u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1652,Z5691,Z1652,Z1652⟩,⟨(R u57 Z2524 57),Z6893,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,(R Z7765 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z780 u12 12),(R Z5197 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u4 Z1833 4),(R (R Z5812 u107 107) u117 117),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7097 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3789⟩,⟨⟨Z1054,(R (R Z5348 u90 90) u117 117),Z1054,Z1054⟩,⟨Z1976,Z6244,Z1976,Z1976⟩,⟨(R u121 Z2954 121),Z7409,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4199⟩⟩,⟨⟨⟨Z270,(R (R (R Z4768 u12 12) u76 76) u90 90),Z270,Z270⟩,⟨(R (R Z1471 u30 30) u61 61),Z5602,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,(R Z6550 u28 28),Z2345,Z2345⟩,⟨Z3376,Z7631,Z3376,Z3376⟩⟩,⟨⟨Z644,(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5723 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6932,Z2586,Z2586⟩,⟨Z3642,Z7808,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R Z5243 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z5855,Z1861,Z1861⟩,⟨(R Z2743 u61 61),Z7146,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3837⟩,⟨⟨Z1105,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1105,Z1105⟩,⟨(R u56 Z2046 56),Z6340,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z3046 121),Z7488,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R Z5628 u117 117),Z1553,Z1553⟩,⟨Z2454,Z6633,Z2454,Z2454⟩,⟨Z3441,Z7714,Z3441,Z3441⟩⟩,⟨⟨Z682,(R (R Z4887 u12 12) u76 76),Z682,Z682⟩,⟨Z1741,(R (R Z5754 u106 106) u107 107),Z1741,Z1741⟩,⟨(R Z2635 u59 59),Z6976,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3696,Z7846,Z3696,Z3696⟩⟩,⟨⟨Z897,(R Z5270 u106 106),Z897,Z897⟩,⟨Z1902,Z6050,Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7217 u28 28) u75 75),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3876⟩,⟨⟨Z1128,(R (R Z5393 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z6400,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3121,(R Z7523 u28 28),Z3121,Z3121⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4607 u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5534,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨Z2247,(R Z6456 u28 28),Z2247,Z2247⟩,⟨(R u63 Z3231 63),Z7579,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1637,(R Z5670 u106 106),Z1637,Z1637⟩,⟨Z2501,Z6705,Z2501,Z2501⟩,⟨Z3531,(R Z7747 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z5030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5790 u107 107),Z1819,Z1819⟩,⟨(R u56 Z2671 56),Z7068,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3762⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z5299 u117 117),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1961,Z6152,Z1961,Z1961⟩,⟨(R (R u56 Z2902 56) u64 64),Z7303,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4737 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1358 27),(R Z5568 u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2308,Z6518,Z2308,Z2308⟩,⟨Z3331,Z7608,Z3331,Z3331⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1656,Z5700,Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5201 u90 90),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u4 Z1837 4),Z5821,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z7105,Z2706,Z2706⟩,Z3806⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5354 u90 90) u107 107),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6268,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u121 Z2958 121),(R Z7434 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4223⟩⟩,⟨⟨⟨Z292,(R (R Z4773 u12 12) u76 76),Z292,Z292⟩,⟨Z1490,(R Z5609 u106 106),Z1490,Z1490⟩,⟨(R u126 Z2384 126),(R Z6562 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7688 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1704 65),(R Z5728 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6940,Z2605,Z2605⟩,⟨Z3651,Z7817,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u68 68),Z5898,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u62 Z2777 62),Z7155,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3858⟩,⟨⟨Z1112,(R (R Z5377 u90 90) u106 106),Z1112,Z1112⟩,⟨(R u103 Z2058 103),Z6358,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7496,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,Z4379⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5639 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2472,Z6644,Z2472,Z2472⟩,⟨Z3452,Z7723,Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R (R Z4894 u12 12) u76 76) u117 117),Z689,Z689⟩,⟨Z1754,(R (R Z5759 u106 106) u107 107),Z1754,Z1754⟩,⟨Z2645,Z6990,Z2645,Z2645⟩,⟨Z3712,Z7850,Z3712,Z3712⟩⟩,⟨⟨(R Z913 u84 84),(R Z5275 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,Z6060,Z1927,Z1927⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7245 u75 75),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3880⟩,⟨⟨(R u7 Z1139 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z6409 u28 28),Z2145,Z2145⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7528 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4475 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4535,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),(R Z5410 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z6422,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3200 126),Z7544,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4813 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z5654 u107 107),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2482,Z6656,Z2482,Z2482⟩,⟨Z3469,Z7732,Z3469,Z3469⟩⟩,⟨⟨Z699,(R Z4993 u107 107),Z699,Z699⟩,⟨(R Z1763 u106 106),(R Z5766 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2657,Z7026,Z2657,Z2657⟩,Z3722⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R (R Z5281 u107 107) u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1947,Z6092,Z1947,Z1947⟩,⟨(R u63 Z2840 63),(R (R Z7255 u28 28) u75 75),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4643,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5546 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z7589 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z459,(R (R (R Z4834 u12 12) u76 76) u117 117),Z459,Z459⟩,⟨Z1642,(R (R Z5676 u107 107) u117 117),Z1642,Z1642⟩,⟨Z2506,Z6886,Z2506,Z2506⟩,⟨Z3568,(R Z7753 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z758,(R Z5043 u117 117),Z758,Z758⟩,⟨(R u4 Z1825 4),(R Z5797 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2677 56),Z7084,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3778⟩,⟨⟨Z1023,(R Z5340 u90 90),Z1023,Z1023⟩,⟨Z1968,(R Z6200 u75 75),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z7365,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5588 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6530,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7619,Z3352,Z3352⟩⟩,⟨⟨Z620,(R (R (R Z4855 u12 12) u76 76) u117 117),Z620,Z620⟩,⟨(R u1 Z1666 1),(R (R Z5713 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,Z6919,Z2566,Z2566⟩,⟨Z3617,Z7787,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),(R Z5231 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R Z5833 u117 117),Z1847,Z1847⟩,⟨Z2729,(R Z7128 u28 28),Z2729,Z2729⟩,Z3827⟩,⟨⟨Z1089,(R (R Z5363 u90 90) u106 106),Z1089,Z1089⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6304,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 Z2964 121),Z7461,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4778 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1499,(R Z5617 u107 107),Z1499,Z1499⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨Z3417,(R Z7694 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z657,(R (R Z4877 u12 12) u76 76),Z657,Z657⟩,⟨Z1724,Z5738,Z1724,Z1724⟩,⟨Z2612,Z6957,Z2612,Z2612⟩,⟨Z3670,Z7830,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z866 20),Z5261,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1879,Z5950,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7167,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3863⟩,⟨⟨Z1119,(R (R Z5384 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6380,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,(R Z7512 u28 28),Z3107,Z3107⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4563 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u56 Z1191 56),Z5516,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z7559,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4818 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5659 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6677,Z2490,Z2490⟩,⟨Z3475,(R Z7737 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z703,(R Z5013 u106 106),Z703,Z703⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5772 u106 106),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2662,(R Z7049 u75 75),Z2662,Z2662⟩,Z3738⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5288 u117 117),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u56 Z2884 56),(R Z7262 u75 75),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z3987 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4679 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1280 121),(R Z5554 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6500,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1649,Z5685,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7762 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z774,(R Z5194 u90 90),Z774,Z774⟩,⟨Z1830,(R Z5805 u107 107),Z1830,Z1830⟩,⟨(R u20 Z2682 20),Z7092,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3784⟩,⟨⟨Z1046,(R Z5344 u90 90),Z1046,Z1046⟩,⟨Z1973,(R Z6224 u75 75),Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z7390,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z4746 u12 12) u76 76),Z267,Z267⟩,⟨Z1464,(R Z5599 u107 107),Z1464,Z1464⟩,⟨Z2336,(R Z6542 u28 28),Z2336,Z2336⟩,⟨Z3372,Z7627,Z3372,Z3372⟩⟩,⟨⟨Z631,(R (R (R Z4861 u12 12) u76 76) u106 106),Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z5719 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6928,Z2582,Z2582⟩,⟨Z3632,Z7798,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z828 1),Z5239,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1855,Z5845,Z1855,Z1855⟩,⟨Z2738,(R Z7134 u28 28),Z2738,Z2738⟩,Z3831⟩,⟨⟨(R Z1101 u30 30),(R Z5368 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,Z6316,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7481,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨(R u126 Z1541 126),Z5625,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2413 63),Z6626,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3425,Z7705,Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4883 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨Z2623,Z6968,Z2623,Z2623⟩,⟨Z3689,Z7843,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z879 20),Z5266,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1895 u39 39),Z6040,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z2815 126),(R Z7204 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩,⟨⟨Z1125,(R Z5390 u90 90),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3118,Z7520,Z3118,Z3118⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4583 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5524,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2243,Z6446,Z2243,Z2243⟩,⟨(R u126 Z3208 126),Z7566,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,(R Z5665 u106 106),Z1633,Z1633⟩,⟨Z2497,Z6685,Z2497,Z2497⟩,⟨Z3519,(R Z7741 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5022 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u103 Z1803 103),(R Z5781 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2666,Z7057,Z2666,Z2666⟩,Z3758⟩,⟨⟨(R u20 Z974 20),(R Z5294 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1955,Z6136,Z1955,Z1955⟩,⟨(R u56 Z2897 56),Z7293,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R (R Z4011 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4715 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u28 28),Z5564,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6512,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3322,Z7603,Z3322,Z3322⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4845 u12 12) u76 76) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1653,Z5693,Z1653,Z1653⟩,⟨(R u57 Z2525 57),Z6894,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,(R Z7767 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5198 u90 90) u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u4 Z1834 4),Z5817,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z7100,Z2694,Z2694⟩,Z3801⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5350 u90 90),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6248,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4203⟩⟩,⟨⟨⟨Z271,(R (R Z4770 u12 12) u76 76),Z271,Z271⟩,⟨(R (R Z1472 u30 30) u61 61),Z5603,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z6552 u28 28),Z2346,Z2346⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4866 u12 12) u76 76) u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z5725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,Z6933,Z2589,Z2589⟩,⟨Z3644,Z7810,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1865,(R Z5858 u117 117),Z1865,Z1865⟩,⟨(R Z2744 u61 61),Z7147,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3839⟩,⟨⟨Z1106,(R (R Z5374 u90 90) u106 106),Z1106,Z1106⟩,⟨(R u56 Z2047 56),Z6348,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7490,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1557 63),Z5630,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,Z6634,Z2459,Z2459⟩,⟨Z3443,Z7715,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R Z4889 u12 12) u76 76),Z683,Z683⟩,⟨Z1744,(R (R Z5755 u106 106) u107 107),Z1744,Z1744⟩,⟨(R Z2637 u59 59),Z6977,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3707,Z7847,Z3707,Z3707⟩⟩,⟨⟨Z909,(R Z5271 u106 106),Z909,Z909⟩,⟨(R (R Z1922 u69 69) u117 117),Z6052,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2825,(R Z7220 u75 75),Z2825,Z2825⟩,Z3877⟩,⟨⟨(R u7 Z1132 7),(R Z5395 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3123,(R Z7524 u28 28),Z3123,Z3123⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4623,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5537,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2248,Z6460,Z2248,Z2248⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7581,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4830 u12 12) u76 76),Z440,Z440⟩,⟨Z1638,(R Z5672 u107 107),Z1638,Z1638⟩,⟨Z2502,Z6708,Z2502,Z2502⟩,⟨Z3534,(R Z7749 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z5032 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5791 u107 107),Z1820,Z1820⟩,⟨(R u56 Z2672 56),Z7069,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3763⟩,⟨⟨(R u20 Z983 20),Z5301,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1962,Z6168,Z1962,Z1962⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7322 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z4738 u12 12) u76 76),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5573 u117 117),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2310,Z6522,Z2310,Z2310⟩,⟨Z3333,Z7613,Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R Z4851 u12 12) u76 76),Z599,Z599⟩,⟨Z1657,(R Z5703 u117 117),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7774,Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5203 u90 90),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u4 Z1838 4),(R Z5824 u117 117),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7107,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3808⟩,⟨⟨Z1076,(R Z5355 u90 90),Z1076,Z1076⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6272,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z2960 121),(R Z7444 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4227⟩⟩,⟨⟨⟨Z293,(R (R (R Z4774 u12 12) u76 76) u106 106),Z293,Z293⟩,⟨Z1495,(R Z5610 u106 106),Z1495,Z1495⟩,⟨(R u126 Z2388 126),(R Z6568 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7689 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z4871 u12 12) u76 76) u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨Z2607,Z6942,Z2607,Z2607⟩,⟨Z3653,Z7823,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u68 68),Z5918,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u62 Z2780 62),Z7158,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3859⟩,⟨⟨Z1114,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1114,Z1114⟩,⟨(R u103 Z2061 103),Z6360,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7497,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1568 63),(R Z5643 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6646,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3454,Z7726,Z3454,Z3454⟩⟩,⟨⟨Z691,(R (R (R Z4899 u12 12) u76 76) u117 117),Z691,Z691⟩,⟨Z1757,(R Z5761 u106 106),Z1757,Z1757⟩,⟨Z2646,Z7003,Z2646,Z2646⟩,⟨Z3713,Z7851,Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5277 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z6068,Z1928,Z1928⟩,⟨(R u56 Z2832 56),(R (R Z7248 u28 28) u75 75),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3881⟩,⟨⟨(R u7 Z1141 7),(R Z5401 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6410 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3195 126),(R Z7529 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29435 ok29435)
