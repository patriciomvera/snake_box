import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s23649 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117018059967332392) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 1130534358689366042) (lf 59926403964965) (lf 59926403964965)) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 7379382255801213173892) (lf 900819989488533558) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1396180759362191382) (lf 6272559592575707807752) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 15369543845) (lf 3219847)) (node (node (lf 204821) (lf 8412697192288196706376) (lf 204821) (lf 204821)) (node (lf 1613893) (lf 891794095449096212) (lf 1613893) (lf 1613893)) (lf 203417570787410) (lf 1117012562409111563)) (node (node (lf 2886000675) (lf 137997836271624) (lf 2886000675) (lf 2886000675)) (lf 59928820162635) (lf 3178761) (lf 8412634115505134338072))) (node (node (node (lf 1204359) (lf 8043645201829859950636) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1130512369261789222) (lf 3288719399) (lf 3288719399)) (lf 15101305051) (lf 3457357)) (node (node (lf 112711552868493) (lf 1008906379203444790) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210715) (lf 828753600028393480) (lf 4228210715) (lf 4228210715)) (lf 9076870067985174806694) (lf 94560953106439)) (node (node (lf 1677893641) (lf 8412697194487219961932) (lf 1677893641) (lf 1677893641)) (node (lf 15369543813) (lf 101166076264484) (lf 15369543813) (lf 15369543813)) (lf 16712130743) (lf 125352782102539)) (node (node (lf 2751766533) (lf 137998104707084) (lf 2751766533) (lf 2751766533)) (lf 5436465223) (lf 3162391) (lf 1116976278525526040))) (node (node (node (lf 4630618117) (lf 8412697176895033917484) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 138001058758704) (lf 12819226791) (lf 12819226791)) (lf 14967070927) (lf 3277151)) (node (node (lf 1302663) (lf 900825485704495168) (lf 1302663) (lf 1302663)) (node (lf 105565935550638) (lf 855758701897170952) (lf 105565935550638) (lf 105565935550638)) (lf 13355938164705535475786) (lf 918828891312324652)) (node (node (lf 221197) (lf 8412724223781565628506) (lf 221197) (lf 221197)) (node (lf 48933166964805) (lf 91265371340838) (lf 48933166964805) (lf 48933166964805)) (lf 2056381) (lf 1026904284635398168)) (node (node (lf 56628540153895) (lf 1130496974890811412) (lf 56628540153895) (lf 56628540153895)) (lf 53331750412361) (lf 3457321) (lf 1035927976698888232))) (node (node (node (lf 73735) (lf 1116987274044571692) (lf 73735) (lf 73735)) (node (lf 11879686289) (lf 138001460625470) (lf 11879686289) (lf 11879686289)) (lf 7181492323) (lf 3457387)) (node (node (lf 663569) (lf 8486511185782886891584) (lf 663569) (lf 663569)) (node (lf 1153027620096901296) (lf 7010429357724455305228) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906676909) (lf 1116998268757737483)) (node (node (lf 6375596055) (lf 1026943868799320160) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 107758045757508) (lf 58829979623499) (lf 58829979623499)) (lf 17249018049) (lf 819738703521300504)) (node (node (lf 1333088032240467976) (lf 16844980246) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 16510599366) (lf 3522869) (lf 981896874993221672)))) (node (node (node (node (lf 155659) (lf 8456585256) (lf 155659) (lf 155659)) (node (lf 11068532857727317475340) (lf 138001058660388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122610245001371) (lf 3162439)) (node (node (lf 1138699) (lf 8486421108292781178934) (lf 1138699) (lf 1138699)) (node (lf 1107986675685277862) (lf 666607517010395144) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 13208400242012121219142) (lf 3441021)) (node (node (lf 83572884127876) (lf 8412724213885960978504) (lf 83572884127876) (lf 83572884127876)) (node (lf 112713432342723) (lf 12348751894) (lf 112713432342723) (lf 112713432342723)) (lf 2056419) (lf 1035951066443415563)) (node (node (lf 15235063971) (lf 1130496974085505032) (lf 15235063971) (lf 15235063971)) (lf 100344827939109294114947140) (lf 3293449) (lf 8412697165899917639704))) (node (node (node (lf 1335435) (lf 8265042159511796252716) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 1130525563401519142) (lf 4228243499) (lf 4228243499)) (lf 15101305037) (lf 3244369)) (node (node (lf 918828891447050372) (lf 9150611981338590085174) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 21072527386) (lf 6494019600652427411464) (lf 21072527386) (lf 21072527386)) (lf 2040039) (lf 123154362794024)) (node (node (lf 12349284500) (lf 8486511192379956658252) (lf 12349284500) (lf 12349284500)) (node (lf 12027628456416746422278) (lf 828755801064947750) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2039929) (lf 136347495776267)) (node (node (lf 88255274378863047984037892) (lf 1130496974353940492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6375989323) (lf 3326231) (lf 900814488306286632))) (node (node (node (lf 9463472261) (lf 8412724198492798189612) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 138000521101360) (lf 35737416622125) (lf 35737416622125)) (lf 6510338137) (lf 3514795)) (node (node (lf 1695903) (lf 8265060184905422045248) (lf 1695903) (lf 1695903)) (node (lf 105015575691422) (lf 882780299661443080) (lf 105015575691422) (lf 105015575691422)) (lf 13355938164155175485482) (lf 1026915282369413164)) (node (node (lf 172045) (lf 1008926171754922074) (lf 172045) (lf 172045)) (node (lf 48933166964745) (lf 1071957878195994672) (lf 48933166964745) (lf 48933166964745)) (lf 1941725) (lf 83571339755544)) (node (node (lf 88859811120685952419553286) (lf 1130514567077117972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12396576851988690042896) (lf 3309867) (lf 981890277923356712))) (node (node (node (lf 1122439) (lf 8265006136212335362102) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 1130514570432561222) (lf 12282388627) (lf 12282388627)) (lf 15504007363) (lf 3482023)) (node (node (lf 11879456905) (lf 1026926275271098432) (lf 11879456905) (lf 11879456905)) (node (lf 5570601027) (lf 828753600296828940) (lf 5570601027) (lf 5570601027)) (lf 61030076833871) (lf 1035937872303685643)) (node (node (lf 14966841503) (lf 123153758896224) (lf 14966841503) (lf 14966841503)) (lf 99740291233317385855918090) (lf 3187075) (lf 8265006119719660945432)) (node (node (lf 7181017131) (lf 1130493676758532122) (lf 7181017131) (lf 7181017131)) (lf 16510599366) (lf 3522871) (lf 1117004865827602472)))) (node (node (node (node (lf 548883) (lf 8043600165833586163756) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 137999715794980) (lf 97318390243469) (lf 97318390243469)) (lf 1126020867820175514) (lf 3293511)) (node (node (lf 614411) (lf 8265123229802647207990) (lf 614411) (lf 614411)) (node (lf 136902151184567) (lf 74772696449032) (lf 136902151184567) (lf 136902151184567)) (lf 15504007335) (lf 3359103)) (node (node (lf 10256632915856606773254) (lf 9150611991234194735176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15369543875) (lf 828755800259641370) (lf 15369543875) (lf 15369543875)) (lf 2023543) (lf 1117015862219309152)) (node (node (lf 12013887651) (lf 1130511267736879112) (lf 12013887651) (lf 12013887651)) (lf 112713566560397) (lf 3244301) (lf 8412724187497681911832))) (node (node (node (lf 1597603) (lf 900814491930394668) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1130507971483648042) (lf 7449600047) (lf 7449600047)) (lf 69825364451407) (lf 3178841)) (node (node (lf 81605370723245044590002182) (lf 1035927978309894198) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362592311) (lf 792708307113869320) (lf 4362592311) (lf 4362592311)) (lf 1876169) (lf 9060565032)) (node (node (lf 221203) (lf 1026932872340865100) (lf 221203) (lf 221203)) (node (lf 13490512067) (lf 882806693175001126) (lf 13490512067) (lf 13490512067)) (lf 25233924184) (lf 136347898544139)) (node (node (lf 125355869642914) (lf 1130512367516958732) (lf 125355869642914) (lf 125355869642914)) (lf 7449862223) (lf 3244321) (lf 1026915279751708712))) (node (node (node (lf 10000375941) (lf 8486529189186280128556) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 138002266783818) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 140752589668572) (lf 3457381)) (node (node (lf 1140957193) (lf 9150503900445091135552) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 8191264170624869285896) (lf 106115691421881) (lf 106115691421881)) (lf 7315742765) (lf 94567329153068)) (node (node (lf 253979) (lf 1035947768177016922) (lf 253979) (lf 253979)) (node (lf 48933703852041) (lf 909834889216999492) (lf 48933703852041) (lf 48933703852041)) (lf 69826975227967) (lf 8412490000317058220056)) (node (node (lf 1035927981061849222) (lf 137999715434518) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1522266157645053970) (lf 3178801) (lf 918844280247222312))) (node (node (node (lf 40134926016521) (lf 9150449851752004452406) (lf 40134926016521) (lf 40134926016521)) (node (lf 20669825044) (lf 138002265931850) (lf 20669825044) (lf 20669825044)) (lf 1603340847750594628) (lf 3375481)) (node (node (lf 5570207763) (lf 1116998268758081600) (lf 5570207763) (lf 5570207763)) (node (lf 6644392003) (lf 101164465651724) (lf 6644392003) (lf 6644392003)) (lf 13503516619794991923246) (lf 1035940073541779532)) (node (node (lf 794649) (lf 1117018059967381604) (lf 794649) (lf 794649)) (lf 8043708269824413548682) (lf 3252619) (lf 864774699795087384)) (node (node (lf 783720904639398026) (lf 138001058578458) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526426767385) (lf 3473723) (lf 119853881704488)))) (node (node (node (node (lf 1138821) (lf 9150404810258172526636) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 1130500274633703462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761947) (lf 3195211)) (node (node (lf 1663115) (lf 9150566945342316298294) (lf 1663115) (lf 1663115)) (node (lf 136352328261814) (lf 828752500516749320) (lf 136352328261814) (lf 136352328261814)) (lf 15503777959) (lf 3539327)) (node (node (lf 48929945346069) (lf 1117002666804592712) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490495621) (lf 828753601907441700) (lf 13490495621) (lf 13490495621)) (lf 8523800679) (lf 1035953265466703883)) (node (node (lf 2751766563) (lf 137997836812296) (lf 2751766563) (lf 2751766563)) (lf 8707854107422429315212) (lf 3244303) (lf 1008889887871205400))) (node (node (node (lf 1409359877) (lf 918828889097732140) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 138000118448170) (lf 16040468655) (lf 16040468655)) (lf 12913288357382577569822) (lf 3490139)) (node (node (lf 1695889) (lf 7527172407557188288576) (lf 1695889) (lf 1695889)) (node (lf 8523341879) (lf 101164197216264) (lf 8523341879) (lf 8523341879)) (lf 59930565173323) (lf 136348770959400)) (node (node (lf 119857371897994) (lf 1035940072937799756) (lf 119857371897994) (lf 119857371897994)) (node (lf 15503843527) (lf 101166210547750) (lf 15503843527) (lf 15503843527)) (lf 25502253148) (lf 900803493189976088)) (node (node (lf 125355869642884) (lf 137998641578004) (lf 125355869642884) (lf 125355869642884)) (lf 14966972615) (lf 3162407) (lf 900819985864507432))) (node (node (node (lf 13221666949) (lf 9150620983040286703660) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 138004682702958) (lf 11879702701) (lf 11879702701)) (lf 17181712606) (lf 3457383)) (node (node (lf 139273) (lf 981890278997311552) (lf 139273) (lf 139273)) (node (lf 869299194305118384) (lf 1071931485487562760) (lf 869299194305118384) (lf 869299194305118384)) (lf 1941733) (lf 900825483422728199)) (node (node (lf 2080595991) (lf 119855224012890) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 111063023157322) (lf 13490512009) (lf 13490512009)) (lf 1720444884563509310) (lf 7527091320773662916632)) (node (node (lf 22542605918217) (lf 16845832214) (lf 22542605918217) (lf 22542605918217)) (lf 1605780) (lf 3391797) (lf 1035937872303685672))) (node (node (node (lf 79791760605864921497911300) (lf 8412616117599299239990) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161687) (lf 138004682096720) (lf 65425170161687) (lf 65425170161687)) (lf 1603340847750348836) (lf 3473785)) (node (node (lf 12013756563) (lf 8486421118188385828936) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 738671708118220820) (lf 13624729795) (lf 13624729795)) (lf 2105521) (lf 1117004865827602443)) (node (node (lf 10625756967207314849808) (lf 1117019159881777254) (lf 10625756967207314849808) (lf 10625756967207314849808)) (lf 981897982089117834) (lf 3350935) (lf 900803495471939608)) (node (node (lf 95668988559498) (lf 1130514567479771162) (lf 95668988559498) (lf 95668988559498)) (lf 51133398212635) (lf 3375425) (lf 1035951066443415592))))) (node (node (node (node (node (lf 155653) (lf 125352782102568) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1130494776941264932) (lf 26941055082509) (lf 26941055082509)) (lf 12765570287955624935450) (lf 3178821)) (node (node (lf 900799099506311300) (lf 8043699250522946633782) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091751) (lf 828743704423596040) (lf 105015777091751) (lf 105015777091751)) (lf 1062975421309026468) (lf 3375485)) (node (node (lf 172037) (lf 8486484168583169130568) (lf 172037) (lf 172037)) (node (lf 55530505183301) (lf 891794095985967124) (lf 55530505183301) (lf 55530505183301)) (lf 2056439) (lf 119855828156506)) (node (node (lf 11208532131) (lf 1130488177992351752) (lf 11208532131) (lf 11208532131)) (lf 44535388921869) (lf 3211529) (lf 918817893981454360))) (node (node (node (lf 1335431) (lf 8412580083304722071596) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 1130514568285077542) (lf 4228259887) (lf 4228259887)) (lf 1810651) (lf 3490125)) (node (node (lf 112711552835717) (lf 9150593966940080570422) (lf 112711552835717) (lf 112711552835717)) (node (lf 21072691242) (lf 747672310303211528) (lf 21072691242) (lf 21072691242)) (lf 1892581) (lf 94560953106443)) (node (node (lf 5972893705) (lf 9150566957436944203852) (lf 5972893705) (lf 5972893705)) (node (lf 8412634141899923931268) (lf 882795692287361060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023655) (lf 1117019159478976523)) (node (node (lf 6778331173) (lf 1130488178260787212) (lf 6778331173) (lf 6778331173)) (lf 6376005711) (lf 3227927) (lf 83571340296216))) (node (node (node (lf 2483200005) (lf 981879283881033772) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 1130507971886301232) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 3318163)) (node (node (lf 1433735) (lf 9150485886046581620800) (lf 1433735) (lf 1433735)) (node (lf 105565935550622) (lf 8191210127429340741640) (lf 105565935550622) (lf 105565935550622)) (lf 13355938164705535475754) (lf 981879286095626284)) (node (node (lf 761883) (lf 8486511200076538052698) (lf 761883) (lf 761883)) (node (lf 40136939708425) (lf 828759099868315690) (lf 40136939708425) (lf 40136939708425)) (lf 2105581) (lf 1035911484024356888)) (node (node (lf 88858040197222780681601030) (lf 138001058529300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53331750395977) (lf 3195179) (lf 100062672109608))) (node (node (node (lf 188423) (lf 7379562420672666271798) (lf 188423) (lf 188423)) (node (lf 12953460881) (lf 138001460691006) (lf 12953460881) (lf 12953460881)) (lf 15504023779) (lf 3285391)) (node (node (lf 5436219409) (lf 1008911876761583680) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 6272586616372495335436) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 105561572507659)) (node (node (lf 6375858207) (lf 9150621011627589025888) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 108857557385286) (lf 58829979639883) (lf 58829979639883)) (lf 2105569) (lf 7379562404179991855128)) (node (node (lf 1333091880732508168) (lf 16845045782) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1818822) (lf 3359031) (lf 1008918473160097832)))) (node (node (node (node (lf 286731) (lf 136347898544168) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1130507971080994852) (lf 97318390292645) (lf 97318390292645)) (lf 1126021967399051466) (lf 3211591)) (node (node (lf 106507) (lf 918834386655871030) (lf 106507) (lf 106507)) (node (lf 1107989974287311014) (lf 666607517547266056) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 13208400242012121219110) (lf 3473789)) (node (node (lf 84022336846697872777953286) (lf 9150593976835685220424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13490495683) (lf 108857557303318) (lf 13490495683) (lf 13490495683)) (lf 2056371) (lf 123152416636939)) (node (node (lf 11476983971) (lf 1130500272620437512) (lf 11476983971) (lf 11476983971)) (lf 100344827939109294114947084) (lf 3326217) (lf 981868288764755992))) (node (node (node (lf 1597579) (lf 8412616112101741101100) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 1130534359494672422) (lf 7449468971) (lf 7449468971)) (lf 1810637) (lf 3293521)) (node (node (lf 385055) (lf 1026920779055136822) (lf 385055) (lf 385055)) (node (lf 12953559213) (lf 828755799051681800) (lf 12953559213) (lf 12953559213)) (lf 1892553) (lf 123151745089547)) (node (node (lf 12349284488) (lf 1008918473831350348) (lf 12349284488) (lf 12349284488)) (node (lf 98531217785703672605851654) (lf 828759099599880230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 206716307161176) (lf 136348770959466)) (node (node (lf 125905692565667) (lf 1130500272888872972) (lf 125905692565667) (lf 125905692565667)) (lf 7449731147) (lf 3490077) (lf 918828887084204072))) (node (node (node (lf 10000343173) (lf 1008900881645305900) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 1130525564072607792) (lf 35737416622121) (lf 35737416622121)) (lf 6510338129) (lf 3375461)) (node (node (lf 1695919) (lf 8412634137495366893632) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 891787498379329544) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 94567328989228)) (node (node (lf 761877) (lf 1026940568922259546) (lf 761877) (lf 761877)) (node (lf 48933703852101) (lf 855780692129726512) (lf 48933703852101) (lf 48933703852101)) (lf 1810621) (lf 7379472332187444281368)) (node (node (lf 88859811120685952352403462) (lf 137998642118676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12396644407632502292496) (lf 3326251) (lf 1026926274868150312))) (node (node (node (lf 1368199) (lf 8412580088802280210486) (lf 1368199) (lf 1368199)) (node (lf 100067571941522) (lf 138001997496390) (lf 100067571941522) (lf 100067571941522)) (lf 15504007331) (lf 3359091)) (node (node (lf 96766755176584) (lf 9150611986836148224064) (lf 96766755176584) (lf 96766755176584)) (node (lf 5033746499) (lf 855785093665898508) (lf 5033746499) (lf 5033746499)) (lf 69826438324303) (lf 109958276907015)) (node (node (lf 122058542669978) (lf 1117015861346893920) (lf 122058542669978) (lf 122058542669978)) (lf 99740291233317385788735498) (lf 3195139) (lf 8412580072309605793816)) (node (node (lf 7181033515) (lf 1130494776270176282) (lf 7181033515) (lf 7181033515)) (lf 66526963769417) (lf 3359035) (lf 112158642372648)))) (node (node (node (node (lf 548899) (lf 8264961094718503436332) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 1130525563267301412) (lf 103915728511117) (lf 103915728511117)) (lf 1810525) (lf 3342663)) (node (node (lf 1155211) (lf 8412697182392592056374) (lf 1155211) (lf 1155211)) (node (lf 136901614297241) (lf 999873890375352328) (lf 136901614297241) (lf 136901614297241)) (lf 16040911047) (lf 3383707)) (node (node (lf 1253401) (lf 1026930674659786824) (lf 1253401) (lf 1253401)) (node (lf 13758963909) (lf 8191120065332397817882) (lf 13758963909) (lf 13758963909)) (lf 8523817079) (lf 123154363039840)) (node (node (lf 15235113123) (lf 1130512367248523272) (lf 15235113123) (lf 15235113123)) (lf 121509793800333) (lf 3326221) (lf 8486511163792654336024))) (node (node (node (lf 7158066364012550996100) (lf 8265060173910305767468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1130511270018580522) (lf 11879702699) (lf 11879702699)) (lf 12913153249393756454942) (lf 3277145)) (node (node (lf 1187979) (lf 1116992771199942710) (lf 1187979) (lf 1187979)) (node (lf 8523358271) (lf 882806691161735176) (lf 8523358271) (lf 8523358271)) (lf 2040009) (lf 7113867275)) (node (node (lf 745499) (lf 9150611993433217990732) (lf 745499) (lf 745499)) (node (lf 13893181639) (lf 891813892429758502) (lf 13893181639) (lf 13893181639)) (lf 140754200477880) (lf 774702701744554008)) (node (node (lf 1026915284114751620) (lf 1130514566540247052) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13893198023) (lf 3277089) (lf 94565113888808))) (node (node (node (lf 11074117765) (lf 1026915280154820652) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 16845832272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101313244) (lf 3539301)) (node (node (lf 139277) (lf 8265123235300205346880) (lf 139277) (lf 139277)) (node (lf 106115691421873) (lf 74772696924168) (lf 106115691421873) (lf 106115691421873)) (lf 7315693645) (lf 864791188308672523)) (node (node (lf 253975) (lf 9150621008329054142554) (lf 253975) (lf 253975)) (node (lf 12101460473106039078920) (lf 107764488208452) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69826438225983) (lf 9150359763266782461976)) (node (node (lf 1035927981531652230) (lf 137999849668630) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14832672917) (lf 3244337) (lf 981894675969933352))) (node (node (node (lf 40134926082057) (lf 7527172402059630149686) (lf 40134926082057) (lf 40134926082057)) (node (lf 20669825044) (lf 1130525565817438282) (lf 20669825044) (lf 20669825044)) (lf 1603340847750594596) (lf 3408249)) (node (node (lf 1812127763) (lf 105561572851776) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 6272586620770541846548) (lf 13356277955) (lf 13356277955)) (lf 131407076245678) (lf 1035940071326973963)) (node (node (lf 794641) (lf 125352782151780) (lf 794641) (lf 794641)) (lf 927853687049044106) (lf 3260675) (lf 7527172385566955733016)) (node (node (lf 783720904639398026) (lf 1130507970409906202) (lf 783720904639398026) (lf 783720904639398026)) (lf 1549291054346862616) (lf 3506491) (lf 1117012562409111592)))) (node (node (node (node (lf 1204357) (lf 819749698637578284) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 138001058676774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321741) (lf 3293515)) (node (node (lf 1155085) (lf 981884782781349942) (lf 1155085) (lf 1155085)) (node (lf 136351858475160) (lf 7231862342004387381256) (lf 136351858475160) (lf 136351858475160)) (lf 127008828350631) (lf 100064618266635)) (node (node (lf 1677910025) (lf 109959619362888) (lf 1677910025) (lf 1677910025)) (node (lf 15369609413) (lf 747687704002871332) (lf 15369609413) (lf 15369609413)) (lf 8523800631) (lf 1117018060974129252)) (node (node (lf 6778298403) (lf 1130525561388253192) (lf 6778298403) (lf 6778298403)) (lf 1062970472097415308) (lf 3260687) (lf 1026904285038542872))) (node (node (node (lf 2483101701) (lf 9150503889449974857772) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 138000118513706) (lf 11745452199) (lf 11745452199)) (lf 15101321435) (lf 3539291)) (node (node (lf 1302667) (lf 8265042170506912530496) (lf 1302667) (lf 1302667)) (node (lf 8523341871) (lf 101164197281800) (lf 8523341871) (lf 8523341871)) (lf 59930564976683) (lf 8456044555)) (node (node (lf 119857170497674) (lf 1117004865827848268) (lf 119857170497674) (lf 119857170497674)) (node (lf 8486430125394151096454) (lf 999900283486847014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2105595) (lf 918817891967893528)) (node (node (lf 1368103) (lf 1130488178797658132) (lf 1368103) (lf 1368103)) (lf 16040714439) (lf 3227943) (lf 918834384642424872))) (node (node (node (lf 13221798021) (lf 1035922480751755308) (lf 13221798021) (lf 13221798021)) (node (lf 12953460911) (lf 1130511271360757822) (lf 12953460911) (lf 12953460911)) (lf 17181712604) (lf 3359083)) (node (node (lf 3288473609) (lf 9150566950839874437184) (lf 3288473609) (lf 3288473609)) (node (lf 1153027620231151800) (lf 8781650052977196253192) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941709) (lf 1008911876090232843)) (node (node (lf 4228112411) (lf 1117012562812010586) (lf 4228112411) (lf 4228112411)) (node (lf 13490495625) (lf 891817185730150462) (lf 13490495625) (lf 13490495625)) (lf 1720444884026638398) (lf 8043600154838469885976)) (node (node (lf 26940786663433) (lf 138001460477974) (lf 26940786663433) (lf 26940786663433)) (lf 14765555860) (lf 3424565) (lf 109958276907048))) (node (node (node (lf 79791760605869320014209030) (lf 8486403093894271664182) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1396149973036613654) (lf 138003608223832) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15369789637) (lf 3506553)) (node (node (lf 97866870849683) (lf 918844282260521032) (lf 97866870849683) (lf 97866870849683)) (node (lf 15235342531) (lf 828753600833699860) (lf 15235342531) (lf 15235342531)) (lf 140753462198448) (lf 1117004867103031372)) (node (node (lf 1335331) (lf 136347898544234) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 3449251) (lf 9150485864056349065240)) (node (node (lf 1417261) (lf 137999044706330) (lf 1417261) (lf 1417261)) (lf 52232909840411) (lf 3408193) (lf 123152416636968))))) (node (node (node (node (node (lf 286725) (lf 1117019159478976552) (lf 286725) (lf 286725)) (node (lf 11068262641749675245580) (lf 1130496975964553252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12765561280206010400794) (lf 3195205)) (node (node (lf 900803497552822404) (lf 8265060179407863906358) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855785096552530086) (lf 7305577260705321746440) (lf 855785096552530086) (lf 855785096552530086)) (lf 1892455) (lf 3391869)) (node (node (lf 10268876947) (lf 9150566955237920948296) (lf 10268876947) (lf 10268876947)) (node (lf 11953832472922519257092) (lf 81369766690836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2023651) (lf 1026943869403299936)) (node (node (lf 11476967587) (lf 1130493675550572552) (lf 11476967587) (lf 11476967587)) (lf 42336231399437) (lf 3227913) (lf 9150503878454858579992))) (node (node (node (lf 1597575) (lf 864785693569187884) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 137999850012710) (lf 7449485359) (lf 7449485359)) (lf 14832853197) (lf 3178833)) (node (node (lf 774698310208405636) (lf 1008906380545622070) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 21072691226) (lf 747672310840082440) (lf 21072691226) (lf 21072691226)) (lf 16711999717) (lf 94567328481320)) (node (node (lf 101715094446217) (lf 981896877409255500) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 891802892078989348) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 1117019160754192486)) (node (node (lf 6778363941) (lf 1130493675819008012) (lf 6778363941) (lf 6778363941)) (lf 7449747535) (lf 3277079) (lf 1116976278928293912))) (node (node (node (lf 4630683653) (lf 9150566939844758159404) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 1130512369932877872) (lf 16040583343) (lf 16040583343)) (lf 1843297) (lf 3440993)) (node (node (lf 1695879) (lf 900825487046672448) (lf 1695879) (lf 1695879)) (node (lf 105565935485086) (lf 7305793433487435923464) (lf 105565935485086) (lf 105565935485086)) (lf 13355938164705535279146) (lf 1008900880973791243)) (node (node (lf 1812111373) (lf 1008926170412744794) (lf 1812111373) (lf 1812111373)) (node (lf 48933703852103) (lf 891806190613872682) (lf 48933703852103) (lf 48933703852103)) (lf 2105565) (lf 83569997578264)) (node (node (lf 88859811084653856798556166) (lf 1130507970007253012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53331750363153) (lf 3244331) (lf 900825483422728232))) (node (node (node (lf 319495) (lf 7527136373262611120182) (lf 319495) (lf 319495)) (node (lf 864788446912544912) (lf 1130525565012131902) (lf 864788446912544912) (lf 864788446912544912)) (lf 15369789635) (lf 3309935)) (node (node (lf 9731940489) (lf 9150593972437638709312) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 828747003226963980) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 1008916276754251848)) (node (node (lf 12819095707) (lf 1035951068054077536) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 999907975236354118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105537) (lf 7527136356769936703512)) (node (node (lf 1333091880732491784) (lf 138003608223766) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 2015454) (lf 3408183) (lf 1026932871938015272)))) (node (node (node (node (lf 548875) (lf 7379517379178834346028) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1130512369127571492) (lf 97318390292621) (lf 97318390292621)) (lf 1126021967399051418) (lf 3227975)) (node (node (lf 221195) (lf 9150503894947532996662) (lf 221195) (lf 221195)) (node (lf 1107989974220161190) (lf 101164196741128) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13208400242012120989734) (lf 3506557)) (node (node (lf 10256524826167014998022) (lf 1008916276150272072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13758931139) (lf 828752501724708890) (lf 13758931139) (lf 13758931139)) (lf 1859763) (lf 1117015861950873696)) (node (node (lf 12013854883) (lf 138001058430984) (lf 12013854883) (lf 12013854883)) (lf 100344827939107644646129676) (lf 3178765) (lf 9150566928849641881624))) (node (node (node (lf 1335443) (lf 900814490588217388) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1130500274902138922) (lf 4228243495) (lf 4228243495)) (lf 1826911) (lf 3342673)) (node (node (lf 647199) (lf 1035927976967716918) (lf 647199) (lf 647199)) (node (lf 12886450348) (lf 765686708812726280) (lf 12886450348) (lf 12886450348)) (lf 16711999689) (lf 126450682626059)) (node (node (lf 101165338624136) (lf 9150593979034708475980) (lf 101165338624136) (lf 101165338624136)) (node (lf 12027736546106405347334) (lf 792724799788285990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 25233924214) (lf 8456585227)) (node (node (lf 125905692565637) (lf 138001058463756) (lf 125905692565637) (lf 125905692565637)) (lf 6375989319) (lf 3522845) (lf 981879282806915112))) (node (node (node (lf 11074084997) (lf 9150593961442522431532) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 1130534360165761072) (lf 35737416605737) (lf 35737416605737)) (lf 6510288977) (lf 3391845)) (node (node (lf 7600842271574581133446) (lf 8486421113790339317824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362592305) (lf 891787498916200456) (lf 4362592305) (lf 4362592305)) (lf 7315742821) (lf 1116987273641295883)) (node (node (lf 1279072873453092876) (lf 9150612001129799385178) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 44535120437257) (lf 909831590682116158) (lf 44535120437257) (lf 44535120437257)) (lf 1153058959399813308) (lf 7527046284777389129752)) (node (node (lf 819750800901554310) (lf 1130534358286712852) (lf 819750800901554310) (lf 819750800901554310)) (lf 12396644407632502259728) (lf 3457325) (lf 105560230330408))) (node (node (node (lf 1630343) (lf 8486367065097252634678) (lf 1630343) (lf 1630343)) (node (lf 2523172) (lf 1130525565549002822) (lf 2523172) (lf 2523172)) (lf 1035953273856082082) (lf 3391859)) (node (node (lf 1204243) (lf 1026926276613275712) (lf 1204243) (lf 1204243)) (node (lf 5570617411) (lf 882806691430170636) (lf 5570617411) (lf 5570617411)) (lf 69826438291535) (lf 1117002667811340360)) (node (node (lf 794655) (lf 9150621013826612281444) (lf 794655) (lf 794655)) (lf 120410416455883) (lf 3219847) (lf 864774698452910104)) (node (node (lf 7181000739) (lf 1130496975293464602) (lf 7181000739) (lf 7181000739)) (lf 53332287234073) (lf 3391803) (lf 1008926169741606952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535047308448284716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 1130534359360454692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510321755) (lf 3457353)) (node (node (lf 1269899) (lf 8486484158687564480566) (lf 1269899) (lf 1269899)) (node (lf 136902151184537) (lf 693629115311538184) (lf 136902151184537) (lf 136902151184537)) (lf 16040911015) (lf 3408255)) (node (node (lf 1677910037) (lf 1035937872572366920) (lf 1677910037) (lf 1677910037)) (node (lf 125907840344261) (lf 855785094605422618) (lf 125907840344261) (lf 125907840344261)) (lf 8121147495) (lf 123153758814219)) (node (node (lf 8338730055520019054755) (lf 1130514566271811592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1062970472097464516) (lf 3162383) (lf 1008889886529028120))) (node (node (node (lf 1089541) (lf 8412634126500250615852) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1130512369530224682) (lf 11879702695) (lf 11879702695)) (lf 105785658228184424664121374) (lf 3359067)) (node (node (lf 1302673) (lf 100064014712886) (lf 1302673) (lf 1302673)) (node (lf 35738356211759) (lf 891813890416492552) (lf 35738356211759) (lf 35738356211759)) (lf 136354878750920) (lf 9329000488)) (node (node (lf 6107160603) (lf 1026932873683042380) (lf 6107160603) (lf 6107160603)) (node (lf 15503794375) (lf 909828290939273254) (lf 15503794375) (lf 15503794375)) (lf 2056411) (lf 819738698689347608)) (node (node (lf 125355399856260) (lf 1130525561656688652) (lf 125355399856260) (lf 125355399856260)) (lf 14966972619) (lf 3178789) (lf 1116987273641295912))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 16845832280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140752589668572) (lf 3359079)) (node (node (lf 3288473613) (lf 8412697187890150195264) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389105) (lf 1071931485487497224) (lf 106115691389105) (lf 106115691389105)) (lf 7315693613) (lf 1035927978913873974)) (node (node (lf 516127) (lf 1035947769519194202) (lf 516127) (lf 516127)) (node (lf 13490512069) (lf 108863999836230) (lf 13490512069) (lf 13490512069)) (lf 1720444884563640414) (lf 774702707247513624)) (node (node (lf 8486322024707295297670) (lf 138000118136854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1802436) (lf 3309873) (lf 1008916274136809512))) (node (node (node (lf 79790579942186610048679940) (lf 8043681236124437119030) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1499191) (lf 1130534361910591562) (lf 1499191) (lf 1499191)) (lf 1603336999258325028) (lf 3424633)) (node (node (lf 10403094675) (lf 1116998269160849472) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 828747003763834900) (lf 13624713411) (lf 13624713411)) (lf 2105583) (lf 112159515033676)) (node (node (lf 794689) (lf 1117018060370149476) (lf 794689) (lf 794689)) (lf 981897982156300426) (lf 3285391) (lf 8265042148516679974936)) (node (node (lf 95669055742090) (lf 1130511268944838682) (lf 95669055742090) (lf 95669055742090)) (lf 1794139) (lf 3522875) (lf 119855223881768)))) (node (node (node (node (lf 1335429) (lf 7379562415175108132908) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1130507971215212582) (lf 1433647) (lf 1433647)) (lf 794717) (lf 3342667)) (node (node (lf 5167751181) (lf 8412724203990356328502) (lf 5167751181) (lf 5167751181)) (node (lf 1116998273120780440) (lf 738665111048454152) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 131407143297191) (lf 864774695634010119)) (node (node (lf 5972893719) (lf 1117002667207360584) (lf 5972893719) (lf 5972893719)) (node (lf 13758931077) (lf 828759099465662500) (lf 13758931077) (lf 13758931077)) (lf 7986798647) (lf 1117018059967332363)) (node (node (lf 3020234789) (lf 1130534357481406472) (lf 3020234789) (lf 3020234789)) (lf 1695823) (lf 3293455) (lf 9150611964845915668504))) (node (node (node (lf 4630585349) (lf 918828890439909420) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1130525563669954602) (lf 12819226795) (lf 12819226795)) (lf 123710025195679) (lf 3162463)) (node (node (lf 1433739) (lf 8412616123096857378880) (lf 1433739) (lf 1433739)) (node (lf 106115691372719) (lf 1071957875511640072) (lf 106115691372719) (lf 106115691372719)) (lf 61030076801099) (lf 900814488306286599)) (node (node (lf 981871590588432522) (lf 112158642618444) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 1071957877524906022) (lf 1646665) (lf 1646665)) (lf 2056429) (lf 981868287690604568)) (node (node (lf 30239321546787) (lf 1130493676355878932) (lf 30239321546787) (lf 30239321546787)) (lf 16040845519) (lf 3260711) (lf 981884780365135912))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641803820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106114751766673) (lf 1130512370872401982) (lf 106114751766673) (lf 106114751766673)) (lf 6913040483) (lf 3391851)) (node (node (lf 5435957257) (lf 981890280339488832) (lf 5435957257) (lf 5435957257)) (node (lf 1153027620231151792) (lf 6272559594774731063308) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1941677) (lf 1026926277485690944)) (node (node (lf 6375596059) (lf 1026943867457142880) (lf 6375596059) (lf 6375596059)) (node (lf 110514207752328) (lf 891820483728162884) (lf 110514207752328) (lf 110514207752328)) (lf 2105593) (lf 8412535036313332006936)) (node (node (lf 26940786647049) (lf 138001997414422) (lf 26940786647049) (lf 26940786647049)) (lf 14765555860) (lf 3473717) (lf 1117002666804314152))) (node (node (node (lf 110511187435657) (lf 900819988146356278) (lf 110511187435657) (lf 110511187435657)) (node (lf 1396180759832092710) (lf 138004682096728) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 15369789605) (lf 3539321)) (node (node (lf 1220629) (lf 918844283602698312) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 747678907372978196) (lf 15235375299) (lf 15235375299)) (lf 974947) (lf 1008926172627337306)) (node (node (lf 2617548835) (lf 1130480481410842632) (lf 2617548835) (lf 2617548835)) (lf 44535388921925) (lf 3547567) (lf 900803496814116888)) (node (node (lf 26941055131685) (lf 137999044771866) (lf 26941055131685) (lf 26941055131685)) (lf 50033349713947) (lf 3440961) (lf 1117015860944044072))))) (node (node (node (node (node (lf 548869) (lf 136347495776296) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 1130500274499485732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12765570287405265141786) (lf 3227973)) (node (node (lf 900803498022609030) (lf 8412634131997808754742) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1107989974287311026) (lf 7453151213295266594824) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 61029808136231) (lf 3416479)) (node (node (lf 10268876933) (lf 981894678385999944) (lf 10268876933) (lf 10268876933)) (node (lf 97926681079912863791333380) (lf 101166210138134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603) (lf 1035951068658057312)) (node (node (lf 12013838499) (lf 1130494775062216712) (lf 12013838499) (lf 12013838499)) (lf 44535388872717) (lf 3260681) (lf 8265123213309972791320))) (node (node (node (lf 1204363) (lf 7527172396562072010796) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 137999850078246) (lf 3154468903) (lf 3154468903)) (lf 1843421) (lf 3211601)) (node (node (lf 918813498284261508) (lf 1026920777712959542) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 172627486654490) (lf 8191102041038283653128) (lf 172627486654490) (lf 172627486654490)) (lf 15504023753) (lf 112159246352424)) (node (node (lf 10268868744) (lf 8412724216084984234060) (lf 10268868744) (lf 10268868744)) (node (lf 56629748359235) (lf 90165859713060) (lf 56629748359235) (lf 56629748359235)) (lf 2023607) (lf 126452293746699)) (node (node (lf 6778298373) (lf 1130494775330652172) (lf 6778298373) (lf 6778298373)) (lf 5302214727) (lf 3293463) (lf 864785690750451752))) (node (node (node (lf 4630814725) (lf 981879285223211052) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1130514568956166192) (lf 1450033) (lf 1450033)) (lf 53332690018385) (lf 3490145)) (node (node (lf 1433759) (lf 8043699256020504772672) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 882780299124572168) (lf 864796144030826654) (lf 864796144030826654)) (lf 13355929156955920744490) (lf 1026915282100977708)) (node (node (lf 6241345549) (lf 9150593986731289870426) (lf 6241345549) (lf 6241345549)) (node (lf 44535120453641) (lf 909828291610361904) (lf 44535120453641) (lf 44535120453641)) (lf 2105533) (lf 1116976278524985368)) (node (node (lf 88859811120682653817520134) (lf 1130512368053829652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 101553310987325458780586000) (lf 3260715) (lf 918839882200645672))) (node (node (node (lf 581639) (lf 8043645207327418089526) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 1130534361105285182) (lf 12282388643) (lf 12282388643)) (lf 15369789603) (lf 3342703)) (node (node (lf 11879456909) (lf 1008911878103760960) (lf 11879456909) (lf 11879456909)) (node (lf 5033730115) (lf 7010456379322219577356) (lf 5033730115) (lf 5033730115)) (lf 69826438324327) (lf 1035937874518523976)) (node (node (lf 14966579355) (lf 1117015860944126048) (lf 14966579355) (lf 14966579355)) (lf 99740291179273090748661770) (lf 17248821441) (lf 8043645190834743672856)) (node (node (lf 1400875) (lf 138004682096662) (lf 1400875) (lf 1400875)) (lf 2015430) (lf 3424567) (lf 112157300195368)))) (node (node (node (node (lf 286739) (lf 7527091331768779194412) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1130514568150859812) (lf 95119232770189) (lf 95119232770189)) (lf 9224371956933029609626) (lf 3260743)) (node (node (lf 352267) (lf 918834387998048310) (lf 352267) (lf 352267)) (node (lf 106115288719513) (lf 74772159578120) (lf 106115288719513) (lf 106115288719513)) (lf 15504007367) (lf 3539325)) (node (node (lf 10256632915856673923078) (lf 8486529204579442917448) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840311491) (lf 828753601236353050) (lf 125907840311491) (lf 125907840311491)) (lf 137455464104114) (lf 1117015860944044043)) (node (node (lf 15235080355) (lf 1130507969201946632) (lf 15235080355) (lf 15235080355)) (lf 100344827939109294114897932) (lf 3195149) (lf 981868290106933272))) (node (node (node (lf 1597587) (lf 9150485875051465343020) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 138001058709546) (lf 7449468967) (lf 7449468967)) (lf 69825498701915) (lf 3277139)) (node (node (lf 647215) (lf 9150620988537844842550) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 828759097586614280) (lf 1564735) (lf 1564735)) (lf 2040037) (lf 7113867271)) (node (node (lf 1269787) (lf 1008918475173527628) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 855785095410728998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 206716307161176) (lf 136348502573176)) (node (node (lf 94569074278532) (lf 1130507969470382092) (lf 94569074278532) (lf 94569074278532)) (lf 7449731143) (lf 3178785) (lf 1008900880973791272))) (node (node (node (lf 13221568645) (lf 1008900882987483180) (lf 13221568645) (lf 13221568645)) (node (lf 35737416572945) (lf 138001998348358) (lf 35737416572945) (lf 35737416572945)) (lf 12986944728738600517712) (lf 3424613)) (node (node (lf 1187857) (lf 918839884214009920) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 909801897425715208) (lf 175926223028272) (lf 175926223028272)) (lf 7315742797) (lf 1116987274916986924)) (node (node (lf 1302559) (lf 1026940570264436826) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 891820490707484740) (lf 48933166948361) (lf 48933166948361)) (lf 69826975227999) (lf 8043555118842196099096)) (node (node (lf 1035923583015338118) (lf 137999044263958) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107586627) (lf 3522861) (lf 1116998268757737512))) (node (node (node (lf 1122313) (lf 864791191127326774) (lf 1122313) (lf 1122313)) (node (lf 2523156) (lf 1130534361642156102) (lf 2523156) (lf 2523156)) (lf 1876069) (lf 3252619)) (node (node (lf 1543675923) (lf 9150620994035402981440) (lf 1543675923) (lf 1543675923)) (node (lf 5570650179) (lf 909828289194442764) (lf 5570650179) (lf 5570650179)) (lf 69826438291503) (lf 1008918473160097803)) (node (node (lf 532505) (lf 1035953267077333092) (lf 532505) (lf 532505)) (lf 120410282221763) (lf 3227907) (lf 9150449835259330035736)) (node (node (lf 90068884478223274941366282) (lf 1130500273828397082) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526963769369) (lf 3440955) (lf 1035947767908483112)))) (node (node (node (node (lf 1106053) (lf 819749697295401004) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1130496976098770982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241869901) (lf 3162443)) (node (node (lf 1400971) (lf 981884781439172662) (lf 1400971) (lf 1400971)) (node (lf 105565532897432) (lf 8191047997842755108872) (lf 105565532897432) (lf 105565532897432)) (lf 16577781959) (lf 3441023)) (node (node (lf 13745439023113) (lf 1035937873914544200) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369576645) (lf 101165405175834) (lf 15369576645) (lf 15369576645)) (lf 8121147447) (lf 1035953267681312868)) (node (node (lf 1351717) (lf 137997836746760) (lf 1351717) (lf 1351717)) (lf 1062970472097464460) (lf 3211535) (lf 9150593950447406153752))) (node (node (node (lf 872488965) (lf 8486421102795223040044) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1130514568553513002) (lf 12819243183) (lf 12819243183)) (lf 12913288357932668928030) (lf 3473755)) (node (node (lf 1433745) (lf 1116992771602710582) (lf 1433745) (lf 1433745)) (node (lf 69823350956087) (lf 909828288926007304) (lf 69823350956087) (lf 69823350956087)) (lf 61030211084363) (lf 136348502523944)) (node (node (lf 86871821664394) (lf 9150621000632472748108) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503777987) (lf 101166210482214) (lf 15503777987) (lf 15503777987)) (lf 893021) (lf 864774695634141208)) (node (node (lf 1026915284114751620) (lf 1130534357749841932) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040714443) (lf 3195173) (lf 94566456066088))) (node (node (node (lf 11074183301) (lf 1026915281496997932) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681310224) (lf 138003608961118) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 140752589668572) (lf 3424615)) (node (node (lf 5435957261) (lf 8486484164185122619456) (lf 5435957261) (lf 5435957261)) (node (lf 141300197744817) (lf 999873890375893000) (lf 141300197744817) (lf 141300197744817)) (lf 7315497005) (lf 1116992772206690358)) (node (node (lf 778271) (lf 1117012562409242714) (lf 778271) (lf 778271)) (node (lf 110514274869385) (lf 111063023091786) (lf 110514274869385) (lf 110514274869385)) (lf 1720444884563640382) (lf 7379517368183718068248)) (node (node (lf 26940786663461) (lf 138000520839190) (lf 26940786663461) (lf 26940786663461)) (lf 1802388) (lf 3375413) (lf 1026930672914726952))) (node (node (node (lf 79791760533807327459983364) (lf 8265042165009354391606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 138003608223824) (lf 34638307581975) (lf 34638307581975)) (lf 13134568224772871192612) (lf 3449251)) (node (node (lf 12013707411) (lf 8265060189303468556360) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 7010456383720266088468) (lf 15235326147) (lf 15235326147)) (lf 1958065) (lf 1117004866834595916)) (node (node (lf 6510092313) (lf 1117019159479009382) (lf 6510092313) (lf 6510092313)) (lf 981896882577490058) (lf 3318163) (lf 8412616101106624823320)) (node (node (lf 94569476931722) (lf 1130512368456482842) (lf 94569476931722) (lf 94569476931722)) (lf 51133398278171) (lf 3350935) (lf 1026943867054456872)))) (node (node (node (node (lf 1597573) (lf 7527136367765052981292) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1130511269750145062) (lf 3288719403) (lf 3288719403)) (lf 761933) (lf 3391821)) (node (node (lf 81000834017446539126980612) (lf 8486511180285328752694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136352328261784) (lf 738665111585325064) (lf 136352328261784) (lf 136352328261784)) (lf 135805189808295) (lf 83569997447179)) (node (node (lf 48929945346057) (lf 8265123241897275113548) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311429) (lf 792723700276658212) (lf 125907840311429) (lf 125907840311429)) (lf 2040055) (lf 1117018061242564708)) (node (node (lf 55528357437477) (lf 1130484879725854732) (lf 55528357437477) (lf 55528357437477)) (lf 5436465227) (lf 3326223) (lf 9150620972045170425880))) (node (node (node (lf 2483134469) (lf 8265123224305089069100) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 1130534359763107882) (lf 16040452267) (lf 16040452267)) (lf 15101321375) (lf 3244383)) (node (node (lf 1695883) (lf 8486403099391829803072) (lf 1695883) (lf 1695883)) (node (lf 106115691372703) (lf 855758701360300040) (lf 106115691372703) (lf 106115691372703)) (lf 61030076604459) (lf 918828887084204043)) (node (node (lf 221205) (lf 1117004866230616140) (lf 221205) (lf 221205)) (node (lf 44535120453701) (lf 891803991590617126) (lf 44535120453701) (lf 44535120453701)) (lf 2056413) (lf 1008889885857480728)) (node (node (lf 30239724216359) (lf 1130494775867523092) (lf 30239724216359) (lf 30239724216359)) (lf 1071978770998051014) (lf 3309863) (lf 1008906378532012072))) (node (node (node (lf 1105927) (lf 94566456573996) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1130514569895690302) (lf 12953460909) (lf 12953460909)) (lf 7181475939) (lf 3441003)) (node (node (lf 401425) (lf 8412724209487914467392) (lf 401425) (lf 401425)) (node (lf 1153027620231119024) (lf 828743704692031500) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676941) (lf 105560230330379)) (node (node (lf 4228112407) (lf 9150612004428334268512) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 891820484265033796) (lf 1663051) (lf 1663051)) (lf 17249018081) (lf 819738702179123224)) (node (node (lf 1333091880732508196) (lf 138002265882646) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 16577716423) (lf 3506485) (lf 109959619084328))) (node (node (node (lf 684626317392527492) (lf 9150485880549023481910) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1396180759832092694) (lf 1130534363252768862) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 15906676933) (lf 3187075)) (node (node (lf 172051) (lf 8265123239698251857992) (lf 172051) (lf 172051)) (node (lf 1017924579749298371) (lf 882786896194338836) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 974931) (lf 1035947767908483083)) (node (node (lf 2885984291) (lf 1130484879457419272) (lf 2885984291) (lf 2885984291)) (lf 51132727140427) (lf 3383707) (lf 8265060162915189489688)) (node (node (lf 26941055131661) (lf 1130525562596212762) (lf 26941055131661) (lf 26941055131661)) (lf 12765570287955625001034) (lf 3522881) (lf 125351439925288))))))
set_option maxRecDepth 524288 in
private def p23649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70a5eccc2d17fa07ac0fd820f0422014c51f8a4d011e087c5f780c1029e05a40b28a7f13ce28045fb806301be02c42cc85710b762f645158bfb18063014165827505812fee0ed899d00fe044c60f4bef985a07ac10885410a762fbc12082c9058a0a0c1704bef985a07ac1088a4d17de26741078a3f1456019461a821f011e07ec6038bfb05820b2c6074bef985a302c500805317fa2fba61acc0b140230b40f58211149a014c5fe8bd91456076c4ce8bef94b201a403f812517dd2f66035824103062f640e64c33894e06d2618c5690b4204325fdcc2d03d6084452681db041e28fc0c0821f04ea2fec4f34c2f84a22ea40e14c2d936e30bc0b28c2c985f07ac61582370d4a0b12616c141140130ae2a0853d042e086c04b823d18512ff60f585410a7a02cc05a80b7058a09745fe8217043630a60c281f897fb07ac05a80b7058a097452682cb17da02e405981fb0a8214ec29a80a101ca0dd453c82e1133a29d4603828300c20244515822103b62ff2613c67f0c113086340859683d707ac52c4c1f81e6018c6104c1b97fe16ba5f9c50b0a0601ac1448bf283d7306c0f58a4d05aa0b142bdc0b504c907ae0dc8a3f03d607f450a81ff136e014c049821f0a6a301c60f899d014a02d45f6813904ea0a0c50089e7145603cc0c0857a984b03cc611c0b1184316642b885a30219307e029809301ca029260ec1650ea9306e0f581b9147e02dc05e8237149a07f40ff8a15136e305602980a497f701940e185b90ad2160406d8c070af6046c00180748d87049403f457b80ca046c0ed810b0386169433185bc8587042c03a85a10cfe16020f5c6c314b20b5452682c303d615ec0d88a1503ae28ac5fd828305911b0e1618bfb05890b0e16186c297f707ac2bd8241046e28ac52681d703622852361c5350d8602d40b28bfa98231a4c33546a585aa29620dcc09703710b0e29a8503058507ae29a85030f5a07ac161c16902ca29fc50083fb14ea07b65d783e883d71ecc35281b9147e07ac0f6857b0586133422f86a10d4614d43d687b7180e0abc60882c1058a09d41208237145629340e185bb0ae2166460a8c1981be02c260bc04900fd30565fb83630ab61304609c6950cbb1a1c32e4c1194b20b2c3d986a5037228fc0f586a10d46301c16a8a4d181f2ff453c4c0d8b7e02c42bb859c837308f40fa41b1836200740dc4c0b8a6a302604a8138980f054c4f34c058302070a601c251180302c42e88bff8cfe16525fec53501c609442e885690b2a02c41cf83a117e92fee500813f028227344db8bf980a202925fbc535075a0ea45faca6f175e29d25f9c0c101860b225f8c2c902d22e125f7c13f13992fb605a80b705912fae035824117d3060c0e64be780d2021232ac2e1058915ee32a84af0af621725f2c01f006206ba2bdc655096229f441788610946216428c846117ca1a5c2bd865709120d1453c4be590c20abc2ab457f8d2215fc341c6830a711d5629a86d1812a04f232ac2af0a062dc442f86d11062129c42d84610a2a14b4338857f0caa122419283e68da314d442386d114fa14fc1f8875507ae041409d813314012dc62898b7097c7140c19d885187720f92161c2af10ae0b0c42a85130aae1a442bf867110a12f661418a5890a3215c363c5130a5917a628183e685870b0c29d85030a6629f41498751023a279a161c5e917b20b0c42a45e98a6a210442b8849085e29fc0b485e90196110a161c53f0a760b0c164816908a90b0e1608815016e090411b8a2b149a214451586c7095a1ec40ed8a59133a0a5404342c18586031c1604bd9902a215c157851b16e12f5e18986c988560f522f4c1690d920b222bec57d0bd12f1e15285eb0afe19c4296418f978e17aa0c6c18d031e143a364c169055e21242168bd710aa2f6415e88570a262f84348857f0ce214bc36386c907d60fbc41587510a4e0a3c1f383b9019a01f40954bd997b221225f0c5130ab12f7e3398bdd8d0e17625edc6750af617f41674bd982ea208a5ebc84917aa208c290817717a21d425eac5210ac20a442994bd38a2614ba5e8c2930aba14ca5e7c18700652f362bf85f89797146c2ac45e38d26178a5e4c691178f1a4c2eb4b9b84de176e29c8b9b0bb52f162118bc387ae2f0607e826e90a321440e087b0977f136c2a64bbd838209f25ddc057036518d63498634977319dc2ed4bb784c6096c0664bb5805a00bc23641f1847a07c2322c44f0cea19dc3224bb38a360adc13e4bb180d203a403f4b8785f22e1a5d7c09907660be41bc4bad821200b40da4bab84a62ea62dc867f0ba12e9e05a80b908852e96155854c974701b4291833a9743198c2d244978676123e24784970a1d2e7e23c8b9d8a72193c5cdc6770d11061e0c381890a1d2e6629183e300da0ecc19d4b978132266c1da8378972b0ef40664b938a0a0f925c8c39f079518f633f863c971f10a41cd4b8d80d203a40414b8b80d20d6c0414b898cfe18925c3c09907660dc25c2c50307c92e0e4ca83fb13352e0629c82cf0d0a1a1c2fd43ff882e0d8426783ff0a7218d45bfc6930d052df611f81f496f7133c1b084c496f319cc326c6870c992dde29c85cd0cd21a2a5bac4290a992dce20b83610809100620a840096e314b42ab8b6f8ce22db6349869096d70fac2984b698a2e14ba5b3c2b1054507560c5823b03a9) (q (ReplayFast.packedGroup 6 0x327405a80c909e60de42428165014a30dc0d78c8317b214d43d687b304a60d8c6304c9d805e009c0168c91048a037c64d8221037601940dc8535058a0b2c0d78c830f5a1ecc3518c03073a0d8c2798379090a318451b4c9b8a6a053c6048c96993314f427d4c9782a605444e74c9589422ebc6304a5394a6324e032859b0b7a02c427681ca9923091c6474c2183de02c461085c2991f14f429d84fa991b046c4e74c8b8a6a28dc5d78a349913025c11e81f503f207ec0bd8bee98a7314c6024c878cde16ea4e0c9d513822624642c1170215320e0eb81db130931ce09f89c094b316c4513c66f0b0915c609f89be811315b404480df13a6054c2b840898112023404789eb142e059452c45718ada274c03181eb18fa089405885990ae2168c639811d144d31ce6398c8180c6043263fc4bf144531f629a83ab075e31ee5118baf1441313e0318c4e98e703b40798c7298f309b40c782a498ef1a4c2f54c7585ea0e6a639cc1d13d531c606482c898df14d4636cbaf14d531ae1368c6997be14b2633c5d904d93006511848714d1163e340858e84a730041294c6584ea3012631c53513d627e42438baf13ed2dfe280853916fe19aa2bfc57f0ab1304623985011822192a629cc530b75318651189951886036c5d54c498b2a19fc2c64577812631222b4c0370aee01e40e28581002615a4304832a98770eac1d78a688af3184c05885790b3d15de2dc85bf0ad215dc2c086111875317e2cc80b098bb02c42ca85990ad215c42c0860d187730ec03c4c5b8cde1832628c06500ce2882625c17b03f1310e0c081c4987b150429d850b0a060a2417082c0985b0bac1974a598eaa08f4528c02d03f126f629a83ab075e291c5d78a44934b2ebc536456d937a30ac0dc81eb0ada269451749c38b46042a4d2c1eb137a15b4120806b0a8214ec04789a505c20b041628275016a053c0b4816513b2310c6258113022a01fc02589c2948301d4001810a934b07ac4de856d14811b0e025807e8adb30ac0dc824100d614d414182c117da0b240e682cb017603240a7816902ca0074018817b03060de4528856d13de05044d5456d80c630dc5ec86c30ada07f40ff89a48d8708940318a0f13f229cc52c80df07621b0c612811513912f664d4814113d9294605d81b9185a27524dec24100d626f40c18c3d137a09040f585410a762f64528814f02d2059417082c104ea314262ccc55016130ce61980b098af19bc2d14c518126301c61b8a4118a2014c035807f0226310e11289d913e2018c07980df0216310c62ac5a318a719bc2cc4c51986e2764625c98d00c6089406d89f11886046c0798c338b36294e5d0810a94a309045ec89bd0306014c0498c0700d607ac16280cd0596302c52881fb186e073c6258a41030601ac6198a5313b1313e05885990ae2168c0884a5380c60e741128a53189b02c42ce82550bab15dc2ea4c4b93b205644f84c41988227fc0b089ce988305640ae89e49877001c1954c339866020a61bc08d011e27b2529c0e301b6265a528c18300a606ba4dec2410126301c03581eb137a0b1416482cb05062f640668c0b14a230dc51789d9148227c41158159011a0e740318c0301c6294a61bca41186e282261cc09317f130de0fe8a2e983319fc2d04a5184820b241418c3b009230e24deca510a8214f41208093180e085403581eb016a053c0b481651832023c11589bd188207341418c371893012405249bd80d6281c4e889e91426037c1d88c250226045408d89bd130a014403f4c4183d609040498c0714a23064115808f02ca05a40a780b5188227bc4eb8a4b0762311c4c58049189230940708a48984b018c6124c4980d6044c03f4c4780c600ec06c811b00ea31160588bff97fe1602620c1eb0482024c6038a51183205a40a7806b03fa30f406f822b011e31042e885690b2a310e4ec8a5700c60ec40584c418456094a61fc24100d630f614181cc9833090403581cd050628ba528c5410a7a09040498c07042a007461d80b501491b0e0ee81fd0ada294436189948adb08ac04783ab097e07bc2e1856d0b2e306261dc5410a7a09040498c07042a0b241418bd9014930e65048c37948207744c64c2d805a30740188535019205a41bc89d713a2273c4ef89e503fa12fc1fd884297b3150429d80b50ca92966115808f148e283c53981fd01be0ec460141eb8a8214f40f58c2d01262f642ba824114b20854603c18b03f129662ba8bfb14b12ff6242832e97f70b5414182c08aeb2f6450a8c2d17fa140c515857503b22674034804901060d641f34575980e15d2352cba904a115d65ec8a15145605f40328c2d01262ff40f58bfb149a08dc1068a3f011e089c2ba86a505920b1413a82d5038616ec3378bf30b3203341ce80b08d4b07ac616820d147e089c047806502d229fc5fb80b10b3215c42dd8c0504ea1a922baca2b03d630b45fd8a4d041a28fc1138bd9142a05f45fe80d9133a012461a816513ce280407985750d4b1a94160457580d2019413a81c30b7a01fc2ba81130b4a042a61ac2370a16140c60fc2c9058a303e16a828897f72f6450a8a2b02fa30b404981eb03f6150429e8247042a08f40fc802d183a28040468bfb01be2fba5fdc23d185a024c0fc802317fa0e745fb80cd02d229fa5f7c22100ca02c46018599059615c416085bb04ea) (ReplayFast.packedGroup 6 0xbc15d8379016229cc1cf8a768bdb302c04244318d0e17b2124c085049210c4657876d0d5e0b3c0ee8cb28d5f1ac42fd44318242046c61e89b8810b09e412485410a7610c44f786af010a260c0ed89f113d60a0c4f982dd139e046c65740858d5e10c465689bb0a7614f4034804b00fe02dc04284fa8bb319cc34385d904dd1abe1248279195a26ec218811313de09d44e78c9700c6043c2d0867f0b021abc4c181dd03b627a44f58057030627f40da8cb9090200f44fa46af824a27c2218ccad137609e429f85350a16140c29d8c9f00d2012c074808300fe049414386af057e10c44ff83e706661a8264fc983193e327464f8cad04f2142c28189cf050e0a3c148811b0f46272c3d04cbb8bee164a65bc5810cfe16840874c9f93fa1abc65b8c9e8d5f140c11b86af0589327e4fe8c9f00c208d465f8cbb198601dc08f89ce99871614337862909ee27ec50083a5198311341e64cbf806e00ec4d18cbd93d20846073821104c932ee06e89fa9973036c03b8cb786a227ea65ac09301ce084460a4cb38f461db4658c2b318f132be3d182b30ed932b607e8cab8a7e0f5a654c18b047607e2653c6730d8d09e629f827907ad04e629a80950271301e11a81cc97ff14b45f7c5390ce61a1c3424be98bba170633485c0978f12641f443e18a060f824f1c0b117fe01da13cc53504f202543a74999823a048c4c045eb93c6046c4cc42798bd623cc5e389cf01fa27c414a8279116a22cc4e5c9cb04dd09e62f582b904f225ec5e6cc6904dd2f1e2f588f3055e150429d89cf178e2f344c18069009601fc07482dc979b047c4fe4bc78ebe0ae43d14bc38a7e14ec22b49cb8bc2180433e86c68f9b08d45f4413982721ad60b38b848d670b5416046af82d20f92350c45b088519d60448a188bf312640e945eb854a17ac34985d70a7e2f0a297c0fd07ad10c6281842d07c9101e33b8674854f167405842499012150429f853b04920abc15982b90f9a1f0c16d8291051e201c3a28513054e09bc2f086010cfa14bc1f7845b0ff50a9e080874484930a9c12486b50a6a273c0b28138854f09241538745023a04544fe86a113950a9e12482a705960b0413a880902a614d43f886b30a16140c20382c5043a09041448293054a201c2f585f50a261a4c30085d70bf21a6413782cf0ab203bc06f8430880f14d43f888090a7e14ec0b281690d5e27fa153c2490f9a0a9c20386c38d2a1ac634385ed0549101e29a87f1101214fc29d8407100e2f8421686af885e11543fd44078a0614ec29942a7854a17ac2038693100e175c5f78745022a09ba124c5410a76276c1248247054e1f3416d86af052a201c1528407901217ac3498671080e1f0c28d8bc68d5f1ac43a2811b022a263c4e280e90d85101e148828f100e1d14289811d0a5d0a9e5e682a4849327cc4ed81530a6a1fc440486b30a8214ec16e8a430f9a037c1538249187a271407782a50bea180434c86af09ca323a153ca4301be27cc4ed81530a6a1fc440486b3054e28c410f8c3d138a03bc15285f5080e180434c86af8aae156c28d84318862313a153c8090d6a142c28181e7054e17d43008699080e299c2ab823f0a36301c14687c2880f17d430086990c7614d43f888090d5e0ec41d5855909fe101a357c2250d661abc1294ca586f2297a651c1f91461328616588f2993f27cc2858503051a23ca64ec2d513e123ce64e82b1057223ca64ec8b5056621ba5e6c2cf179a17aa64dca5f0756299a646c095191932460b282c8991b07dc0fa802d018e1d5261ec09517b314d43a7497f812a14d401c89c50e9f03d409d46a385720a92348c6930d222f8232ac9ed097e27e209acc91026a091c2a0853b048a19541228135048e140c064816909e6307461e4571843e088450b4135848e25fc044824517b204d43518571191a0a0c4e989eb010a261c08d874e810b012c0424c8d92fe091c0448bd9026a1a8c1228c97037230dc29a82c105920b2c064816909e612544e98a1701be28a4031821f189a31ee1d683a918f515c612285030ae201ac14182c903a605a460ec49d07d11a8e1238089048a059460e82c9005a006c1418085130e06bc0ee8a02826b2f64123897f0112091439981350d46059460e82c900360a0c04289d30236261a351c5350f5a04cc4cf86a30aef03942bb46a3991a260a350c0f5183904d6123897f0112037c07e86a10d4614d43d687b709ca0abc13785e10bae180434986990bd60a8c152821f026a094c218855a97b3091c4bf8089048a327c064816502d213cc5ec8bf91936050424a89ea993712544d34bf9816a02ec5fc4bd98a060fa424e85718ae227aa4cfcbd9133e04fc4d14bd9829205044dd497f8a7e25fc5ec812507ad2fbe14a829305812f664bf8c91048a14fc042804b009e0f6a042c06900fe021405c84ab09e525fe64d8c910372037c5ec801b183a30dc64e8bef1756076c641805300ae25f40a4897e993b32441228c9c97b332441228bd9193b327464fc2c9051e0b1264ec2450a0603240b484f318c3124c1f44bd983722f6460e8c371922037c64d8bef1756076c4c089830e9e04744cc4c4389e60e74626474f8a6a04cc3a74bef931227540ed811b0e652eae122822100ca06045f7839d09e612145d58c4297b3324412280df193608840dd8065037214d40168027005e))) (q (ReplayFast.packedGroup 6 0x46c0a787cd0b4a198c2de85a10cfe160408580d90192031c0f685a7001e01d41178005007612740e3c1c70d3f121427945a781b201840ec869f0b4e08bc27b849c8d3f031c05d817b03f2171e0a089a88b4f166c046814f016216f406480c70a6a072c24284f3093a13a4649813312b1127651f820b142907b6030811b029e1f342d286630b8e16f42cd808d01b2032405a80c70302089c05881cb090a099427981fb03de324427482a102d2299a085c11b01b2053c05a80c700c2042c04687cd0b42169433f86630b02166c2de85c703da076c0ec82bb1986099410881fb140a060411384f703de02c40e584e914290aee0a780c9018e281c0c082270162072c4de848509e629320f6c11b01b2053c06480c700c2003c03a8221044e08bc002803b140e071c661848509e628fa085c11b01b2002c0a780c70216003c110822713de330c4f6410b8016031c0ed81d9197a27ba005c0c7017614d40b3800b02161d3c514410b82ce327c2d381ed02160ec40dd8bf683db14d4281808f012207b451b410b993e059c0b2814f00c2042c51880d90576127405842bb993e0324063850304620aec51f449d8da6046c34f410b8da6046c06c8a1f0da605940a780c9018e030405d80610a6a04ec016802f01da0de408585a50cc6166c30780b1045208ac0e78a5f14ce121424e8c2d14b9312e114821f14851a7e50f86d3029e01842cc866f0b46043a2d3cc9f143e1b4c0b38165029e01845328a3d01b2023c11485a70162166433785a30d3d169e0b380c9017614d461e85a714e530f606480c7074e0eac5368a7f148312742794a1f943e059c13a800b1452327c51e812f0492032406380c1017614d40e6803103760de453f84bf14e5287e00580c7017614d4520874f943e1d3c50b4a1f80162f640b28a1d01b204bc124814f0192031c030808f045202c42cc866f0c1a287c51184bf145613cc2428c2d0926288250fc00b17b2032405d80610a6a2ebc1bc8a2105c60bd41948343143d2f6629a8c7a978f08c451f4a4184ea059c06380c10a062f1c0e94a11890a073a4dcc44b07991b4e00589d3193e27540978249019202ec29a81bb13ce12fc4ef85a786f200bc09d41bb8192031c090c49509e5002e05d8535001606ec09089b913410b0e06380bb180a070c62589d48377059400589db045a03645ec850b0a0606ec14680610a8214ec16e89d703b60b343698ccc801703640058bd9025e09240b3814f0192031c03082c303b6076466a8a0685872f640a78c3d045a046c007c0610b12190c2df81c3001e0014161400b97b2059c0a780c7017601845088c3d045a0364005811b0b12190c2df8c050386312c51e458980c216242d38a408017284461e822d17b2053c06480c700c2335c331859b0b7a070c0e4800b090a02c42798cb787622fda61ecbd902ca053c030897f01b2046c65b8074942304bc124816503b230f45088cd114153356648866319a9334e29a82b31135284603081d901b204bc12480c70192053c0b38bd902ca142c28181bb051a334c5084cd797b233562d2814f191b018408d810e942314fc29d8cd90a7e14ec50984f7142a335c5084c3d83b203645ec81650a16140c0dd828d187a335466d8a0504be323266dc1670a7e14ec66cc20b147a13dc51f8a3919af115c2a9844b114933565ec812f0492059c0a780c9018e0184669cc910cc6169434fc14f0176018429a811b0d3d30f65ec812f0492059c0b2814f0192031c05d80610a6a282c06c811b041628c464886630b4a1a7e34f810a97b304bc124816702ca053c0308c3d04ee2f6453281db03b206fc06c811b1486282c1058a31011e334416584f714ce29841d8844b183702c460d817899a3082c51880c9018e02ec29f85350a7a084427b8a67097e297c63ac37518ea0de261ec16500c2150429d89db01b208b461e82dd1992076c1668ccd05721b8a666c16513b60b340b389e5199a053c667c0b10b2a19fc2e88256987b04844d080bb0a6a26e609d80f5029226e2090c16713ca33340b289db045a03640a78061018e333c05885950cfe160461e89b90072048403a81d9196a2742667c08f0116275466189a0999b14d41d483ad13be2ebc4ee4bd982ca018413b897f01b2046c03a85810cfe16845ec474f8e9e07e25ecc1650236053c0308bd9138a03bc0864ccb875202c25ecc0bb17b13326521827713ad32461138181011e166c2de80b10396121427484f317ee29fa614c2371921295608f8a54940f281c51680971851082e0c2820a998f0de452346078cde181a662c5f70c2532e610e8cc3142e08ac65c4cc3812608340fa4cbf98fa32e627b8a2a996731240584b8981620f345c48594995f28b4656c2a11485327e04b8ca898cf050465a89ac8417025c10581f6987f060c61f45eb933217aa3c4c1330f1130760a089a6978705044d049bb944e16423e6c0f302151e8e03587cc8f17059411b82c48e9f00b409d46b18d0e319a357c2b3059d17b611981f8849302140378249187a049a124c085012a14d4124812102361d3c4dc42bb983a13ca124c0850bda059c0b2814f0192092416585350f461e2c15d89e5085e2f0c3ca42bb810a025429a82bb0d3f03b409d42bb81b214d43c5869f0f460184042809504f209d408585a10b4a19fc33185af0b3605e4217813b14ca) (q (ReplayFast.packedGroup 6 0x2ea664583ab147d270e50189c28bf3002c01a8c9f186e053c03080b10b3219bc2d18131018e030451a89d502361f3413a85f8971303240638535171232dc5368c3d10cd2e265208a6d074629aa5c2c53517e926fe29a8a5d14ca2ebc1fd8a5e8263002c01a8c9f186e053c03081bb137e04c450089ed170a08ac05849c3946208ac533474f86f2270c17a8a5a826304c43a7816913a1281664f8c37029e018405885990cde168c50f89d88e9f28144df81bb0b7a002c01a8c9f186e053c0308a3114ce08ac09f8141016227144d78597196a2fe43408a0b03f615ac2e1874e8873154c21c4a05806a06ec0058c9f186e26fc0a78061140602c45028b85937e06ec01a800b0192031c06080bb0a6a28541bc89c305ea27d2502c035193e28141508c72940b0a840058035193e30dc4df814f00c206ec50180b10b2a19fc31285810b7a02d405d8a39068e05044d48cb500a2029c502837b00760f1c0b88076943f018408d810c942b00d464f800b14230924504c6551401281e25f836a940708a45e349d7885a274619283e093871664337860d05c600c4030834314220caa4dfc1bb075e0e8453c49ad88962e224d5cbfb14ad2696513862891e7018462e48dd8af20cb2433cbaf14e51d3e01a8c9f1462002c61b80c90176018429a803b02fe00540f782e3097e3292359c66f138516f629d853d037613ea2dcc11b0f9916c661d8a6f074e29d22d3c595016106ee0dd80348b4b30dc4f68181039116762498a4489d313dc4f742c3858608bc1188a1c858728ac1168a668577269453941ed828226ba01ac0351709072660681c4806b00d4005816913b6273c4e981c903b607644eb89d1041611220e4c03513a605a44ed850b0a060a340e482cd194202244eb82c30b0a002c4e7808d045a03640a7806103da16fc321859d01620d8c1d283af18de277a0f6c22d0562070a0e4c03513a6161400589cf02d2276c116850b0a060a3403081c9038a07b415d89d683db161400589cf011a03644ed814f00c2150429d824705ba23cc0df89e709d207b22c2c0c7017605ec0c081f913a90726030803502d2276c00589cf13a603640e4822d0b7219fc2e8858504ae33222c2c0350016273c0b489db05770aec224c2a113a90b0e27b89e68577002c4e780c719862f0a0e4c08d045a053c06480c7017614d416185bf0c86167405882a113aa07e4018837913be0e7c4f041bd837a07220f6c22f00c2036c66741c783fa26bc60a8a0a837f088406480c709e612140e281bd9752095a085c6870cda1402044c2b119a501d629a88670572237201ac1c7006a01d4044810b04ea1acc50d410b838e00d403a81691452002c4f5811b01b2053c03087cd0b4219fc2d7817908962892044c03502d2071c03a80c9018e286404484f30a06318203ac16902360364005814f019202ec0308535021607b415d85b10b6619bc331856f0b0a168c2cd844900ea076c0df81bd13de292c04680f3016200541d482e3198d112608d814f00c2000c08642bb83da05a408d80d9029e05e415d85a10cfe17442d284490442095a2d2c16903b61126525844b14910aee0a780d9023605e40b4800b00c20aec4ff844913f90aee0a780f3021907b6085827502360364005814f00c21acc4f880f303da28243a7825083db002c63389f08217002c0a785a703da27bc4f882d5021507b60a785a702360364030808d0f9a16842d281410cfe198c08585810b3616f412882bb05aa07b2128c06103b200ec03a41ed935a32d4504403582360364005814f00c200d40f685a704a227cc52187cd0b42050433f8589135e160403b8cb50076282a128c14f006a07b42d3811b01b2031c05d85410a7608b400781d904a207d44d5814102160b7415089a9196a28124d5c00b018e02ec0fa8c37029e018412489ef13da060427b89fb14020e9425f80b118c6166464381ca84a307b401a85410a76042c12f82dc83db002c0e3811b01b2031c0f640358016071c08d80d9018e00d40f6c9eb143a07b44d3813f137e2fe412882a1142d174e06480c7095213ca128c1fb00c2330c1078a191406088c0ee803b04a201d451385d283db002c0a089ea806b002c13b89f3011a03640a780b5017601842c48a61135600d401b803b007a26bc5058a5b014a029c65a81fb0722332452f81db04420e7c60141c782360364005814f016a02ec03082cb038e09d416081ed04ee27cc046858914c226ac01a8037007600f44d78a0b14b6029c65a83911992297c0ed8221073e311403d49ab801627cc079811b01b2053c03080770e9f30c42c046d3818e02ec0bd818119451626530824b86a2298a0f6c2cb038e09d416082b11439071e165811b01b2002c0a78061021627ac04687cd0b42169433f86630b02166c0e380b103da280c01d807503ba286465c8c1c83db036405a80bb00c207b403a8035006e269c65a80a51432083c2b841ed801627ac1258a19196a30720e3cbd9145205a450e82cd197e2862085c00b029e032405d853f0a6a14f408585a703da27bc12481c713d2082c27b8a0118ea19520e3c11b01b2002c0a780c9018e01840ec817d001e16241178643140216fc0e341ed829e169c085811b01b2018404687cd0b42169433f86630b02166c2de81ed13560aec01b81d900e9169e08d80d903b6088400741ed80c2) (ReplayFast.packedGroup 6 0x23741b2416b854202340ad806101621664337860d18f6319c243820b11e60cac0ec8a0e802704cc04680610a6a05ac15d801314ca287452e815d175e297c27b82c314ce02c42ca85970cfe1a042c0861914e6092c50642bb8a6a0e8c1cf82ba8027004c0b58133001613dc16189af0e0510d62a9844b086926be046815b00c202c44d78351011a056c03080b10b36198c3208133054229ec63d49af935e0a8429a8baf00da166c33186410b2e1a0430c815b026602340058c7b136a154c21a8447026228ea4d7c5950cfe18942c08cec8e0714d45368a6f0aa61c0c1508a35026308cc04b81f504c20332009c16b026602340308535017e032c1ce813114ca29740ae8baf0776297c1618a67016216542cb867f0d0216342e1861914e6001c00982ef05e226bc51884bf12b207bc1b4854f09ae0dfc5bf49af987607d44d781fb0706027a539ca0706ca28c41c18c3b135d283629a8baf14be018429f853d05c6001c173807914b6076450583550902016c65a8397064526d65398a3d06ca30ec1c189b4826305ac030813319d60e74046815b058602c465d8a0d0b36198c320813106a2056c1ce8a7b887229ea098ccef0a6a2ebc2cd86630c82165c34086191976056c1ce80cb017e04cc0468439026229cc5038a3c99df165433f86250b020e74676c061000e01dc0b883cc941b04cc29a8a6d144229bc2a982a1146a082c50681d90fe933ae0ad839d019602fc04683b7077629a4510822d016216542cb867f0d02163430c8ce706ca001c1508ce9946a30ec0fa89b103f6027a673c383136230ec672c2a1146923760308007054201e451a81d9041628320b5c08d00c20e841a3816b09ee0b0c6728a6502ba2372672c16b09ee0b0c1a383a1011a01840ad88dd81621664337860d11b9269e50b8c3b134d32ee1508c7a91bb0c94194832d05c60bac66b8c0114e905ae1a383a1011a01840b58a65143a057427b8a670586121c46e4613935e30ec518416b87420c94046806102b605ac16183bf01621664337860d0b2a19fc3128581017e0d1c1d080610a6a0ca4171800706ee01dc1bd8171078d05ae1db815b019602fc1a383a1011a018467180b1045208b40b58a1705d630ec0fa8329134e07ec309838319762fca671c0610b3219bc306832919c3056c04682eb054205aa66fc5af02f130d60058c34983f08dc60f4cdd8a6a110c66dc53f0a76116a2cec9db14c603cc0ac811f184506f60058061048a0b1416484f3059609d424284930b3a28840ed81bc99a7001c1944cd1868e0e840308cd3048a334419482e305d6335c52f4cd9864a17a2669c3a109e612146694cd78a6a335604c837899a70cb4668c6090cfe18941e64ccf868e01841758328999b08941178a1899930ee45354cc780d608d406649b7947e30ec4db4cc3874a04845c24cbf869a0f1a5c7c0990a6a0de417a802506ea14f411a80cd01ce2e3a520c2431481296652c8178821b01844f380f3021a047c53e4cbd80c212140e481db0b39295e0ad808d14ad32e61dc83bd14dd32961de8a7899470d7c6458ca1874228e2649c9d501e6043408f8a3a9923327c175806106520d2451d4c878a7e14d429d83b90d41319e118808d02b6319a63dc5990cde16ec51f8097195228ac15782c300c212740ec817d038609dc4f34c3d877a30f4090c243024130f61de815b09ee31bc61e8c7518c2285c51d8a2d13aa047c0ed8277001d31d663a8a69073e29aa63ac3a7074229c2637c223045a286261ec4f7077a056c046806101621664337860d0b7630f46378a3518ba08fc34f4c6f877a056c0468c6118cf285c52b89d498c308fc24984f298bb01845108a35148a025c11f81f903b605ec0e24c3d877a01840b582eb065e0ca4242834909e608fc51d4a5781e609dc62749ab94fe26ac11583af011a01840c08a57090e07240ed8a4a987708cc66149ab945226ac2b64a57801608dc52b82c498630a8451e4c158162165433f86250b3219bc30680990a6a0d1c1e4837b06520b8c1bb4bf785ea039c1cd45bd8b7a0de2533c1eb14cd2fce01b809e86570e7c03082eb06552e26030832b868e0caa52bc2d514ad04c60308ca903f228a40c2822d0262284a50acbb705aa2fca502c061068e0cb22dec025019916260fe81348377025c11f81f9006214d41db837882d7018451b8a7101b2025c654823f03f20d1c5118185045a283c098c0b103b200ec2cc8a2700f100d65208a6a8017036401a800b0192031c29a813102d627dc5d78a41142905ae0dd816b02d204c429a85bd0b1217e45d782a1193517e653785b1074a31ba2c4c5bd0376031c0648035026205ac0b48bc70266002c64f8c37029e018429a80b10b2a165c33f86810b0218645fb85f9175e28141508a5f0b12046c503800700ed281615089da8bf30a8452e45bd8376031c0648035026205ac0b48bc7193e2ea42fc416b806a327c0b581bb018e03240988bc703d608ac2de8bfb145d05ae0dd80350b7a04c45c4800b02d62fec0f5800b006a327c61b814f00c202c42cb86810c3204cc29a8c1518622ebc502801101e6281c4ef4a058016281401a4c318262293a60ac03517f3327c5174bf78542299a2cfc59f01612fd64f283fb13bd2f664f383ab13bd2f1e5e38229045629745208a66978f327c5188a351482280a2b7c66f0add)))) (q (q (ReplayFast.packedGroup 6 0xb1416580611472025c65481b903f228940fd817b03b608846174035800a13ac01a425798fe28aa01ac035038f004c64741bd82f607dc0fd8252806b00d40b5c00506fd00d60578005144a28e4530822d012e08fc0fc81f502b605ec0fd8034815f00140098a48800b004c29a8005073a02bc1d083a5073e0aec5c28cc3037a05ac5d78a5f054230f20b5c3a507420e7c5c28a5d14d206ec1508ca2800b004c29d853d000a13ea086c1db0ce900d604680610162166433785bb0266076c60181c304ea0222002c0350016001412282c9021a04841418438821b004c086816b037a15c41108c61144105ae0058245059209d40468061077a0eec5108a6d03b608840ae8c890162314c51a410d948a0eec6308a41037a04345164005806a001464f81210776339452e40058dfa00d40b5825700260234030800514ba287463081db044228c40c08cbd09e602f405b825303f607fc0e340058542004c0468061006a05ac11180b10b3219bc2dd8257070228d4002806d09260cf41a6833b05e628ca1c0c23f18c213cc2428c5c84af04cc0468061017e032c1de83bb0b42288452e822d03b602c42ca85990cfe19bc2e885bb04a6095c0fd808903ea09d46028a3482d7004c52283bb18c232ba01ac0130a7614f427d8381068e04cc29a84e5006a0abc12284f3095612a44838b71120900d61c08121001614d401a815b0b42110c2228cd0806b0d1c009808d00c200d462580b10b2a166433f866f0b0218340b582a1143a076c669807882d7004c6564035802600d40b58c6f044228720b5c03507020d1c0468061016200140dd823f0d3e05aa002c08d00c202c42cc866f0b76165433f85d10b02285c51881db00f200140e182b104ad00d60098a43145a06ec01a4381802614ec29e838109f50da61618ccd0ae904361138a18806b0d1c009808d00c231bc67180b08027002c0098c9f046a04341ce8369075a00d465b85af14ce0eac2a745af996e002c6188c870bf10eb61b4839d074e0eb42a7c53514ee29c45c7844286d30e7429a83a1074a0e7c15d8b85088629045c78a68821b05440868013046a327c046800b00c233642a782c904ea0da401a81eb0b5e28e21b4c08d00c228e41b485af845602c42cc866f0b4601842dc89e08a9f043400984eb993e10d651c837f854229821b4ca79077629aa088c0b10b1a165a086c1510222004c11a8c9f001614fc29a853b06d20b2413a810d024207ac350808d00c228f4275822b18b104361b48013001608d41628111026614fc29a853b085a115c08643698222004c11a808d0016018421a8bc70162166433785a306d20dfc5328c8714b90dfe64f82a100c2324a1b4c08d00c204440098235086a2f1c05885970d02186464f81330a6a13dc1bf8a3114ce29745d7836914bd10d60888013193e04cc046800b00c214d421a84f7138602c42cb86810c32153c5188a6714ca17ac2218b8f14bd153e0098c9f001614d46188443171e0a842d744358222004c11a8c9f00d604cc04680610a6a13dc4e180b10b2e1a0430c837f1462299c2f58a5f01321d3a1bfc59b0cc619040998435197504460098235193e002c1bf82c917f6054413a81110872153c0f544eb80c213aa2a7c08d00c228bc11580b10b3219bc2d189d914aa1f3221cc3bb149d04461bf8013001608d4164827502a2327c0468061068e0e040f589d708720ed42a7822b01621664337860d0b4604422f5c2eb140d0446194801105d604444ef454f80262fec5fc4439935628f21c0c503064a0ef41f4437f8bd60dfc0ad85a1077229721bfc5eb0026327c1f089c30266023403085350162165c3408619087228c452e8a67175e0ee452f8a6506d312fc539895906d20bbc178854f06fe0e045bf44398026327c1f089c3011a0184058859b0cc619042f58133197610e41508a3d077228d22f5c5eb0dfb056c0ac89da8bd7004c64f83e1138604cc04680610162275c2cb86810c3217ac5328a67076a297c1758a728bd7004c64f83e11386023403080b113ae0a8464f8a3d076a16be2cc866f0c1a327c6488a368b43056c0ae8a6487c30eec1de83e089d716e44f2416b8b3219bc306832b1712338452f40138016142c2818c1f0025043622586fd1429004e0098a61002604cc00585350a16140c0ad816b073a16bc22184f7088a17ac2fc8baf051a2f64044810d18fa09dc44d84eb112d0436037810d14fa16844cc867f19bd17ae1d78a788b5f0e7429a84f7196e29fc1d783ab10ce1c0a0b5c16b0026235c0ad808d00c2002c09984f7058602c42ca867f0b5e14d4221844500de142c281828d0bd602240bc48d7826614d42848503017e032c1dc83bd076a32946648a2514e21284243895112aa12fc1598c6711ae167612f81f482d7056c0468061002613dc16180b10b36198c3208a7914ee056c0998438802705ac009808d00c213dc161859c91bb182c2c6c6810c31004e009816b87420e941cf84f71709004e009800b0a7e14d429d816b0d41092e04c837482d7056c009808d00c20ee41de83b5058602c42cc866f0c1a05ac5108ccf144505ae046815b00c202c42cb86810c32165433f858d076a0ee406580bf026605ac1a38cb914d2339c1b48365097e001c674416b811a056c03080b10b2e1a0430c85950cfe16041de83b9076a04cc0b58a6919ce) (q (ReplayFast.packedGroup 6 0x3a4034853f0a7a28e406b89a90092058c1ca83570105058e024809301d2029a09eca3f0a6a14242818a3509420eb444a88b1115a0ff41fc8551097a12dc5bf413194ca14fc29a853b08ae298422589448243282404240138266004a06dc0e10161022604482a114bd022629d853f08ae02246188a64811314d41fd84350542299c22584bf128900d600280e1132d003e0078229044e2872007c3691461002e2258432800b00140b58c96800b002c605800b001e0364090816b0112036c29a8baf001e001403085090a0627ac4fb89ef03b6088401a81eb09420ebc24385a50d5a3222044c00b1816003c044800b024309041648283000a27c2044c0d90111045e3c58c0f1851022600580891816003c005821d058a00144f58221193a27ba044c16b01b600144f789f913d602241cf89fa8113076c00289f90122003c0058061016232242cc808913da19bc12285bb18ca0b2206dcc35001f0014007816b13e5003e29a800f175e17a201ac535175e00140058061076e06ec66b802f05ea1d544fa89ef13ee27ac61b803d0686036c0ed80790b0219fc2ca80b1074227ea007c00f022e003c161803502d60014500808913de27e44f58091075604840af89ce8243076c06d8097000a018405885990cde16ec4e78277037a070a08bcc9f02d60222086c43913cd003e002800b07c2043419580350016302c637800513de27ac06d81db139e27f40af8277023e003a086c00b18160f8400289f902420bac1d38035000a27bc06d89eb03b627f403083490652182433f8581024601ea01ac0050492002c030853509ee00d44f989db14ce025409e897f005e03d44e28117021a023c11584bf14be2ebc1bc8a5d073a0ed415d8a6114ca0d1c0b089e2821b00d40868233146100d627b800b0a7e14d429e80350262327c605808901320dd41bc8bf7198d04c601a8005001614d40b1813101322ebc1bc89f7005e04f2098c16309ee00d40058c0b000a002c4fb808900da04c20b1c4f7006a001400580610a6a058c1af809906ea0de41bd802f05c60bd43aa89f51402318c01e8343075e0cbc304867f0c060c120b1c00b09ee0b0c605816282d7002c6054163864a16c40028061140227ac4fc8089090e0bac105832f13d218440be81d90c8616fc0e24089800a284201ac4f7006a05ac0448163193e280c0628c9f04ae14d405f800b027a00b4076839d180e09d415d89e11472023c6274257800a27ea0b1c005006a05ac04480cb017e13dc0058535058627444fd813d005a03b407a81f918da0aec0b1416b819602fc0028249001614d465283b513f629c409e84bf005a07e451c4035873a032c06280bf09ee002c030853501ba00d40b5808906fe327c5018257027a00b407680f5039e0efc1af8baf191627744e3808f022e02c4603859904ea1aca1dfc499077d0dfe01a816b011213dc161837e82d7032c05f80050492002c65c8c87076a05ac25f8a6886ff03741ce80cb017e002c030853504ae04f401680ed01ea07e40b1835f175e322c51089dd138e023c13b81171865058e1ce8005049201840b1808f0162166433785a306fe12fc51189df09d627221bfc06113ce27342758a2a82c70e7406580bf00c201bc0b18a1713aa024413b80b118aa270212bc0dd073a032c05f80050492018429a89f714022ebc32a89f9041630ec0fa809113d2268c0fd80b100760e0c624809e806b032c06280bf09ee0014124800b0a6a0dfc09e802d01ea07e45018257039e12144e883b50a9e0d1c06e839d019602fc030803502c6277c4e4808f0072045c4f14257819602fc29a800b027a00b40fc80f501da0014124850b0a060a344e883b504ae153e0af89e713be10e625f89d484af280c06e839d000a09240308439075a023c05885990cde168c12b8061090e279c4e684eb84ee321221cc3250a06142425080dd073a032c05f8061006a29d4511816313be27240c0808f04ee045c52988b0875b28fc2438a1686ff03741ce800504920184500823106fe327c61b8655076a022460a437f800a2804118834701ba0e7412489eb090e0eb432a83b506fd0eb60028061041630ec4f489a303b215a21bfc005140227ac24383250a061424250823101ba0e74030808913fe154c39380b10b3219bc3068a0486d308b450b432b9482302c4fb42bb800a002c06e8c0b13f5071e6138580821b0014005853513e628c404a810c82d70014005853513ee043451a4163800a002c29a89f9146e0436528813c8113057c0b189e4806b018404885790655001606c80048027287453385350a12140c2508a5d090e2542002c1c70026001401a8089021a0e740568133011a14d45248121144a076c5d581e90fe1043615d8a48811305ac0864075811201d2086c035002604cc2a085350a16140c29d810d06d20dfc1d783ab1752025c65485f905ba2ebc1468a5f07030b3403a437f8a8214d429d8a67147e025c6548a2b05ba076c16687c886d326f4526410d806a02bc5188ca119160d7c1d48c3d147902be1ce81bb18c231d201ac013026602bc01a837f03d615b41b48381021a018403785350a12140c3fa87f109ce07a425f8c950fdd0e0601a80af000a0aee51c823d05750dfe01a80af000a002c12282c906fe087c13a808d13c203cc0ac8c4e86ff00d412280af000a0aee00582c904ea) (ReplayFast.packedGroup 6 0x30405d853f0a16142429e800f00ea012460b8211010604940ca80fb0066029c184839480eb002c11b82d5058a02d40a78264801f09d404d800b046e0b541628169016a325c0078091000a261c4cd89890752089c0c0826503f607bc03a85c28137002c11b82d5058a02d406080bb021a01fe61d85ed003a026c09e807e8137001404d8982821b002c08681630016285c117815a821b002c11b82d5058a02d464b812104ca04340b480c10262058e25f815b89ee15d20a7c5410a7a08640268bb1027b04944cf4131812227b451e83a90262305c0928c728263150429e8219135201345d880d302263092090c00502410436005823705aa0b140b480c9016a325c007824701220abc29a89d3139e16144f28bf5075209940fd813113aa043411388d903de25642e285c9059e19bc32185fb0b76186c34381cb06d619b428c82ef05e21402098c9cf18762f0a086c09113aa043411384f313c212140708c0d0395002e00586b51816002a090c98909ee12fc4ce40b1800a2632042c4b30531003e031806513a5002e0058c9f010a27e4090800f13ee0e9c1758131193e30dc4f98155001e27dc03389ed045227bc06f80b10b3219bc30682cd048601ac09e818317fa073a09ec9ef001e27dc0338243193e27b461b89e903fa12546214131810a002c64f84f7024102be1cf83ab14f102160428c8f0016003c2f44085810a297c0058c9f146213dc53384bf000a263c074806b0a7e14ec29e8a6103da0124041835b14c6116c1ca8a5b089a0df44954085810a002c64f813c810b002c04282a1193e038451c40858016327c61b84f7010a056c15080ae81b70cd41f340af993e270c11a806b147e28e41d580af146a095c24c81ce815f03a403382eb01621664337860d0652327c035833d067e020c0278a32810b327c0de40758d02165c01a80b0802702c42cd86630c8210ca007c3bb1481002e00589f9001e27cc63789ef0a8214ec16e8c8f13e627ac042850b0a06004c1b181308027024406f815500ca0b3462681fb002627b404b8b7c802707a4042400b8026003c52f8c8f143a002c1de8005131e01a466e80c7016a13cc0e281ec801705440468a4301be01941108a65075202c42cd86630c820fec0058a60802714ec0078c9902d608fc04b81f9030a07d40fd800f18de056c04680131446291c507806503ae0b3406f80af1805004e007816b012e08fc0fc818502f6008c00e8013016a03242798075029e00144c380df1906019416681be80eb008c00e8005029e262a009c53d0a82025c11f81f503f2061410d817b004607ec637815b011a00140578013077a0334072820b1315004e29d854105ba31bc0ad808d0a7e14d40f5820b01ca03341dd845718a201d45128013145101d6046815b18de036c2cc866f0b7614ec2a082dd0a16140c146807507f6058c50981d70385082e002898701be320c03282cd180507ae29f85350a76292c1fd84571492112c46982b3129105ae09e800f054231bc0b541c58092053e2558082827b0a8451b4131851a0e0206dc0db149229dc06f8cca81b70e7c06d4013859a0fec22588d2801f003c05d80c7029e004c4f989f913d60244032822d02620484500820b187607d41d589e9134607ec01f813d01a6022209ec38313f504c612384e88027003c0988013000a263c05a80c1038a07b2098c013001e031c05d813d187607e412b8130827b003c00981bd016a030409e81c5809207120b5ca39142e27541cf80e114ad04f615085c68263001404dc14112f9004e046800f18a213dc2d8809b14be28745338a5d0da60bac24389db01e6004c25f8a310c26082c505803f02d5004e27b80128137140c00784f70a12128406380bb0a16026c5118a7518020a344ef827711620a841598a370b3a21b204dc4f70a06142c1468131013630ec09e81eb0542269a0f5c277089104f6150813c837b001415089888263140c28484a10262307429e853f072e09240f581bc82630a840a089b6801f00140078097046607e4098898304ae003c09884f7140227ac4fc89f3187614fc28585090a0614f425089f7090e0a344e78277072e06f2098c00f012e08cc0fc80050262263c12b800f03ce04c4309820b141600fc50e806509ee326c5338a5f011a025c11981f902f62974175848713b603cc0b5c0150ad61a043058c2c8263023427b800f012e08cc0fa81fb1876082c0ad816b0261095e0748023003a07161ac808282630014098899482d7003c04b823303f2008c0b5801d01d203341998082826300144ce83ab130e0194098416b89ee0b0c0078c3b0a16140c2d8828d02d6288c4ef8a711366035c52b416b8a7a14fc61d8397012e08cc0fa81fb03f2140c28484a118a205ec0f3816b038a09240a089a6849314f429f839704ee27844d089dd0706121c15c8938838b30ec0f381bd03d6269c0e28a24837b14d40de889483d7121c53589b1038b0e0c44584e7111d06f64568361111105ae04689e714f226dc24e8a6f01e60bac01f838301ae027c00a856f0b2104c60028987132e26144be822d007e0e0c06b80899966027a007c53f0a6a14ec27b8121001e17a41508a5f14ce12fc04486a1064a26fc0984089877202220b1c3fb17ea09dc514400f89ee04842858503051a003c5188a37142e275451f8277075604f452b80051312))) (q (ReplayFast.packedGroup 6 0x8840e4498985ca0d0419445a1878e168431440818092039404043bb877608424c3c2f5058926160c681cc9307018c0b082a693030074084497f84ea09dc1648abe888310941b6844092fb039404149598a1e0edc17e82c288e319cc326847092a3149c28748f389a623ca4a2c567174924e622f847091e70c0c23843d189ae027419983d1071d02a602a80a891af2ca459a84bf1679226e20e85f68d130ae4344489582662c42384c4290e111bd626b86f491130cec339853090db2bd40a08ade8e13136c38448678a2e2ffa3f7c26f089219f429546cb899e1b2a014c0930032025c01481b504311f36239878b875a17723a7c10104dd036e29180da8e4f109c1eb47238bb609b238cc52b0d631ac433947098132024c1cb46e98dd205043748093012e04fc56e46f589a21bd2381c099012a108c12446ff885a2f2a37ec55d05b11bce19983ad08e11ba60498097012a2b8c0a48af28da7006401481b48d3f1804261468f8d1e2c52349c6930d3d09fe28b827e8d6b10c42f2427f84fe14ac359c57d0cf915ae01b8077137615aa356c2ab04be0b82350c41906d5158628f85610a651a7e57b814915cd1a4e09f814115c11a3e0a08aea8d1b08ec0c581ce8d0f08d4343468b87aa0f941f383b90b8d1a2626881e90d0631dc15141938322064c28746878306073a2e3c2f30b8d0cbe1d582eb090e0cba342c091075213a2340c11f021d19fe28c85568cef1a44338467596f214b2337c45f08ed19b65f78b68838f071c194466b852e14ca334c06d07c5199e1fd83648ccb12fc1b3423d812e08f4066466380c6308a330c4810369196e02d80328cb311a4292850e84bb097415584e30142085a32bc48309be13840544637876618da32ac15318b2043a2fecbb90bf9194611b82c88c9f109c22d464988ba11ca323c45d1821190e213854c8be7109c1ea438b8be60e2c3848641884e187a1c5c40b011a022c1c5814d01fa103c3938091080618e437f45f38be618121c5c41f0de62f5c1c5463785f208421c5c38b01fa184c302461b8a02197a1c5c6e90c361c8c393808d0122022c31c86ff07ae104c21584270de61c241e184030c6e0f441c584d3095e1c6231cc42307ad17d626685f48c670c6c1ed462f8a4e0fa2316c31707b1188e18b83dc8c43159c228461f8ac6116a30ec2b704fd131e19983f9098d186e39385130a5a186633984310c09185e18d84828c2b03d409b46138bde18465dc826e8c1b149c143460b8a4e0f92201c42f08051826233846500651816046808f055118061fc83328bff1a0c63b82a88bf306140f945f58122023c2fa45f797de14aa2fac45f098d17b600d81ae8bd7109412445e780aa029a2f0c0570369071e0e380768ba30124053445980421b42220c4410465114e22c854508a50b5e11b826505ae2efa2e7c0e9009e2e2a2e6c421087608ca2e4c46d0a1d0bee17d850e8b8f0d5410845c5874613a22e1c35100ee162c1bf83cc8b7f10ac2a645bb82d216c22dcc44d078d16de17283288b67121410845b1848a2e522d7c42b07ad16b61368bdd0bf60b3a2d5c1870369169e64085a5974200522d1c031064506de0c381b68b43289c03c40f382b203cc640459d8c4a0f1a2cdcb9d08ed0bde17b850e8b333064640459784fa16562f185d68517149c1464285850a141c1454089811602220e4c0650391125e03684968b23054c623458597320f922bcc0dd197d15d61d189b88ae708b452b457180da2f8a2b7c057175915b60a98a1e8ad7022c5f9456980ae06ba2a9c535172d15460028b8280f3018403c407780c201da03dc06100f5070e03281c2813f022c04f41ef811e07ba1b3c09106cd0ca60338328865f019c197432d80ce0cb2087c063021d0d9604883648a9f19dc32b45398cee179a280c6770c9d0cee343833a89d71a1c30f44e98cfe169a25ec67f0c2d127630085fe893318042fa44498c02178221cc6010b9d10d630085ac88231924323440f8c9218e2206c6490c45102e32485aa87f319a433043e18cd219621e8c6690c410efe3348614875b19a432843098d260c221cec6930cb50e062fb866686ff17dc31643798c861992178c66305e10dde331863286eb198c2d943738d0218121b8c6810b6d0dae347853886d31a3429c433b8d0a14e2199c68b0a710cae3448538861319ac28042f18c5e0f4200ac57300290bbe11e81f885bf01ac60342d98a3e14ca0f8c09703e10b1604c83708153024c05441cd80d60732161c09906e50aee04c837683a301ac0e841cf80d6073a0e9c06b03a507e604b81f883e7025c0f941f5812e07d20fbc09703ed0a0e29a840c84af14d420742498a6a1042119c53508150846036833a810301a4040408780d2021a053c093014d029604980a4810701a40414137812a04da09dc0950275003e1af800e841701345c641d580d607520fec005133907b6002899a83d700144cb41cb800a26520e2c005132506fe0028990837b00144c54195800a26220bdc005130d05ae002898482c700144c0415b800a25f20a7c005130504f6002898e82630824090c5dd022f19a42e6410d8556085207dc4e30429026e208844280ff0b7c2a382d8801f002c2858503022e002c11b8bf10a16140c007828880eb17dc30e400f801608dc16a82c50176030405a807f001608dc16a82c5016a) (q (ReplayFast.packedGroup 6 0x284e20f89269423107420f892e941f016c02b83da941b0adc5c0498d89ba2632505cbdb0a59281e2678a068b5b0adc2d64675899a19d449c4a09899e25fa503c93118262802502c4d506751e9e0d281a30f4d280e5ce89389403139c28c8554871b05141c649ff89a2208a228c42908a127f60d187b68c9317741d686488613147418449fb8d622da23e6c7cd04d911ce23985dd04d911ce22f83ad08e527e627284fa821f043c1b549f786660fe449849f5899a27d2498c46109ce1302429c09d071920e642984d509a620e2429c85309ae24c24fac4d1099e20d2104cb770411014e02980a693e713344bf49ef83461f3a4f6c10f0ca527ae123821493d3133446549e7899e133449949e58a2a14b24f1c515179927860cb826c93bf068c32449dd89a611c24edc2f907660b0a4ecc1a308be13344ebcb9d08e5275623185230a1d1e460ba816f0f21274e5eb84b493a3032416346ed80121bb24e7c1330551273628d82b70aad0bf617e8cd48cbf063c15146118c22197a4e4c3b7047e07e40188cd4932b265434b49c79792155a4e2c6b10a61270e2eb826c83e307c433949c180b606d24dfc42f065d26f626688de9357007c0da49a98552063c13644c988c2139c26449a1889209ba2ecc5d916d10c7e18f8997835a120a4cac4070d8d263612f861e92ff0cec653497d82e21daa46ec5130bed168606e85a087a3107c1e8465581ba1952307c0dd0c1d01a60498068813f00fc04f4403882a100a2bac0e10ae90d961cf83648e5f059c02f457381ce15ca036c72700d91ab62b286ac8cdf13343374553856e2f2a243c0050aa506ee0468535012227e45d789f7011e27b464f89eb037628042848503090d162624885888d97135c3654713809225f236bc2950ac112861de823f0199121e24384a107151b560d282088d6f03f413946a78876114211ac23503a51a6e016801b0369060e0c181d0801b0034194468b877a19de0b484428b63149c144406980d203942d8465586a233022e8c0e50ba106ce24081850365035e0b386148113035c1d280888c6711ac019461f8aca13ea1b2c2e706fa0d921ddc4930775164600f81088b131414284818d046a073a2b9c20d09eb0154052447f98b60ca2238c51508ba11c429641c982fa07221f4c15307d1002600480fd08fe01b606280c100da0f8c31c844288ff002423cc0fd0e4d0fa606f866281df03bc64043dd85660cba1e5c4d10bed0dc621583dc868708841138aa88407148c1f4409f8406027a13bc59f06fe0f2a0e1c17d0385043e22482728013002421686688013043c1b88277068e0d0c1a4800907a62d82004c61f00110f163c5847884ef043c00483710ac601b41e2834f06a209dc5ae43c580da2d8c1a6827716bd0f06293868a86e30024087806d00d20f045668acb06960dc456243c180d20f04569833f06e22b221e0c069068a0d0456383718ac609da197c6770d8d09de1e9845a8393075c0e442518b120652007c00f039507660ec8b20801300244d0870d13961c4a087c10f00da01a45428b0106a22c0a087c10f06920d1c582410f80d2043c1a28a88821f01a454540c38a560c243384009888a0022035c45f099a11ca011c50507cd002601180091342030c060806b00d22a8c5478ad307d6268c293897f0dad017e20486d080470024128834900be09441a48343021e00244d0806b00462d8413b84810bc109de35b8b2703b22d02128c9a104a20fac4d1872f0a4e1b5c13785d716da0ae45e54251801201b45b141f197ba09ca087c00900da2c04004834306922bfc08781f1131a2be20f8c06b15fa07644d0805f0d6d043e0358afd13420c6c2408af903b21adc35385310836191202fc531132a19ea012c34316a5002602f835113520022010c42b0c65005e28985548013017c1a6835100420f041e2833d134201b4012801716be00241978322801301b4585815300d62cfc011846f09022c940ec803b04a205f42c0858318320dc42b6810f0352002413b81fb0b222d6c11381f116890cbe4d1831b05a3148c25a405f889a0084034806d159900861e283c307820d141a380210aca13d402f82d1065e01ac0348aa4865f0fd4034847f08122b641978ace88ff030c060806d00d22b6c1f484870a4e148c16389970da90cbe175832f11ba0d92168c3c507820d141a380210aca0304061806b00d22a4455289a3152a149c2b982c71581017e06280c100d601a402f802508862a9c5498adb045e0b4454b808d02b2167c6628cd5065e2b42010c33f068e0d14034802115911166175836485a3030422c4021867a11fc1a3834507820f1403489ab157601ac0348aa5152226f406280c30182008400b89a30886149c31c84230a9a0424089865515820b44163465580be09dc116869b0ca926f606280c100d214d422181ec9377068c13649b98bb214c223fc025002e136c23f8322936f26cc55a49b5882a15fa4d9c347069a2d3a4d8c581184e0ca24d7c4e10a9926ae036806915ae0d1c5b249a980da0d1c08d8b0a934f075c0ec8ab0934701b41f349a180da267e28f83e6933b046c584499b957604745464999822a2a324cbc069152609dc5614995882210742274993859e127434c499181de198a4c7c1db03b22c724c6c017004606d2307c5870c1e0d1c194800700ed262e29382fa8393) (ReplayFast.packedGroup 6 0x55411184e88cb70bdc32d407981ba01e21d7c0e307990cb61d7832c96c70d541dd4ad18ea21e0626b8780907b1354269883c8e9b134c3a6486d95a221b25b0c8ab056223b25afc2b3057221aa45bca6d116d2d761d185c296b729d43064b4f874211341a283cc8ad703442b543c986fa0f2425f86270b1a0d9a1e4c37d0791170e06e85c2968b0a7c306413781f204da3e5c7a70f952d060748b3f809e020a592c0e9010d290e2678a429643137c215831b07312c7618b83d484af109412b427197d209b20a2c14504e107c60d181f10d8d09ae018802f04d52686267841f067511ce26684728ca7185c4d086528f3300bc2f5879904652c5629b8af2962310744a44b0b883a1064469499789c20c844cb4b0984322c1607380a681ff03fc1374b03883a0cea580c4d30e3528c628b8c6a8fef28c43fb884895eb135457a4603984e180a565c0dd1595280e2668a02868301141a04aff83d20aa257ec1a31469122e28e848a93d70ac45b382cf03ce27aa57cc5eb15ef035c1194af5834a1c6a2d1c01d0b452b6e56d83d695e7068c38d4aeb88560c6c1ea46b38572145c5de86b30d8d2b9e2a0853d042a0942572c5350846153200bc42f002d2b8e2a4854b042d2b8654482f500152b7e289867495bb1c9c2138adb80b20f5256cc2b905452b5e07a828295a305245684ad382aa03842cf4707847e07e22aac51d03821c1a200c42f16da18d4200855495a304fc572499d807601da4cdc99b02462672567c02d021129ae015832294c30ed4204898693cf04e40a747cd806e01da3b8c01b0ee11e660b381368ee300bc191423b806200bc535418b831608ec0e646878d0e239c0b887708d0f05d40b787988b13162434384828b730d142dc444f87620e9422745a580c60194140410d89ba043213ec28104fa018c2d241d38486074a38dcc6b09fa1f321e4c39f079109f613e828102be3202162c3b505891c5e15c889c8e1b0afc03f470589ca263237bc41906751bc620f897e8ddb0aac12f8a608b2b146c2ca46e793ce25c4269893a8d5306340e840ef82c203ba334c3a705d60ca21a0c2e506820c12309c4230505031630982a481830ac4152406d87de2b1a004c0090a3e1aa406280c10dda2f5c334806d0dee110c07e841b159a0c5c38d84d31735002629186a9018a030400487050dce2f5c33486f10886106c5668423062e1c5c2698a5e8e0b01b407e89e28dcb2f7419d841314791aa635487050e1a002425986e48e0f0ac413e470580121b942588705159e1c1c28a852d0ce62f744dd4acf801212ac3724939944e01da307c3a10c1d130626684c089871334261431f89c60c7a30bc4cd1271035626f861680d305a4034409f81aa027a541c42115052b3621183d48a6714842af85328c9f159c3274acb869a00f403b41c78236183c1a38ba10ada004400181c69593105c1954ac782021fba562c42f17952b0e0278be68733024c04c83989583025404c8248957f0f9c55dca7b07c92ad645f84e711812ac629383e6916f22dc47a4aaf94de13ea12cc219043609640fc49c78566271c136420783d2081a554c42d08a92a0e21d8282933326645414135837a04d40ad4aa788f209ba551c31b07352a5e26b84d1119d2a4e04c8a928af70acc1524251837a002c128816a83ff032c0ff4265818e15ea0ffc0b904c904d60dc813503fe065254ac1650da117b601685ec95270bd4019432f885a0cba548c2bb08ca0bd42414a8f94fa09146384a8d84be086a545ca6f0c3d09460dc825083df12fc0f74a8999ae002a542c4d70fc529fe12081ce94fb09142794a7b8772084253bca7710c1187628d861c916f0ac445b459584da165430e438f87860e3a538c7dd0ffa0f0c3f445258a4a29d42874a6d856629c24c7ca6d1532263c58c41df833a077a53cc16907c529de0f4897a94eb099c53a4a6f816e02e42794a6d94de29b253ac269006529ce14f80b094e30ae44384a6f83ba075c5504a6d9656263c5574a6b84d60bda534c0f70a1d197e13682b30cbd294e52989cc94cb1ff40e08962932b265400b4a63834a28d2163c0b7016a0b1a260c45f098116f61db85bc88e30c042384a618aca0b7252fc63307ad290e20b8a428c6703f45cd446988d218ca52ec4d5034a1c8a52dcbb904d906de02d81b694af1354266885c94ab10bc3c640c38a2e030a2dec0990b7927f60d289fc880313fc2004a53979209b2261c45f098511ce0d184728a670a4c299448b8382122a4fac19d0fad0e262238388907327d441c4297852e0b62528c3e507ce0ee42214a4f876a092a526c35f06020e52525c19d0fe929261da82c28c8b19142954a47948e133c2688832948f24ac26b884a948b145c13e48b18a26145c28a88b094871a0c31a8b729483144c3f74a3f947e133c268883c947f217c26b893c9327264c26784d11075264e42e84d71275155e4c98556947b2f041ed4a3b833a09b251cc2f5057528de2898517116928d635886c6946703f431c46b78d6e18e2518c1a503461eba516c52508d6143a515c1a503461ed2514c41d0832251a512c4d1108111de5dc850104e2286423b4a2388460f5431c8a2185ea287e02c8322943b22744f6c51717991fde0ce87f68cdf27b433749ff899a27fa50cc30101fa0f6a50bc41f083a24b2509c41d1425285620e841f1191))))) (q (q (q (ReplayFast.packedGroup 6 0x175c31a8c770516272c5e684ff170a10640998b9b0552101425d8968851709bc224867d16d50796145817503c90a2e0f2869103e2050c1558b0b09362e6c21b869104de175c63b81f102860aac5858b9b0a9615041ea83d717ae00244f6856b0ff2235436e817102661dac15282af05151fe626984cd119d15ae43584d310c9126e0f8814305562c2c348854b17362c7457588b9099e23020f2c1f10556079424d88bb055607c434884a713c6238224dc1e503e21a440a1826f089219f424d813311fe129c4f2894289371a4413785d718ee15ec0f281f10a962c7448641e58d2207c40a182ab03ca237c4a0813304de175c63b857b12c107960f882ab111e126c44784d30a6e1a440f8814303f609bc2ee85d70bbe11242e08c77081619f44f288e7128604cc3fc816f054a05340d182cd0ad60792473c69104de175c63b888f099a07c40a188e7026612ac47f48e78af625a2447c69102862e6c5e68419170921a61798a7a87670f5c5588b4f05e60f52145c1070a4e2ac41d982f30a1a0a2c5a74325864a18ba306cbcf181205943064019803229aa348c0fd0a960f5a2c2c1010ec51446099857a8883171c1f343b392a20ecc53a4437917a0f7626688c0804729ec01143b385e62ac21b7c5f30a3e267c1aa82f307ca12a453d4233826610da0f8c54b0a8e116a0a1c5470a961a9c15581f106de050c29382330a221a440a58bcc85070f5c124c0fd179908ce220854b14da092447288a3046610b414183d7025e03f406242498a96107452f414387ba0aac34382ab03e2152c1d9824907ba0f5c07e85850286239c20e8b9a828705d4452826f05622e6c2eb8c7702860a921eec54b07660a0c124836f055607c41ee886902ea10b411988a30b0a05bc3cb45858a960f5417a85410a8e16145eb888e90d3239420e869186562ee45e243dd94660f7420e81f117350f76289854b07ba2e0c1eb43dd85560f742a583b30a82151c141842d049218e41ea80fd05ea1a445588355117616141f887688d2321a413782b90d22175a145c18d05150f762a583b3050610b41ee444192d605d447a43b387ca035c31c436f86de152c28f83d507ae2d844cf8af717560ecc19a85c684831434120436f8952152c259844106de147c10883e6911f149c4ed83e68d1f133449e463792c6259c500896a893726f447142339752154a116c43b08a107c62a5823317ae07c41eb899f15ee12a431b41f1846616bc116868f0a8e15042a5823317ae0dbc0f885850a4e223c5aa80f709360a22447cab103e108b61198bd7045a12d2347c5470a82152c1198bd706de07c42c282ab053d16161eb8ac115622bdc516863683e30aac14c82330a960aac1168547111e0b041b78bd707ae0f54353858501fa0e4406b868f16be133452481f115f228dc1f587ee95f329b44bd41f192d21fec0f8896694932304159891a911f2be42d74233845a08cc155854b0a8e0f5431c86a701fa2bdc51183551562267c49689cb179a145c447492d91a205d4496422d8a962c74566831106360f5c5248af6845308b41148b2895832b041eb86a700122d3a119c6390a962bdc119837b163a0f541888a49949216125b0cb1d0a3e0f541eb831115ee12942c28a7b07cd2d7e5af8b60846708cc21d82ab09a6133c4ae817511d108ce1bd854b0466276c1f14bd186aa0f8a5b9c5070a162dca5e7c0f902752d3e082810700651e660a98c8c88b303845a7436f86de1e62103c4d1040d0e9e1d3845896cf0df45b34b8f8aca2e3a2dbc3a10b6d1f362228b84826b30ac09a411981a21f32086c25f021903be08c80ee8e1b0a3c3864a8d89ba2a325e4c4dd04b119ae2ae866a8dab135436a4bc78a6a2542546c2ab15192b8e214845a945b099c51641b5836206d40c28ae29787015c5e74b558212016456645f9847e17e24dbc9b716a92ef618080fd07b1147628e8bbc83c707040f14319820e0c641ec4bbf88c603525cec2b1027e0a922f0c45d09a62e74479447d884e1152228c56308a106260c4847d0bc12ed629183e69763133426a8824975b135c5814b63811e3082290c43b0b9a0bd42c2426b84d60bea143c52117a10906143828904822d8a08dcb0702362a825d5c3d707aa016419182f307cd2ea634a8ba597ba10c45d0c26f027e15ea5ccc6b117a5260614982d8838f0e840e344958b2211b45da898083a712540e944378d862f821d5c3ab086d2e5e15882b91189199e1d48666972b134c2678972971f0aac26e8ae495ef2bdc1244b8d80a2029a026c04d17cd2dd626d856316e9190e2b1864297130c741b84b858a2613f44a48b89129e1fd40d1826d0bba0eb45c2847497170cdc1f34b898a2614542518954970b0c042f94aff82022e6a2c8c02f0b210b6e2a582da828b13340d28aff03d2051436a420989ae027420f8208840b0814090826c86270c4c1b84b8381fa1fba4d1c1e915b1002600489a297030e4451c466581ea1b422e2c0e10b8910de1738664869b112c21b4079807a0d3403c47a383161e8c10c4347868e01e25b1c18d039d1a161798b62893f055c342449b8936127c2874b5d888e2d724d6c15713592df61e3837b170e10ce1fa843296f30364091807683df08ac0f74b7786fe15d22dbc33f0b6d2dce0c981f896cf0e7c173836693130e843148c5b131126b61d189ac96cb) (q (ReplayFast.packedGroup 6 0x145c29586730c9a01ac30b865d099a19c42f1843117ba00542fb42e98a2e14ac3398bdd0c9a0bc4174806a85e31d3c3b542e9834609bc0808736818717cc1808617123a2d4c5eb852081831344267881e808f226c3b44015808e17d422f851704de066c06185a505d203c400a82f107ee03024bec4d1099e203a3adcacd0eb5237e2688b028f231e444be88de887b108421e48f788c623da536c4db14d9128607184a0869b0e8c1a645b981c216e20e3c0d9038d1a9e38186a682cb0594604443f887e114a1e4c39f07912d6e28f8baa96af037c5b245c582ae17121a6c157069916e61d085b896ab13743214615883e1e0a1dac8c50586032430a83b4962310645884b538832224a5a8c41d10252d3e20e841f12552d2e18b85f28a8f107c49a45438a86151c10a43c189ce0f02328c1690ca12aa620f8aa895f303f435a4af7883a2272578c41f0fc9247620f888681d70aac26e891d021901f603e80ea95df107420f8884958f107c20e87e2902b2b1c40a84cd102d2b1e26884d5114d27fe5d889ff11d12b1602b803291f713444b947e789a21f9a416c8c50c71209e47d8827099e20b247dc4d109ae23ea560c4e30b7d2afe4e983d69107107c20c8882955310644904aa5856e1f7a549c5d70bc62eca4edc91d042918be0738b8c88af0c4422b45cd8b9a276c317445788c60c84292443d887a115a142c28f057e0a124fbc527157d1e4e0b781750f2524760298216921b25a44a848ff8a4e22ea47bc465004523ce267836113ed1a9e31c86a715991536210854c876b184c1da88c588462bda45dccab0a1d04d60078134911f08c41128b4a90c704ec10c46dd88560f5c1ea830d13a5191659f8126882b144c20a842f0c891b0e56e83230be518be21d862e8d4f0c2c4e945fd84da17f4357464b866a2ac22bfc41f10e50f765ee8aa684f308cc48e891110fe09e4327890b083a0cbc4828b8f15da20bc26a8682865f0ae456281330d8509e611988c304f205d448542798466244448e85630c96109c43f82b90a362b0413c8aef120909e6554857e846708cc56383dd065e1a9c23e8af10572159409989bf1582134c26684d511ee09e441482ab111d1a9e15c8909137e240423ecaed0c72175c5e0432f84662b1c1ee856505720cbc23e4559884e1a9a1eecac70a2e08cc489864f121a10744798bfe84672a4c43186dd118a08cc45e88bb083a0f744bf42338a2e05d4552842d0466156447f86950c722f745e04aa582ea2a9409781330c2623fa462ca93084e158c19784548dbb244c46286dd15f123ce266891a8dbb145c58b88fd09a61b72431ca93110221e443188f30a26158c2138b1708aa21cc21684d3083e15fa5a3c4d30de12a9655286a2962f158c5714aa58bde101c5524af982ea2432578cafd0fa52b1e4408ac710f12bbe43f8aed0bae052e0a5826e95db0ae45b68c77179610b457682a4936b10bc4da4aed825e184a560c13308322b02170c56705c12b1e57e87b895831a0c63b86a2954b14b4363851711012a4e5498b9710c52a4e15882b3110129d60ba87d494db098c27d4a6b854a297e15786ec94af0abc16e4a49883a2ffa325c4cd12310e76325839d098527be20e88769383107c20e88f68f171e2c4e0838306fa2bb24e0cb51070e2bba3c5caf116ae0e145a94477830e2702200c78b0801002600484768977002425d43b380120eca4f1c0091785274e0048b4e88d30024234465b8012196a4e1c00916b5149600485248c13002430449bd80122a4a4b4c00914e908f6004823c8b7700242dd494380122eda066c009019900ce0048032927b068c22e8309138523ce0ba887691cf1354266882c91c30abc15242e585ca0c12447c4db0b7d21ae28b8ac68ff3092439340098c8200223e0c10117991b7620f8bfe8d6b108c1ed469187420ca2324c4cf17fd17fe2b184fa8af70774552456b8a2a145c3e045558c361302025c04b010513d625f8b4688eb112c23a43ab86f60eaa25dcb4f07b112861d283cc886f12a421b43938726179a24fc3b7058511de04b84a088eb0e7c070849f0b39100622e81a308e90f065b48b6f1399008e0118b92872f023c10f8c5e87130e5c27a8394847708ec49984d710a908ee26a84d3107507c652b885509a225c20f2c1a30c9226ea0c7c45d11e5050e1ff8361071104ee0f881e5028612ec09d84010476152c29789470266063c1e088a2847705d409dc40103ca07c4155854b0a82151c09d823b11c904ee0a182ab080207942a585410a8e04ec11d88da8277079425d82ab0a9611dc58e88c30aaa0c6c46883c3080204cc0a181710ede10141eb8299020a04ec58b45558a960f5223bc1e509760aac475840108ee134c4e988d088ef12ec20082ab03ca23bc22e81f102862c2c2a5832b13de11da25dc5470a82152c200823b8ad6260428f83d5133e12ec11d85548ad70f5c1ea899f097616442aac35514f510de25984af086d12ee28f83e48937030435a8554886f147c1ea899f17560c3455d440f82ce3022200c2ab03ca12a421b814311b604cc0f888e5145223d424d82ab0bfe0da4341840f0802100c25f88f0893723c426684a311d5063e137818f018110de34881f103ca050c254826f0bae31dc21b813302ea251a21bc57b02ea25aa202c3d5156221a430541e583ca1a440f8814304de) (ReplayFast.packedGroup 6 0x1ebc3e082e90f651f065d687e68f5f2a143d747bd8faa1ea45d687d08f63222443387bf07d61ee23d6c64f00291e56270821a8f27219c44f83eb10f5022611780888f07107c42947818ca62e3405b81f88eff1ef43f887f513461eb23b6c68d131d1dae2b3854c8ed3134c26a87aa8ecb1ec426b87e48ec3212c26688488ebf1e341b087848ebb24cc4a6836112e10e761ce806a8eb72344478836111b517260c385c88e6b107c20c8922833f067c4eb46f592be05d4475449b8266126a377c41d0eb51b3e20e8966868f107c49b42fd87360144052839501720bf201dc03b068d19b641e866c8d9713f44eb46c189a6135441946b5944620b2336c93509ae215a32ec4d309aa207a32cc41d0f2d032e06589d08ca72c2410a464d8dea1b2c360464983d21b3a311c4d50f01185e0b8816f11c918263cb81750edd153629a854c85f70bec1f3424b8a7e14d429e800b15c2092a27ac4f511ad173605a82c88b7f054c0b144eb89d6201a2c2c2f317450fc61ea854909050fb61f6874707d61cfa1f6c3f107da1ff22bfc129010115ee641817a8aab136423384828a4b109c4a2411f9672047c58341db8a4a269c54f81db163d1496596857b1635034e0698c1a89eb13d40ed857e89eb2d0c27a8b4884970e6c12544c18aaa01aa0bcc0d902f10cfe0f581bf067e0712012c9b70982009455c452189be16fa275c7e906c21fca265c1e90d3d13064d9833f156512e60658c70896f29fc144448b8c122432234c22d0b990fde20f8419118d0efe326865d0c2e293426040c18cb211a42924015802a030443788b506271b1c184cba50ce5030e25887128183005406180c1084e2bac39385f3163a03f429088831736132c184897c81870c4c0608015077e22ac36386730c9a030a1dfc0c10e4e16142f94313802a030458b8047028711e45cd40c1862603040a1801506361074566838f883222421c6cb210042035408281070c110c4e0608015083a2bdc20c8653112103060a18aeb0286005418980c1113a280c18086c881830fac06084cd17ae21e2189c1430a62052e3398bdd07ed050e00a8aef002a052c189838f028622141f5862d10e5050e31c84cf06d22ffc5cd840d09fe18b41ec8301028622441b0838d1485050e2678369081a0fac0a18874871f03f45cd84cf110a0fac258887286a703f43164313802a2224267886502ea22120a5c01515de005402380c18e6a01be5de8b9a808f13342678886802b145c5e680fd0e4e011c28b8bcd01fa01bc00a8021169d0056023801500de145c2968407179a03f433984eb0296219c01080c082972094471841d0042233c54b8ac9013a236421186b50c460c041c788c080df145c5e680fd0b5e005441c806e802b0c4c00a806f0a2e14b43398431027628c40cb867d093a132c4f5406f8a2e14b43398bdd0296219a00ac3dd008e238c294848b119e145c00a852d179a19e407e83bf0c5a0f64460830107d60f0c1a9829900de04b2245c047119e23a426983ee879f025c049821887831c4c5504047808e0c4e21582b086130c242f9402989ba00a2184ca390611011e1ee8046861304ec32181138582002a023c5170a5a19c42f1867317ba0054089814b10ce13342678047124e1bbc518826f01fe1d74021891f0fc6128c0cc892908c20c240e083cf04f9011e0ba8a15008e145c18983c10c9223221e0c3eb17fe133c46584b111710c4e50a8517062503060ba8a46808f011c5b4867308622f745ce826e808f285402380c10cd9011e50a83c109c2145c294852b0ce619e41f085f7099e27ec14c8047032e1d7454884a316b2233425b84b909151d7631c8acd06220ed21e0c51707811d6e20c89408eb314b430ac9a10ce515fe55b8abd097e2aaa238c7130b9e086a1f7c41f10cd0f062958673142a0cec4d089e8862713345ff4015802a0c4c1e0875f07e20fbc43e88a117ae109c2f980db11162c7418088ad13ba229a1e0c51706260f04296867317ba005455385170a5a101c3ca83eb0ef22f5c23884b10f3511c63c184d30c2a0caa189c31308e215fc5758759099e107c4bf87608aff0c4c238875d0afe144c3b047378602280a2bfc4cd0cea2ffc18084190eb511c600a83ef07e20c4c2388aeb0e6e109c58e88810afe2824439473795d621dc5778885099e1cda238c01507de0fc418984710be60c043b2887915be22023b2c5f306022f5c06d88b10a5a19d433989a1110d11c644e887708e21334209873797fe145406d889e8e6b25fc50188aa8ca718e4566858581fa0c043294471913a21dc26680db07aa11c444f4451885a11421fbcbc10b5d0c4e1ee83c1002a145c296867306260ac4209842b10ce133c0ba877e86272f743b4826f13420fac07e858506261d921eec5170ff10f0628b87c08563145c1414015802a0ac43af816f10dd0ac600a886b0eda1d1428b852b0ce2178c3398bdd05620f0200ac01507ee14c43398bdd13421d641ee875d0d0f10ac18d8a3c87bb0f7439a43f7820226e21eec1a313890f0628b826d1416075c522404793421f1a00ac015008e145c29583dd0ce5011e25180470f260f0434340478a2e14ac3398bdd04de03f4010874f008e133c3b242e9899e1eaa130c4dd016e09845b98214802b005428b852b0ce62f7413780fd0e4e1e4200ac01505d10bc620e8888802b))) (q (ReplayFast.packedGroup 6 0x10044dd43bf8ac610a426d83bf09f516660f487528af30e7c1be85788b1316bc2f3457b807a036403b40438042010a2b5c6490e55089e0c0822716c5073e270868d039e162405b89da88cf138423381ab0905151e0c38450849313441244529871a09fa04dc4fd0809026620e87fc812b14cc05f80bb013202544c0853b0a8a026c30544fd945a0eca25ec1a503461cca234c5af06460f6222bc45d0b350b6e2a282da88a3064c329443d88321cf2172c60305c9085e04b8093042d0db65eb842b0809031e06380c909e50c9e4f18283806226aa0a1c1b10285067e26a819e84fb00541b6827d050613342158327087a145c452841d0a8d10f6193836d0506133433a830104fa10ac2a38acd16210c9e13e8283087a138c155876b04fa10ac2668547064e10643e64327899a0c9c29643bf89ca0efa141c27d085628dc141443d86da10f44fe8a30887b2bd440d436d86da26342728a5f16e1104625e859c86db0db4208846f14c60fdc4bf84cd102a1d8442182b9137d10461b686c70ce619c4531841106762bb45a8441188de2bb440a436d84fa1044272836d0d8e19cc218846f087a1bdc09986a3102910f657e877e882309f4228899486db10f4384842909b6105430f838906da250a1c7c41d071d0fde20c841d107d09f613e806f032e1c6c2668a3111150bc6269806f032e104213ec06f032e2c02037c27d04fe01bc49a814304fe01bc13e8313119509f613e83f704fe01bc509897f05e10fde0a1801500de09fc393846901fa115a13ec27d00de09fc26783f702ea25721fbc72712e603f44e5427d828609fc03788e9099e1bc4476419984fa0962037c3f703322bcc563806e833313341fb8529028606621fbc3f70a5213f434784270a8e106423489248a8f132c50c8b9a87ef14a40a186c70ce62f74218854712fe1b1c339843117ba2e841fb4547899a2e8446743f787ee14ae51989ca8a53107c269806f80de132a27ec1430029132e5ff84fd0de5123607e81330299122e2e885e706b9115e5548b9a889f00bc4fb443d8ace10f220ac56514d90fbe29a8baf00160ee466d8676879303844d642a985ce0f22075c25f01d5050e0a182a904fe0fbc50888030fd620245ca806f14050fbe13f82f115e62e5434742f1942224d44b08b9505e2219c5ff83eb115614541f78912864f19d433983010dc9050e22782a9064e1fac2698142864f10541934143883e050a227c2a904fe24d45ca854702850fbe325896e8553113c363867308620c9c13f810d03ce0fbc1548b8f091a134c22b42a9971e1b1c339843117ba09bc15481010f110fbe22783ef091612364bf8af3158d122e1f78327021a079c36386730862134c5c7845795fa273c3f043ef864e2a342e8810d03ce097c22786c70ce610c413f8a1312fe327c5c783ef139e24821f7c4cf07de1ffc147898e889f0c9c12f84dd0ace1bb415789f916e1105615584dd04be04345468643193e17442bd81bc85bb02dc2e682dc87df133c56c88a6864f09fc19383ef0cda2bd457987b688231b2c5ff43ef864e09fc5318b470f5620e4579432784fe0c9c42b8803033a19b42a38722864f09fc19386c70ce62f7428983ef17fe2bc4554819d0d6d0fbe51d82e8876b0cc44b44327906a20e437842c9848a0b22174c7690ec90b8656886230e990a0629a870308ae2b3213fc4a3008509f602887808333233c0ba892a8087010c258819883c712c40f142418a120902124c4e708c2132a0f1c31113ed06a61908311091506864168639159a0bd41da41998c162ac453d88f706220fc20bec00b05aa02c20b9c405084605b62938a5082bf0f5c2c889f682070a3c17040ff90e6133c43e4043896201c400a87ad0a52010c2518a8d021a097c389818b131e0a6c07f810302be0fac439887b10fa18544f2415f910a0c9c3ac88a08207145c124812681ff010c00a8071151a043412f87130316076a021c103094615ac296867301fe0fac021848c81ff1f444d087da808700540388103094615ac296867317ba03fc3a7826d04de010c33885e303f611bc0b686ed055e291413f817d035216642da41038f5a1efc3f185170a5a19cc4d087fa80e3040c3d680710946057c1f5882707dd057e251810300e21eb452383ee82071eb403884a30ad62b1c296867302060fac3de41038f5e0cea038c17300e2203c29886731342205a038c5170a5619cc0b985f702e60ba408187ad148e209c25185170a5619cc5ee826d0332068429b86710bc619ec20886790b82091c20a86bf106e07040f1874f01fe2914140807104fa08c40af844f0cc505ce0b982e8891b1eec4d087c285d31eb4251856b0a5619cc1748ac70f61040e3d687b30946040c24683ef87de1f0428a851715de1e4a246c103091a14c433985f79606128c3d68833064e107c2fb448d82e61eca193c5150a2e227a0b9c53117be28ea081c103104e1eb41f58a4682071ecc41385310ce62f7451d867b082219c42f1853709461eb452384150d7e20dc407851503822f34136886b01fe040c522828103320abc0af827d111e113c0b9866284fb070433885e30cf20f84246832704f9105626783c3102e145c5e680fd0c72210c20a8a3e8f8331a451d43ef87de0fac4e0886710190fbe40983ef10651ece3d684a30ad62b1c5ff84a30ad614b433987ad05d3) (q (ReplayFast.packedGroup 6 0x15e41be85a10c52189c23a81dd0c0e163410f8307073a2d9a018cb3505d6055c0738b2b00ce2cdc1d1812f019e00c4594847f072d00c602a8b3501ce039459b80310076083c0d9403b9542263c01d8b1880630bac59b83a3025e26c2006c0e716562cdc1d1812f019e00342c0858b184e0dfc01883c709420b8c1bd849f1679003659b83a3025e033c00683cc806304bc59b83a3065100360338b37074604bc314862518b600c400685c48063039c59580b9044a087c59e8b2900f20b0c018870680f3039c595821f1652089459e80e5154201e459b4013966e2cec1d18013023e2cd417c80ab15d203940738aa11656089410f8135167a2ca4314849f144e01e605083910bf22cc44c7807881572cec59b83a30156164c1bf813481572cec009811f166a0be405980ab154203a45958225043e2cf4594849f06f62ebc04f8149084a2c6457d8ad7030a2b12055c11f166a02ac59b83a3025e033c09e85810b1618f41bf8b7c827b00dc097815a823f2cdc1d1812f023e18a43138a270b1a04f459580e701d22ba4550803702b72de459c413d966e088c1128b2f167a04c41b283f507f60594587411f825e2cdc06783c707062ba407383af1655004e59b8b3b0746004c57480e5026a2a8459b812f019e047c03086290c4a289c2e2800100ed04d60978b37019e0f32098c685166104be59b8b3906a20d2c1a28aa116622ccc07480e50d0a2cac5748b3d089a089409780139676055c009806380c62c1a097cb3716720d4455080e916560d14599834b16621a1459e8225074a11340728ae90116033c05a8b0700c6054c13b81490706044657d80e380be2cd2009cb370746022c067827700260dec1c183f5170e2cd2061c34f06922cc405dc6851665017e0a08b0f01ea017a058c141161d02be0a48afa8113189432a403f8176270a01ac00b026a30fc058400f8a7e138401a800f0902083c1cd400f806a327c09c81bb0a8214d428585090a060dec27081fb04660c54187847113ce05ac0bd8065015e086c0ad800f007e272424381eb03fa057404440af993e05ec03280970a6a0dec5c080a1041a002c0e581eb037a0e7c071822113f207f41dd85bb038a07b4175866702ba044201ac509063e150429a84e103f6030c10c865701f62e042e7800b032a072c0b580350b7e0abc27b817f015e299c0b184bf0456018c5b140c38a7e1384240839b09c204bc05081310186279c0ca82a1027904c629f8481072a04c465a84fa826314d412285bc825f138429f84810a6a0324097802f19aa0e52097c4e10a7e12041cc81ab090214fc1ca82f90bd10486090812f03ea258a090c859026223bc402812112ed07d6098817511dd04be097813111de0acc4bc412f83ea139409785d7154d04be5b68c77054a04bc09989530c2610b42ad897883eb07d426e85fe83eb04c44778979048e1abc2fd81f512a610c428841f58ac6137409d854c826315940fa824309c20aac0988ae512a504c609888af03ea090c4bc82b909c204cc1978c7912c6065c5a58525151a1c4c4f3424392da07d45c78953026629ac2f78bb91376201211fc51b057226d20fac131115e193c4b1841d10b225dc34489788373108421d8620828f135c1954131826224dc0a3885909ae0d1c2ed8147048621620a3c147051e1ab20a3c131068e24dc3cf810104de175c2ef8c770816051c097813312a62a0c0b88962828f23841254131900a25dc0a3885903d21344098819d147626a42ee812f02660fe44a984c506be17aa0a3c1b90dd904c64bb84e50262263442c413189a207a4098819d100904c639189a904da051c09841b9857e06e44bb84db047e21640f481f5082a187c16a82d3145e0b5c2128953181222520fac97710b207a44bc872514de29f42dd83b7071207d4212842912a630244b1842f162508fe15f8725057a0abc12e810d131a03340cb85bb076e31e40fac12f0266095c4a941b992ee079c0fa82af03720a8c2f785f1131a2ee41fc84e504de130c07e802112d907d626d81f504b608fc30f41f58dda07d2125c14d013a1bb442c424394762012119c4830a7a143a105caa50f7107be0c2870683af00e42e141cd88120b120dfc01d159d0606515807481d729543d240759002067442a402b91f6215a002c01f005e00ac0188535000a092c0eb81cd02f60194105800b0396003c1608bed05de2a5404881bd059606541a18ae703020a0c5f281fb00ea16ec0f68c4101be0ea4626407583f606540fe81ef0902172c0df8075075603aa105c535003e00bc0188baf137a0cfa0e6c53b0a7a0b7c0e6824309f5075e119801f049614d40178031041609e425481d102f6185443c87b910fa220443d84cd09ce14640fe84f70ba606f43aa81d7029e191c26083fd10e9185600f824b006207440bd8615121e1f6423989148c2b07043ed87df09ce0ae45338a8f0279092e389808301722fb4125420b8a6a12bc4828133041508ce00f8233041604cc119853510ea241c3e986b30946240a105c5090a76279c1058083094629ba103c2b90a390486126819d040e048451d41ad889212645d041ab835a06ac01946038e321d1a2fbc0d900f5082e25884d90416120c2e784fa8417082c27d41c38442075c0e145cd8f4e1f2c0ce88228b6b016c02a82588b3b254c44c81c10fe5166e20b88f28803) (ReplayFast.packedGroup 6 0x33411c8b2b059a0952030c06100cd004603e8b39002201e40508aa080f30d4459b401180d22cbc1188155167201dc59a8091000e2bec0088aa100c200e406c8067988a2de2008c011166201a459782311672001c03c8b3300ce2cdc03b8b3501220004070844d15a60dfc01dc03b0bcd01e61ab857e8023018c03b8b3501222ce40348b2f02aa08c40088aa1000e2bec03c808900f70cf43894079967201a4597807f00ee2cd404881550462004455082e7000e2bec0228c5f0c0e01e4182401180c20d3c06c8c45002101a659c800715f6000c59b844d00d2075c550406980822ba459c8b37089a038459d8077166a001c57d80a100d22ccc04f8b3106fa01ec055409f86b6027a055c37d0681027e020809e80d3000404985bb167a05a403b8b35077201a4066823d043a08dc5948b2b094218ac1548379166213c417983570b650286003833d0afd01a603b800100d205a411e88d6813f1c4c574408982922ba203ec04115d101de03b8b0f000e04fc57d407780ee01f203dc6070c5216e203bc04115d22cdc03d8b39088e0e8c0038afb0ba20dec1c88b31069601fc1e3862918ae01da03fc0e1166d01f659d8409081d01ee59c800715f62a8401c800316ba2cda03bc0ef160d010600380ae806f001c57d803182ce04fc5874013959626942bc4007800e17cc0184011807a2de2003cb37000e2ccc59c800307420d140098625160e054c0084013800e2ccc22c8b38800f2ce401884450006001c5508357160e2cdc229804107e618c421f843b183219940094007966e001c574803700fa2ce40188445000601dc1bd8383166a2e1c2e183a308762cea03bc00316720d4408c858b06fe03440188445078e0e8c1cf8b3b166a1cbc05840079672000c0008c39171a0e441bd8b37166a0e7c0448aa101ba0d4403f86290c4e289c2c6899d00ee01ec58c8007196a083c1b3868509e9022602c800106ae020a03ec003000203b407a8b07161e056403e8ae906aa32042d4837f00fe2cfc550407f966e00045c68b390062111406e8351007501f607a80b080770dec1c8803b078d01e61bd83850ba22ba202fc355166500466138c1906520044640404b952609ba018c003166e2ce401880410096017c095877480bf2cdc2268b38809700c4000804a808300041a5835116622a8402c8082806300c45998bd7067a2ce459b800300022e34574804116620d6c550860f06ee11341f940418b6e01041c382e480632f5c19e8b37000600041ac835515422cc4566803d15962e1c5c68583166a1e2c1b982e70609004e0798b0e801b1b4c193400180262ba4072811b00262ba40728aa101ce2cac0008b3b166e04bc0188b29001a083c4c785f716ee162a018c061011e087c1e4400d801a02dc0c881f28027052457d8013016a050403c40138002184c00680b5026d00060068b3700022cc4001801315422b2c2c0858b18320dfc59c8b0701e62c3c07c844d0af21cbc59a401381ca2ba40a48afb0282035c587400380fa2ce2000cb3700020e941d080bb1679000659c80010006003428380b3009e0f9c179896917d9000e0008aa1160e2cdc00185a906fe1952001c153025e2cdc06787990ada09d400182c10596004a000cb2f00622a84074807f167200c455080e916560b34111815500022ba40978b37089a017c03ec11d160d017e04580d30db201f434e403182aa0004574808b025e2cdc0678061006e2ce40098b790b02306427482b50d022c1a000c12f166e033c07280e715422cac16681551672004c0008088802711340918a5916f1003659b800d00622ba402f8b310026286c1d283a1073e2cf45998b3507be0e444ac40139672004c5508123166e11342e1801315422cdc04f8b3d01422ccc0e38b068143017c098409f8006000459c8013154200c4574812301ce2cac11283e9160d02260308b570111017e59c8013154200c45748123166e11340738b2b025e15ec2c3858b06ea0dfc09a80ad02f20b2c1668b2f0b620b1a01dc39f166900c60098aa1006e2ce4006812f166e11345bc858b06fe0504587803b1662017c1bd83830061017e0978b37019e02d40a483c715f60e7c071403b80262a8459c8037025e2de42c5837f166e113400680b50af205240884013967200340978b37019e02d40728ae9089a004c59883870292050457d8b0f00be199459a83f5073e10441b2401380262ccc05c8a1b05e60d5c24b401381ca2ba459c800d166e00ec598801306f60e0c59a82f5039a02c2009cb37167200342dc86270b1a0394574814915f602d4009814107ea01e63328b0e807703945748b37070e26242dc403194c22cd2009c0b502920e9c088400d966e2cec00684471671003659d801316660034574808b00ce2cdc09783c900622cdc1d1812f00762a840748b2b043e2ca409a86290c4e316c2c780790cd22cd203ccb3700f2027c0f78b1880f30dec1c3849f05ea2cc201dc157166e0e8c09780cf017200ec314863f078e0dec1c18387166a2cc42198986807700dc0978a2702b500c659e8067025e2cdc01885750c52189401d863d09de0d3201dc12f18b60cb2018c08b166e04bc1e4400d80262ccc0338b3b025e2cdc0738b2b001a2cd40488031167a08941e44031966a0bac0738b2b01ca2a840338b37167604bc272803b00622cc201dc3a3007a)))) (q (q (ReplayFast.packedGroup 6 0x46c4a8811d08d6008a08ec00d0236149c17d411b818214fc1ea40c182760f3c007800d0a4e0f9c30582f3077229ec19180c10a7614d45448ae30ced030600d80c080b3016408840a38146066208cc01d00a20962007c4b1001a003c47b8950801f14fc58e800f0a6a14ec1ea83111472002c08d8ab10672182c053c45b0ced01de03b80a706220c5c08c84a5023715c45584119814e01dc00689d503c5029e0068527014e04644c0809505260a2429d818d0765046605383d715b601dc088c01b0211029e03b800d0a4e04ec2a4853f08560f4c4a882f7014e28b425685b508d1029e23685c9014700742284077801a04ec1ea86c907b215242a2853f130225440df818903310036286826900ee00344cb80a307aa15141ec89810211028e00680770a1a265c0518269014d028e088850d00ee00342708483032e028c2f982670276182c1ec8acd085a03f425181cf02e60a1408c8bcd0a26145448b828b12c90466090811911a223c447a875b140d046613685d716da05d431b411189620032053c10907b1028e03b826904ce028a006c07704d2099c285852702761b241ec83d5001a15240cc40a38856138c1cc80a30dba04241b8407780ee099c1348111012600cc28581a905060c3409d8261014d044609d807704ce19845e4407784ce04ec02d8076814704ec27180a31712015c12c40e980de009a031c7cf02ea1ff2016c269005a149c0318b44803703fc00d40278c2e182200dc0270a4e006c3b883e707ca0fbc293826907ce10ac247815e8037009c00d852707ce0f9447b80e881ff149c017c35507cd009e0168027005e274a07cc46505fd03d6268869e81e704ec12c40e581ca0d72077c45d033d03b60f389ce81c312a407040e982120fbc53440e189660382071c3d907ce21a41f240e1933e147c2b0829501c2164455d40e187b2147c42885c681ab03543b840dd83b22ae206cc98f004a029206bc4cf082e18045bd40d5805a009c36e40d38b2e09ba068cbbf0085033e5eb81a081870bbc14640b18ef2030c04484730161030e25780c2819b2bac13f40c38ef61df436385130ce60c4c3b18565018619043ba40c393421dcc52488df099a1d2c03d80888167266c4c780b1816202ca05fc413086d02ce3a380b30e821d143a485130cea0c0405f8acd087902fe058874701661d0405f82f10e7502fe058874701661d0405f84cb17360c0407e8370817f02cc3a084cd0e8902ce32084af0e7e02cc1f68aeb014a1cec316841b01fa1d142678b9a81671d1c298867317ba02cc3a386030fde02ee0cb80fd004209fa059c5150e86118c4f0805e816302c4024873a816312bc3a084a90e8612cc052837b09a6063c5ad850108462b2439e40af8a0a0902055c4d70f05026e2a2853b0135029605587c514ea02ac3e2809f014a1ce4299820b0f72157c3ef842708f209bc2eb845516da1bfa052c0a50157027c36b80ab0c821f52056c1e715b102ae0b88738814b05bc3e240a1895e022204fc7dd013e1f443ed84cf00de107c0cb8722813f027c3ee87df0d8e0c243e2409f8fbe1f74363867317ba027c3438088813f1f7436386730a262bd43d4825f013e1f543ed84cd1491027e1df87da801f14ec007406d8112027c3ab864110ee12bc251887f116201b204fc88101121904257887f13de1b1c3398bdd0a52065c13980fd004203fc4bf4089813e022445e816f0eee0a1c43c8913011222f40d68699013e154c21687d70aba05d4484845509521084487849b1201022604f808904da175c2f18bd5013e244c43c87d7040e12a448740898112244c05088790572065c12f8a8d021a1f5c38981e703160a8c4c785ef052a2ee43a787768143065c14887d709520674415825f151a0434389876c813f244c4888a351396065c07e85af00dd02264fa882a80ff139c4e3407d94ca228a03dc2ab001e148203cc08115860e6a03bc055179101a624083d480cf0c0c26981a3078a26ea031c29f096d01865148afe80bf035413f4049885610da022c18b17d60852020c5630ab100ee3af87a0807322dc3494037927624fc46884e70a32155a018c0bd017e13ca009c7f702ea1732008c0e7155d00260e08000800f271c32f8cb10bfa139c2768151049e089a001c13b0f290006000804115d20044598800306f6179a001c013166e038403b8b3500120ea40ab8091000e2bec0018991160d004e0208ae900222cc400980310d0a2cf4112822b165615cc5944031966e2ccc0188345167100c603b8b3505d6316c3488b368027002459b844b01c201dc59a862917210046008804115d2002459b844b00ee2cd40018013078100460048b370896038403b8b350752001c57d833d00222cc402282e706fa0f1c31486070609004602f833d00822ba40048b370896038403b8b3500020bac0188b310d22316c008403180ee2cd41758009166e112c07083a906fa0f1c3148c5b0d210046314803a801301dc59a8009073e2cda004c011167a2ce400480c3154201ec03e400980222cf40348b2f02aa2ce459d8077166a02440038afb000200c4550803901b201841148037001100c60088b3d00d22cbc59d800715f6000403f8063009208a4018800880932cec0088b3d077a01a4597815500ee2cd4048800715f6000415385d500822ba40498049027e029458781fb02ce) (q (ReplayFast.packedGroup 6 0x256c01984b3120d00de01b884700762bd44a7403b8066241c1a9803b0066241c13984490cfa14b428a84a712a900ee01b8a4b108d00de019800b120d00ce01b87f50066256c298867317ba00ec4dd894e807700cc4ad80370a6219cc5ee89e10066256c01b85310ce62f7413f874f071a1e3a01bc03312b60fac320894880671fd4257894f00ce0124492402580aa1e1432087970f4200cc3ce845f0f4a00943c6803b01d6106c2678683098e0ffc31a84ff08060a844da40258c821e5c019879d00aa1e1420d80250ede2e3c52e8752806700943b78033171e1e343d080550f0a1e942cd803680671e843a9859900aa1e14019820880ab19043d080250ede1e942b280550f3a128c32c812108c2139c03d87530b3203d202ac7a1099a00943b786410cb20ccc1b58117089212640a2875305561c8c5c7825f032e1e3407680fa80a713445cd403789460482019c19d0e8d00961658641004d00660198019006e186401286c70e5900de01b80338032186436380330e4100de0d180190c321b1c35d40338c32006425189e507150096035861b0be9006600c802500aa190436d40198066006432081750d8900ce01981750d560dbc02940338116023c126819d04090066029805500661c542af8037084e006202ac03302ea00943714033804a00cc36f81750c821c2a019c60500a60244047803280a70094370864102ea1c3a01bc1390375009632080e10e62009401b80e10e02023404884030c761264302403781c21c3a012c0e1004900ce2f883f9099212a41c540258e1e1074046808b171e1b34019836b06d210d421c840d029a009457c40338d9a1344394402586020244045808f0daa1c74055831b0df1004600682990066002c0088a21004a003409d811316a900960058033001a014c0128015142e1bd449685e10241009601c8bb4802300cc008800b001a17cc01b8107159a014c01280550f1624b202ac00d002900965c3802507c62e9c0414053811209f44858175118500e61798a1e8067003414c83d900160044019803900160f643b886390da221b201cc0c907c616141f240338c720f643938011001600345d3803302ce21b4322829c8067002c393863907b21dc4008800d0da2110c0658015007100460088b8d016a002c01985f3159a0b445284033801a2e3416380b9001604ec50f8ae105e62d541f1800b0d6a2e9a008c093001600343938053053a18e41ec801101aa168c02a8ba700660bcc10184b480a71c9c2e8800d025a00de013827d0f21006609d8ac1001626bc5ad40118b120f62005c00b001f0064007800d05361ab2005c13b00162d540078011062e1e4400c802f001e009a017c00d04f90066008851f005d004625883d90022003c2b7401187aa1514007800d00220a5c0078bd70be603a4008c25f02760f542a48bd70a8a003400780db042a086c0ea85d101660044070829b0165004614b829c801f002c5eb800d02760c6400783d507b22b342a48545003200dc10b80570976119c029805b0436028c5c685230021016e04281b50ba204aa029c5450a9204ec02d81b505ba014a02dc13b04360b745c640578a9204ec19880f90506086c072848a806f097c18c8bd7160a003c1ea8549001a04ec3d18037066a2b3400c801509660a64090878b0fd20024446403786322f5c5828247001e0f64566801907aa1514006835d024a0b6406d83e30ca20b6c00a8121116e1e2c01b4019970e293c1f1400f801e1bb40678bd71472015c00c800f062e0c0418c800b001a04ec02d819309ba194a02dc06f0a3e148c02d812080af0c2c18b813b00ae00a455f405780320c645eb813b0a92194c2a4825903f202dc1c9401980160c5c18c85ab0a46147c5eb80cf147200340078197062e0c0400c86e70242015c02dc8b705322d3427584010eb9015e291851f02422f5c39a83170602003432784571152257c4a6823f12e900663768014801f2f441aa8a79001a033c25c82c10c9e110a005c00d17ae14d429f83d51472002c25c850301b61102006c527001a003c00c802300ae14242b788ba80af0064006800f0046013c02b852708ed015e1ea83d90a7e254406d8494809f003c08c8019009e016c02b83d8809f013c00785270b560062027cab10a7e0cdc19c83d5151214d402786770c15013e00c853f141e008c088872680470064007800d1562182c1dc8023009e0cdc03b853b0a6a2a2433b8ae30d8501de55883370a4e061c369869b0cb612ea027c60b15620ee420282110a7e262a011c60b15620ee400c800f001a149c06d83310b9214ec29a853f014e2a2200ccab100460d5400c402380ee008c006852702760f641ea81070a9214fc1e7865305f6064c4e9401980ee008c558800f0b461dc400c82f313a600cc027812680ef2f5c27186c90b5e0c740604023804601dc04083d515b60442040c02300ee2f5c293813b0a9214fc051407781fe0f62011c02300ee09d409d80c30a7a14fc1ed80e70102086c2e78a72810309d4073808114e5039e29e81fb0596097c10a821b193e02040bd816b037a070c1108c8301be1a92061c4dd0276008c0618863042a039c08d813b09f22b0208dc5e707b1030e08d800d12a2124451685270185046e007811980ee12d2011c4dd0276046408e800d023625440078ab10046123c2364023801a) (ReplayFast.packedGroup 6 0x2872021c03d162e00f4215800707ae03f400c827d00860fac4b0871702660312021c0fd04fa176452088aa807b050c00bc27d000e00f400b806f032e010c1f58a311139010e037819704fa010c4fd88aa808701bc0cb8b98802f09f42158017056222aa00bc0070086005c5c78018802f0fac5e9867116da1c1400b4043807a10ac13e82b1113900f613e803d07ba22aa01ec2ab007a138c3b580190852251409989e7146a065c05a403d84fa01bc0cb8a31114e2474023872280670c44190896880331904021805500d60184257801902ea250200cc0610aba2604030803d0892006405f836a803300f45ee85fb0bae178c5b6803300d6133426a806d056e146c2a989cd0c3a2ecc16785a50762058411780df00ce020400c84f080db01ac0ba8890807b00f42698061137601243f0403d80d600f420e89bb0fd900f601981751122030401e406b8086018425788d516162364266836b089226ec3e440618086018446988db0086005446c80930ce6237c006882080c3010c0ba8947002a024c18480328087010c320806d01c20184049806b107e19cc5ee8a3b0fd901ae006806c808711140708061006601b403580a3001a0fdc0218a630ddd01ae0708061006601b404986730a6e0034021806b108628144a5406b8a6e27cc512404381c20184019851318d6065c021806e80c31fcc03e80b3129a068c03680610556097c0818025020209bc2ee83ad00d6255a030c07f129a0214012808300c1021603e806d04be1c340b64083899a255a03fc0b300fb01f409088450c8200cc514824912ad01f642286411452128c52e894c80db01b403e827d1126020c4a0803314621b1c03f81970ce6043421880ac810701f4036827d07ba224a03fc8410066144c51886c7149219cc100843115b101f603680e1129a1fcc239895680db03840368899016619044228a2900661a244ab406d8066144c05986410962001c05d838f1122204444b83eb0795019e1c0837901060214032827a80970d2c003c06d01c201fc00388bf000e012c20c841f120623e431c8acd01fa2bac1808089122a019c337404b8096001c05b8089035a0dac26689148097001c03f8916807b0cec1b586950119001e03e808b0a32027c003806d014a12bc04481a313b2271c460400780da12bc04480a50116012c0fd848509ce13b455a86eb0346146420085fd1962001c32f824f02a202ac0b78397007a24e2045c06d0142246c04f84cd06660eb44ef80a4809701b4257809f011202e405280ef10621af4036855d00322034053816f016100660d1893d038200642ca85ad0116012a00cc2b70a32117433f8a530d2a1a5c0d3819b17ba042c29c854f091209bc078861d05da04540a9801881830dac224833b0d2a179428c845d16fe2734137861d141a022e07884ef09da045404540b980fa027c40e80b7011203bc05240b7895e01b2053c98100d9027e03684af0112029429b81e480ff12a4036407d81c201b6320807f013e022403e80bb00da00344f7406d813e022403e807f00da024c3398bdd138202dc01080fd014e09ca036c09f011201f403f806d0a2e14b43398bdd017102ee51880bb13d902e634389c080fb01fc03e809f011202e4049867317ba0cec3438826817301fc044806d0a2e2ffc29688270ce62f74136826f032e03f4068409f80fe09f40498407013e0cac00688e6813f01fc58a809e816f107441440a7833a027a03fc6411216107403e882f014a067439184d1123101f6000800d04f1018e3a884d10f35017e0378197014d010e26f8bbf00be10ac021831b05f9000e3fb826c8003018c0018197014e0002031c4a3095e048400080b30006065c13685dd0bae0f845b6806311e2118447a851909ce2804244842d0649018e2578003032e128c090864102ea259c4b5851900fd000625780b30006128c32081830532000400a807d00c5000e575800d095e02cc14c800280fb048403e81c102ea21c2001c4e1094612c406080b701722d04389800281831a340e982350a8613ea05cc4b10c8209fc25784a3000201f405c80010242070443f888d0786037205cc27f0c8212bc0598062816f12c4251846703a20fc423284af01660a6405b87130c8209fc060800100fa138405c80c309f6084c57240c389f2263c0ba87ce817312c4251846703a20fc423284af01660a6405b871304fe030400081210b3a02e427c8543131e079c40387e91016139c06b40c189ee0eec06c40b9816e138427d862f07b102de270846701e502ce00680b2816b1c4c54640b389c2097c30f84a3018e0b24376408d939a154c1d882b7093a11242be82cf04da2ecc06f8157011902ae13881e0814f1ac404940a397de024e32085310d8e00340498aeb019a065c05183eb109e24bc5088a5b028d028e049852d0a2a1b1c0518093019a065c575800d0d8e129c14088fd1622296c0a38830814712c448b4093801a14c429685150d8e024c1f580a30956216c57a896e8147022457a88308127258457a884e8123061c0db8bbb07b1023e26f8aa2803300642d3408d80320722045c01907d1021600c8982810700642cf40818032094a03dc019189901de49d81e91075019e0d180a480b71c9c56e811080af25d4197895e80ab01540b8816f11a501563b381750f0d00ee070866a806f06c40374033806e))) (q (ReplayFast.packedGroup 6 0xc0414c800f007e00bc1978046801f005401e8063001e0f4200ac01b011a070451d85dd0bae17042f181df0a3a091c52b4013801204a400883010002002c003800900421c9c006802515860a6c00d8073133100461ec80098012004c0344009800e002400080108013001c251808d09b200dc00980fd0016003418d838d0aaa009414d8001002a01e40e8801700e6002454c401181fa004200dc0890055004e003842b0002104c07e80711735002e258800717ae002c03e8003011600dc03d40078966001c28f84a901c5001e006851f0076001c09d8107095e147c00684dd086e0124014853f07a6151c25d826b07cd001e21b800701fa12bc209842b05d22e6a003c36f01c212bc00980070a3e038413281ff086e006403683e4800f001c09286fc800f12bc0d88007095e06c4259851f0036076c037804b07ce2a6c0248038803705ac28f800d0d5226140c680bd0082274a003c4b3153a2c9c0038b2307a610da006c059095e01fc00d8059001a009400e831706360c44561801f015200b4013805f0272053c0328551006a010c128402d812e128c033806b00aa00c4046800f00e600b2013c0590a4e00cc23d850e803f016c00ec05909b200342938059003a007c241846307b2007402c81090962113a00fc5ed035e04240c3853f07b5007602c84b100b20c8400f801d004a006c006804d004e15dc028805307b50136006801d003e0094507804d0ad2014e2158019006e00540fb80650202005c0398015150201dc543401780a6005a013c3210946136401b805700e2009c319805c805b005456a8aad09ce01d2013cb251516021a008c0710021006e03f801b0e4e009a00dc0590a4e003404080f7003600b423185ed046500b6040802d00ff01fc082808080ff01fc02c88f7001a0f6447f8033010a1ba2040cab10c160fbc03f805911ee03f401b8aeb001a02040d483f1032e01c408740818c9a2e6a03fc4b100b3003402c85450826109c215807f01c226040408083011e05dc3fb86c10e45023e32e85cd0e45020e25e82e10e45020603f80590a8a260407084270f2101fe006808b00b210ac006807d0006104c03dc10f177a2e7a02cc3d700f60f5402c809513022ac41aa809a80f70f5c006803701fa01fc5cd407786c201da008c037173500160028010805700ac1e8801680c329740304007869e001a039c073000d01be1a8800680db0fd4221406587ea0aea00cc4230031017e29a801880af10ac04740418a462e2a01bc03700ae01040404057806e08b420c8018806f015c037806d002a008407e80370a6e128c462808d06be184449840578006020c2398014806f107401b404f94060052022c303000d00260ce8009005d008e39b8014801f0f0c0034005801e013c5c782ab00462d5400a800f0dda001400c82ab04be0b2c26e81fb185612e4022871319aa06f40bd81cb044201941b180df0b7e01ea011cb8f001e097c059856509ba1bb427d84b509261a2c1014015802a017c320817500ad000e001802280ef000c03b402580060092013c003004d023600181208117000c0c04089800629c2042c0030ad5020e00180988103000c39a407f800607c203ec003047501d60018a7680e3000c4c9406f800628a2036c003142d01ae00186fa80cf000c388406380062232030c0031075017e00188f080af000c4b3405580061ae2023c003109900fe0018860807b000c4514037800625aa017c003103100ae00187e8802f000c3da40158006005c00c864f12ce00544bd832f001a22ca00bcb8f002b000c42e8015004607c40d280170ace00ac2ac80188057000c42e801500460694136844903e21a8200bc0030d9e1c8a00ac003002a19042588967000e2bac001885d1276264c04e83c306d60f4421a830103420f642468018802b000c20f8aeb1275000e00a803d0005005600a8003808e00dc0178003008e2f5c0158016805f000c023897f107210ac295802f0a5e011c41c86c70ce62f741398b170fed00be00c883917ae005c215802f088a26fc0b882af00c605d455883d706da05b44ff8337020e0a3c01f4003805e107420f84190032015400180411425000e363867317ba011c116800280ab24d411689608057024c203802f00560caa023c00d0016005a01ec0930ce62f741368197019900562588014805f00bc237803d04fa050c0a58092807b09f4049867317ba09b401e81750f4d00f613e80930cfa00f402384cd09aa11bc4ff81ad10bd011e02382ad04fa024c33980550a6a2dd202ac6f70031011e02f827c807b11bc13e803d0125010e29a8a4f02f9008e0118055008d008e01180430049008e01188a900ae006423e89748047018425a80230e3e14d421184fc80470154475828f0a4e0064306813313e2008c04880751619018606d805511d6018414780af00ce006402a88eb051e1c7c099860d13e22ac418c83b512a1019e02a88eb051e02bc5e382670d4d01864ba88a90a360ae402b801901b6048440081c11466034a02ac2cb0c821bd2023c64f11d5010e0b8895e807b19cc5ee8002802b005c01e8015008610ac0108c39011d010e00b803d00e1005600a8565002e128c26c8263155d00f60008017802a010c0dc827d008e010c01e8425002e0f5c07e85d91156205457b88dc808f010c13e803d000e0fac31c80fd045a) (q (ReplayFast.packedGroup 1 0x400180230d910016003800100160014001803700c201140038001009e000a000c00d00160024393802109460f5c2a280130032152c00080070022) (ReplayFast.packedGroup 0 0x28007006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23649 : (runProg 6 (evenMask 217) (s23649,get4 s23649 0) p23649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h106 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s23649 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5181 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,Z6292,Z1083,Z1083⟩,(R Z2318 u61 61),Z3620⟩,⟨⟨Z189,(R Z5453 u127 127),Z189,Z189⟩,⟨(R (R Z1365 u25 25) u28 28),Z6736,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u116 Z2602 116),Z3868⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z5681,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1712,(R Z7153 u104 104),Z1712,Z1712⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4643⟩,⟨⟨(R u1 Z823 1),(R Z5964 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1927,Z3351,Z4853⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5239,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z6424,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2377 126),Z3675⟩,⟨⟨Z289,(R Z5490 u117 117),Z289,Z289⟩,⟨(R u29 Z1461 29),(R Z6808 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2665,(R Z4121 u84 84)⟩,⟨⟨(R u16 Z557 16),Z5726,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u106 Z1758 106),(R (R Z7526 u28 28) u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z3048 121),(R Z4691 u127 127)⟩,⟨⟨(R u26 Z878 26),(R Z6036 u75 75),(R u26 Z878 26),(R u26 Z878 26)⟩,(R u7 Z1984 7),Z3422,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z6496 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2438 107),Z3754⟩,⟨⟨(R u71 Z327 71),(R Z5594 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6852 u108 108),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z2740 u61 61),Z4212⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5817,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1820,(R (R Z7623 u104 104) u108 108),Z1820,Z1820⟩,(R u126 Z3199 126),(R Z4762 u84 84)⟩,⟨⟨Z926,Z6124,Z926,Z926⟩,Z2035,Z3512,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5312 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1224 120),(R Z6584 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5633,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1658 u80 80),Z6892,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 Z2816 126),Z4463⟩,⟨⟨(R u7 Z723 7),(R Z5842 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,(R (R Z7808 u104 104) u108 108),Z1879,Z1879⟩,(R u126 Z3303 126),(R Z4812 u127 127)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z6216 u75 75) u104 104),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z3570,(R Z5140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1101 u30 30),(R Z6364 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2336,Z3642⟩,⟨⟨Z194,Z5459,Z194,Z194⟩,⟨(R Z1391 u75 75),(R Z6743 u104 104),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R Z2634 u52 52),Z3876⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5687,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1739,(R (R (R Z7253 u28 28) u75 75) u108 108),Z1739,Z1739⟩,(R u121 Z2958 121),Z4655⟩,⟨⟨(R u65 Z847 65),Z5984,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1945,Z3357,Z4877⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5251,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),Z6440,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2388 126),Z3691⟩,⟨⟨(R Z298 u78 78),Z5497,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6818,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4162 u84 84)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z5733,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R Z1787 u43 43),(R Z7568 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3071,(R Z4715 u117 117)⟩,⟨⟨Z887,Z6056,Z887,Z887⟩,(R u7 Z1992 7),Z3430,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z6516 u104 104),Z1184,Z1184⟩,(R u16 Z2461 16),Z3763⟩,⟨⟨(R u71 Z331 71),Z5601,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6859 u108 108),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2745 u61 61),Z4232⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5822 u127 127),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1827,(R Z7696 u28 28),Z1827,Z1827⟩,(R u126 Z3207 126),(R (R Z4767 u84 84) u127 127)⟩,⟨⟨Z942,Z6148,Z942,Z942⟩,(R Z2053 u56 56),Z3524,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5436,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),Z6632,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨(R u71 Z366 71),(R Z5639 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1668 1),(R Z6961 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2837,Z4495⟩,⟨⟨(R u71 Z751 71),(R (R Z5849 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1895,Z3318,Z4831⟩,⟨⟨(R u29 Z1032 29),Z6240,(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u107 (R (R Z2241 u75 75) u105 105) 107),Z3579,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5214,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z6384 u104 104),Z1114,Z1114⟩,(R Z2346 u105 105),Z3649⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5481,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1427,(R (R Z6760 u75 75) u108 108),Z1427,Z1427⟩,(R u116 Z2643 116),Z3880⟩,⟨⟨(R Z519 u43 43),Z5696,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u106 Z1746 106),(R Z7333 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3018,Z4668⟩,⟨⟨(R u65 Z854 65),Z6000,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1957,Z3375,Z4883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5257 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z6460,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2415,Z3725⟩,⟨⟨(R u7 Z317 7),(R Z5502 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u29 Z1554 29),(R Z6835 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u29 (R u14 Z605 14) 29),(R Z5739 u117 117),(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u107 Z1793 107),(R Z7589 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4731 u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6076,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1997 7),Z3471,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5298,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z6548 u28 28),Z1203,Z1203⟩,(R (R Z2501 u104 104) u108 108),Z3780⟩,⟨⟨(R u7 Z335 7),Z5606,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,Z6871,Z1633,Z1633⟩,(R u62 Z2781 62),(R Z4252 u127 127)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5828 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1836,(R Z7742 u28 28),Z1836,Z1836⟩,Z3229,Z4778⟩,⟨⟨(R Z967 u84 84),(R Z6180 u75 75),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2105 u42 42) u43 43),Z3545,(R Z5127 u84 84)⟩⟩,⟨⟨⟨Z160,Z5441,Z160,Z160⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z6656 u104 104),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R (R Z2581 u52 52) u58 58),Z3858⟩,⟨⟨(R u1 Z396 1),(R Z5648 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1678 1),(R (R Z6996 u28 28) u104 104),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2848 u56 56),Z4534⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5858 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,Z1919,Z3322,(R Z4837 u127 127)⟩,⟨⟨(R Z1070 u93 93),(R Z6256 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2262,Z3594,(R (R Z5168 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,Z6408,Z1127,Z1127⟩,(R u62 (R u14 Z2358 14) 62),Z3663⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5486,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6796 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 Z2649 116),Z3886⟩,⟨⟨Z550,(R Z5703 u117 117),Z550,Z550⟩,⟨(R u106 Z1753 106),(R Z7491 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u57 Z3029 57),Z4675⟩,⟨⟨(R u26 Z866 26),(R Z6016 u108 108),(R u26 Z866 26),(R u26 Z866 26)⟩,Z1975,Z3385,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5264 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R Z6476 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2427 u43 43),Z3739⟩,⟨⟨(R u71 Z322 71),Z5587,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1566 29),(R (R Z6843 u28 28) u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2725,(R Z4184 u84 84)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5746 u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u107 Z1808 107),(R (R Z7593 u28 28) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z4756 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6104 u75 75),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3498,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1212 120),(R Z6568 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R (R Z2505 u80 80) u104 104) u108 108),Z3789⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5628 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1653 u80 80),(R Z6880 u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u126 (R u120 Z2809 120) 126),Z4421⟩,⟨⟨(R u7 Z716 7),(R (R Z5834 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1854 116),(R (R Z7755 u28 28) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3234 u61 61) u64 64),Z4802⟩,⟨⟨Z973,(R (R Z6196 u28 28) u75 75),Z973,Z973⟩,(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),Z3564,(R Z5133 u84 84)⟩⟩,⟨⟨⟨Z164,Z5448,Z164,Z164⟩,⟨Z1360,(R Z6688 u104 104),Z1360,Z1360⟩,(R (R Z2586 u52 52) u58 58),Z3862⟩,⟨⟨(R u65 Z430 65),Z5658,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z7090 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2922 116) 120),Z4547⟩,⟨⟨(R u16 Z783 16),(R Z5868 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1923 u117 117),Z3328,(R Z4845 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6272,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2304,Z3614,(R Z5173 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5182 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6352,Z1088,Z1088⟩,(R Z2319 u61 61),Z3632⟩,⟨⟨(R Z190 u84 84),Z5456,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1372,(R Z6738 u28 28),Z1372,Z1372⟩,(R Z2611 u122 122),Z3873⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z5682,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1724,(R Z7154 u108 108),Z1724,Z1724⟩,(R u121 Z2954 121),(R Z4646 u127 127)⟩,⟨⟨(R u65 Z840 65),Z5968,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1928,Z3352,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5241,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z6428,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u106 Z2380 106) 126),Z3677⟩,⟨⟨Z292,Z5492,Z292,Z292⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z6813 u104 104),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u120 (R u116 Z2693 116) 120),(R Z4123 u84 84)⟩,⟨⟨(R u16 Z564 16),Z5730,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1761,(R Z7541 u104 104),Z1761,Z1761⟩,(R u121 (R u107 Z3058 107) 121),Z4703⟩,⟨⟨(R u26 Z879 26),Z6040,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u7 Z1986 7),Z3425,(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5288 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z6500,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2451 u127 127),Z3756⟩,⟨⟨(R u71 Z328 71),Z5596,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6853,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2741 u61 61),Z4224⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z5818,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1822,(R Z7633 u28 28),Z1822,Z1822⟩,(R u126 Z3201 126),(R Z4763 u84 84)⟩,⟨⟨Z938,(R Z6132 u28 28),Z938,Z938⟩,Z2041,Z3519,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1228 120),(R Z6588 u108 108),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R u7 Z344 7),(R Z5634 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,Z6920,Z1659,Z1659⟩,(R u126 Z2818 126),(R Z4467 u127 127)⟩,⟨⟨(R u7 Z725 7),Z5845,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,(R (R Z7823 u104 104) u108 108),Z1885,Z1885⟩,(R u126 (R u120 Z3304 120) 126),Z4826⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z6220 u75 75) u108 108),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R (R u107 (R (R Z2237 u75 75) u105 105) 107) u108 108),Z3572,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5192 u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6368,Z1103,Z1103⟩,(R Z2342 u105 105),Z3644⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5460 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1392 u75 75),(R Z6744 u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R Z2635 u52 52),Z3877⟩,⟨⟨Z514,Z5691,Z514,Z514⟩,⟨(R u106 Z1740 106),(R (R Z7274 u75 75) u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z2960 121),(R Z4659 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5988,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1948,Z3359,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z6448,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 (R u106 Z2391 106) 126),Z3694⟩,⟨⟨(R u7 Z314 7),(R Z5498 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 Z1541 126),(R Z6819 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 (R u116 Z2698 116) 120),(R Z4163 u84 84)⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5734 u117 117),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1788,(R Z7578 u28 28),Z1788,Z1788⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4716 u117 117)⟩,⟨⟨Z897,Z6060,Z897,Z897⟩,(R u7 Z1993 7),Z3456,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5294 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,Z6524,Z1187,Z1187⟩,(R u16 Z2463 16),Z3775⟩,⟨⟨(R u71 Z332 71),Z5602,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,(R Z6864 u104 104),Z1606,Z1606⟩,Z2772,(R Z4240 u117 117)⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5824 u117 117),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1829,(R Z7701 u108 108),Z1829,Z1829⟩,(R u126 Z3209 126),Z4772⟩,⟨⟨Z943,(R Z6156 u108 108),Z943,Z943⟩,(R Z2054 u56 56),Z3525,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5437,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6636 u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5641,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u1 Z1672 1),(R Z6992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2839,(R Z4497 u117 117)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5852 u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,Z1897,Z3319,Z4832⟩,⟨⟨(R u29 Z1038 29),Z6244,(R u29 Z1038 29),(R u29 Z1038 29)⟩,Z2259,Z3589,(R (R Z5147 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5215,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1116,Z6392,Z1116,Z1116⟩,Z2348,Z3651⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5482,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1430,(R Z6761 u75 75),Z1430,Z1430⟩,(R u116 Z2645 116),Z3881⟩,⟨⟨Z546,(R Z5697 u127 127),Z546,Z546⟩,⟨(R u106 Z1749 106),Z7340,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u57 Z3019 57),(R Z4670 u127 127)⟩,⟨⟨(R u65 Z856 65),Z6004,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1968,Z3380,Z4884⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5261,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z6464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2423 u43 43),Z3729⟩,⟨⟨(R u71 Z318 71),(R Z5504 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u29 Z1557 29),(R Z6840 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z5741,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u107 Z1796 107),(R Z7590 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z3120 u108 108) u122 122),(R Z4751 u84 84)⟩,⟨⟨(R Z913 u84 84),Z6080,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2016 71),Z3472,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5299 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R (R Z6552 u28 28) u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R (R Z2502 u80 80) u104 104) u108 108),Z3783⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5625,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1634,(R (R Z6874 u104 104) u108 108),Z1634,Z1634⟩,(R u62 Z2789 62),Z4319⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5830,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1844 u52 52),(R (R Z7743 u28 28) u104 104),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3231,Z4782⟩,⟨⟨(R Z968 u84 84),(R Z6184 u75 75),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u106 Z2180 106),Z3547,(R Z5130 u84 84)⟩⟩,⟨⟨⟨Z161,Z5443,Z161,Z161⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6664,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2582 u52 52) u58 58),Z3859⟩,⟨⟨(R u1 Z398 1),(R (R Z5649 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z7056,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2877 u117 117) u127 127),Z4535⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z5859 u117 117) u127 127),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,(R Z1920 u117 117),Z3323,Z4838⟩,⟨⟨(R Z1072 u117 117),Z6260,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R Z2264 u42 42) u43 43),Z3595,(R Z5170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5221 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R Z6412 u28 28),Z1128,Z1128⟩,(R u62 Z2362 62),Z3668⟩,⟨⟨Z247,(R Z5487 u127 127),Z247,Z247⟩,⟨(R (R Z1444 u84 84) u90 90),Z6798,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2655,Z3915⟩,⟨⟨(R u16 Z551 16),(R (R Z5704 u117 117) u127 127),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u106 Z1755 106),(R Z7497 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z3031 57),Z4686⟩,⟨⟨(R u26 Z873 26),Z6020,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1976 u104 104),Z3386,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z6480 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2428 107),Z3741⟩,⟨⟨(R u71 Z324 71),Z5591,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u29 Z1568 29),(R (R Z6844 u28 28) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2729,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5748 u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1814,(R Z7594 u28 28),Z1814,Z1814⟩,(R u126 Z3195 126),(R Z4757 u84 84)⟩,⟨⟨Z917,Z6108,Z917,Z917⟩,(R u71 Z2022 71),Z3501,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5306 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1217 120),Z6572,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R (R Z2506 u80 80) u104 104) u108 108),Z3801⟩,⟨⟨(R u7 Z340 7),Z5630,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1655 u80 80),Z6882,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u126 (R u120 Z2812 120) 126),Z4443⟩,⟨⟨(R u7 Z719 7),(R Z5837 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1860 116),(R Z7778 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3235 u61 61) u64 64),Z4805⟩,⟨⟨Z976,(R Z6200 u75 75),Z976,Z976⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3566,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨Z166,Z5449,Z166,Z166⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z6692 u108 108),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R u116 Z2589 116),Z3863⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5659 u117 117),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R u65 Z1701 65),(R Z7097 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R Z2928 u104 104) 120),Z4548⟩,⟨⟨Z811,(R (R Z5871 u117 117) u127 127),Z811,Z811⟩,Z1924,Z3333,Z4847⟩,⟨⟨Z1076,(R Z6276 u104 104),Z1076,Z1076⟩,Z2310,Z3615,(R (R Z5174 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5185 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1097 u30 30),Z6356,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2320 u61 61),Z3633⟩,⟨⟨(R Z191 u84 84),Z5457,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1388 u75 75),Z6741,(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2613,Z3874⟩,⟨⟨(R u106 Z470 106),Z5685,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1734 u42 42),(R (R Z7163 u104 104) u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2955 121),Z4650⟩,⟨⟨(R u65 Z843 65),Z5976,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1931,Z3353,Z4857⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5243 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R Z6432 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2382 126),Z3689⟩,⟨⟨(R Z294 u78 78),(R Z5493 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6814 u108 108),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u116 Z2694 116),(R Z4124 u84 84)⟩,⟨⟨Z586,(R Z5731 u127 127),Z586,Z586⟩,⟨Z1765,(R Z7548 u108 108),Z1765,Z1765⟩,(R u121 Z3059 121),Z4704⟩,⟨⟨(R u26 Z882 26),Z6048,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1987 7),Z3427,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5290,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z6508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2454,Z3760⟩,⟨⟨(R u71 Z329 71),(R Z5597 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6856,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2743 u61 61),Z4227⟩,⟨⟨(R u14 Z657 14),(R Z5819 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1823,(R Z7669 u108 108),Z1823,Z1823⟩,(R u126 Z3202 126),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨Z940,Z6136,Z940,Z940⟩,Z2048,Z3521,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1229 u84 84),Z6592,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨(R u71 Z361 71),Z5636,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),(R Z6922 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,Z4486⟩,⟨⟨(R u71 Z745 71),(R Z5846 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z7827 u108 108),Z1893,Z1893⟩,(R u126 (R u120 Z3305 120) 126),Z4827⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6224 u75 75),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R (R u107 (R (R Z2238 u75 75) u105 105) 107) u108 108),Z3574,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5210,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6376,Z1105,Z1105⟩,(R Z2344 u105 105),Z3645⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1393 u75 75),(R (R Z6754 u28 28) u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R Z2638 u52 52),Z3878⟩,⟨⟨(R Z515 u43 43),(R Z5692 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u106 Z1743 106),(R Z7310 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z2962 121),Z4666⟩,⟨⟨(R u65 Z851 65),(R Z5992 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1949,Z3372,Z4881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5254 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z6452,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2401,Z3696⟩,⟨⟨(R u7 Z315 7),(R Z5499 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6824 u104 104),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,(R u116 Z2700 116),(R Z4171 u84 84)⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5736,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1790 u43 43),(R Z7584 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z909,(R Z6064 u28 28),Z909,Z909⟩,(R u7 Z1995 7),Z3458,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5296,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z6532,Z1193,Z1193⟩,(R u16 Z2472 16),Z3776⟩,⟨⟨(R u71 Z333 71),Z5603,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u16 Z1614 16),(R Z6865 u108 108),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u62 Z2777 62),Z4247⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5826,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1831,(R Z7735 u28 28),Z1831,Z1831⟩,(R u126 (R Z3210 u122 122) 126),Z4773⟩,⟨⟨(R Z964 u84 84),Z6168,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2055 u56 56),Z3531,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5438,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6644,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2556 u117 117),Z3835⟩,⟨⟨Z387,(R Z5642 u127 127),Z387,Z387⟩,⟨(R u1 Z1674 1),(R Z6993 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2842,Z4506⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5855,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,Z1899,Z3320,(R Z4834 u117 117)⟩,⟨⟨(R u29 Z1041 29),Z6248,(R u29 Z1041 29),(R u29 Z1041 29)⟩,Z2260,Z3591,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,Z6400,Z1124,Z1124⟩,(R u62 Z2351 62),Z3656⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5483,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1439,(R Z6775 u108 108),Z1439,Z1439⟩,(R u116 Z2646 116),Z3882⟩,⟨⟨(R u16 Z547 16),(R Z5698 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1750,(R Z7353 u28 28),Z1750,Z1750⟩,(R u57 Z3020 57),(R Z4671 u127 127)⟩,⟨⟨Z859,Z6008,Z859,Z859⟩,(R Z1971 u104 104),Z3382,(R Z4885 u117 117)⟩⟩,⟨⟨⟨Z35,Z5262,Z35,Z35⟩,⟨(R u71 Z1161 71),Z6468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2425,Z3733⟩,⟨⟨(R u71 Z320 71),(R (R Z5505 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1558,(R Z6841 u28 28),Z1558,Z1558⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u29 Z615 29),(R Z5742 u127 127),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u107 Z1799 107),(R Z7591 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4753 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6092,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2018 71),Z3488,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1206 u56 56),(R (R Z6556 u28 28) u108 108),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2503 u80 80) u108 108),Z3784⟩,⟨⟨(R u7 Z337 7),Z5626,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1637,(R Z6877 u104 104),Z1637,Z1637⟩,(R u62 Z2790 62),Z4350⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5831 u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u116 Z1847 116),(R (R Z7749 u28 28) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3232 u61 61) u64 64),(R Z4783 u127 127)⟩,⟨⟨Z969,(R Z6188 u75 75),Z969,Z969⟩,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),Z3550,(R Z5131 u84 84)⟩⟩,⟨⟨⟨Z162,Z5446,Z162,Z162⟩,⟨Z1341,Z6672,Z1341,Z1341⟩,(R (R Z2584 u52 52) u58 58),Z3860⟩,⟨⟨(R u65 Z418 65),(R Z5652 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z7058 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2909 116) 120),(R Z4540 u117 117)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5862 u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,(R Z1921 u117 117),Z3324,Z4842⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6264,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2295,Z3596,(R (R Z5171 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z6416,Z1129,Z1129⟩,(R u62 (R u14 Z2364 14) 62),Z3670⟩,⟨⟨(R u14 Z267 14),Z5488,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1445 u84 84),(R Z6801 u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2658,Z3997⟩,⟨⟨(R u16 Z553 16),(R Z5707 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u106 Z1756 106),(R Z7512 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u57 Z3033 57),Z4687⟩,⟨⟨(R u26 Z875 26),Z6028,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1977,Z3388,Z4892⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5267 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z6484,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2431,Z3750⟩,⟨⟨(R u71 Z325 71),Z5592,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1584,(R Z6847 u28 28),Z1584,Z1584⟩,Z2731,Z4205⟩,⟨⟨(R Z651 u93 93),(R (R Z5749 u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R Z7596 u28 28),Z1818,Z1818⟩,(R u126 Z3197 126),(R Z4760 u84 84)⟩,⟨⟨Z919,Z6116,Z919,Z919⟩,(R u71 Z2023 71),Z3503,(R Z5094 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5308 u117 117),Z87,Z87⟩,⟨Z1222,Z6576,Z1222,Z1222⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R u7 Z341 7),(R Z5631 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1656 u80 80),Z6889,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u126 (R u120 Z2813 120) 126),Z4448⟩,⟨⟨(R u7 Z720 7),(R Z5839 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7798 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u126 (R u120 Z3301 120) 126),Z4807⟩,⟨⟨Z982,(R Z6208 u75 75),Z982,Z982⟩,(R (R (R u106 Z2188 106) u108 108) u122 122),Z3568,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z185,(R Z5450 u117 117),Z185,Z185⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6700 u108 108),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u116 Z2590 116),Z3864⟩,⟨⟨Z440,(R Z5662 u127 127),Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z7102 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57),Z4624⟩,⟨⟨(R u1 Z814 1),Z5956,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1925,Z3339,(R Z4848 u127 127)⟩,⟨⟨Z1077,(R Z6280 u108 108),Z1077,Z1077⟩,Z2313,Z3616,(R Z5176 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5188 u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),Z6360,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2321 u61 61),Z3635⟩,⟨⟨(R Z192 u84 84),Z5458,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1390 u75 75),Z6742,(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2632,Z3875⟩,⟨⟨(R u106 Z481 106),(R Z5686 u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1735,(R (R Z7217 u28 28) u75 75),Z1735,Z1735⟩,(R u121 Z2957 121),Z4654⟩,⟨⟨(R u65 Z845 65),Z5980,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1937,Z3355,Z4876⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R Z6436 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u106 Z2386 106) 126),Z3690⟩,⟨⟨(R Z295 u78 78),(R Z5495 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6815,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u116 Z2695 116),(R Z4146 u84 84)⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z5732,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1768,(R (R Z7557 u104 104) u108 108),Z1768,Z1768⟩,(R u121 (R u107 Z3060 107) 121),(R Z4707 u127 127)⟩,⟨⟨(R u26 Z884 26),Z6052,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u7 Z1990 7),Z3428,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5291 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6512,Z1182,Z1182⟩,Z2459,Z3762⟩,⟨⟨(R u71 Z330 71),Z5600,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1604 u127 127),(R Z6858 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2744 u61 61),Z4230⟩,⟨⟨(R u14 Z661 14),Z5821,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1825,(R Z7691 u28 28),Z1825,Z1825⟩,(R u126 Z3203 126),(R Z4766 u84 84)⟩,⟨⟨Z941,Z6144,Z941,Z941⟩,Z2052,Z3522,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5435,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),Z6600,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨(R u71 Z363 71),(R Z5637 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1666 1),Z6923,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2836,Z4494⟩,⟨⟨(R u71 Z746 71),(R Z5848 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1894,(R u126 Z3306 126),Z4830⟩,⟨⟨Z1023,(R Z6232 u75 75),Z1023,Z1023⟩,(R (R u107 (R (R Z2239 u75 75) u105 105) 107) u108 108),Z3575,(R (R Z5144 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z6380,Z1108,Z1108⟩,Z2345,Z3647⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5463 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1426,(R (R Z6759 u75 75) u104 104),Z1426,Z1426⟩,(R u116 Z2642 116),Z3879⟩,⟨⟨(R Z518 u43 43),Z5693,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1744,(R Z7322 u28 28),Z1744,Z1744⟩,(R (R u121 (R Z2964 u105 105) 121) u122 122),Z4667⟩,⟨⟨(R u65 Z853 65),Z5996,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1950,Z3373,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z6456 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2404,Z3703⟩,⟨⟨(R u7 Z316 7),Z5501,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,(R Z6829 u28 28),Z1553,Z1553⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4173 u84 84) u117 117)⟩,⟨⟨Z599,(R Z5737 u127 127),Z599,Z599⟩,⟨(R Z1791 u43 43),(R Z7588 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4730 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6068,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1996 7),Z3469,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5297 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,(R Z6544 u28 28),Z1199,Z1199⟩,(R Z2475 u64 64),Z3778⟩,⟨⟨Z334,(R Z5604 u117 117),Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6870 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2780 62),Z4248⟩,⟨⟨Z705,(R Z5827 u127 127),Z705,Z705⟩,⟨Z1833,(R Z7741 u28 28),Z1833,Z1833⟩,Z3228,Z4776⟩,⟨⟨(R Z966 u84 84),(R Z6172 u75 75),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2100 57),Z3534,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5439 u117 117),Z141,Z141⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6652,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2560,Z3854⟩,⟨⟨(R u1 Z389 1),Z5645,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1677 1),(R Z6995 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2843,Z4527⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5856 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,Z1902,Z3321,Z4836⟩,⟨⟨Z1046,Z6252,Z1046,Z1046⟩,Z2261,Z3593,(R Z5167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5218 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1126,Z6404,Z1126,Z1126⟩,(R u62 Z2356 62),Z3661⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5484 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6776,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u116 Z2647 116),Z3883⟩,⟨⟨Z548,(R Z5701 u127 127),Z548,Z548⟩,⟨(R u106 Z1752 106),(R (R Z7357 u28 28) u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u57 Z3022 57),Z4674⟩,⟨⟨Z864,(R Z6012 u104 104),Z864,Z864⟩,(R Z1974 u104 104),Z3384,Z4887⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5263,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z6472,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2426 u43 43),Z3738⟩,⟨⟨(R u71 Z321 71),(R Z5508 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1560,(R Z6842 u28 28),Z1560,Z1560⟩,Z2722,(R Z4182 u84 84)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5745,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u107 Z1805 107),(R (R Z7592 u28 28) u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z3191 62),(R Z4755 u84 84)⟩,⟨⟨(R Z915 u90 90),Z6100,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2019 71),Z3489,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5302 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u56 56),(R Z6560 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2504 u80 80) u104 104),Z3787⟩,⟨⟨(R u7 Z338 7),Z5627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1641,(R Z6878 u108 108),Z1641,Z1641⟩,(R u62 Z2792 62),Z4362⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5833 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1848,(R (R Z7754 u28 28) u104 104),Z1848,Z1848⟩,(R (R Z3233 u61 61) u64 64),Z4801⟩,⟨⟨Z971,(R Z6192 u75 75),Z971,Z971⟩,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),Z3563,(R Z5132 u84 84)⟩⟩,⟨⟨⟨Z163,Z5447,Z163,Z163⟩,⟨Z1358,(R Z6680 u104 104),Z1358,Z1358⟩,(R Z2585 u58 58),Z3861⟩,⟨⟨(R u65 Z421 65),Z5656,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),Z7059,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2911 116) 120),Z4546⟩,⟨⟨(R u16 Z777 16),(R Z5864 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,(R Z1922 u117 117),Z3326,Z4843⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6268,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2302,Z3613,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z6420,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u14 Z2368 14) 62),Z3672⟩,⟨⟨Z270,Z5489,Z270,Z270⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6802 u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2659,(R Z4035 u117 117)⟩,⟨⟨Z555,Z5725,Z555,Z555⟩,⟨Z1757,(R Z7518 u108 108),Z1757,Z1757⟩,(R u121 (R u107 Z3047 107) 121),Z4688⟩,⟨⟨Z877,Z6032,Z877,Z877⟩,(R u7 Z1981 7),Z3390,Z4896⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5285,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z6492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2434 107),Z3753⟩,⟨⟨(R u71 Z326 71),Z5593,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1585,(R Z6851 u104 104),Z1585,Z1585⟩,Z2735,Z4211⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5752 u127 127),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1819,(R Z7614 u108 108),Z1819,Z1819⟩,(R u126 Z3198 126),(R Z4761 u84 84)⟩,⟨⟨Z922,Z6120,Z922,Z922⟩,(R Z2024 u104 104),Z3505,(R Z5095 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5309 u117 117) u127 127),Z88,Z88⟩,⟨(R u120 Z1223 120),Z6580,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5632,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1657 u80 80),(R Z6891 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u126 Z2815 126),(R Z4455 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z7799 u108 108),Z1871,Z1871⟩,(R u126 Z3302 126),(R Z4809 u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6212 u75 75),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u107 Z2232 107),Z3569,(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5452,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6708,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u116 Z2598 116),Z3866⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5680,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1706 u105 105),(R Z7147 u104 104),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u57 Z2940 57),Z4631⟩,⟨⟨(R u1 Z817 1),Z5960,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1926,Z3341,Z4852⟩,⟨⟨Z1079,Z6284,Z1079,Z1079⟩,(R Z2316 u61 61),Z3619,(R (R Z5179 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23649 ok23649)
