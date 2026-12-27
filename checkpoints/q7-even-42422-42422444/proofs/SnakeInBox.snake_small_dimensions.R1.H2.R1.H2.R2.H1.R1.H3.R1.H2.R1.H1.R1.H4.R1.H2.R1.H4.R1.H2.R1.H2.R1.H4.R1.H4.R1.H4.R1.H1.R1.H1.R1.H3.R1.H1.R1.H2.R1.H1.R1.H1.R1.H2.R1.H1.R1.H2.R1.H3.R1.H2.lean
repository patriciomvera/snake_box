import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s22718 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116992774689177644) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 1103489670241091596) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 7453178242589612261398) (lf 114912724082885) (lf 114912724082885)) (lf 17249018049)) (node (node (lf 7527046280383705464964) (lf 1117009267900710964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 765694402843820040) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 909818389160312864) (lf 1744981) (lf 1744981)) (lf 774704907143184412)) (node (node (lf 2214780949) (lf 1035930175722291258) (lf 2214780949) (lf 2214780949)) (node (lf 34088820293674) (lf 972886377069330440) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332689952801) (lf 909831590682116158) (lf 53332689952801) (lf 53332689952801)) (lf 102263910432826)) (node (node (lf 6509830173) (lf 136354743484488) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 765694402843820052) (lf 55531042054213) (lf 55531042054213)) (lf 130857723248810) (lf 8486276978811053899804))) (node (node (node (lf 1597587) (lf 8486421102795223040044) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1103496269055787046) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 828759098526138390) (lf 5436465223) (lf 5436465223)) (lf 3211535)) (node (node (lf 1695883) (lf 837769591081353270) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 891797393312530440) (lf 12550824099) (lf 12550824099)) (node (lf 51682952757318) (lf 972886377069330464) (lf 51682952757318) (lf 51682952757318)) (lf 136349911056395)) (node (node (lf 87421711769747) (lf 1117019163908161594) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 891789696731086860) (lf 4362592311) (lf 4362592311)) (node (lf 6778806339) (lf 999913478834339920) (lf 6778806339) (lf 6778806339)) (lf 125353386082376)) (node (node (lf 12013854883) (lf 981901274516242516) (lf 12013854883) (lf 12013854883)) (node (lf 43435608825923) (lf 855768595756695572) (lf 43435608825923) (lf 43435608825923)) (lf 7449927727) (lf 8486322014807327686684))) (node (node (node (lf 73735) (lf 1117019162968637484) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1103500669115629636) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7969885235038023893014) (lf 14966972615) (lf 14966972615)) (lf 3162407)) (node (node (lf 3288604689) (lf 136351656247350) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 792723697592205320) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776148) (lf 891813892429758502) (lf 16644776148) (lf 16644776148)) (lf 136350985707564)) (node (node (lf 18143888236557) (lf 8412697187890150195264) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 7305604284502109274124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789637) (lf 7969885260326791331908) (lf 15369789637) (lf 15369789637)) (lf 1026937269984591883)) (node (node (lf 125906229436579) (lf 8486529214475047567450) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 882795691481792532) (lf 40136939708425) (lf 40136939708425)) (lf 2007251) (lf 1026906483658915868))) (node (node (node (lf 1155085) (lf 918833285130944564) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 2147647496) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751244) (lf 7453277323980437848090) (lf 123159329751244) (lf 123159329751244)) (lf 3227975)) (node (node (lf 3556941843) (lf 1008906379606097974) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 108863999754248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 7969885246033140170794) (lf 1826911) (lf 1826911)) (lf 981884780365135883)) (node (node (lf 4228128799) (lf 136353132675144) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 936849886958714892) (lf 5033746499) (lf 5033746499)) (lf 131407143526599) (lf 123152819290123)) (node (node (lf 11745419427) (lf 16441835528) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 130854232637460) (lf 13893214411) (lf 13893214411)) (lf 17249018103) (lf 1117015863359963164)))) (node (node (node (node (lf 1106053) (lf 864785691287486508) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 134701985955860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 891795194289324054) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 90119) (lf 981883682330198068) (lf 90119) (lf 90119)) (node (lf 3691421747) (lf 882787994900283400) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 909823886718533664) (lf 48384216432660) (lf 48384216432660)) (lf 864776894657298443)) (node (node (lf 5972959255) (lf 8265096210403906191418) (lf 5972959255) (lf 5972959255)) (node (lf 105015911276715) (lf 972891874627551240) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332622835744) (lf 909834889216999492) (lf 53332622835744) (lf 53332622835744)) (lf 918839882200645643)) (node (node (lf 87046201075363972919820304) (lf 954875278705459276) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 882787994900283412) (lf 125908377182403) (lf 125908377182403)) (lf 1941733) (lf 810733699665920028))) (node (node (node (lf 1409359877) (lf 8486457131592242069548) (lf 1409359877) (lf 1409359877)) (node (lf 24741830492172) (lf 1103490772168654896) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 882806692101259286) (lf 6375989323) (lf 6375989323)) (lf 3227925)) (node (node (lf 1433759) (lf 837769593765707830) (lf 1433759) (lf 1433759)) (node (lf 3557179428) (lf 90162369658888) (lf 3557179428) (lf 3557179428)) (node (lf 1777753) (lf 828755800930730020) (lf 1777753) (lf 1777753)) (lf 837764098019508268)) (node (node (lf 120407060603027) (lf 1026926274868215872) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 999876089398591500) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 7305793463174249873470) (lf 15369789603) (lf 15369789603)) (lf 126453166161992)) (node (node (lf 8338730055520019054755) (lf 1008922872280514644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 972862187813158932) (lf 56630151028807) (lf 56630151028807)) (lf 131407076245678) (lf 8043618171436002656284))) (node (node (node (lf 1368199) (lf 8043600170231632674868) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1103500669920936016) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 7969930271034297679894) (lf 44535523156041) (lf 44535523156041)) (lf 3309863)) (node (node (lf 14026940557) (lf 1117004869988352054) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 101166210138120) (lf 101717107859607) (lf 101717107859607)) (node (lf 51683154083914) (lf 7453340380972290916390) (lf 51683154083914) (lf 51683154083914)) (lf 98960878764043)) (node (node (lf 17594132414484) (lf 8412724209487914467392) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584112) (lf 101164465258508) (lf 4362584112) (lf 4362584112)) (node (lf 9003074083391570215076) (lf 8191327255104513048646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136353670062164)) (node (node (lf 12148056197) (lf 136354072494170) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 882798990016725012) (lf 48933703852101) (lf 48933703852101)) (lf 1859795) (lf 8412670146501176623132))) (node (node (node (lf 81000834017446539126980612) (lf 1026919677798449204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 96760244633608) (lf 1450033) (lf 1450033)) (node (lf 123159329751184) (lf 891813891624452122) (lf 123159329751184) (lf 123159329751184)) (lf 3342667)) (node (node (lf 5704687637) (lf 1117018064128081974) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 122058139484168) (lf 12416639157) (lf 12416639157)) (node (lf 6376087631) (lf 936849889374634032) (lf 6376087631) (lf 6376087631)) (lf 136351656796214)) (node (node (lf 6375596059) (lf 116555749425224) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 7453340366678639755276) (lf 13624729795) (lf 13624729795)) (lf 1892581) (lf 1035953267949748324)) (node (node (lf 8486322024707295297670) (lf 134701314785288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 891820483057057812) (lf 14698537163) (lf 14698537163)) (lf 16711884985) (lf 1035913683719208988)))) (node (node (node (node (lf 1597573) (lf 918828887084433452) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 16443179040) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 6272631657866327261206) (lf 130305886822541) (lf 130305886822541)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 1008905280094470196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 972859988789870600) (lf 3959873587) (lf 3959873587)) (node (lf 134154714497220) (lf 114361557975072) (lf 134154714497220) (lf 134154714497220)) (lf 981870486713761803)) (node (node (lf 5972860937) (lf 981886980865081402) (lf 5972860937) (lf 5972860937)) (node (lf 104466155454634) (lf 76967961591820) (lf 104466155454634) (lf 104466155454634)) (node (lf 141302345490641) (lf 1071964475802632260) (lf 141302345490641) (lf 141302345490641)) (lf 1026926274868150283)) (node (node (lf 2886000675) (lf 1117015866581188684) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 972859988789870612) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 810733702350274588))) (node (node (node (lf 2483134469) (lf 8412697176895033917484) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 134703329247300) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 999900282413105174) (lf 7449862223) (lf 7449862223)) (lf 3326235)) (node (node (lf 1187857) (lf 8043645207327418089526) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 107756703186952) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288969) (lf 999900283352629284) (lf 6510288969) (lf 6510288969)) (lf 918828891043889196)) (node (node (lf 120409073868947) (lf 918839884616663104) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 6272568601973985820684) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859779) (lf 7453376422963449479230) (lf 1859779) (lf 1859779)) (lf 16644137032)) (node (node (lf 55528894341157) (lf 1117018066141347924) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 12348293140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129789599792) (lf 8265006121918684200988))) (node (node (node (lf 106507) (lf 837768491569725492) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 675616911396012040) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 855768595756744730) (lf 62128917192781) (lf 62128917192781)) (lf 3260715)) (node (node (lf 1543675923) (lf 8486457137089800208438) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 909818389160312840) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 7453277332776530870314) (lf 122610245066955) (lf 122610245066955)) (lf 98963563118603)) (node (node (lf 10537353356) (lf 1117018064799170624) (lf 10537353356) (lf 10537353356)) (node (lf 141300197695665) (lf 7010501415318493364236) (lf 141300197695665) (lf 141300197695665)) (lf 60480052543526) (lf 1026940571136852058)) (node (node (lf 125906229502117) (lf 1035951067114553440) (lf 125906229502117) (lf 125906229502117)) (node (lf 396360752573235268) (lf 882802288551657492) (lf 396360752573235268) (lf 396360752573235268)) (lf 2040053) (lf 8265123215508996046876))) (node (node (node (lf 112710479126669) (lf 7822338320538517733428) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 111055640625160) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 999900282681540634) (lf 6107603027) (lf 6107603027)) (lf 3285391)) (node (node (lf 188435) (lf 864793387868880954) (lf 188435) (lf 188435)) (node (lf 16711622839) (lf 909831583300042760) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 7453340386469849055280) (lf 123710025195679) (lf 123710025195679)) (lf 954865381221548043)) (node (node (lf 12819095707) (lf 119854284357704) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7969903243938975268876) (lf 15235375299) (lf 15235375299)) (lf 16040960227) (lf 126451354222603)) (node (node (lf 1450151) (lf 134703328296968) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 999907975236206612) (lf 44535388921925) (lf 44535388921925)) (lf 2007277) (lf 8043591158634331406380)))) (node (node (node (node (lf 1204363) (lf 1035922479140896812) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1103496268921569316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 7453232285785140805654) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244301)) (node (node (lf 1433745) (lf 1117018063993864244) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 738675003700232200) (lf 12148170899) (lf 12148170899)) (node (lf 5973270551) (lf 891820483057057824) (lf 5973270551) (lf 5973270551)) (lf 1035913685531148316)) (node (node (lf 50031738724379) (lf 1008908578629353530) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 792710503452540940) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 999907981276201030) (lf 140752589668560) (lf 140752589668560)) (lf 136352327884864)) (node (node (lf 11476967587) (lf 1117019165116121164) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 747682203089190932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856897103) (lf 819740898920677404))) (node (node (node (lf 13221601413) (lf 8412724198492798189612) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 134704671424600) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 8191210135125922136086) (lf 16040730831) (lf 16040730831)) (lf 3293473)) (node (node (lf 5435957261) (lf 1116998272918487094) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 118753161641992) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 7969885242734605287460) (lf 5973385289) (lf 5973385289)) (lf 1035922479140667403)) (node (node (lf 8043618171440365453450) (lf 8486457142587358347328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 6125012663782550487052) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778798148) (lf 7969903271426765963326) (lf 6778798148) (lf 6778798148)) (lf 112157702848523)) (node (node (lf 11611185315) (lf 8412724223781565628506) (lf 11611185315) (lf 11611185315)) (node (lf 126457663250566) (lf 111055640723476) (lf 126457663250566) (lf 126457663250566)) (lf 679987) (lf 1116998271173656604))) (node (node (node (lf 1155211) (lf 8043645206227906461748) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 765688905285599240) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 7453250302382673575962) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277119)) (node (node (lf 12013723795) (lf 8412697182392592056374) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 972870983906312200) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244874) (lf 999900283755282474) (lf 122060489244874) (lf 122060489244874)) (lf 837769590141796363)) (node (node (lf 1286284) (lf 954875276826345544) (lf 1286284) (lf 1286284)) (node (lf 140750441922736) (lf 8191147079233580695564) (lf 140750441922736) (lf 140750441922736)) (lf 16040911047) (lf 136354072313867)) (node (node (lf 1368103) (lf 1117019166726733924) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 111063023042580) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130791) (lf 1117012564825030684))) (node (node (node (lf 112711552835717) (lf 8265096207105371308084) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 693636807732150280) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 7674755346455666966554) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 86871553228934) (lf 864793390553235514) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 936856480001851400) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 8191327243009885143088) (lf 123160269275294) (lf 123160269275294)) (lf 1008908580441292858)) (node (node (lf 14966841503) (lf 123152819290184) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 693636807732150292) (lf 55530236715075) (lf 55530236715075)) (lf 16040878251) (lf 16644104304)) (node (node (lf 1515685) (lf 134704670638088) (lf 1515685) (lf 1515685)) (node (lf 43985633099844) (lf 999913472794427412) (lf 43985633099844) (lf 43985633099844)) (lf 901182) (lf 819749695013699628))))) (node (node (node (node (node (lf 548869) (lf 7822257251347178405932) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1103490769752735756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 792716001010778134) (lf 130306155323595) (lf 130306155323595)) (lf 17248821441)) (node (node (lf 7527046286980976582794) (lf 8265123228703135580212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 792716001010696200) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547396) (lf 101166478606368) (lf 48384216547396) (lf 48384216547396)) (lf 810733704162213916)) (node (node (lf 1543675913) (lf 102262098165818) (lf 1543675913) (lf 1543675913)) (node (lf 34088820293658) (lf 999907975236206600) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332287299617) (lf 972881985465417790) (lf 53332287299617) (lf 53332287299617)) (lf 136351924568075)) (node (node (lf 35736342732817) (lf 136354877718600) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042086981) (lf 792716001010696212) (lf 55531042086981) (lf 55531042086981)) (lf 130857723052202) (lf 774704905331245084))) (node (node (node (lf 1597603) (lf 1117004869317263404) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1103500667102363686) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 7453277321781414592534) (lf 6376005711) (lf 6376005711)) (lf 3244303)) (node (node (lf 1302663) (lf 7822257256844736544822) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 909811792090447880) (lf 12550824083) (lf 12550824083)) (node (lf 51682952757270) (lf 999907975236206624) (lf 51682952757270) (lf 51682952757270)) (lf 136349911965724)) (node (node (lf 102815008792731) (lf 136351925010490) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 909804095509004300) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 999917876880851032) (lf 15504023779) (lf 15504023779)) (lf 125351037042699)) (node (node (lf 15235080355) (lf 1117012568583127124) (lf 15235080355) (lf 15235080355)) (node (lf 4899528771) (lf 891797393312530452) (lf 4899528771) (lf 4899528771)) (lf 13503521126143398363182) (lf 819740901605031964))) (node (node (node (lf 319495) (lf 136350985486380) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1103496271203270726) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8191246163922941165590) (lf 16040714439) (lf 16040714439)) (lf 3211559)) (node (node (lf 5436088337) (lf 7822338321638029361206) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 101166075904008) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833497) (lf 972878685722574886) (lf 16644833497) (lf 16644833497)) (lf 837768490630152203)) (node (node (lf 15944730714125) (lf 8486484164185122619456) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 7453178237092054122508) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676933) (lf 7969903274725300846660) (lf 15906676933) (lf 15906676933)) (lf 1035944469373550603)) (node (node (lf 12148121765) (lf 1026940569324912730) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 101166210138132) (lf 48933703852103) (lf 48933703852103)) (lf 2023651) (lf 136349911416860))) (node (node (node (lf 42334217805837) (lf 954862082686779444) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 90162369560584) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 8191147086930162090010) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293511)) (node (node (lf 29139004465171) (lf 1117015865104793654) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 111063023042568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338139) (lf 8191327239711350259754) (lf 6510338139) (lf 6510338139)) (lf 1008906378532012043)) (node (node (lf 6375612447) (lf 1008922871206674504) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 999900281742016524) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 136354475335776)) (node (node (lf 12282290339) (lf 134700240912392) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 909831583300042772) (lf 120410282221763) (lf 120410282221763)) (lf 16712130777) (lf 8486529180390187106332)))) (node (node (node (node (lf 1138821) (lf 8043645201829859950636) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 16443179028) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 909809593067241494) (lf 130306155323589) (lf 130306155323589)) (lf 3227907)) (node (node (lf 253963) (lf 1117012566435643444) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 891795194289242120) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 104465953177632) (lf 119311307530437) (lf 119311307530437)) (lf 85771235688476)) (node (node (lf 5972877321) (lf 1117009268303364154) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 999917870841004040) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332220182560) (lf 936856486981271620) (lf 53332220182560) (lf 53332220182560)) (lf 981890277923356683)) (node (node (lf 1335331) (lf 1117009269511323724) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 891795194289242132) (lf 125908377247941) (lf 125908377247941)) (lf 1941709) (lf 8043591149838238384156))) (node (node (node (lf 2483101701) (lf 954857686519414828) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 1103496269726875696) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 891813891356016662) (lf 7449731147) (lf 7449731147)) (lf 3195163)) (node (node (lf 1695903) (lf 1116994974383554614) (lf 1695903) (lf 1695903)) (node (lf 3557179412) (lf 91262015504392) (lf 3557179412) (lf 3557179412)) (node (lf 6510288981) (lf 7010555471708161441828) (lf 6510288981) (lf 6510288981)) (lf 864785690750451723)) (node (node (lf 120409073885339) (lf 1035933474257174592) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1071933684510261260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892579) (lf 7453367415764194721854) (lf 1892579) (lf 1892579)) (lf 9060614216)) (node (node (lf 1351717) (lf 1117015867118059604) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 999883785980035092) (lf 6912811079) (lf 6912811079)) (lf 62129856716849) (lf 837755300114546716))) (node (node (node (lf 1630343) (lf 8412535051706494795828) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 1103503968992739416) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 747682203089240090) (lf 62127843434569) (lf 62127843434569)) (lf 3326247)) (node (node (lf 14027202705) (lf 8043735279319965663286) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 855775192826560520) (lf 135802102669463) (lf 135802102669463)) (node (lf 51683154083866) (lf 7969849215037097885734) (lf 51683154083866) (lf 51683154083866)) (lf 918833285130780683)) (node (node (lf 17594132414476) (lf 1008911877164236864) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584096) (lf 855760899175350284) (lf 4362584096) (lf 4362584096)) (node (lf 1892455) (lf 7969930299621600002122) (lf 1892455) (lf 1892455)) (lf 1008926169741606923)) (node (node (lf 15369412773) (lf 8486529217773582450784) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 909820588183601172) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 8486457122796149047324))) (node (node (node (lf 81000834017453136398098442) (lf 1035926877187407924) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 12348194824) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159329734800) (lf 909828290133966874) (lf 123159329734800) (lf 123159329734800)) (lf 3211601)) (node (node (lf 46732801187861) (lf 1035927977370370102) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 130854232637448) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 972878686393663536) (lf 778331) (lf 778331)) (lf 864793387331960843)) (node (node (lf 6375596055) (lf 136353669611592) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7969849200743446724620) (lf 14161600707) (lf 14161600707)) (lf 2040039) (lf 125351842578443)) (node (node (lf 12416508069) (lf 134701985955848) (lf 12416508069) (lf 12416508069)) (node (lf 14698504387) (lf 999906875724562452) (lf 14698504387) (lf 14698504387)) (lf 9445854497302812229816) (lf 1117019161894895644)))) (node (node (node (node (lf 1138823) (lf 954857684640268332) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1103478676735262756) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697860) (lf 6493992586751244533782) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3227913)) (node (node (lf 1187979) (lf 1117015864970575924) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 999881586956746760) (lf 12282405043) (lf 12282405043)) (node (lf 134154915848388) (lf 118759604551712) (lf 134154915848388) (lf 134154915848388)) (lf 981870490002604060)) (node (node (lf 5972959241) (lf 1117012566838296634) (lf 5972959241) (lf 5972959241)) (node (lf 104466155454618) (lf 738667307118788620) (lf 104466155454618) (lf 104466155454618)) (node (lf 141302345441489) (lf 909835988728627270) (lf 141302345441489) (lf 141302345441489)) (lf 1035933474257109003)) (node (node (lf 3422871587) (lf 8486529206778466173004) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276964839618) (lf 999881586956746772) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15906480301) (lf 1116991674103791644))) (node (node (node (lf 4630618117) (lf 8486484153190006341676) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 134703463465030) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 7305766419586253045782) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 1140957193) (lf 8412580088802280210486) (lf 1140957193) (lf 1140957193)) (node (lf 134152768102578) (lf 108856349032456) (lf 134152768102578) (lf 134152768102578)) (node (lf 794713) (lf 7231979450987862016036) (lf 794713) (lf 794713)) (lf 918828887084204043)) (node (node (lf 6862900449933387776138) (lf 1117004870659440704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 6493929530858903093260) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859747) (lf 7969885257028256448574) (lf 1859747) (lf 1859747)) (lf 1008918473160097803)) (node (node (lf 55528894275589) (lf 1035944470044786772) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263053914246) (lf 104457765650452) (lf 113263053914246) (lf 113263053914246)) (lf 7583957040) (lf 8412580074508629049372))) (node (node (node (lf 221195) (lf 8043618184630142189620) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 693631310173929480) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 891797393312579610) (lf 62128917192777) (lf 62128917192777)) (lf 3309867)) (node (node (lf 1812111379) (lf 954863184077553718) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 936839987327189000) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 909828291207708714) (lf 122610245066907) (lf 122610245066907)) (lf 136351521865735)) (node (node (lf 1286298) (lf 1035933474928508992) (lf 1286298) (lf 1286298)) (node (lf 106115624272048) (lf 7453232280287582666764) (lf 106115624272048) (lf 106115624272048)) (lf 16040911075) (lf 1035947767908483083)) (node (node (lf 125905692565637) (lf 1117019166458298464) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 909823886718533652) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 8412697168098940895260))) (node (node (node (lf 112711552868493) (lf 8412634130898297126964) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 114354578161672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 745555) (lf 7453340374375221149722) (lf 745555) (lf 745555)) (lf 3309935)) (node (node (lf 253975) (lf 7822284280641524072506) (lf 253975) (lf 253975)) (node (lf 12953526453) (lf 936853181466918920) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 7969849220534656024624) (lf 123160269373646) (lf 123160269373646)) (lf 954865384912748602)) (node (node (lf 14966579355) (lf 136354072313928) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7969930265536739541004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906660523) (lf 136354877718539)) (node (node (lf 1515687) (lf 134703462531080) (lf 1515687) (lf 1515687)) (node (lf 44535388921869) (lf 999910174259494932) (lf 44535388921869) (lf 44535388921869)) (lf 17181868268) (lf 8412526040109193527340)))) (node (node (node (node (lf 1335435) (lf 94565516771372) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1103500666968145956) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 7969741119849947774998) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3293453)) (node (node (lf 1695889) (lf 1035926877858742324) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 747682203089190920) (lf 12550856883) (lf 12550856883)) (node (lf 6376022039) (lf 936856480001851424) (lf 6376022039) (lf 6376022039)) (lf 85769423388683)) (node (node (lf 85231410240267290920763402) (lf 1117015865373229114) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 101164465160204) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589619408) (lf 1071965575314260038) (lf 140752589619408) (lf 140752589619408)) (lf 112155286896651)) (node (node (lf 12013838499) (lf 136353132970060) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 765696601867108372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856897071) (lf 7822239228152575868956))) (node (node (node (lf 13221798021) (lf 8486511174787770613804) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1103500668712976446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 7674728322658879438870) (lf 13893198023) (lf 13893198023)) (lf 3178789)) (node (node (lf 2214731785) (lf 1026920777310076982) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 122052099178504) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 7453250308979743342630) (lf 136904298930389) (lf 136904298930389)) (lf 94565516541963)) (node (node (lf 8043618172539877081226) (lf 954868681635692608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327662) (lf 6272586616372495335436) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778798116) (lf 7969930293024530235454) (lf 6778798116) (lf 6778798116)) (lf 136353132675083)) (node (node (lf 12148056227) (lf 8486511200076538052698) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 114354578259988) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 6577340466) (lf 954848888547246108))) (node (node (node (lf 1269899) (lf 8486367063997741006900) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 792710503452475400) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 7674611231267590848538) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3309887)) (node (node (lf 14161207443) (lf 8486484158687564480566) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 999892582073188360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 7453340383171314171946) (lf 122060489244826) (lf 122060489244826)) (lf 837769595577647158)) (node (node (lf 1302559) (lf 1026932871938015304) (lf 1302559) (lf 1302559)) (node (lf 140750441873584) (lf 855785093665898508) (lf 140750441873584) (lf 140750441873584)) (lf 16040911015) (lf 136354072715354)) (node (node (lf 10846928735012479320070) (lf 136354743582820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500821782538) (lf 114361557975060) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16712130743) (lf 8412724189696705167388))) (node (node (node (lf 112711552966797) (lf 8412670159695316156468) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 82465519747080) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 8191291202118238208026) (lf 14698569923) (lf 14698569923)) (lf 126452897726475)) (node (node (lf 100065692762246) (lf 1116998273186922554) (lf 100065692762246) (lf 100065692762246)) (node (lf 1116998273120780468) (lf 972885277557686280) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610177917086) (lf 8781623053369664536624) (lf 122610177917086) (lf 122610177917086)) (lf 1026922976333217803)) (node (node (lf 2214846493) (lf 136354475016264) (lf 2214846493) (lf 2214846493)) (node (lf 55530505150531) (lf 82465519747092) (lf 55530505150531) (lf 55530505150531)) (lf 16040681643) (lf 16643915787)) (node (node (lf 1515697) (lf 134706147213320) (lf 1515697) (lf 1515697)) (node (lf 43985633099788) (lf 999917870841004052) (lf 43985633099788) (lf 43985633099788)) (lf 770110) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 548899) (lf 8486340038001930223660) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 1103496267310956556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 101165136347158) (lf 114912724082829) (lf 114912724082829)) (lf 141303889002688)) (node (node (lf 7527046286980775231620) (lf 8412697181293080428596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 101165136265224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48384216547348) (lf 909820588183601184) (lf 48384216547348) (lf 48384216547348)) (lf 837755296490422283)) (node (node (lf 5972877333) (lf 136351924682810) (lf 5972877333) (lf 5972877333)) (node (lf 34088820228122) (lf 936859778536783880) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332622901328) (lf 999903583229689918) (lf 53332622901328) (lf 53332622901328)) (lf 136351925231674)) (node (node (lf 53330676293661) (lf 16643915848) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 101165136265236) (lf 117111747289283) (lf 117111747289283)) (lf 129757540335786) (lf 1116987276057215004))) (node (node (node (lf 7158066364012550996100) (lf 8265096202707324796972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26391299309604) (lf 134702523875376) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 7969786155846221561878) (lf 7449747535) (lf 7449747535)) (lf 3293455)) (node (node (lf 1433735) (lf 8412553067204515938358) (lf 1433735) (lf 1433735)) (node (lf 6863008549520194945170) (lf 936833390257324040) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48384015122454) (lf 972891874627551264) (lf 48384015122454) (lf 48384015122454)) (lf 810742494416699403)) (node (node (lf 120407194837147) (lf 918839882200711232) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 936825693675880460) (lf 4362592287) (lf 4362592287)) (node (lf 1876195) (lf 1071975470918910040) (lf 1876195) (lf 1876195)) (lf 126452897726536)) (node (node (lf 12013887651) (lf 8412724220483030745172) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 909811792090447892) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055) (lf 1116992773615435804))) (node (node (node (lf 581639) (lf 819754093060210740) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 1103500669249847366) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8191264178321450680342) (lf 16040845519) (lf 16040845519)) (lf 3227943)) (node (node (lf 5436219409) (lf 8486421108292781178934) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 891802890870751240) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 999900283486847014) (lf 1794139) (lf 1794139)) (lf 864790088797028363)) (node (node (lf 18143888187405) (lf 981890279399964736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8191048000041778364428) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 7969930296323065118788) (lf 15369543845) (lf 15369543845)) (lf 116555749425163)) (node (node (lf 11611185285) (lf 1117018066544001114) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 909818389160312852) (lf 44535120453641) (lf 44535120453641)) (lf 2023635) (lf 1117004868243521564))) (node (node (node (lf 80999653353768227677749252) (lf 981883680853655604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 91262015406088) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 855785094605422618) (lf 114912791199888) (lf 114912791199888)) (lf 3342663)) (node (node (lf 3557007381) (lf 8486529194683838267446) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 114361557975048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 891813893100847152) (lf 6510338139) (lf 6510338139)) (lf 100063074762763)) (node (node (lf 2080595991) (lf 1026937269984591944) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1071957875780075532) (lf 13624713411) (lf 13624713411)) (lf 9076870067985174806694) (lf 136354475016203)) (node (node (lf 12282355879) (lf 16441933832) (lf 12282355879) (lf 12282355879)) (node (lf 13758980291) (lf 972881979022753812) (lf 13758980291) (lf 13758980291)) (lf 17249018073) (lf 1026906484464451612)))) (node (node (node (node (lf 1204357) (lf 864785693971841068) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 134703328296980) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 936831191234117654) (lf 114912724033677) (lf 114912724033677)) (lf 3293443)) (node (node (lf 385035) (lf 8412724202890844700724) (lf 385035) (lf 385035)) (node (lf 3557187619) (lf 909809593067159560) (lf 3557187619) (lf 3557187619)) (node (lf 1098997070630109380) (lf 108863999754272) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 918820090991050763)) (node (node (lf 2214764553) (lf 8412697184591615311930) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 675616911396077580) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 972885284000301124) (lf 123710025179345) (lf 123710025179345)) (lf 981890281211904064)) (node (node (lf 2617548835) (lf 1117012568046256204) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 909809593067159572) (lf 117111747289221) (lf 117111747289221)) (lf 1941677) (lf 8412526031313100505116))) (node (node (node (lf 4630585349) (lf 1117009267363840044) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1103500667773452336) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 936849887629803542) (lf 6375989319) (lf 6375989319)) (lf 3277083)) (node (node (lf 1695919) (lf 864791188845625398) (lf 1695919) (lf 1695919)) (node (lf 29140413874196) (lf 96760244731912) (lf 29140413874196) (lf 29140413874196)) (node (lf 5973385289) (lf 936849888569327652) (lf 5973385289) (lf 5973385289)) (lf 94562832187399)) (node (node (lf 120407194820755) (lf 105560633049152) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405495) (lf 5682272791614206427148) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 7674728344649111994430) (lf 15504007363) (lf 15504007363)) (lf 16644104264)) (node (node (lf 29140078338083) (lf 8486529211176512684116) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912794691) (lf 93461307195412) (lf 6912794691) (lf 6912794691)) (lf 7584202832) (lf 1116994972638724124))) (node (node (node (lf 9740205138888510980100) (lf 819754095744565300) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1103512765085892696) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 765696601867157530) (lf 53331750395977) (lf 53331750395977)) (lf 3195179)) (node (node (lf 114361021636748) (lf 8265096208204882935862) (lf 114361021636748) (lf 114361021636748)) (node (lf 105015642841255) (lf 882796790993436680) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154018330) (lf 7969876236634862157862) (lf 51683154018330) (lf 51683154018330)) (lf 954862086377865268)) (node (node (lf 15944663597068) (lf 1117015865775882304) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 891789696731185164) (lf 4362469408) (lf 4362469408)) (node (lf 61029808136231) (lf 8191327260602071187536) (lf 61029808136231) (lf 61029808136231)) (lf 1008926172627337306)) (node (node (lf 15369281669) (lf 1026943867859796064) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 936842186350477332) (lf 48933166948361) (lf 48933166948361)) (lf 1728691) (lf 954848890426392604))) (node (node (node (lf 95117487743109) (lf 98963563282484) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 107756703088648) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 936849887898239002) (lf 1728595) (lf 1728595)) (lf 3342673)) (node (node (lf 83418980840616371454885892) (lf 1117019163639726134) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 882809985133166600) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 1071957878195994672) (lf 6376087631) (lf 6376087631)) (lf 102263910105146)) (node (node (lf 6375858207) (lf 1008926169741606984) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8191210129628363997196) (lf 15235342531) (lf 15235342531)) (lf 2040037) (lf 136354743484427)) (node (node (lf 1368229) (lf 16443179016) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 909835981346619412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105589) (lf 136349911744540)))) (node (node (node (node (lf 1204359) (lf 1008900880974020652) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1103489671851704356) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 7453223278585886048278) (lf 936861435992506508) (lf 936861435992506508)) (lf 3178765)) (node (node (lf 1187975) (lf 8486529193584326639668) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 1071939182068416520) (lf 12550840499) (lf 12550840499)) (node (lf 6376071239) (lf 122058139484192) (lf 6376071239) (lf 6376071239)) (lf 1026906486276390940)) (node (node (lf 48380659286036) (lf 8412724206189379584058) (lf 48380659286036) (lf 48380659286036)) (node (lf 104466155389082) (lf 747674506507747340) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709958062288) (lf 936857586492899398) (lf 123709958062288) (lf 123709958062288)) (lf 105560632983563)) (node (node (lf 6644097059) (lf 1026932872743518284) (lf 6644097059) (lf 6644097059)) (node (lf 954875284410613892) (lf 1071939182068416532) (lf 954875284410613892) (lf 954875284410613892)) (lf 1957999) (lf 6863008536317934354460))) (node (node (node (lf 2483200005) (lf 981879284283686956) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 134703731900490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 7453340372176197894166) (lf 14027448519) (lf 14027448519)) (lf 3211553)) (node (node (lf 2214731789) (lf 8486367065097252634678) (lf 2214731789) (lf 2214731789)) (node (lf 134152566751396) (lf 111055640723464) (lf 134152566751396) (lf 134152566751396)) (node (lf 729161) (lf 7969849213937586257956) (lf 729161) (lf 729161)) (lf 1008900883591462956)) (node (node (lf 8043492070650799079562) (lf 8265096213702441074752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 7453160222693544607756) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 8191246185913173721150) (lf 1876069) (lf 1876069)) (lf 1026932871938015243)) (node (node (lf 10773132750418740527108) (lf 1117019165652992084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 107756703186964) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811091) (lf 8486367050803601473564))) (node (node (node (lf 352267) (lf 1116994974249336884) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 76967961526280) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 909811792090497050) (lf 62127843385361) (lf 62127843385361)) (lf 3178801)) (node (node (lf 1812127763) (lf 1117009268034928694) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 792726996127137800) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 936849888971980842) (lf 122610245001371) (lf 122610245001371)) (lf 136351521865739)) (node (node (lf 10537353356) (lf 1117019164310814784) (lf 10537353356) (lf 10537353356)) (node (lf 1153027620231119024) (lf 828755799320117260) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504007367) (lf 119854284357643)) (node (node (lf 125906229436549) (lf 136354475147360) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 107764488110100) (lf 50033081294923) (lf 50033081294923)) (lf 2007253) (lf 8486484144393913319452))) (node (node (node (lf 95118293049477) (lf 1117004869854134324) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678096) (lf 118753161543688) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 7674701303260138422298) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 450583) (lf 8412580091001303466042) (lf 450583) (lf 450583)) (node (lf 136902151184565) (lf 972881979022753800) (lf 136902151184565) (lf 136902151184565)) (node (lf 123160269373598) (lf 7969876242132420296752) (lf 123160269373598) (lf 123160269373598)) (lf 981886979388424203)) (node (node (lf 12819095703) (lf 1026943867054456904) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8191291194421656813580) (lf 1613893) (lf 1613893)) (lf 15906463915) (lf 136354878021734)) (node (node (lf 12416589989) (lf 134703730999304) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 1071967769371164692) (lf 42336231399437) (lf 42336231399437)) (lf 7449862207) (lf 810742498443296812)))) (node (node (node (node (lf 1597579) (lf 136350985158700) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1103478676869480486) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 6494019608349008805910) (lf 1695823) (lf 1695823)) (lf 3326221)) (node (node (lf 1302667) (lf 1117019163505508404) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 101165404733448) (lf 12282388643) (lf 12282388643)) (node (lf 5570617367) (lf 909835981346619424) (lf 5570617367) (lf 5570617367)) (lf 136349911056391)) (node (node (lf 85232590831888008332066826) (lf 8486529196882861523002) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 855760899175251980) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 116553870278667)) (node (node (lf 15235063971) (lf 8265123246295321624660) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839556) (lf 792718200033984532) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584211023) (lf 8043600157037493141532))) (node (node (node (lf 107763146522757) (lf 1117015864433705004) (lf 107763146522757) (lf 107763146522757)) (node (lf 1062946280693858444) (lf 1103490773510832196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 7969876227838769135638) (lf 14966972619) (lf 14966972619)) (lf 3195173)) (node (node (lf 3288473609) (lf 1035927976699035702) (lf 3288473609) (lf 3288473609)) (node (lf 34088551858214) (lf 747687700647411720) (lf 34088551858214) (lf 34088551858214)) (node (lf 136354476007636) (lf 7453277330577507614758) (lf 136354476007636) (lf 136354476007636)) (lf 136350985674796)) (node (node (lf 1286173) (lf 1117009268706017344) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 828747003226963980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 55531914428452) (lf 8191327250706466537534) (lf 55531914428452) (lf 55531914428452)) (lf 136353133191244)) (node (node (lf 15369281699) (lf 1008926170815397978) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 118753161642004) (lf 44535120453701) (lf 44535120453701)) (lf 2023669) (lf 981870486714122268))) (node (node (node (lf 1400971) (lf 864790092018352180) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 82464848642056) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7969759136447480545306) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 12013756563) (lf 981884781841825846) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 101166881308680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 8191210146121038413866) (lf 122060489179290) (lf 122060489179290)) (lf 864791188308672523)) (node (node (lf 2214846491) (lf 1035940071326974024) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 882806691430170636) (lf 1597507) (lf 1597507)) (lf 16577781959) (lf 1026943867054456843)) (node (node (lf 10847144907794593103878) (lf 136354877800550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 118759604551700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943) (lf 8486511165991677591580))) (node (node (node (lf 6346382602072256233604) (lf 8486457135990288580660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 738672804676943880) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 8781650062872800903194) (lf 14698569875) (lf 14698569875)) (lf 16644104203)) (node (node (lf 100066162565254) (lf 1008908577555415098) (lf 100066162565254) (lf 100066162565254)) (node (lf 1531963) (lf 909835981346619400) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 882809992917844030) (lf 1843297) (lf 1843297)) (lf 1035930175722176523)) (node (node (lf 4362346527) (lf 1035953265466703944) (lf 4362346527) (lf 4362346527)) (node (lf 46734412161093) (lf 738672804676943892) (lf 46734412161093) (lf 46734412161093)) (lf 15235375275) (lf 8043555121041219354652)) (node (node (lf 101166882275492) (lf 134699569807372) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336164282380) (lf 693636808134836246) (lf 42336164282380) (lf 42336164282380)) (lf 7382745150) (lf 8412535047308448284716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116994973712465964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702001000833034) (lf 1103500665357533196) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886871749) (lf 882787994900365334) (lf 130305886871749) (lf 130305886871749)) (lf 3187075)) (node (node (lf 139275) (lf 8486484157588052852788) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 855766396733407240) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 999892582073188384) (lf 46734747664404) (lf 46734747664404)) (lf 837755301926486044)) (node (node (lf 2214780937) (lf 1117004870256787514) (lf 2214780937) (lf 2214780937)) (node (lf 32438948806682) (lf 999910174259494920) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622901280) (lf 891820490707484740) (lf 53332622901280) (lf 53332622901280)) (lf 105562176553024)) (node (node (lf 6510092321) (lf 8486457149184428113996) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311491) (lf 855766396733407252) (lf 125907840311491) (lf 125907840311491)) (lf 130857051963562) (lf 6862999529118679597084))) (node (node (node (lf 872488965) (lf 8412670155297269645356) (lf 872488965) (lf 872488965)) (node (lf 26391299309580) (lf 1103489672657010736) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 855785094336987158) (lf 5302214727) (lf 5302214727)) (lf 3326223)) (node (node (lf 1695879) (lf 8486340043499488362550) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 999883785980035080) (lf 1482805) (lf 1482805)) (node (lf 51682952658966) (lf 999917870841004064) (lf 51682952658966) (lf 51682952658966)) (lf 837764092583575563)) (node (node (lf 102814874558611) (lf 954868679756546112) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 972854491231715340) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 1071978769453793374) (lf 15369789635) (lf 15369789635)) (lf 126450682888203)) (node (node (lf 15235113123) (lf 8486511196778003169364) (lf 15235113123) (lf 15235113123)) (node (lf 5302198343) (lf 936833390257324052) (lf 5302198343) (lf 5302198343)) (lf 16040911023) (lf 7084387479601361141788))) (node (node (node (lf 1237127) (lf 7822239241346715402292) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1103500669518282826) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8781559988681230073878) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 11879456909) (lf 918834387058524214) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 765703198936973320) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 7231979452087373643814) (lf 52232909840411) (lf 52232909840411)) (lf 98965106786356)) (node (node (lf 144131132739452940) (lf 1117012567240949824) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356162593) (lf 765688905285763084) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497435301) (lf 7969930297422576746566) (lf 130307497435301) (lf 130307497435301)) (lf 136353669611531)) (node (node (lf 15369347237) (lf 1117019166055645274) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 101166478606356) (lf 48933166964745) (lf 48933166964745)) (lf 2023603) (lf 8043735265026314502172))) (node (node (node (lf 81000833945388945089052676) (lf 1008905279020531764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 93461307097096) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 882806692369694746) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195211)) (node (node (lf 5704491029) (lf 1026920778115612726) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719541) (lf 118759604551688) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 909828291610361904) (lf 794719) (lf 794719)) (lf 136351656099851)) (node (node (lf 4228112411) (lf 1035944469373550664) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7231979437793722482700) (lf 14161584323) (lf 14161584323)) (lf 16711999717) (lf 1035953265466703883)) (node (node (lf 15503646887) (lf 134701180551176) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 999903577189629972) (lf 14698520779) (lf 14698520779)) (lf 17249018041) (lf 1117018062383251484)))) (node (node (node (node (lf 1335429) (lf 1116998272247398444) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 1103489670912180246) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 972859988789952534) (lf 130306155323533) (lf 130306155323533)) (lf 3318163)) (node (node (lf 647215) (lf 8486511179185817124916) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 936831191234035720) (lf 3557187603) (lf 3557187603)) (node (lf 134154915848402) (lf 111063023042592) (lf 134154915848402) (lf 134154915848402)) (lf 954848892238331932)) (node (node (lf 5972959253) (lf 8486484160886587736122) (lf 5972959253) (lf 5972959253)) (node (lf 102816351084699) (lf 693631310173995020) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490649) (lf 999906881764573252) (lf 141302345490649) (lf 141302345490649)) (lf 1008911876090232843)) (node (node (lf 2885984291) (lf 8412724216084984234060) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 936831191234035732) (lf 125907840311429) (lf 125907840311429)) (lf 15906676941) (lf 8486313007608072929308))) (node (node (node (lf 1409392645) (lf 8265123224305089069100) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1103512762401538096) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 972878684648833046) (lf 7449731143) (lf 7449731143)) (lf 3293467)) (node (node (lf 7600842271574581133446) (lf 7822284278442500816950) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557064724) (lf 12348293128) (lf 3557064724) (lf 3557064724)) (node (lf 729173) (lf 972878685588357156) (lf 729173) (lf 729173)) (lf 94567060275244)) (node (node (lf 120409073901723) (lf 136352327336000) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 6051207673089068548108) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 7969876249829001691198) (lf 15504007331) (lf 15504007331)) (lf 16643588107)) (node (node (lf 55528894275619) (lf 1026937270790029396) (lf 55528894275619) (lf 55528894275619)) (node (lf 6912860231) (lf 96760244731924) (lf 6912860231) (lf 6912860231)) (lf 7584202800) (lf 8043645193033766928412))) (node (node (node (lf 1138699) (lf 1116992775226048564) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 76967156219912) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 101165404782618) (lf 62127843418185) (lf 62127843418185)) (lf 3244331)) (node (node (lf 1204243) (lf 8412670160794827784246) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 891803990382395400) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033282596890) (lf 7969885243834116915238) (lf 50033282596890) (lf 50033282596890)) (lf 981883680853491723)) (node (node (lf 17594132365324) (lf 1026926275673751616) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389105) (lf 909804095509102604) (lf 106115691389105) (lf 106115691389105)) (lf 60480052543558) (lf 1026940568519524363)) (node (node (lf 99517413499013) (lf 1117018066946654304) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 101166881308692) (lf 48933703852041) (lf 48933703852041)) (lf 1108019663920054450) (lf 1117009266290098204))) (node (node (node (lf 95118293082253) (lf 136351522029620) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446929) (lf 108856348934152) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 972878684917268506) (lf 696403) (lf 696403)) (lf 3318163)) (node (node (lf 1237015) (lf 136351656575030) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 891817184522125320) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 7231979457584931782704) (lf 123710025195727) (lf 123710025195727)) (lf 918836583665713163)) (node (node (lf 10671579287) (lf 1026940568519524424) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 7969876222341210996748) (lf 14161633475) (lf 14161633475)) (lf 16644882660) (lf 136354743804004)) (node (node (lf 12416589991) (lf 134702925594632) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 972886377069330452) (lf 1679437) (lf 1679437)) (lf 2105581) (lf 810742495758942252)))) (node (node (node (node (lf 1597575) (lf 1026915279751938092) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 1103490771363348516) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 7969732112650693017622) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3195149)) (node (node (lf 1302673) (lf 1026919678603984948) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 84664543035400) (lf 12148170915) (lf 12148170915)) (node (lf 6376071191) (lf 909831583300042784) (lf 6376071191) (lf 6376071191)) (lf 1035913683047514123)) (node (node (lf 1269787) (lf 8486511182484352008250) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 765688905285664780) (lf 102816283967642) (lf 102816283967642)) (node (lf 140752589668568) (lf 972886383511928902) (lf 140752589668568) (lf 140752589668568)) (lf 136352327270411)) (node (node (lf 3422904355) (lf 1117018065604477004) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878448541828) (lf 738675003700232212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584211047) (lf 7084369465202851627036))) (node (node (node (lf 11074117765) (lf 1117012565898772524) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 134704134553680) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 7969849206241004863510) (lf 14966989007) (lf 14966989007)) (lf 3244321)) (node (node (lf 3288473613) (lf 864791191529979958) (lf 3288473613) (lf 3288473613)) (node (lf 134152768102564) (lf 114354578259976) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332287332425) (lf 7969876235535350530084) (lf 53332287332425) (lf 53332287332425)) (lf 1008900880973791243)) (node (node (lf 8043618172539944263818) (lf 8412670166292385923136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 7969669056758351577100) (lf 105015911309487) (lf 105015911309487)) (node (lf 55531981545509) (lf 7674755366246876266558) (lf 55531981545509) (lf 55531981545509)) (lf 1035940071326973963)) (node (node (lf 10773348923200854310916) (lf 136353669840980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 108856349032468) (lf 126457193447558) (lf 126457193447558)) (lf 811059) (lf 864776897878818844))) (node (node (node (lf 614411) (lf 864790089333997620) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 738667307118723080) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 7453232287984164061210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211569)) (node (node (lf 10403111059) (lf 8265123229802647207990) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 909820588183601160) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 972878685991010346) (lf 120410684874907) (lf 120410684874907)) (lf 136351522578484)) (node (node (lf 10537353356) (lf 136352327663680) (lf 10537353356) (lf 10537353356)) (node (lf 140750441922744) (lf 7010555458514021908492) (lf 140750441922744) (lf 140750441922744)) (lf 16577847527) (lf 119856096477274)) (node (node (lf 8412526040113556504708) (lf 1035953266137808996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 108863999754260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007221) (lf 981870488190664732))) (node (node (node (lf 112710479093893) (lf 8043735278220454035508) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 122052099080200) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 7969849208440028119066) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 819742003734659206) (lf 8486367067296275890234) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 891820483057057800) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 7969885249331675054128) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 981886982677020730)) (node (node (lf 14966579351) (lf 1035951066443415624) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 8781650055176219508748) (lf 42336097181763) (lf 42336097181763)) (lf 16040878283) (lf 16643915783)) (node (node (lf 1450149) (lf 134704133701640) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 972891874627551252) (lf 44535388872717) (lf 44535388872717)) (lf 901214) (lf 1116991675177533484)))) (node (node (node (node (lf 1335443) (lf 8043699245025388494892) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1103489671985922086) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 7453250300183650320406) (lf 5436465227) (lf 5436465227)) (lf 3162383)) (node (node (lf 1433739) (lf 136351522357300) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 855768595756695560) (lf 12282388627) (lf 12282388627)) (node (lf 6375923735) (lf 936857579513495584) (lf 6375923735) (lf 6375923735)) (lf 136349911932956)) (node (node (lf 85232590957989897410068490) (lf 1117018064396517434) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 882782497342128140) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 972891881070067792) (lf 6913040483) (lf 6913040483)) (lf 123154362794056)) (node (node (lf 11476983971) (lf 8412697198885266473044) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 101165404733460) (lf 1630279) (lf 1630279)) (lf 7449927759) (lf 8412535038512355262492))) (node (node (node (lf 1105927) (lf 1035922479812231212) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1103496271069052996) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7674737329858134196246) (lf 16040714443) (lf 16040714443)) (lf 3227941)) (node (node (lf 5435957257) (lf 100063074910262) (lf 5435957257) (lf 5435957257)) (node (lf 34088551858198) (lf 765702099425329160) (lf 34088551858198) (lf 34088551858198)) (node (lf 15034163412) (lf 882806693175001126) (lf 15034163412) (lf 15034163412)) (lf 136350984929291)) (node (node (lf 18143888236565) (lf 8265123235300205346880) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 7010456379322219577356) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778552356) (lf 7674737355146901635140) (lf 6778552356) (lf 6778552356)) (lf 981901273039798283)) (node (node (lf 125905692565667) (lf 1117015867520712794) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 101166075904020) (lf 48933166964805) (lf 48933166964805)) (lf 2007267) (lf 1008892084880998428))) (node (node (node (lf 1663115) (lf 1116998272784269364) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 84664140333064) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8191120065332397817882) (lf 123709085556881) (lf 123709085556881)) (lf 3162439)) (node (node (lf 14161240211) (lf 1117012566569861174) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 107764488110088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 7969876238833885413418) (lf 120410617757850) (lf 120410617757850)) (lf 100064618414134)) (node (node (lf 2214846487) (lf 112157702848584) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 909828289194442764) (lf 5033730115) (lf 5033730115)) (lf 15503777959) (lf 1035951066443415563)) (node (node (lf 10847144912193109417990) (lf 134699569741832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 122058139484180) (lf 120410416455883) (lf 120410416455883)) (lf 136356019617974) (lf 1008892085954936860))) (node (node (node (lf 7526974222789667537028) (lf 954862084565925940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 747680004065902600) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 101166210138144) (lf 981901281160872082) (lf 981901281160872082)) (lf 774704900767711243)) (node (node (lf 819742003734659206) (lf 1026922976333332538) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 936857579513495560) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 891817192172601406) (lf 53332690018385) (lf 53332690018385)) (lf 102262098051083)) (node (node (lf 4362346525) (lf 125351842578504) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 747680004065902612) (lf 55530505183301) (lf 55530505183301)) (lf 130857723248842) (lf 8412490002516081475612)) (node (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 43985633050636) (lf 6272586621870053474326) (lf 43985633050636) (lf 43985633050636)) (lf 17249018081) (lf 819749697698054188))))))
set_option maxRecDepth 524288 in
private def p22718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c1dc461b8bae35f22cec3691aed13a60248d56840f099c6f14091812203ee64b8af1021a2f8a06ac58f0be5024606a80910c36091407d8c571686316462a8051043e064427440fb840e03ec2cc43738a4e0dca07dc245008e06442ce80fa840f014c1228cbb15a232045a982ff017a0504013821f040d0246048861b98c232f4668805302ce0bfc12781910412194c337862f19122f4c309c05301a604fc08d40918122166656b8c85021a2f2a1ddc53100490ed602380fa874b1034232435d8c0a17ca048c0d50c5a024407bcaa318aa04345d24091808e03dc122805503220bfc104864d0cf2188432786750c8a184c30581670086034c1dd813f156a02f401480911ba2001c026841d0a960d741d283b5193903de122805503220bfc104864d0cf2195c310864f0cea19140b38043008e29c45dc80bd068e02446e88671083a152c2cc8bf50b520264054861b01ed18b65688c81021a2f1207ec04701f9186e067800d05fe0154122805904120eec326813d0cf201f432b8e0889d3081432686790cae13a22cec0cf077616740a0813f164513a612284e88b3b2d3c0a18bb889d303041a38270877701540b382ff0c5a046a1bbcdcb0c99081e6fa820684e7180c6b240d581aa2bc461a8107192d07762a2839681ab0eec06a80590086093c1bb82bb1802308c5468c1f00a6059c05e82ff03220824327864d0ca619d433c866f0c8a188431a86570c5e0774048854b083a13a42628273188a302c1a3867104e2167410d821d188e30542d48037013202a403e84f7027a375a139c0bd04e513a6029811f01a62e321bbc377154630040838c5481ab03542748b35197a32ec5688c5716a6091402a82ff017a009c10f82070ca619bc30d80650282320259ac2bb166a3002274c0d51b8e03541bb83bb95a230640838c808743012c1dd4377849e010c029837705fe0644104864f0cea19146db4377983e385c56b427389d2024206accc919e231cc66d8af1186a2da4021824300a6064405e816501aa009c10f82051b92193c32686530a9619d433c866f0c16184c31086570c36001c026809104e601a41bb83a1089634ac6988d6d1a6d371e62b8c6116863164021824f00a2087c6e3462d8c5a082270cc5e90985385e0838c849c2b026c27c46518b1a08e2316c6510c592cd6029824f0576308c5468c1f166a02f417f8191004e087c104864d0ca619e433786570c3609c4032817f1815196e337865a8cd31974334464980a202dc111803100c91836003860d0c91384e010800d073109d604885ab04e9384611180b71b69383e02181dc8f4f032c21b80ae8c2b185403447958f2a0c843d34e0d84f602ba705c0c702b1197e32f86109c13086c13846638cc60242703c2491b6d199e33c86668c3f0104048861f0cee184402680011b71381627085fa9c0710dc27d4e0180820f141d846278c4e02426d8c61f012109d66d882749b7336e40ee4671868e09d2331c66303bd196633886589bd709646f54dc3800e02446e186089bff011c0bb80f88ccb197433246158c2a02426fec4731bf7138c2654df984b20cfa101c055040537de18f83488ca319c43284df580ca37ce329866f0c351836337860c9b5f36bc0c446258c4a02426f8c28b055537be14583069b8f06446e38db69bdb139c2fd4deb82e20d0a6f4c1fb06b1379e14883270605379614583029bc710e40574de1808e05d416280f69bbf0a2c1544ddd840a02446e1864c9bb719d43224dd98cea184a6ebc4fd0311375605583428c2f19e430b4db39b6609ca6e4c055008606446e88dc7840a190c3f1c6790c99198e6e486448c83010c6e846158c3e19dc30a460f8f021e3c0d887e28c0f190432486070c1e18443318dc68c47188c0484dc79b8e0132330c6750cc1374e0ba8047058a03f26e8c19103b9373e057801901f1373603282710c2e372e33c86569b9319d43114dc780060ec26dfcdbf0c81371633b86408c5719e4315465f8cee197a6e1c6790c4136be0488daf0c6504de02d81369b830d0c12c835a9b7f19dc3084dbd863217e26ddc60f0c9136e632480910c1e18926dbc19103b536d61388db3812236c632a8daf8cee187a6d6c1f706b536ae04b8da981320d0a19ec447082504ee02d813a86770cf4054833a9b4f02ac19f41a38342068c2e74da588a614126d1c28306b536860c085069b3f01c420d4d978bae365a6cec2690691366e23784849b330eac2504d9785260aca6cac179067e02b427c4d938bb6174430082ef0bd5364623984ca9b1f06141a54d8d81ea0afa6c5c07102a9362625980f50945361e12f82189b0b163c1c5841288d7162c1f3841288c3118404d846a9b070c8415e4d81895a35fe23784828337066c0cc83169ae30da46b8455d84e6190433b86548767012c1d94555876a15542ae85ce9afb0a541584d7b8142029c0124d79833606742e74d77809610ec1d94d75888a02ba6b9c25b0b5135c602f843b07d9144628885f29adf180c2f94d6b80be0d946b54d6d886a13d60258363076913ce27a80ab09e535ae200843307d935a621a83b29acf067c10c4d658b2617ca6b1c07702b1358606f81529abf037c09a4d5d88ee11e40124d5b84da16ca6acc29106360c026abc19f04ba07a26aac4e308e613226a9c94d096224ba6a8c26d0449353e22784531321) (q (ReplayFast.packedGroup 6 0x3945878b9d043e2e6a59cc6c100b201745cc86c100b201740fa8650965b2ce415d8b7917fa05145964b9984fa08d22a9c5530b9d2ce602c805b18962e640a28b389917111c2d64c6580b2017402d8b3b189a05145cd4c518522399a5d9cc8b18c92d2e02c805b167f2cfc72e8bb302862d2a59fcb3f18a139a62eb85f29ccf04641814e6588d2105a731c05900b60552730c019013a03fa72fc47109092cfe5d08145167d397609f81411639322e5ad81411915396e01c80809cb306940d385ce9caf13e404b84668853015c214865c9cab093c0b686229ca702dc0608a549ca306340da4e4f880e17ca726c4db1ad5392e68683cb1a3d39265ed83cb17a9391e22183b89c8b10d42324e4383320862720c597130938fe23884ca9c7b09b41a44e3b879e0f2c61e4e3980ba097c0574e2d8b1616021bbc52d0bba173a138c2810b2601cc11c4203848209c41bb82029b9b05bc06b80fe86d310ec1b44d7780c60ffa6a5c31903fe0c423d3c233018e02023b9c32d05360c423b8c3270bf51d9e1ad87a70a351d7e23784ab09091d4e28f853a8e8709f41ad46b98c0217ca34bc76700a21ae434b8053029605343a181810ebd1d0e35c86970ee612ec07387428d731d9c35c875300a6015c3b884cd0ebd1dc63b986b90ea6014c02b84bb1aee1d0a393c05300ae1332389c25f06811bf623a848c8d731dc43b985d100a6015439385f30c021ae4389815702560c1437e4737897638aa393c05700a2162c39b83fb089e1c9a35cc7730bfe1d7c6e686b900f6352a6e6c7730c02388c3894d4b80ae01446c3873686d30da41d04d43870236025b9c5d116e317fc2f94b6f80a201541cec1b104510e4e1c9801107391d9e3b387271b9a1d0c716875f096e01445b78e310ee2114c5b9840108c12dbe3b387271b9a1d0c716875f096e015c5b88737089a11846a547678e4e37343a1877316de0e043b34b6f8e4e37343a18e2d0ebe12dc02b80511a862dbc3b884531a8a38de20284609c6b10241ce4b7180ae01445b8840d1a96114c3b84e3381920202718c039081238be1b283948ecf15b43b34e2d8ee617fc2e885f30e4e37343a1805700a2162c39b837d07f937366e6848e9c5711d42474e298b6e14e2713c295062d389623a8490860b0c7c1824e2380a201546e54e2183a20ad270fc2950569387603d81589c370e2c2484e1783960ada708c28906420afa704c38b0a91381e10983169c0314942bf4df587ce13626f9c12b09b5133627284cc9b9b014c02b846d08ea37326ecc25f067d375e29485270049374623a84d89b9b133c3a94dcb84da089a6e4c0eb0299371e10985809b7f17542f94db984260c426dbc05700a2361a6d8c27d06a9361e22883fa9afb014c0288185029535de23884ce9aeb00e403f465f8762197c0264d6d8a5615fa6afc4d30c412ee62c48bb89aaf04cc09b80df09b118363068e0e8123355c6af80909ad305d407c43bb8a660eea2b1c43709f115862b085630b9d359e26284fa9abf07ec5ec810d191d355e04881fb15c50db61b6836b0b9d34de6df8e0e9a6310d41d046598cb20caa1a8c3510be534ae0238175015d33462c585849993147c29e4cbd867e32ee1a08c9d85360c5a198c331015d1e9e12c81790f4d31860bc8c6081f7063c10280fb036d32262d48c858a561612103c175008e081a640c445181531ce22083a098c3099c6ba4c4788820ee25dcc5250b0902465dc8091188e2b8a62cc36318af11041d94c47821a2f62316c2210c59311621a8c1e986b0a2c1804c238132025c19f4c1f86c60eca60ac023072d3006148830281232ee40488c15180130662f484c0982b04340838dd3171930065dc8c010121302e13385a8980329c40808dd315192ee655a80911772040c6058dd3191d2fd60ba80fc97a735e40eb4bc59bb2013227ac44309e92e962c6823696a7162c2f94b4f803e036415981d696870c641a54b35819210340404ad18a8a18fe1b183988c5b00c40c780651be608122ccc26706810b8e14482a881f718fc32740f7889e0fe2048c62d01220ae417185990c5a024407d819104860ae432986430fc6082417f80f685c733c46308cd104960bfc0c882090c9e376c0ed42db85b6171c171467980a2373233bc0511c21185602886148ceb010c6dc46638086198a2aac04b0aa9181e02286068ce30914338467388423802337c2491b910136020804c8237014c08d41db8086076a034c05100d1081602a8204823b014c08e411f80a6047a1d8c04507610196028806487b3015c1ec41df8086077a1ebc05707ad0f6e02b83da80cf0144033406b80a201aa336c45107f1082602a820887bb015c1ee40078cea001a31fc6750c7d18a633a86288cbb19dc6d846578cba19b231ec66f0ce5182633c86088c1719e431e40078c16001a304c609000d0cae17f816704960caa329c0431c0d184e0ae86128c9b01746c34645809635a21f6c05f07d9021602c80848103016404042b58bae0ad20f4c04903d1086602e82188c5f01746b3448f8baa123a07fc04701fd01fe02c807e80fb016403e408380b2020a07cc04701f115262e9854889271754249448d8baa1232248c5d509210ace2eb82b2856f175c15b42b18bae0ac22f5c5d10bd5188602d8d5e826b016c09a413380b604ca09cc05b02710ede02583b68773) (ReplayFast.packedGroup 6 0x2cdc60b8c1b1d82125460dc04b008e3af45804c178096011c60b8c1b079e125c61f4c1b8096011c7488c40982f011c1e383c5093e312259bceb10326029c04a8047007e3afc6158eb707820f1c60d8ec3184a30f405e81f9182e1194607802b07de10340b183a9166d3b0e0c9849f1d6d306e0248047093e306a75bcebf0096011c75b8c410226302275bcebf0096042c7484c2b9d7e012c0c98c2b1d6e345a615c04b0326011c1e38c2a9d7f064c02580471d7e2c04760c49f15213afe0c9804b008e125475ec49715153aee24f8a5c9d7307e40188a629d63064c025804703f63ac402580471d6e345c615c49718553ade02383c7093e30ba75ac1b1055d3ace07983a88c8309243204c9b814e025464d4a65812a029c5324eb195c22a1424c8ae68753090c0c682230c2a01a41d486191bb6383a74fc017001217542e983989937102c2324c99825639da5fdcc91078a32325f5cc99078a326a532c5f30b16119206ac5d301a9064e0c98a0d809629bc24ec0471716041c5db41938326127474183c5008e299224ec19307820f1c1e28047093a2834532ce8517752836023850d1722041c5de449d941a2fec5fc8beb0a26127420585f2893b029c04a8464832b1514531419394ee064c32f8e9f098629d20c9c04914ca011c52e8a6b014e298424c8a750a1a29cc536842101860eac24e81931d620654028805700a6293c5388a5f09aa3442758c04914ca090c0fd8a68832701240c98a64832b057c33a4193832a064c2dd4eaf8cce190a629c4b10a09283600b80090baa174c1cc8a0c969b0f046854b419682314c0a18b4c9683051409f8b409d5b16e42504eab8096011c6048103176d3aa61f3857e9d4f135427b477988a6197c3bc4ea5831a39f2751c36107ad2a5e238848294a7294c52a8143152d294e0a2813f14a53a860d8853e9d37150c1cb4b0b9a0e2b8232fcb0b0bd23a52000c0050002197a5f4c3191bd929b60258a6d078a0f2c5f44a6d809629bc1de8a6c9d2b011c74a4e87863217ea683c3c50796341a6a4c3c51a3132962c885f296173a7c6528e870146012c58583c51a913a460838ca09d0f3a7c0238e9b05f20bc474386df01ea303a652ce91014e025402384691d3e2c24624810719493a7e25984b50e3d3a762cb85f68147029c05184f89d37029c05180471d363a7408584f918613a7605380a309f2348a74dc0a7014613e45744e9995ce04245424e91814e028c27c8e909d2b2e1474a8a6b008e3a5e0808a849d2b011c5578b859d2a041c0868b849d2b2ec40818c049d272a3c0808a729d2317a405380951d193a3e0838c949d1b11a46904e8b864217ea744c12b02a53a1e38f81870e0d3a16083810d171d3a0e053809508d139f612186748c0f181c7074e7785360c4a730c18d1c5309447074dcf8022005c00e80231aba123269bcd7b0741346e22183a09a231024327c36507d90936069814302390816018824d031e0884003864f0409134e269813a823f131c08f437186e2173a674c0db01fd33060ff83d30b0d32fe17683568f9332fc07280e90f9132fe3c680e710f532160238dce823304642654c298bb60bc42f54b6786fe14e2596c3e708311c1628f85388e0338a415546f985320ad237bc4e509911bce2c9807b04711bb6190834a810b00e404246e980be017464246db86aa1aa613485ae8d1f344457583c11a350e6e5648cbf0782330211ac23507351a2e02c805d0b22074411d423580b2017413e81c30469128e0e182b687370e6c25187048d0f34dc02644a387362ce425186a90e021be405080930dda11a4229805900ba2d8466a821f044233a40fb8cac89471b6c730805f00b6398c343868b09761bcc23780e701ea128c5bc8b8d09c2131c26e86f68d172ce4300868e87371ba473e868b07351a3e5b385ea8d172ce43018e631cc22cb402f801d001601745dc8b670d2a17ac25d868f0d160e6407a838118512cb673b8b2c96cf028404f805f00ba170c2ec8e6a965b398404f809d06862cb23a4c29106011cf60738bfc8737398c3748b390d821a8c1cd805f00ba2ee42c585850a5615ba1cdc05f00b2017402d873d00c62ee41cd8e830eb50e6e3b7873d013e027402c801d00162e643a4839b06860e0c1938b669d07046459e4e7f889e16b273ece7f09c239f4740c05f00b6137273fc6e91672028404f809d068613e41938d049cfb13ac273874c9cf70d846e14e7981ea30c273bc09f003615ac0f44e7588a21412739c469082939c625985068dd31ba43008b39013e02741a18356968f017c02e8bb900b20074005858b168d39be1c185389cdb16542c34e6b8b52161a733c5950bf139765d88b9f02822c6a59cc2f916712d2e07482aa968f0e6420c4b2d968e2d2c17f8b2c99570a246254c6585120aaa625c0e505552eb60d88dde965b016402d8b2d16952d5e110821d16ad2d465a8821f19552d1e02e8c65168e05040a18bac968f319402c805d162e04fc5a34b9980be016c5cc46cd9896039c07286cc98971a0c074868e97fb11bc257848496731c1459c8e630d4604643ad86e900be016c26e84df09c211b423a84a30e912e6e07582aa894703d425784a29673016402d8b3902aa1a8a5ccc47509bd2ce659c8b9900b2017402d82f30dae03945878b9704422e6a5ccc05900ba016c0fa82f30dae))) (q (ReplayFast.packedGroup 6 0x3ade08b8dee9d670c7c1804eb1803e04ea755c4eb0ee13a9e22385189d3f05bc06b81349d23045c1894b8984fa2e22741c51f012939267248a6a9cfb215c19088449caf00ec1cc4e55830a141a729c4710ded394627285fa9c97392c5734dfb88e237ea714c28104791ae62e886b89c330c7c48f4e17863e37b2700c27d047936160758c64871f0e3c6afc1d30a91346e3f680eb136d326e2cb85f88e3f00cc38f4c3b83560aba60cc0eb055d305e0e385488d8f00cc3634c0f8bc2173a5c4c1c704791226075848896df0c7c6f24b5786320d625a8c485159f16e41554acd896e21ba102c0510409077601d81dc8cf302dc33c4ab596ae2d42542c37f0e0929b60218e54880f10dc72b41698b1a101a034c03100d1047e0b4811e94cb00ac7284671818219c2289c1730a2529560178a6c941f0bcc70b46bd8b123802269c17309a51aee0b98d5e8c5f097431746b38d6616243b586bd0b1a1aec0d88a0e94a700dc0eb4a0f80a2015411486ba93c71534000473582561372397c12b0e47136c2e683168e3b014c02a8dee8d97111413080ae8d6717bc35e86b30b12014402b83fd1b6e1cd41fd8447089e1c8c28d86cb0e3a1d1a391c05700a21acc1fd84471b6e1cd42f7872f0a351b2e1c1805700a21b2c391472f8d66015c02884bb0d961cba39ac05100aa16342c486b7073a1d7238ec4bb0e460e0c38e46b38b121acc2c587348d672dbc2c6858b0d65278614d82dc8ef303a45fe46c984d20d6a35ec6c90d791d8e25d85ea8d93015c02886c90da21b2e22783fa8d7b162c36546b5852a0c4a303c0c90105000600086068d630e0c6bb44d381be134a34fc47509b519f618b83428cf7156468d460d81be135c09d4513887a3a9a24ec58b0a620f942bf446382ea0d02203c213046d064e305864282d700e403e40a7895e12cc4d54095851216ea01fc54d1c5100ce019803f093a064c0238095078e02960868c0e812b011c54883c3077e2a3c5448c9b1d06025424a8a92812b011c4f185108067011c01f849d0066029453d80a7012a11a41e28047181902960c9810d007e011c0198e951d062a3c3bc8762806700fc24e8193014a00cc1e0816b0a26011c2f98c9b021a301a0b5c0471d3e283a019c0a5008e00fc74a849d13c600cc61240b9898e2a32019c50d008e2a4c0b58a7b009229fc64d89e100650296023803f1d2a127400b80090172101c2f481fb150602942a183970822164c0fc8a5114fa088c35e40a5808e00fc2038a8f1d2a127405c8e9f0bd207ec541804914fe07e453e818d0be603142108047009229fc2878a9302d602942a5867d1cf90296023804914fe029c05285a90cf62a52203c49d007e011c1e28e8518190e961b083d88173011c56683c1078a30ea01fc193020600fc5c481931d2a12740808e19159e1434532403f807e04040c9403f9712064c24e8e9501723a7c0538095009200fc0818aab156e326c1d281fb14aa2ab40178e53184a118c1f7869e8173064c0808b891d2a386405c849d17123a540c983c51d3e005c0048407072e150c7554407878a101c01a8c16880f0f1452a8409156a0d842f4844701a2101c6c284c0880f015c0248aab03f62ab41218049155600fc2b7854b03f2183455440b9893a0f1422381931d2a018401780b9080e2ad41f986b10b16105a358c049155600fc00b8009072e15145548eb31509101e0c9849d1d2a00bc20383ef01720f140fd81f9155a0124555803f1d662aa234fceb3182d101e203869f093a3a541e28009002e0e5c030854503f62aa411e8aad04461ad422686b0880f005c00484071d351a7e5c4849d1d2a306425d8017014e0f1475883ed1d2212741e2819300c2111c28c84d514a6054434f4eb1878a3a7c2038eab8be63a46287849f15751d8e2f487628c1b06343064c1783f22aa2532ca6515752e265c4810303252e265c4849909392e260c9810115710e96053809507492cde136834c95a70e042568d40893b2b4c755849c95a7064c086849c8ef313f4280877894db051405a8066941b1724248449d8326012c0238a8b02022aca0c9c0a7032602542348a0d093a29b2567c04b07532ac455b83bd1565064e24e819300960ea45328ab2950b07ec5564a65808e127c53d43a9893a064c1d4804b15c2011c54243a9893a012c1d48a6e93c3029c04a840f08c90ea60c984e1141a12744f085ef0a3229940b180a7012a119420783a893c3064c59b8a0d093a27842f98513093e2b360238a89077a2a3a536ca6d14e50ea624f8033814e0254023803f151229441de8033016a2a3c23281f903f60fbc53e83a91505299624e8a0d166e012c0248acf159a0ef45698513009227a4532449d9712012c24e4069844601a25c4c193141a0f0424f804717112dfe15c8662941b2dfc0c98a0d014e02540238c17078a119424f8b8e982f3a44506467b8486153433d867482d7011c0b1816b14f52dfe60b8193141a3ac424f83ef008e2e3c2068b0d16f6058c5bf81fb17052dfe0238a5d0166009c0248b7f007e0ea40fc8b7c9d6328341e28e918326011c75d4c41831a076a61fc5970a9d30f62cb8c2b864217e260bcc1719363a7c59b8e83184b144c2f94c1b94d62f5c1e28bda982f064c0238c171836127c6164c1b8326305c02383c5150b127c5424c1780962f5a59bc193008e) (q (ReplayFast.packedGroup 6 0x40d601d81d6a0670a5c15950318b161ae261ac1ff18691f7e19a83528f631f7c3d846db8b2e1b6c64d502f87d613623efc7df0fc215ac3ee85970d5240ba36dc3190db540be3f0856b05f218043ee83550632326c3ef502d85ce365a815c0c5084636d2814c03b17793d160238f4501ae0092813cfe70c99034e069815d0239069e10c81a70afd409608681071705408e29285808577330c15d8d02a0430a4415f431d863a0d2280fc52b1b8d407608b8de49d1f30c47478ae88e3f0f4c2bf465f8e3e3af4273865ea037172c2e182e0a0332b242a68ae0857b0a4418d82bca02f371c1098f0e9b8f16346e350158c0614621c7c593071d38262c78e0880d302dc0344b2d8b162cb278ecf1d0699404e1408279015d40462608a38a01f0a64159500d8516312a242c0e7090938a60378e2882a300e40a8500b80b2017c20c4cbd80b6017c26f401380b6017404e809f197a004a74bce971279402618f8850a00f04340808a82a00b078c0d45003813a13e2800c179067d3f461c88fd09fff3f740124ffd853e04ea7fdc025024e3d1274bc4ad125d2e165c28aaf1d2e29aa7fcc38908ee12427fbc05b00ba0c5a758ceb104312ef602f8bbc9feb13dc2898ff382f20c4a181c31f06053fc62b184dc982f04a460b4fef89f213727f6c25504b616027f5c25504313d7e04b8f5e9fd305bc07c4fe7852a0aca5dec365004902960528bbd14ea3f960838b90814b2ae40528a90957304040818ab89fc70dbc1f64d6985c235a416e47238a4a1c8a7f0c4eb09ce26fa7cac0971f290486090815299f30c7c1a54ca7994e34f41a38cf897f72fec5574fdf824a136a7eec12702a53f6e6178ae7020e324a7e1c5dd1f9a173a45ccfc31171228618f88a09fb3139c48d4fd786c60a5a7eac2e11fa7036c2e74297852e0a640124fd187123f227e6c29d1f992cd601c8b349f9f207441e84b710591c8e39185809f9b0a7c01248b991f60c9c45c48f389ce23ca7e5c31f0bf53f2637c82b5052e00927e3c12502a53f166ae848e99d701ec20b499d9a0633ac1a38c9291e713ac4ce48af91e60c9c4574fc386420c7c4554fc18bb60a7c16e47238a4a16342c2843f038e1c8a7dfc31f19353ef622785b29f7701bc0aa4c1788fa136a391c2370ad235ca051c5250b1a084c2c080a3182e04ac391831504ce05e465e4c17982e1634109807b038e08ea051c5250b1a084c2c0858500be174c7db80a3182e174c7db82130a4a16342c28581087e3ed403d823b0a8a11a420d4c17842614942c685850b0210fc60b83ec86630cbc19840a39f6a04ac3918315014631827dcc12306293ede2c68d6e9f6b01bc14082388807100c2f94fb3895e12d44b54fb181ea20027d7c1b10ffd3eb609584de9f57137c27d4fa98bfe30a27d3c30b02a53e9604c809706813e8e42081b111393e861b183b6997f180c1968cbe9f3f09641a04f9d9f0a0ac27c8c3831f213e6e42181b1113d3e66438837f10c53e5e1d5851f187d3e5604d84fa9f270c8471e4f91870225827c7c45f08ba02ba7c6c4e508e63a4676483191d213e2e1c284909f1306c47b7c2a90b6e3dbc2484f879f060c4a7c2c1bb039200927c1c3191d913e0608b8f7f88e613ac2654f7d8642235a7bdc11702a52fa65f483569ef312ac76d4f778a020d327bac0e916a13dce18c8e3c9ee303a41574f6f86ea14f27b6c4cb0b720aa27b5c56b10313da627185049ecf06c47b2c2a90b6e14ea7b1c0e918c93d1e7a384de9ec3036c1da4f5f8156119a19ec3d306793d7608b8e3e9e77114479d4f5b88a211344b44d8988e6138c6c44f59850e3b7a389c3170e260c4a7abc5970b5d3d562f7835a9ea7113c6ad4f51830e0d321c3c3870a913d3e4378893096e2202732c05900be024c0508e648027016c0098f449e9b3d041884f4b81f20b6a7a4c529037a15227a3c43d09f13d16189831500ba3d027a1c05b00ba0c527a0c2a10546009279fc419019211a2629c4e718a53cf62298c529e77113440d4e919d22132a79cc56713753cde77f82a89e6b165c2d64f3389d617da798c51d0a753cbe136822a9e5b16542d74f1184da3c42795c4511e5312ac78f4f27863239da2d8c26d0b613c9613685ae9e4711442d94f2183621d4a6d0c4e71b413c7e27385049e3b088c1574f1b89ca3a7278cc5971df93b2e2398eca9e2f13ac74e4f15836220ca297c5dd0a5e173a789c38d08353c460c2834c9e1f172c1884f0d86ea1242785c29b066e0c42784c4751e0f00ec2484f0586420d22781c5d10536176c2e74f0186820c42775c1e71dd53bfe1438310997704d465d83149dfb139c2fb4ef98bb60bbc16e422b869a3be41154efb8632367277cc145055d3bde26b85ce9deb238c777883c9de706c460c4ef183620aa2664c1b119913bbe0d882e286e30dbc1b84eed85360cb41894eeb8bba2782774c06307f91b7e01986de9dcf00dc03f4ee585123b7a771c3831dc303ac5674edf83560aa2567cacf090d3b7625589ce9db711bc76cc38309053b5e2738506982f0d9460b4cbb826a32ea76ac29b06720c42769c3171da30c440b881349d9f01e411c4ecd8bb215926ccc4e708e63662765c4eb09913b2627585fa9d8f06042854ec583021eca761c0ab06813b061c684909d7f0bb416d4ebd80661cb2383c0330e0d3aee12f8171067d) (ReplayFast.packedGroup 6 0xfbc1f98a8d087a193c26284d5049a29e2003c48b002e02d4004806102b200bc27e8345020201ac02886030baa1464622800715262a2c5c28163008a10b40c486350c6618ac30b865d00ce01941f780b914f203c40708a8101da2a1c1298245152a2cec21c904481db05c41868d5681c3092c10f8a87069e2cea05cca93022e034c72680b8800f180c28c8c450916005c05a8009005e13f41a2806b00a217547f48e4d000e05740c486350c6618ac30b80d30c26019c03280ed0236011432e80e115c6131c574411b9606131c57e40ed87aa2c1c2168afc81c3086c17e823f0402038456d84c715ad038610c801f1cb20b2c1da4007816a3fa400b806b005e01840ac800900a2180c1a284fd0baa12045538aa1153a2a8c0b1804506c2062431b86350c6618a430b842900ca086c070800701da062c0d682a7153240d42a385f281c33fa406780e1076a378477682e7153e0ca43c340f1886617cc7d885751506087c54040ef8c0612ec6c98517179a043c548406b821a005e05a80090c060d1427e80170a32146c25d8c5903ba01ac01380f1031218d430b80670c06146462c802701e202d41a284fd031218d430b806520862f34077844905da2f6a078c15d02be2e7c7f49041171d03be10d83ef0082180c28c8c59016a01441a284fd031218d4319862b0cba08fc8218fe9179a37fc5cf8eed003e033c08d8219023a08045e584c5026901ae00480170c06146c25d81dd0a3213f403580ef14b901ae5398c5914de108402280b500a20d147f48bcd1bfe2e7c776801f001a0084067815d031218d4319862b0c2e197408d80f100d601941f78031032a0e5a078c23f0436080453340ef8012005c301851b0976077428c84fd068a02d40af81890c6a18ac0778a7318b203c45c2824107de0fcc538843d0c9e131426a811d173d090631a86171d72019a0eec06102b21f0a09ac43d0c9d005e03081590012180c00b813503ba0b3c0ae816304823fa45d542cf8c0602d4004806102b2005c09a8027068a13f40c48bc50c6d0776083850d16f2044c5c84135826a14345bc8a750213042452e41358a2e29dc2458c4514de127c52e8fe914be1a7c7268b7d0f79005e03081590012180c27e85d5002e3fa45ce848b0a1a0b3c1208135209a297209ac2cf016a0d140c48633008a3fa405a8051074e04d432e8351093e07745f3435183ba2e1a167cfe9188a29bc0838b8a802f311403081590012180c2ea8017059e29bc5c085170d3e2fc425d8d6b06a22fb25c0c50d02262fba167c345016a002427e85d5002e05740c486350cce0b3c5c0850d16f22e0a5c0c69f14ee35ac2168a710cef0d8426383dc859f19dc00485d5002e01840ac86031702145c34f84bb1ad6041c1678b9306a22e325c0c3c70a1a2de47f246778012175400b8b810cee14345c183c71fc92e0e53a849914b92e0600485d5002e2de433b4b7d898e29c25bcc50d02ee123c23c80f88cef01141a280b5001213f40ae81890c6601840ac80510c06145c34f84bb1ad619dc5f38bf3084e077432e4677808a0d1405a815d031218cc028842d0cba35ac0ee8be306a3131c3ec41dd849e37a41a981f11785005e62280b500a2180c1a284fd14be2e8c02083c7175214345d58163085a0624319865d002e0b3c5d0904906ad005e24f8b788013180c09e8141028a002400b8c45209e07745ce8ba9078e2e8a0eed04f00120d440a081450c061754245850d03ba0b3c0838b78859f011c0ba8bf501f20b1416982cf05ae0ccc00c800d00423f547c78541072d07760a28fe903ba09060b1815f172507767f48c45027a051409a8107172610b45c541359fd202d4083817100820d1409a84d9080210cc1b2904503ba2e0c5be86770482091c5c0857b172904d609a85f3001a00842058e9aa09f0024622813d028205143018a6f14be3fa452e8b9d0a1a413624f8a76a097131409a50478a8a40d21a8c60306a20d5a5cec517167f1aec2474351827a002430185d5208e145c2458c45167e2e5c1a89045015610cc26c8ba702692e5e3018358967f05040a28061068a2eac52f8b3f1746058c2168041209207ec5ce867703f22e5a824c24503f62e72823c6030baa002421b8359208b17cc2058fb181961192534c6031b7d005e2ea80171add298e04b80ab08c9005e0048145028204f430180170976364c28b848f179a0d9c35d864517462de424c8ba8802f0024205896100c6163440e40098c06175428d84bb1ade00242c6881d00c6162c4b040098baa180c6b7851918b205140a0813d00c22e7c0b980170b22164c00440178c06146c28c8c59097605040a28b9f1fd2005c8218a5d03f20bb40fd8a631f62088c5345043820e3a14820c3c5171500260048133207f003481f4ba7804200342c58e9a973f2e8c5d383c514bd005e5c28fe9173d00260b9805b0c0616442c98009072e005c0109040801305cc02d860300120034820c13509de404c066833106b1299e10c8a66a04b05cc0994bcd82ee03f259dd025200e29a213ac05500a62cea101c24704e9063e0c7821d04052f2e5e683f3179540fe01083969b6b040458d424180aa090410e8db4a07b152c0c68e0e8fbb16345b947b58fba061c3da47bf8f7e13943de503b8bfe146a7f4c0d71fd1408e2c49022a07317bc11b503787ce137a22cc41f08b1)))) (q (q (ReplayFast.packedGroup 6 0x59c0ae8b1500a6036c06c808f000227f411f854b0ac22c841408b1714e615ec5948b23085a131c0024281811e064417f8641048f190c104c7e3041108fe2d481ee817f005400c8001016202fc0578439164907be00a801900022cac0f780b1017e02bc5928437153507be59581ef153608fc0108c7316422f340ae8b150a9a035c5878053011e059c5bf423f885e10ac53b41ef800207bc2ee80fc83df036c06c89fd0a56173a0b7c425085e2c943228b2082bb0b24089411f82ba2c42089c00101f9023e11f81131656007c047811f0ab607a208fc08f03de2c6412282c28227091c047cb1504922c5c1278b1d02de0c340898251165600040478b2914ea11f427d408f962a092458b8251165615ec591824f163a05bc1868b0f05fa023c0678021098e047c318866907ba0d8433d8b2082df2c541218b190002006411f8113049e2c7400a80af04922c5c00f864d05023762089cb1504922c5c1218b19049e2c741288b2b047e00044fe811306860cfc14f8b11069e15e47ea82d71b6a2c32089c251165610fc591844316420d842228b2904922c5c1278b1d011e033c17e830d161e131c08f86310cd20f72061c25b1bc5000652780c302262c940008b2101560f2c54740c382262c94061841f164600042ce8b208187293c58880c300a62c3c0b78aa68187044c59280bf0186299c58a815b0c3e093c32a40bf817e293a061c54b00022c8405583b88003299c58a865d161a05d458e824f02262c9458880c3149e0f1421080010a9a2cac05580a914e119765418b108227293c0898655954a2c72089caa3161a2c4405d816f161e014c0bb8b2914ce2c5412784470086056c0558a9f02262c6c2f48a99164210b432e865503f62c642d68670954b05d45524aa7820e2c32552cb0d1547041c5884aa1817a293a161c2c31639044e593811316212a7e5888107161a05d458e8177153717d45944a99983e0ecc2608a9586d61242541c107149d091e1238a8283df07bc58d4a8f983e2c7a543c35f07b12a0e0f88b1895032c640fd8b1a94f303647e94a7796460da45904a7582f229ce2bd8faa83d72c6c0f58b1294e3152c2d44a6f86da191233ac0bf00990b261648b1a85870b0c58d40058086189c33a8669000a0f7201fc005007d299e0f98b1a94bf2c440ae8dcd161d155e01f8b208aa7155c2a948f591ea2bec1e28d4491eb0ef41e08b089167140464148a780ca397210ecbc1179208745e848a59c322542110c22111660c9c47a422186420c7c45240d381a60c8418f88a68217324c557810b18090446085811102262dea10fc21f04420874599421f965e087c6094a5d927a1ee4075885e90e703a4439466b8072174c2ea8e3488b30fc422c866b0cce0f6222cc3f108b10a3601c828c8f970c5c0b883108f1f1f2c074878e94b706ac0b44a598a563b3247bc4f711ee02ba099c0dd0265228619088a094af003c0118398947f163c51f4a5582fe052251fc38b201528be2c88b8893c7016402e865091ef028404e805f00b63fba32bc58d0dd108d632b82348f7b32242c14787884e39ea3a4c05d00b63272035cb4100d518fe31f874914ae087452d4749843e088456047358142027c02f805d1cd51a7605090028cb7017402d82ed062a2ce232bc05d00b6389a31fca59157e088c56a463986d234c420b4637804600841524635871628347044633804211ec26f902509b118ae1168259062e05c405743df87be13bc26c41318a4a008410982a31b8e2ee418b843f02620fb2314c05d00be2ee230ec5910722357a309c21302d208ec063807e8a5314a40df8e08851f070c11b40e3851e038c15545b9887e302a2a3c0bf017a28aa26ac5b7055112960958eec88b71014064843308c9115e1098772889307c41aa4429879a0f3c51f43d584a2090c517437b831a0d461218e0e865707e44f64329881a0e4a173c40d1ae90b960758874859f17b40bc85168597175c2e885d51e9e174c7e781b11dba26c2146c5d30baa18fa129c7cf01d21e4a126c0e91139080e0628202849717741724241864e17e2100c58d03bf14ac2c041dd85f236c20dbcfe905c906b616e82e102ea3f5407c4195841e0c5a0c5c00f182906261c5848c828b0f9c39a4135888a10f46b6411d82e63fca08dc28d055503be193874880cf3bdc18b406581de019403340f18446001400186430c2e182c03481b70a420dec29c40ef828a019a070c24f03bd034e47b83271169033621789e2817310d41dc40b5857e16e4252406b96422edc0a08ba280cf2d2409f8b3c80cb050c627402f9d32044c0838c2e802f00741cb40099cb20862003c603002e043c003851b0a2e2de40524007802e02d4004806102b200bc27e8345020201ac07780510baa001c2868c5901723fa45e68dff1dda007c066815d031218d431c86330c56185c32d80d300ce019426283ef043604d40708ae507e62b8a070c2b900a20b1416480f1160a2bcc1ea80e081e301441f98afd15e21084070c32b01c21a7432e40e1847e093c10c8ac6819b2a8454e8aa5008a108416282c9153e2a6c0b0824f1b5d02e605a80610c060d1427e8a8f15162e1421080b902c205745438a79069e016c066900701c22a341f98a550c3a195c22b845b006616ac6308a9481c3393c21e84d50c9d02e601780b5031218d4315861700ce) (q (ReplayFast.packedGroup 6 0x172c14d81790b32371a187c5cf061e002257ec5cd091d2be62bf858504c20022441c4eb0fa108161af8204884b139c27588828407109410144d189a210f47f14141992a2d8c0a08c7095ef357424848f987060ffa24fc32711f1125e57b849f092e34ca57bcd35093234f2579cc27068e308223ec47d08f60092578c1eb087e371a54fc525153d2b6e4918a7112ad01ae1d5806a95af163429982110b01194610986508d970174365430b82e20c2c0994ad592ba261c1c0899295a3025c0558468958f326c4204ac18a620fac2c34abf81420fa426e84df18c217242c34ab98c060d52553c0cb08d12a96259897a800734946578d1f1a2e000c66142e985d2365a551c5cd08ee11e47c282b495433cd4223851509c23a72269c4d3091d125624a8497186505ae20b816b08252a7e0e3820895370844299900495330f9c0614a95831217247044a8f89623662543c2f10f39005e005801695070dd40024a81887e0fb253bc5a71ad91e5e01d8ad08f2b1e5c3ca4a75837207140124797863e0c9c3cb425384a6039c072888094e70a2c5a54a7182fe33e209fc13f19f118ce0c28cf8894311cc27584a087c70f8c3194a67884e3a8a527c5bf149d25b6301851680270074009427580a209d2173c0c905cd23d621e8ff48ce70a7c7ea4665801a2d3a082c1051571004e00580128a5f0a74297464b86c62a521b6c4e712d90b662ce8c45082d0b4601083b505a20b641b640b180720d942048396800715347308dc50c22192c00180b115cd192e2a68e610c9619943398ae6836b06d447a83c707860efc57c41b5836a299c1e683c915fd299e69f83cf15ed06d60da8d4094bf2c2c68a4a4f8b86172c22142b18c020ac219ec505067a13222cdc26b0b3616ba305c31b0c1527f622986408fc7164c1878ecf1e811f362f48c908f1f0c9c6f6478785de096a3b3c4bb091d1a1e674848e8cfb180c3b3825a8cf70b7c74f83128cef0bb412d466f83ce3afa324c31f1d91185e2e98ca4890b11bc242460b81ea4082304c5931b7d0af615e866f1ab1095e28f854e836b095c6a340f1831a010c111803100a2190c07886170c16182432480e3036919d62c2857f04c216a2338c6031cd119a625984af096a258a313c0551bb9087e313821f1661198e31b836c822b03d408a41a9842e06a2330c1870cbb139c73846558b2e15420f4c1fd04c607a2158c2f50562171c2f546538a3e39ba283c13f0a0d00162c480048c8b1474733858089f7073c2e49036868713ec09583428c8312c47b4418f8a4a073c2c78005165a00dc117818e8c7b012c7eb463188562a1a313c061043e30441118c1c8c3f0db41d945bd90c20e0c43145a38f1e039c072887c8aef10cc1f6456180ae1e1a2abc2130262028c76945558b1a1ae2224cdd703a2082208ac0e502290bae1758d9688870db41db442f8b0a08ec21f8d10883b13c47ef43dd8b163aa2139c5bd04e50f6e011821904c212721ecc533039d0ec62c6821304750d860bf834a869f164c11e42d785ae039c074879085af1f34072887e85930b243e380e510ed0b2607380e90f150b0e421883d08a2208a14cc7ed01ca227a140c5ef06a9099627389bc84bb0a6c7fe425b8c060d5a12bc8f507962c02123c52b0a4a15ba085c60108923be2017c02f021508fe14c8e20841316442a441ef80561a1a0f5c58d042616120e7c3e719a106460e782b4831f01f4064846a82df032403e41678b2633aa0aec25b0509047e01c8bbc822716a421f858481b70f84061c58b1ad900b601683cb0ce902fe232827308d102c61e28674800b14942a44001949e2c440028001020e03e4586408f86c619ea01fc58d0479005606580c2800b001432e8b0c800b001400a8b2b04ca2c5401f8261162e194c15c8112807f001400a8b2b04ca2c5406b8b0f04ce2c741308b1705fe06440478246802b001400a8b1904aa095c58b8b15007e190c058854b0c8102c601f8643000a005458c8257162a095458b81910aae00140568021074100fe06b8b0f000a005458c8259163a095458b82ff04ae2c540c8808f0411005600a8b1501ae2c3c0028263163a097458b82ff007e0d1c588403f9542063c0f54015804205bc550801501ae2c3c029808f000a02b4010800107662c842a68663057203f200ac0d7023e2c3a002c0db01b200844fe803f000a15545904005817e2cac00c8015000200fc05780b1000a2c740ae8b1501ae2c3c047854d085e059a05fc03f0b5227f400080d701b2036c0028b1d017e2c8c2a5856103de2c8205fc5770af602fc2e741ef80320054000803f015e02c40028b1d02ba2c5406b8b0f011e109c0b3c11f00a6198c15c8bf4817f0b5c33e403f807e293c05e8a80807f001458e803f16360b1452f403f883a057458a804301ae2c3c029808f0c4a188c3138dbb0cc219a405f8b2b02ce10ec2198b21164a153401f8673149d059e06b8b0f00a6023c20e815d162a010c3138669017e2c8c595841d00a6023c02186270cd2188c33086250c7a1af40b384c71652110421b8b21164a15341b085a30762113c1ec4167883a008400683dd07b60d7c1f78397163d02fe20e8443088a10fc5908b290cee2c8a002c15d162a010c06b8b0f00a6023c0b381ef017e001420e8443088a10fc3138b2116522c8c3348676800b07bc05f80d7161e) (ReplayFast.packedGroup 6 0xb143968a5f0726119421a8c9313021f0c4b5881d0d622582162d02d1a820bcc1a98fe70589350617981f7056d34fe2ce862a9a7b391c2c34d3583ee3472089c1130b0134c66928d73022614c46bd4d258b02160c02f83ba9a3b0bd46854d11814e392a162cc9f15a236a423442938526177416e82930bba0b120f4c1e906a9342e300835a994b10dc28b4b4d89d6271252fc6031b4518ae52f8ca5169a2b921c2c3850c55341e0ea848e99d70634078835099d3139c68c4c9399263432242c7c3090a25aa657c44d133509962758264994b341c1de8ade993f02b46ea4c9d9a923482649cae70782345a641c4531d8d31461c084830b6a14e25cfc3911c4904fe5b7813f1be11a2e1ba83fe870f06ac31a41d183a2164c15a868b0b960e1a345c1d10d160ad45cf85cb071d064634581d1032238847fc8391052d18ae31582b2954707fc077498f876a2e124a4c453131d1be607380e90f11112603780ae84132a8c24841c183960702090c3b5024203f20c8c6f9089208242e581908f671ecc0bf8ec512912e061db836b091918ae2e68c50841f3a0410741c19702398c0e041dd8c02077222cc4771f1510be217858082170bbc085441f883e11622b0c0450ac1184e02c862a84a3163430940cd84a203325c7cf431e891c8e2c6872288931a2c22447db9e862e3a3d9c7b3030e1f6a640d00f07692e067318b8098e71f2c78041938326383a638c43908c9129e2fa84a698c3072415b4c519d820a5a589c26d1bed075617985cd08f211dc58941c1808e12440ea81c0989f0bcc5db4c45876a11e4247459997ea0d5a0b8c1710b3113760918215015d04760978c4509ba173408e4c45825e137a5c5c2b703922e2a11cc239046d07060e08b4898733e5428c4c3381360a12617c03702b1308623c81bd839a06f40124a598b22296211ccee704712e4e1c88b92983b2b9c5ee810d192530560068080834f069c2c142c5858a0b82609cb490b9d304604b8e14980b175423a85ce980317545a48b9497e703944414bf1866e0ce405742c585260b141594bed891e2d241c6849297cf13e40b984de96830a6c5a08312979311d45e44be382f202ba4b8cec912e12f461968356823311cc2758118979713bc1f484d8979317547848bd292c70cb41768eea92b3347c4b18958978b05fc3764bc1864e39425decbcd185d0db6275836c9547398c55148f980f605520f7c1ef1182241447c897311e30c9c2fd84e111e2300247cceab120923c608b869e89f709f40fe430185e6128a0f7c1ef12d626044c288c1120a379c077811703fe0c043e182410b2a165c4c1852b09f6161c1008f9112c20f4c774881c86033dec6f341ef83de2304482832711e107be0f7896b13022304482897305220c9c23885fb0b76139428e85f9060225ec2ca81ff0c0616042c588f8976f398c33ec67d12d923c63e188c1120a31444b948ad8b4a169c05741ef91420cec7d984c103dd228645088f1115907be681856f03f607cc0fc854b19e6332c57a8cb50486063405e81ee91e3228419388f096672ccc6b64bab9dde20625c6c0e5055d2d76777881c822b0604259811487ef09dc13f80ae87eb00e43d343f382462e321f8c3f507ee0fcc1f88b5c87ef34241fb8b5e87eb2d8468e83f51a152ea601c8158974737c44374b2d9fd2054a207c171165a14642078154974305c40a94b9185062e4257bc0c7010500ce0198af68d9700cc365447d806611f2551c033154529d60198a74957f00cc55f467d806619f23f1c0330fc52e7e0198fc8889300cc224411f8066047a5cec0332051005601980148c5700cc3154b9580663f0a5c9c0331bad23de01988f6972300cc7064b8f80663d325c6c03320252e2e0199032971300cc7fd4b8780663ffa198c03306612e0e0198fc4852f00cc14b4b8180663f425bfc0331f1d2df60198fcc96f700cc7a04b4f806638e25a5c03318c102be01980ae804b00cc0124b498066357247cc9611632120c25481590a36018422388f896833fa416f4a97930a258458c8a9712f52cf64c2892f167338f440e4b338b3a1592598cf2110ad2cbe6ab84dc965b298c28c4a9788a2351219eca9706ea0cf2595cf7b1bc908ee2c9807b0475258e7ad8962965303242324b278ba215ba592c2131e1e07aa591c39109212c867f68b1f818e0a1258ecb1d061a40da58ec58b07ce073c2c1852b190103b66fa81450b9203b258dc44509f103b61f381cf01da137258cc96b1f22260258bc03308fa40bc0124b158b9e0eee01983ba962700cc7ce4b1180de1942587c58d0be5083e019872f1be6083c23e4b0d870a123253cca7901f100ce75e803305f23a5257ec3191c092abe3d3815894b3074411e472d8b1619c2395c60306b51c965578ae90a022b92390c4e71a451c1e2c685808d8f2bf415a46af8782327a32fc4c507d9011e15a85cd092100ce01980470e4a15ac39640478e0e011c0198ebd0e420bdc363875303621abc3ee865e8e0f15b475e44978b2a3c921a7c49718710aee03d834e80970aec61740498922173415940479d7a1c1c0258047009200cc16d83190ada15ac39087250ea606ac6ce81fc8dbf147c1c0853880971b7c38380330e5630ac02580490b2a165c52c8724961717642f54b0987ba17246fa4b07892e30da582c217062d2bfe1098e07062a))) (q (ReplayFast.packedGroup 6 0x172c7688e06958f07ac57883ec956b17547db43f384262c9418a9017087e0fca52cc58d0426371c3e588ad0225181e04286070106389452c4aad973211d45ca41b7853606dc1894a97994a146a07bce7f01ee1c7e2ca871e8353078c0d44a91815a369a099c4750266301252fcc1502b129663018c38929305dc34f47958b121cb62e98d6e8e2718745c146c787a61af2099c1330a5919d61f383dd03d619d422280ab165d10be109842e81a722841d580d28d5f094401c83b082d70f9c1ee86750af210e40b5466593660eac4b4463f87a618f62ca86bc89eb12cc6d0441d9316018c41643db8a562cca1d4c3e1015d0d9e2308d1e85ef12ac4c842e98fc212ac3e7400985d20022179cb7f082d0b9e2278948858b0eac12b42b7936a0eac4b542b595222c62158c1e303ca193a14bc5c90a620e5c24842919d0a3a4a11fc5810b0614c41f641d196762ebc55681031805072e0ec81c38a3e15420e0c4450ce9064e2cb8f2481e33df449f402b87522fac1e586ae801300240e58017056e0bdc16281fb052e0cec015895711de22e4491829119f205fc3f681c101e2210c0c9819183fe3aca078cd5903fe2ad47188bb88057005c15b82f7052e22e40048569058a072c0f981fb056200ac0e0819101e100ae15888b9067614942c481c303a20ad452c823f057638c403a83950d7a19d41b380ab088a03fc26c813b09823ecc0158ccb031a32d215ace3d158d074615888b901e2296471886bd0af207446ba40f19c7a21040788784856322e464d8954852f00240e58e1e81e330f4078428f9b9a1c4c0ba8312843f018c1134209883a02ba004c2b705ee00242b741c386d213d42bf41938b1a0a3a023ca4f1a79002602382b705ee005c0fc81f31c3e0ad42e385cd0bae2a5c0044047802e0adc17b821f0386387c0f7833b008e086c104854b054e07ec0f982bb11722a445768cb3198e33bc532818d0486064a10fc52b008e082415b82f7002e07e40f982b50b8e087c14b85a5086a159214bc2b51cc60a5c1ed8e3302b10a5e01e80771651087e70f8a5f098206d42ac859d01860cec45c8a9105e634b41e78aec81a3087c081863e808f005c15b81f91c3e0bdc14b80d103e6011c54b848b1c3e175c00485c70569002629585650a5615642ce8c1f1666161c0568008852f0adc17b84c101a1059603c802481e320040bf8b3681a30adc0f981f903f6005c17b86c701e100ae57a8ccb19e632d45f28c371a7231dc69980bd0056090c06881650ac103c60788e1f11721e52078ce1f056a172c2e385cd03de22e419d854b0bae162c5a380f1047a01e414b82b1093a156439642b185ce18f433240f18b162be40f788b9067603c459e82b081e3332c6798cb50486063470780f116d6101405882f2967b12e446a8bc5127900262c680088ae314cc2b8472d97162cf43964b8b9a522bb41e38d2e8ccb3ecc3324b3d879a0efc5774795872607bc19d8a9109823ecc69747358e6a1242035c795114201ac0694571877615c402e8d2496173a0423e84da955f311c05c851894bf297c59e461b815a3b0a2bcc099013616a22b8c3bb0af215c404f861a952f22e47334a9195222a5c4d848af8bfe145a451c8af063e0c844514a9786fa0e044cb4a9186fe0e044c541d59a9e075220dc58b08351cd62e487351691297e4978321118119c62ff85ea8ccb34ec57a83c51a65128e0568c32856f128c15b42f385e62bd21edc295052e0f6c33842b7856e072c5c286650769283e054809705091cb657a83c11a6519c62e5855b052d193e10c8112887710ec2c3448589e6121230dc5311a4a35ec2d4455b87ca3342296cf4709b5103e2c58112870b0f945dc42f580b2017c04980a11ce50bce69d83cb1a5d0ac625c87ce846b193c33a4049897220b200bc017046a0ac417a82f3009212fc395825b205a3f9c6f58152860305e420740499cc60e1402442f3802e0ac430082f51cd231845578d1c856308d400b85d705e6130c731872b098201240ac8c611ade0e143d34235846a34d41584293989238ec5484235846a0bcc18082f30ade0a4c640802e8603151415b4235846a0b160e58004846b0bcc2b782c50bde0a4c11a8b8b0a5a0c041f2841286030b1429682f30926180c0538d11060114b62b782f3002e0a4c11a8b8b0c06118456885ef07ca127420c807111590b1616285d716a50b1600b8c4f05890c062308a96858b11842b782f3052636b42b782f3046a2e2c29680230c3607bc0da859d0ab2157c0fe827d1fd6161a0eac98512c211444bd401785e6005a0e4ce611c1e090c67d4017802e0ada0ddc55b03f9005e0e481d51a82005c0e58b0b046a341a00bc24709861cb4301867114be0adc81683011fce283c00b8ba7037607dc5ce8355193e0b120eac2b71a8207240e58b0b046a075424681f70e56130a6a0cd35056d34f62ce8d3c9927167472386bc8527079c1494b0b8ade07b41494aa5896a2a9251fc48d147e2d22358c601161512167f08d22858b0cc43268f550b09072617982b7039607246a08d1d0add072617981c9056d0a062c68e00839315ac7d9856905e607240dd81c3058a0a0424242c58a560e4c1cc83650b16334453b8fe704310a0616281c3037615ac2608d4105e606d42ce852b0ab235b42c3902705010b160e185690ad63ecc26082f3088e) (q (ReplayFast.packedGroup 6 0x11c09b813b90e22e1209bc4f308c204dc315813986da2ba45ef810d192904de1ba903f010a04e4453813717f61efc64a41378f661c143da40e18bca2c32067c1e70ade2c342f282b0819b0bb400a85d3019a0384067856d026e13047d98bb704a62f72067c56d05da130c55280cf090a14946084137802a1e542b682ed09862a9454a80cf83aa0d9a066c0150ada0bb406784c11f662f742b68fb30982079c0f281e305da094c5db80cd094a14942c4864f09f609f40e382ba819f0bb400a80cf14be0054067852d03c607c409b82cd05aa174c0f686350c0e00f42a08391182500f601e8032826f0bb400a8ab9019f15b417684c3154a38ac24240cd89e6033c69140bb95d232546628d271a3202ec06640e18b8a06b2067c42501d223ca00ac0e105da00542ee8beb065a033c30187430c9a079c19a8333026e0a0c21d4015802a15ba09bc2ed0e55038633b80cf802a2a94261856f05da28e42ee80cf066a14ac53c8fda819f0bb40f38cc30bba2fac4b1854b068a0ae4681866f06a603847f4827d1fd6191c637865919ad0246724841e802b02cc4ad82ed0bb62fac08585550c9a0cd41998a59129208245c88bcb05da155409d8caf12b60ccc19a85db17d6042c3268a590ad6011c1048af703ee2e441418531072604dc45381410c56024400a84332036161a048c39b008618ac07c8021019e081c2bb868f012208745ea8bc7000208145df421d85ae165c2d1414185da364c2aa8531095205043dd878901d20872104c2ed0bb62fac2b581fd1eaa075c089800d01f2406a0a0c9650f92397c4b740b38c02364c25f895b14b202cc6df83351b2612fc17685db2062163452984f903f902ce52c895b0aaa042c19a82ed1b2612fc2ed8209026e13cc5f5856b0c9a011c6598bd1050640c45d48461010618ac1b68cc515d233645b18cb102820924059862c97a30bb40fe4a5983e20bb4685495b85da3292220c4410a3122964528ec88fbf172430e8b4885cf0b9c228895a8e5b25d41d589ca8a5b164439644fb838e15a413e8a2f09f62f443ef807503c611f429681290a4a2964012436b988e0da41db836b09b1332e4c1884113ba3d4c4cc45318bb614c209dcbb714be04ec2604cc786ea32f60d58004984314940894b938962113478f433d88e20cf2563c38b0c6a3d240e6c1cd00652a565638a9518420622506cb93141932d62a08a0c8563176c2f585ef0562123a659c5db17d6252481a849094a7176c5f58a5302b13296300835696233fb46984a598b1a0fac0e087e28ec726d407587ea8acb20b407587848a6317fc3b1443b8a5622b4057843b0ac909fe14d8db91c0e0cdc2988a5904fe2c42298c531024e0eec53a80750761259e07287848277180c3a19031027508766c984a91b36364c25d856b0ba2002410e8269194a259c65981b110fe3d5c43e421d9b2612ec08580090bb62fac2b587df195e259c659821d0c9a18bc5604cb39056204c7cb8828995f1744652c60316a5087629a8393035606c47cc821c990303a443749678a7e14ec28f896682170a6c196810a975340fc07c8b848413082409944f997d6054c0f88fe905c2097427c8ba91c4930e61ba8c3895370a7454d415182a212425e8c4f31fc211840ea8aa509863532560cfc11e9508262e4901b1fd214b209dc6030e56368c5608bd104f607c409d8949041131862c58c61182131de25d8d9294bf2ad43018bd1161a297a158c5c905622522560c33506ad13e625287e31f8e13e42228e25015a2b041cb4a5f8c061cac12d8da304f60cd452f813a98c340dc09485709293176c2e881ad8b9217340d648719fd2252463044bd870221c2053c461072612f4053459d853636e20b7c03702dd0b662ce82d90831029e15a80a703aa35120aec57902b9259e29a8ad50706259a0eac1d513aa32bc4c24a9b83722a6a608cdf507ba073c81b8c1102e61b2a61ccc390e0a2102630c4750a59313e2ea8ec1157d31262c58df507ce070261ccea10e0a227261bc4531e692b0610c8ac098670f840d341a9853606a260ace0b0509301610887e2980701e40194201840216142d28fe28733002c00e839920150f7e65e83df015d2fae00f829d03c635a25f2cd3f08252f662c584170afe334403886ca838307042bf43e587ca00925e9c65103ee0ec258dcbab0b922c6a3f1cc170fc50ea629583a8978b162c1f0843908252ee66e08356975f2d2458a441f97aa2f3c5ed8bd917c22ebc2d5841e975f031405e8ae4875322b41d44bab87ce3eb21d4c58b1c5a15fc10a83a896370f9c1ee8145023a2c6a5cccfb506612e265998b88972b096c5c5c1fb172d297e23a82088277054c52f813a96d7084c0b483b10ab6016403c8b7b0fb6186c0634b47850e06ac5944b3d80f20e6259dc21318e52cce10b87da81db0f9c0f58b250b9203b2597c2131b722bc413883308b4f084c80f85a718e52ca66dc8efb02d12c762958b9496332eac45e4b178632394232ac51f0ca9259e1bf8966947f0e2c51f4b0d8baa2d4a2adc5310ab52b1e23b8b0c957f00245e9441f86be107a180c5ef06011f8e7408b1681db2c7407642c981362afa09ec13d0591184e02d87e2818f031c30943f38b1a05a41d88e2900b201d41f9833115e2172c1dd81271c0d08267318bcb0411094610982510d5e00340088e25158e) (ReplayFast.packedGroup 6 0x2444e8763159e0e044c1402b8416073420f8609031e181420f81cd0eea14a43ef81890716164c2ea82350fd6063c4aa8c251306011c0bf802a8417107c0e6818f0416248421d834f16d510ee10589210536073420f80ed1b723e0c4e344258bea142220fc1cd046a082c4908251042616341a7841f0a4a02641b3cfed04710d3e0d581cd0eea2764004889d1ede11dc23c8a74839b08d43f58841039a26d4004889d0ec63bcc4ec822b959e331c60c41cd831e255442081cd04da27720e6c009113a21040c78955046a1fac0e689d91f4608aa0e6c34f13321dd42c7838b1e9207341a7863513310d4e78e814e869f063c4aa83ef19950cbe0ff8efe84f307fc18c8f36849b2bfc39742358416248411a8319031e255419088ed05360c4c08b824d1efe271a126c319041624840c7895519320c844764235841624847648e89138d082e19a818f12aa0c7c5958352831f0d9c490818f065e082c11a818f06ce24841978db90426405c592855b062a10fc6b98612846b16341099017164a10fc2bc8d730471082e4ee832f031e0d3c13c8b9713a60d9c490820b0de6266422883150256271c056809908ce0c442e585cd015200241ac84f70bde139411a849117f209344da434f865e0d9c490818f0b1a36e410985cb02250cbe1b38921031e0cbc1a789d9083f16441098c20869f0d9c490832f031e1634109834f1e62044a1b5c5f90b2a2a8c8114367831e0d9c476836b138e002444e8bc113a62ad47b189b486d70dac4da836711e223b21b5c7790669063e20f89d3031e26645c98982831f107c21289d3031e276400489dd187238944e389fd1305063e212838b13ba107c1b589d3031e271c2728775152a12a46d28982884b0cd44da836b083e274c3b1875e883f002444e836b0fd60394004889d06ce23b4144879513b23e8c156436b866a0dac1b388ed0512054c6e68d8d170a0c645c5439b89ca394c1c2c71f0bed0dae4208009113a0d9c476836b13ba002444e838513320d9c47685890a4a0b8c0d5800506ea03dc4c1438593a60d9c47687750f1e248458d89c71ca2139418c85f70b2a12746b18b8886d73bbc4ec4367a05a1dd406643538516312c3f5434f835609f45d2433580122272199c4011ad6118439b8392865b1ba4456430b8a8a0e4a09dc13b160d0bde21b8be285270ae407a85e903c22c04650810d17dd07867d083b7017200841da8292834307840d08c72852f11440ee41bb898a13ca0d3c0090c520332048c009019a398c31482f713c60b6c33b8e630c52002c00482f700360ccc17681d7034e162c0dd805f00ba161c00586290142024c00e839708ca0a5c36680908377028417681bb0b51069e050805f00ba32240d342f780b2016c176800904fa229c34a86830d0206c43a986a30ad61a62170c5650fed0b6e14d8ff705af002406642d582f22d3a0eec1dd13090b4e292838f0ba603b41098dc703d60e143ed8b7b0b72381c59787cb0b4e188458e41dd83ba0b4c6f6897885a717442ff8b5303ba0b4c25d8e2b12e10b4e2b6897f12be25a4168c46f057712bc76c41dd8ada25fc15d88bf064224b400b886d03ba3bbc40d41dd857622fc19081dc85770c6415d890305e2176c5a042cd8b2214940518213000a10bc0e786ae83bb0c640ee892c85770aec4bc8e17125a18041778be885770b3415d8968859b00243bc886c85770bc429842b79c82260a158c2f11dd50a166a5822484bb21140d887f8849324bc18f89048413084c65d4207a012215a102c2f7131507962e78d7901ba2e720d6c243188106465718ae9098e2a720b3c331062505161f38c8b02cd05062c5867502d5047670385cb03d504462db81910c89043e2c583e71756051408e85c10b9214445ec410583620412084c60301a90416004884e814b02940888109020a043c53d410982220424530413b892a0d3a09cc61f14de1102099cad919c20f0466f40e1988e02e428a40cf97762adc0818c0c8177176c33840478c960eda01ec0bb007a15ac5528c1c807b02ec01e80cf154a1214023836b1a2d033e4a4848f01c102ee261856b019a00f426184bf0176176c5f589490ba2124459682db20360b845d08f030ce6054c6ca8df904ba37445ce81fc8177033401e84c3129212fc05d85db10e20b6c80d82e106163c0c6ca84da817704cc066803d0986252409d85db17d612fc27980cf08b23b040128b7d1f820b847f481751c0e308c19f80ad04ce11a405d4133819a00f426189490276176c25f813910e22f2480d81fd1e06283c099413b949e0ee478180ad01560cfc560413989e6033426185db17d600f44a484bf019e11647608c4f004a07f47e0825902ba0a1406580bb835a0db405d40479c562f7415b8c810756093201ec047007a04dc0f381410ade174409c83b705a22e1209cc13b019f118427981ad027100f60a081ed03c6033c601803c819f079c2b781e3071a2d2406741ad89e6306c0d6842509ce2fca0d6cc9d15d1011e0238141897e03863348c1c808f011c0708137965a2e12070c4750baa079c2b785db0b9a110c06680e1028204da070c1e31692079c2b7838d01c2124a023c04702830a6c5c28fe905a60c4a067c58b091e17946df4047819e011c0f281e30432079c248903f02b2396c08f80390af20a5c2c34047819a07940f1821903ce))))) (q (q (q (ReplayFast.packedGroup 6 0xeac25a81e117dd039e08c80e7096a0772073c0e717b9046616281190b2e1aa2162c1190b2e36f430083548567102c23042738af231c208cc56d0c021ac407382b3023209cc162831b080e20fc2738e871b61101e30086b1056604641398d9301ce0b1418d861318ca22f218dc9cb107625dc6d883191d9226ec6a186fd057d0b161628eb513950b1675a89d70c2602ca139c1cd06ea046415986010bd6170c2e286b10ada09cc16289d7016612c427384531cea19044c98c4913810b16750883f103212c427384531cea19044108c49106509ce4e58ea1107507363008742823318042f585c50ece15b408c86010bd6171c7fb867c82332edc15980e70c0217ac3588d93058a0464472891d064e17ec27081cc823304643d0828908de16ec1578537090d046675a81191dc63d8c46241198b8609cc0a08805023220ca162c9ad0c0217445878eb510510ace00486b1056619bc43e42b380121ac42b6886b1a8622520e6c6010a2d039e30085eb0b8e0acc07386b1039a21ac07386010bd6171c15986b10cde073443e84ad0ada314444a41cd8c0217445a9866f01ce1ac40e680e9130d073633780e70c0217ac2e382b30d62168c5db80e913660afc22884e70966347c2038d2281cf180407385eb0b86171435881cd058a123c15f831b1e32312454789a086373c640ee42c59b26180435885eb0b8a0c6c073856d039a0b14715848d1f4240fc1da84ab075612d468b44ab89e60db473c42c588c20afc33489591e32262454289ae839b18042f585c5091e2edc2b685c705661ac410e81cd058a1f22073c0e909562edc30085eb0b8e0acc2b680e70f121b7c3c644ab81d20c6c30085eb0b8e0acc6c984ed0956139c07a8bbd1a450c6e6c986730cb219d407586010d620c6c33885eb0b8e0acc33b856d0c9d19de16287988ceb19cc33786591b2603943cd46738ce219bc6c98bb70ce6234c78c82be8ce703a432c46718cde19643588d9301d22342337c6010bd6171424746598c0217ac2e2848f1b2618042f585c70566211c6c986010bd6171c15988451a8615b4425464f909603ac3cf43db8bba0f6a326d00d1115192e004889e8c8f37c42a044938a0a12a40ac849300c21a2a322cc071562040c5da462d81d22b3a313ca990c3f165477e461389ce3cf21b3c5250e0e30842bc83668c0f002443e45fd85e215b401e45c98b1a03da17dc00905f517061788009007916e61a48ddf04d206ac61a82368b6f13942fe45a586423c141a5826f0b6d04c63148130835314cc0d442c181b20b02087c10f1635036e2d280da8b532b6c3f641c9831a07222b8c5d5155910be295857086bb0484613430383fe3542088c31f02210b9e173816b82d602ca15bc92f04da20720b5c56d06060d742178629031e0adc2c485250ad23ccc4b9810f02d510be15b82db125e07742d4842f0b722072217c5890c5214940e38131085d0ade2b482b68b730b6c792892e8b53077454f8485903a15a4242435d860615b41ae4485856e3c921aec58905b6174c1ae43038ada0c0c48281dd0ad200ac7df8c9b090a24ba181c1a70c0a077449782490c2e2ce2173c0b30ada2302059c3031252005c43482e71176260408588ff05160aac1818929002e21a405980e912c902ce4c082e711760c0c494801718ee02ca173c2e7060624a400b886909fb0a246c642e785ce260418189290632139c27e897485cf0b9c4ba8303125226042fd831909fb0be412d42e789fa0c0c49489810c0217440ee8b5305ce1476259850486070c0c45d81dd0a3a16a2181c009060516a661e897c860721a42d488ff051604fc1818f7b0f8116a62d4831903ba326c28e897c8b6f0a246158e8b05c6360c21881631d4916a64c0810b125207742ce88171e4a165c158897c8a3b15ac4c041ef812207ba07bcb6706fe147407b44ed912615b443384ed111e22347cb88908b0f350c15f44ed8ad6224a0cbcfcb06060c1427681970c4d15960d88f2e826304c4166454597b617a45fb4541923615b448d856b122a23f448c8f97122d14a607a88aa8a4f312c3ec451594b60aa2082c10510011446786866c883b3a74270851685cb107403182e48a131fdc41682e1159d0b0616083b489f713ac4b944b9934612e44b944f9801221ba27bc5270a9112be25a87c2894b201c18f880e820b0414474449d8012213224ac8ad203d0d0e0bc834283a7135c31041bf838e0b32098c52503d606fc0e9813107d60092242c3190ced119e22f8d9e849b045c793403b80760e5a11dc07b049a08ea0ebc0230022075a18dc7a30b2e1e82169d01915d50afe4d582bf05a624d215fc34508ce26ac18d89a700120afc43c44678ad626aa169c9a90c020b4c17c86da863715b44d242bf935224d47b281ab0362209415f88cd1f7e242414d8b28857f3d940d881ab05123194233890906360d2c08082be88cf209459481690b9609a47968dc688832f9c2794297889a0a5a21dc4c51ad5107e2b58c46819b002406680fc87db31fc564810d17850d3e19382410b2a381458443359d5e299a169c56b134d09360ab81ff1d6d08d60958213049906e60dc87e28457163411e8ba500ea3012105c021207e38941f641cd8df21eec0728862800707ec0f88002831f028c169402b866a00ac11a8763031e1fac11589b4831f08d401589b513b2) (q (ReplayFast.packedGroup 6 0x133c3ac404f80761c0c320803b8b06193c01d8129010e133c370856b0d2e30f43aa403b825201bc2e885db053601dc027808900760dc4099403b80ee01bc0ab830d042a021c01d8057182a0bc46808c8f068e339a0abc05300ae061c04485d100de0a6c2ed8371009e04a403b81338afa11fc78140899fba01ba027c06f00ee085c14d85db0ba2013c0448b8700422eba044c089009e00e401b80050b810226037812909e601dc02b805102ae0c341788b5f16c62d6c2bd85f516c901de037803b02520024178829b062e049c2ed85d100ae014402a8cd316aa0dc447a8cd9026632a40cb8077007215dc00280890eba1adc0d884ec832f01542e8829b0bb6015c6698371009e06a4012413380aa015c669805116aa00dc099808909d61d2a094ce8900dd021e037870f010e1c2c08787091b6e1c52043c7270e1d01be037808705d6065a037c08700de04a4178805300ae01546358cd31d760c7c6804129810e176c037803b00ae01542a0812906320bc4669862f191e0b741a381a51fd6339a0c3c2f118d504a602980570252061c62a412980ae01540948ebb05e2334a094c057030e325a043c06f0076015c02880550676021c09486a70db20c8466d8b690dfe09b46788255163d04a6045808780a61bac6f386dc80df01bc270803b0012065c0438128832f1bac38e86c4810f021c04586ff04da3d42046c4e11f9501be043805500de02346438197030e1baa0cbc08d00aa01bc7e5819705e233620cbc05506761b741938cdc82531aac7e586a6811322cc66a406f811200ec0468197010e01bc2ba85d10be615f45908ebb0bca179c0948ca7192a140c690406f807615ec0468197010e022475d805116da2ddc5ba806f08a611442d58b591fd60954507800f0ad618347588c610e35065e2be857b011210cc01d8ad108c211a404c83dd1d610226044857b011200ec02980510aea15f40468b4518fa38dc63d8b2118c616ac38a8fcb0dfd04ce2028e32811b139c043408980a6015413a8c5f1c6e316c04485d100121962044c08709fe179462e406f8e2a0c7c37f403b82b2014c02a808d007602241b7870e807700ec0378075026601bc03a804f00a60154703858d0426172c14d82a3052a349418a8af10dc613b41338d2b189a31940808bfe8267013c02980551c0e163408e8213054638dc6928c5b062a2d2c626850118bd023601d807b011a04cc0cb87150e72077422681b906320c8418f86e51cee1bfa0dcc07b026601bc03a805300ae015463c8c5b18ea097c1b6820f087a05e447b419780f6014c02a82350252065c0dc8c5b18ea08bc116825f200208aa0dcc05300aa114418286ee832f01ec0cb8451063e1bba0cbc5d100a6015462d82310be6179c63641339c6e3d7c7f8412980a601543758def00121b12046c235010f1c3c029805506dd00ee33a85ef0076021c092812900de01d4217857f0b0a084436587e28117014c02a8304810f086c09980870113014c02a87270e160c1437a4087810e0224045808d00a61c3c3a581970a8104ce01d86750bde01d409380dd885e07aa01dc0dd0a2601d40dc83950cea03741178723035601d403d84ab00761c4437d86490e9d00ee2598d71045e144c2f785d1009e015401d86970bb214ac10081e5006604ca01dc54b090e1cd41b2803a890f121c27387091f961bba255c07b096601bc03a804f0246049c24a811f0d2e00cc3a980530e8237ec3a7448780ae01441fe83830e8a3c5c39f439580de086c04380890116023402780530e1e1d841ca874b032e150409184951e2e1a5a1cac70f00a60154095836f860a150206ec6750bde013c06e832d80de01d403d82350246049c1098169092a12cc2178b1081bb013c33a839500ea03742f080090042013c1b785d1162a18dc178803c81bb013c33a83950162144c2f7807500f6037481c832d0fc635c4243852b0e6a0154099432d80de01ec2558ad7024a0fa41968d7281bb01d42e882110afa00946b080dd181d0e5603a807b0e46001410883650bca2e0c1ca436d80a601546db8715060a1bfa099c669097e04cc1b68ce28ceb1744587464f8012193a337c56d0e21191e2b6876a8b07160c32380170c06174432cc6b30be5193e3598b728c8f193c15386b30c8e35bc2c146478be217543a386470d42160c301805300a2372473486d48c8f160c027805300aa196433780090daa3edc2df86470ce72bc4338c58d04262e62337c6bf0b061e543b6800901221b5477786e68cb3160c5cb826900a2015413e82270d7d190638e864e8b0719042c186590e4e1d6232cc0090e4e1b3c3bc873f0c021acc6df46418b0616ee3a584cf88e6014c02b84ce8b07160c2dd86a10eca1904087873b1b6e1dea320c0090c821b522ddc5bb0c9f002436a45bb80a6014432786bf1b921d1c2dd8e248c9f1d9402b80510ef6361c39d805300aa03b4323cdef0e05190638e87028b770dd402b805100aa0e743b68ee907161cea2c1c0090d661ae20b8c2130b1a2c9408e81710b05168e0568c328abb1b2479145378c8e13b2148c05d00be027c05087bc819f0a4406744b3804612ae2c685330422121a0cac02516f606521f2c05f07c9121e2c08a810b09101e05e82430aba06b21aacce519fe0d1c646431b84a60aaa162ca0b0be507864b387f681cf0be4073411981ea) (ReplayFast.packedGroup 6 0x9c10d84270c2a28440bd817d0cf105ae4f685d10baa02241e6901082970f04044410f946210344ff40c583f628442f685f113da043416240b3946e0f145194089816602240878b728167002406280b302d621aa059c0c502d606b4059892b0e520b5a059c14b016606b406281db02d6240414d81c31ece37b440c83191b71076e70b81c3818a05ac4bb41ad82d6031445e8215125600240b1886a809f0a44051804e818b031410a81dd0b2e06b40048857187a17e442283190b3a081a062c1ef03ba165c0d6821b0ea63cd42fc85f7035e05b40e185af0086093c11880c5007636ec0ed42158112043c35c41ad829602cc12486ad0476087c04a81dd042a165c2d78c9b0b3609bc0d683251b76097a04ac51f012a384424d8e8a849302cc790823b843e00243f7819303b9087e044821f0c020be436d81dc8463165c2fc85ad0bee05b40e185af049e0c3210fc809029602cc0048b30842b147c2cb854f085a3a72087c1dd0012043c2f780890ba22d4a087c231021e215c10a826d0b1a1fba10ac58d04621fbc087885704ba3dcc11887ef10c208ec124829b0112176c2e88311062607fc10a8573022e0c3c236821f0f123264265886484bb043c118885704ba17d4792425d8462043c71e88568493043c11888570b1a1fbc73e8e3c8477163408782310012215c42887ef063e38f40ee423183de043c118823b0b16249211dc1dd0462163411d858b102108ee79282310b2e162c044856b12b908c60ee810f054e1634118823b007609243fc825d1c7a35441548319065e2282124c08905e215ac7b388190ca6022440a8531102508ee2c6810f1ece2022118c4510b1a02242d685971ece3daa099c3211b19043e2f7810f01120be43a1410f8112005c2f782f903ba043c818858910c202cc099855d09d904ce04480e7097604ca087c10f011215ac0a580b31632052c05980892062039c2548f2110221c141c188130976205479d8f1e83df052c059416b8ad602220a5c56d011104ce04480e70952005c4308edb10c5043e04881dd0b1202cc044858d20620bbc2f7810f1ece20442ae8814821f005c04481dd20620bbc2f784ed0aba2182044c4f9021e24bc0ee873101121f0c099858d0076230413f81ee807730f401d4133821e07740a580b3103a0adc0d881328297043c497814b0b2205ac0f7c905049216e20b5c0890f86028c0a5c10f125e12140ee413383ba043c4978ddf1c7a089413c890481130224087813f125d0226482814b016604cc40e8cab11820a6c087892f0e62022454d8b2912d606ac0e28b491edd052e655853505cd04ce655810f125e07742b282e6821f005c437810f0f8604cc0b58cab118104ce00b886f02663d9c40e4133826625ec0a58ab512d5052e087814b120a005c43787c301d6319422b88c08297005c437810f0f8603945d14133821e13d43e1410f821e02cc0a58905002e21bc39882db11822d7410983f30b1a3ed40d581330115043e0a5890503ba07bc4bd801710de069c2c48525118208c44b0810f12e60e6c1c3414b802e21bc0f7814b047607744bd81a7118208c44b08bc1069e25ca11dc4051039052e00b886f03ba07bc4bd873104fa377c0d5823b05022e944b081d500c201d4108814b07fe0dd401982b483df108c3ca81ee8847054c08b812b12e613ec6c84405975a02ca1c3c2e3070e25aa001c1f70005017602e805f19a10ff61508b0487c3063c02843dd89c638fc2838d9a873b0d641ab865b17210e56792859700ed041e5818c43020e328a1b9c4e711050dc62318b8e86df10942d6416398563a2c218832105120d241a582e31b0603040b1830486db24f41b4c3690ad624e2062c0c50846097a1b4c93d06d20db449341ad8b2e147c3a981ad0aa10db67cb893a86d315b449b4367871213da1a3c47706e500ee01d85a4840700ec101431b8076370a186c03b20550c1601d8ea485d700ec53642758076188a12fc03b0c49095601d8db284633b940a5422f83be00aa116c5bd06fe12f2115cf15110d083e2f4862a840315b44e141e58976039a0dcc56b110d06a61b486bc834b17542e884c0802b002400a4197822e36420c3c4c112d9055e145831a8297114400283750cda18fc2d6414789aa14f2099c2130a5612543398fb882631634094c31f0b71022e3a9802a81132e6c5a38c18810f0c645a040778ad200aa037c8750f26018c3fb40578b1e174c612405588220562029c58b07c22f142bf40518262155a027c213031e0d9a01dc5830076015c355804f00a2015400486c5073a19ba01dc05700de00ec00486a4807700ec029805102fe03940a3406f80de013c02880551c460e74323406f8012388c368403b8b0600ec34480570cfe388c34d405780ae01dc03785ba80ef1f74027405780de00ec029805700ee133434840779afa01bc2c1805300ae1334385406f8076160c03b806f09ea1a22037c0771afa01dc01d805700a201bc076868d1b0e1a6a03bc58d009e17442c1807716e21c3a03bc58d009e01dc076813116e61ccc3ae805700a20ff41ba83831c4a0afa03bc58d009e00ec04586850a8217fc73486c300a601446e487370de101be01d858300a6015434283050d11013e2c1871700761a84029805102fe052a01dc03b009e1afc2c1871700a201546e5877a809f013c2c182350076))) (q (ReplayFast.packedGroup 6 0xfda070c04900c6271405b80c901ca3ad441b40bd816e03240728c3a80c702dc06480e51876010402480b7128e05fc06480e5017a18d44c68df11226053c03182cd106d03260048049111502f60248009111602dc004813d009212e45a889a2816f1f64024c0b7009212d405e856b01c21f541d58d1705262a1a024c0bd016e01242b58fa901ca15b40648cab11b63e5c46e40c991b204644e040b7817a02dc25d80c902fe1f1c2b68d430fa50326020856d0ad625144a08f97128502de02480bd097602dc2f48bb08093002405e878b019212ec02440c981923ea405e40c9801221240208859111215ac61e88868183030412a4095812a058a05ec0bd02b603244888041128a18cc3eb40c9808203240ad84f50f5d03260ad80bd02f61ea4064860b0f39032605e815b02f61ea418f804106e613cc0648d0501122a4461184531d1905ee0c2834b0112114c1b7415b801213b402080bd0a8224fc09f87d0821f162456340bd821e02f44de8041127e002401d84ec821f043c05e815b008205ec4a2856b1e32250a05ec10f017a235c0048849008222c446e81851b1e3c4418c87fb1b720d3414382690a2905ee0c286ec82b7043c05e8041128e237c1908d8f137d043e05e87d700121e2c3ce804100761eba05ec0bd021e1f642ed80c9053619ea087c319017a01043d7817b021e38f43be410f804e0ce419b831900821a4c14d8e07041218840068021163a326c3ea40bd804e05ec020829b017a043c4a3870d101605f418c83370672381c1048621001a008458e8c9b1285043e14d810f137e176c0d2802702f6043c05e882f0e9a010414d8319066e0ce470382090c4200340108b1d193626ea087c17b017a0a6c0ad810f0e920f820bec29b06263a7c2ed817c821f20dc29a810e82b706140ad88371062176c1a5831905e20ac44f0883303b219520d2c3131d3e05f617882de817b010400480bd09da3c4442c40bd808205f47b380bd1e22064c79c89b882fb251c78889be82f701044a289bd0fae06141328e7082b706145a1859c821f15b441840c985e21f6205ec56d128102ce0138d64808302cc0208089019202f407384a9021615b4087815b0d2617020adc00901ca320c29b410f8eae1702064c0bd00121e2c062c4f509d902f60488040816f039407487c6816702cc48987d900121932059c0b308ae0102059c8370012222c02080b3034e2712059c1b10ea6377c0158963122502be004888b011f3d9c41b40418082002444588df0512149a034d00d1225013654280888083039c02084bb009a01a43e38cab119501a602080e709761de4026c0090f16012639e8876808313cc30080090082139c024804d1091012602084e709e6180402480e50f3a013607a82f90b3230c2024c4f518ca1e72020c00909da1f4465588d6806314cc00f821705420ff40e78ed0805b0f24044402987860222013c089005200c401385d30ba2175401689f713d201044f8839307de01244f3856f031a152c1a88ceb0c86277c333828d0cd627cc4fa842107490126016832a8083009c01689f7079206944fc402d804e00b4020842900910106013802d0082290c1e38049834a2922020c5d30baa0e4c0138031144200a42f88363051a395c31c8a051432152c675402d878a0f3c1e585d10baa00b42608a40805b17442ea802d09822912016c5d50ba60e4c2f88040805300c401380c50ba617442ea8a2b13d628742a380290c22371404483cb078a289c5148797011e15bc50983d5207900a6062802d009a00a4504402d818a00b451385d30baa17c41e283931452010614682d88063043c02080270abe07cc0598088804f00c401380c50ba6174404481a50ade152c02489eb13f2279c03489f1077e27cc21a85590abe27ec4f4837b19d6190c4ef86670192116c23280b713e901a64f389f9018a27ac2e985d50be20e4c20683ef073208f44ef82cb00d2117422f8619059e376c057837b04c627a2024c5d30ba2009c0d2856f0a9602240248435017a174c2e88027034a15bc2a58049086a307c04481a50ba61744013856f0a9601242ac855f02f60f342df85f102fa056c22d857e82f710d40628a2d149a288c0e48ceb0c86281c33380c908b60a342328a47148202de1f786308093022406285d30baa05ec02480b6808307cc4f640318ba200c42ea84c080630104087854b004e03142e985d5011205ec01889f9016f28b452283c114820e4c2068a07147233ac0f98a228063022401380c50ba6175402489eb13de27cc1228045077e27c41c98401081a0fbc4fa89df084e00c405b82230c2a05844f24049811203142e985d10baa17c41e683c7147a28a41c9840d047a280c111804882f7279c50b83c7143501060138435011201044f380bd94360f3460f8a148083043c2e980890abe156421a854b0baa010405e8465072603240bd817d818a27ac1e68a26817b17c405e82d882f7056c1e689e919d6277a0adca1f19d6280205ec45b0be216fc2bf4041818a043c2ac855f0a9627e45168a3b149a288c02080bd048a398467586431bb6281c33380c908b60a347228a4714820fbc1af842b07ae0bac13a84c51496056c701416b9e6a00aa087c5d3164d009e0fc81ed02d628c44f68041018a289405e85d30baa175c1f682430f2e0c2c72b8a3307de100408781d7146a) (q (ReplayFast.packedGroup 6 0x98e039887504c613b444f845104ea139c249427584c609ae27684f50f25098e13186d704d62e7c30b85250e4608443f1850f0e2509ae2c88a6910aa1e4c538885e84c7227c020826309da2154047814190be3efc03b40c58a46177411740739c3a1e4c0628e1d0dae063c42a8525071e14b4039885f0c920102039c58b07ce05041f18a7700e5099e27684e7113e13b474e802b0a56099c02084751821099e4fe808882b7162c0ad804109ca2b3419e415b8c4e056a132c45110e9098e77e863f1aa9097e18c831f185621542ce884e8443079c1ed4193832600aa0efc1b11e4a165418181de80f735b4015407380f601cc012412982521eb20c2c785030a203a069c08901a6228c569822084bb21d40d8882284b33b9c1284033806201e4204803284ab0c6414d83170692045c3dc8a5d029909361368fbd011109262b48048848b3694044423f896a022211ec613011108ee6288088846b305c020423188ea010202bc08900ae2f92117c29b02f5019e0bd8af103d63f8c0f5821300cd06de0db81d884573894020421f85361dcc78587cb16fe1812019d00b0065083e2c98417167a104a03dc21107b101ce006859307ce11f403d82f300e60f7a104c4d90081081e34f804083df09ac18e40e981ce0224731812104b61cac18081ef04b22dfa024c21f0092082448f822f11d21dc4024820712a203a45a64207840e0824107421f841208ac48f4209843e0824020421f843e1f9c275804912a20b6c47485fb0632364408b86b51956226210fc04912a203a45a68041032f065c0a9421582fe03941a9404980922d342fd8049042a010418c832111d2276c0578f17005508560248041068a2292107c7e701ca0852104c04912a2005c44c820918ca0b6c4744049841e1f9c0bf8207043e083c3f3820918ca23a4024834a8413083c104421f923e083c3f38009027e2262107c23501d2254418f800916562262074c00904760d141188e1d001222643b7821f136203a41078214843f023c4e78997043e276a11dc22b046b3a2448f422b8456273a118c951045e05c42c5889911d2180c7e38f63136211d47448e2502b22f2c1ce8dab1cb508be0488950845708ac70b8950845708ac3c788e884571dbc16b421f88ea38ac2548e7509c237441e98510842b37c448f420f8256084c11a83151f760b24198420981ca1f9a103c009113107be2ff81ef0a3108066878d09098e319a0f7c41f041d06d60da808883db02240088c57041d009e013866283bb009c5374139804e04e20edc027080507660138b1c839f009c58741cd804e110a0e5c02715f102fe01380be8393009c2a94067804e019a0e1c0270a5d06e60138c248347009c0d141b7804e0dda0bec0271af105ee01385ce82e3009c6b7412d804e3c1c55f4121804e01546b7408f804e3eda03dc4f1025a2c2a020c08f0ada010403d8945008201ec4a0808f01e215ac4a140f19f2e0222020c041011e0be4078812117090466315808881e3023c078810b001215ac2b681191382221c48781710456377a0b8c0f1011e0bbc0e64119811e03c4177856d0c02002408c89c311121d0c7908834823303c4047856d05de002478c811918ee1d3401e411981e202240478f190b2e046464d858706321e1a08cc08f01e215b44dc8dbd0f0d03c6047808900f605f44a180f106d215b436f894081e301ec04782f1128a05f44a185311e3224fa03dc0f1001201ec0bd888480f70024078808f111201ec2cb81b880f703c404781b9039603c403d8849011e22241788c9b011e176c0788319063e2784429407b801203c4444807b1f261fc203dc00901e201ec4298889043630f415e407b85720d1403d81190b96371c2ca8c2a8233084c2c6831118e6186c133823e80f701ec15082a305720d1408c83e502e101ee020807b05720d1459d82770ca104660e28b6a81e303c404781c9023204cc0db8567038504ce14481328387070c46e41c99ece03c20e1c19311b506de08c88d881e306dc15380411cc6023c2fe81b70cc20d1446b80f109f906de0db808f0bfe05f441988350112009c2cb8e7f16a6207a0dbc027011e17fc58741ad9cfe02220a7cc53011104660bd8041023220c40a7890d034b0c7c595414f80821d4413f41198232053c136817b137205f44e085970b623ddc2fb417d8ad6023a0bdc56d011d053e100808e8233023c100808f0ada09b410d83450232022404782f10ad627042cb83ab19da391c6724119811e0bc42b58531138205744cf859701d22f82057c1e70bba06da047c089023227144e480af131a1724004888b0232023c4e2413d86fe022208cc9c9015e2634084c089089e15a40b540af939202bc4e285250082163c3ad814f0a92014c0d5813d12260324084860508ce05ec46f82e3023105ee14d8bf1062213741894109815e271408489bf02c715a40adc089186e00aa09ec0af138a163c292814f0a9206ac09e414f815e27141c589a306ea360404440af80823874057413d8012377c44541198012222a070c5950b2e08ba064c02716a502f61be8088816f113c0444069895a0222031c381011101060208088809309340a44041809202dc06480e5017a0384020898d139237c47de891304d205a2020c04900c6010406d856e8083012402080e1017a02dc3ad80c900d205a41098b6b1daa) (ReplayFast.packedGroup 6 0x1240d882e311aa0a6c14280131c7a20b203bc07701f3004c41689b70b2e03e40b88f2506d9040629580e9057e13941c280e91aaa0afa07cc2bf1e3603a2079c5950b2e0f4c03d40e98256054a068ce63014704ac118827f07fa05441318b868107045c6fe812a80b30164224401380260c6407980a2802736e40418295009e0a1c051808f1dbe1634009832d0761028e05182130629028e18c8ec902aa020c047801300ea028c11a8041033e0652051c083011e2bfa041c0830256084c08e81cf062a017c13b86710c09020e06880830426381c18a85cb0632371c4ea85950b6d020e051804901a216341098e0705220c5407085cb052a0a6c18c8673009e16dc04140d181a227542c6821301c23cca068c117162e2c941e984cc812300240274083929a0254471406f825623e201cc6030192024407480d1011e00e40038101088e01bc041880111920abc6bb81ab15060412041c0f900df03a4041806f007200243018b5706150406041901481d3020c30180c900de2e5c18c872b05da03a40a980f39d9204aa074cb97202a36ac64f846481a300e40048793000e03443d68cbf01e503460038df081072bf45ca406f801200e4003826904fa0a0c13d830303f6040407487f7113e0484041879300de089c0ff814d022e03445d9831505fe2152068c0830dae0bdc068412180121b5c0a9825b02e60c645c88ec904bd03a601c827d01d2001c63280071be20abc2b48049020a3ad44b188068203180c0fd8121197e1664181828302021464232843301420c742758e8e824307ec18182830c0614642328a6301420b5c5dc41018072061a07cc00718c903ce63287a481d31e542b780398ada00e2067c0cf17a900e607384a90ad60be4003803917aa03342a280b9019f2f5c0a58a6a819b0b24535403985f2001c2b580e709523e845eb80390a8a02c61678a6a80730794709839305f2102c1cc82d7131d001e01c80070c0602c417c856b00120d5c10e8dbc8163001c01c800904a500e6048803902a6001c6e68b8512da0be426040398072020673182d680cb227c05b88748073054c0b880391b9a029400384c08073180c047815905f2039c6d180e90a1a020472d81ec800f0c0c30180390a32001c5318b8501f2006406640398c0607940588007026e002401c84e1066e0194248837506062ad414c81e1019e034407285f70f8a165405b86c707f1034643a806f016e2d82067c04906263a8405b833080cb1aec2458065019e106c26840cf882a0fc43e240b18a1a0cda01cc007170a016416b8bcc800f180c003851905da00e41608fe91ba63d8407e83b5040e196c24880a9012e02ac531801f0876059c05f840b04321ef201cc603000e146405884910b8a173411881dd09d600e2058c2ed000e07ec0fc830303ca180c19b848b0162171c2ef85690392012430181e5066e122c28c84470012073c59a815903c23e2418640b18c0614640f28337001202c4067854302e1033e301903f03160a940b4835906122cd4068815903c102c60f2848b048e05ea01cc10700722a4c0808aba8073052c0868644800f001c1768bcc800f180c19b850d000e12442e285cd0272033c01c864505920b945594039821a040454482e51515001e62c8603066e1434067800702b2054c01c808f0c0636fc09087a701022e5c04c809b05da0d0a003c1e500120a6416f82d9000e02c408180f315660ac40fc81f3155207ec555830503a102c653d82cf1811001e0f2810d02022a2c158802b0ad2079400482b1020204340038a51053202dc0fc81f3016229f40fd8a7f151a07441bd85ab1e660cd219bc51b0a2e2de4052425d985a04046484147828e0fe412e4147828e21d43fb83319aee1e4a197cfa50c3611a2195c231091d0c763018a63046209fc104850d086e2cfc16b8465073a04ac6d5431390ea3d9c411430f89ce0a4c72a430b809e0c2c037887505de217c3fb8793061e35dc1fd83d306263b2418bc23104110c4e43a80bd11010c3e3018ea6861b013c03788750fee1e4c6bb83fb07a61af409e804886170bbc42f83038b1605c2180c89f0b2a165c015827901850bbe44f82ef02fe1e4a179c4eb1c7d0bbe0278b370fed02261e8808885d70e8c04442e7874e0222172c3bd01110b7e225808885b3115404442cf878a0222165c3c701110b261e58088858b0f3404442bd86f2022215cc45301110ade1df8088856b0f3c04442b187560222149c4b101110a3625b80888083136c020427f89be010213cc3e7008109de1f48040824b0494020412f825e010213ac4d70081098e1f5804084bf13bc020424f89e20102095c12b0081067e23d804081ef067c07b410f8c52043a107c657092906862c585a2831f0e241a3416d8b1a0a420a2cbe50111050610d82e481ef078c0d040ed9fee2cba039c629031d013e44f804f02da01242c6814500e614ac04480f710ea050407683e707c616b442a8447048211ac20b820f109e00e42b84073809e012410d86d30056147c2cb8f350aa23a742fc80730b5d05160b6824f02820512127c58d009e012443a80f7011105b612780410b1a05b42cb802b1ada0f4c765424f8b2a05b67998040828316542cb8a99005501ce127816d04be0c32027c56900e61644027407390aa01cc2968141113d01ce131807310ea227c4408f2b09d9)))) (q (q (ReplayFast.packedGroup 6 0x31e01a80a7800e2ff2047c067006a001c5fe87ce8107019c153815680eb019c153882d05c21d7a033c0831c3a020c01a808f014e00d404780571c3a071c5178075000a019c717863c810700d40418795018e020c01a8589034e29cc02b80ef11a9031e02b80e91216150414682b91fb21412041c0d700e201240d8880714e620b202bc0c701ba015c04140eb9f36377a06ec9b712460024539889e818f031c01a808f13aa03740d381bf11de1e3c49140dd806a26dc4cd80c7011e03e44ea40c7936e266c004889f017a031c491828b01ba01247cd82a881bb26dc4cd8009113e02f40638923006a069c477832706d5031e0748ee10fd901b60048f9a806b00d40368083936e192c68d8bfc80db01b4041880f018e00d43dc836d1dc23bcc60c8375197a0122041c0c7054e00d40368a5d1be2004447d406d8106031c7b8806c81af3d94024408380da00d406382a70356020c06b804903620b845fe40d7806a031c0d58083054e00141ba83950a11020e06380350022163409480c700da03ac5678375000a020a036c06d018e00d43e78011105a159406e406d818e0a9c036890a818f0474004803505dd028e1378183069901b61b680350f9e04fc44040358012031c0518035100e1fdc2528b2a806b00d406380a301ae03ec4858109005602dc05e806900d90426168824881f7013c0d280fa806b03ec06380a3006a21d40d2890681f7031c05180d7101e23ec004885f1bbe06ac2c68153022e37bc0ff823701c21aa2063c0e9018e00d449980d7023a037e47d8ddf0362042402440dd872a0122063c0e901ae00d41368349063e0934483403581ae031c0048e1d006a217c58987f6806b031c06e80df1bbe06ac00283751be200d429a828b1c3a035c07d8b131d2e35fa07dc80f03de03ec75940df818e38742c5804901be06c4416880f0222018c29c40df9bbe031a06ece1d018e035c1b68b131059031e00480d71c3a015c403805711f621540c9858b018d015e2c5805681af192c4db80e914e6248a063c1df0491022e77082e91afd020e031804880f309e435e85250b0a09842a4815b0832390c02b816e80e7262c10281551b3501b6158808880cf07542d64051822e1384103404183220b3c01bcd1918d2131c6894013849e0102008c0370ca20ec40fa8b85006e0ec4008829b1c0e004c06b81c500a100de00882130b3a16340098061006e365c033807900da096411c826904a9019e0098011006e0a6c703805101ae2e12028c29b1c0e084c7858ed50b1a0a441dd80dd0226074c0db40378b1a0a44008803700420a6c70380df001a01442c6829103b215ba01bc213002600dc018855b02c900de009829b04261674163858d00ce0eec03681fb0471004603980111f4a004c02882130b1a0a44024808302d208e40d580370ab62dec2d3808a810701cc008861b0632084c06385cb1cce1c1a039c011076219447cf817503ea2e12008c01317a6084c18882a10546405c592843f062a16341488073010604bc008807907c9004603f80110cbd020e10983110546405c592843f062a1634107904b1ae609e411c407384260c441518315164a025c036904b04c62dea028c091054e013c03980510b8e020a0adc279082505564c580eb0f89054642182b91079050e5b08c6d02862f6a0a6c009109e3a2c42f4147803e0a840cd81990f96412a0a2c2b515c104ae0d181fc824700240914127975a0122090c89f0fee0484589885e8243227c18184ed029a056c440411f85fa08c42ee8121023e21d2090c52b0b1609e402781ca823f227c118852b0bba05ec143811f041209fc2708117060e07fc73685f6823f1b5c17e804f024201241f782310a5617740bd829f03860f4c05b813d028e124408f8158824308c40e185dd0a56162459181cb04c63002077c0ef048207fc07040e980e2162402b40d18f5a03ac48540838a4a019c7ac82cc80ef0544276405781d2015c03b8153022e0bca02bc15300e2015c0d583671cc614942a483910c6a03a4093812a80af002402b817102a6045c07484eb1eda020c276405781a236fc0388605071632d42a48057024205540fc814482ab01c47318cb5071615246df81b9043e358c0cc8a3e82430bec1478145037200ba02bc0711b7e18141c585cd0536062417d805681a303a40388e631ff203440a981270a4a04aa068c00d07222834617854880e301c406884eb032d01c60908071014d048e7c4889e80e3054c0918e630ade0ea4038815882a3099444f414d802e099a090c0e9029a3e04090414d801200e407480a300920a1c14d8ec91de204e6427832110bd04160828516826f3c940ef8597005504ae01282171a4a161421f865e82433e1c074411d8012217a082ca971acd028e00980a3101e210c0748ec91e660c641908597100202bc01540a38072004c41e80e909ca028c4168f5d02a503e67bc80488147004c36080a3002603e416d88011b1220f207cc605002620f430f80130192208c41e8297019204140748dbf00ee11c40098823101e04741e986bd01f1047637b883c820b004c411880f0b120b0c07cc013009203e44008095020300243fb40f9802620f414d80f91f1a034207cc0130092210c41683831e6a00ac2ee852b045e11b47e7848280ef004c4168009110226dc07c802b020205c41b6826d00ee) (q (ReplayFast.packedGroup 6 0x1244038907027a3a8201ac03300620124027805100ae241c01a892280af013c0d2803e806b08fc09e803480a300fc03b803f0066012409f8907124604f405b85ad07f21634079403f802a01240198933006204f411f8957006b02dc044403380620054028803f0066354c250403380ae00cc03380350f09019e02b8051006a0c3c41e4035801200d201fc009002a001c01f801100ce08c4028804900da19740248007006601441188015007e0044033806d1f120612036c0071f1220f2033c051006609aa01fc00700a200fc02bc01500a21814304800680a3015c00a803300a200442c9806d00b311cc27584c907a6019c7994057800e015c00a80510022001c02c84d300e608c413c827e80e700c411f84a080db00542d4405980a2001c287860880a300240198015000e00c401a87850fee203c0f0823f0556295475684a100a100d600a8033009200d43dc885f03622e3201ac0490066001c01880450f2612bc0d884a100e900ce038803500b200240194059806a024201fc05700e611140d04035806a00fc70e8127063e210c2fc858b00ce3b2413c403f9c3a01c44038071006a0124491858b026d00d6038801511f6012470e8bad101d00c601a803100e2016401f808e80b3005445c85fa807f00d403685f70b2a01ea01ac06d0062001c2708083006a13ac18b820700be04946ef81ab04ee0fdc01f8ba5041a0162041c08b0106023e158802a811700c4038801511720cec00a82fb0a520d72041c03100e201b404189070b1a088449185950359020e0188e1d00db012401a8f67002a00c40388035000e129440385fb09c213ac80e8206806b00d4004804f0fed00d60048015006201c4003885510be0c7c01a8ec9056200ac08f8875009204f4018807110aa005442f831f0676213c17d8cfd01ea40fc1da8c26806b086c01880710067048442a4031802a00d40088031009201b4004804f00ee04fc4918095115600cc2fc8c9b0b2a00ac03dc58d044100ce02480a301c6001c18c8323064a00cc0f3817f01ca13d415582af023614dc0a482870366158408b824b1d96081c118825f1bfe082c13f4077802a004409887ac80db005400887b911f6403404840358092005401a806100123d9c42f4061801201240228f670f2501160bf8b37042a227a01ac015006a0c64024880f094a210c3c28323064a0c8440080090fee02bc019c04500560ebc1d68032806b00540248035101e0d843c24035800e0184764803480c300540038e3d1d9208c47c4811c806b08c40914031806201841728421006a01142c58049002a14e4290806d101e210c3c28323064a01ea036c0490e0a00ac29f80151ece01b4004813910be125c1104061806a012403088431ece192a030c049006a005403082bd008a01dc407878506460c94173807b8066040203bc01500923cd42d68f67005616542fa858b04420532030c0490a7214fc03685b50b1616b42fa806707a6132413c4035806200d400a8009009e017618f900d0f7100d600a80110012013c022804911f61eb419182e705d60c9449180339eca06bc0d980a301c60c6a018cec9000e381402b4015807200540188033006a3aac471403589d6147415c8bc111dd00c601984eb0062248c2a082b90a3900ce01a80070066022c01a82490062005402e807703aa04f41ff853f00c206ac140405d806a001c019c0db00e500c601a800701d200c402e85931cca164c295821315e207ac076855b04e22dec01980bf1e25017601880350a5607ac80f859502da001c0748251000e17dc2fc84eb063208c41318db91e0e2dea018c035001200c40538248806300c42e38009068a020c0248ded1dfa0a4c76b814f063205840a882b906221ddc7cd81ff04060892018c0350116001c0748459011e0e34295803100ba01ea047c007092208ac236808e814f001c276883d03623a8429d83750b6a1244115808f8b9a13ac748408b8106005404581d5029d022e00480491dea13b203dcb4916f605ea00ac2db002a163401a85690092002403d889f1f36377c491407b801200d42b4804900f608f4276407b847a15045d6883c802b00540ea8035000e01ec118808b062e04d4220408b80be0b5a03dc01505da118403d40838ad200d203dc4eb0376348200ac0350ad2399400a4077932223243c7890680eb08c47b74073846209e42208056806b00d4003810f0add015e13c8316806b00d41db802b0072130c552846103aa0ac46a34035800e00d402b818f0add015e649856e806b001c1b280390986373a003c03500ae00240038881014e001c44084ed1e9e03a42738f290f2617dc03b83dd0601015e0038009110211bc039885500ae012409082bb10e9015e004800710aa015c01a81a70b1203bc4274073800e0242033c5950b2e01ea003c06700e6001c041854101a21d7c4854073806a01cc22b800700ce01d415f87e11b0a238a03ac07300ae084c2c680e11df901ce039800700ea20f2039c073036201240d5808f000e019c00283750115023e003805702c60afa039c08f000e019c02b80351ee20afc3e78f191dfa00ac2ca89630a56235414482ad00e6030c1e98d5504f101ce0338007054e015c0a080731b0e3304114408f8106001c2a0890b00ce03443af4007806a023c65f8035000e020c5fe890a811f023c0638cab11a9) (ReplayFast.packedGroup 6 0x1c027802315a2005c0078025009a1a1c01a88eb0052238201ac007009e2b442b18321027500a614982b11a2d008e05180650b8a123c01280230012226c01f89d7000e013c4d9806900c634342448393081a05643f440238562001c0278025017208fc68b400f800e013c0128073001e028c03280b90b8a0ac468b80690037123c045400f80da00940398007009e005c568805d001e01342b182b119d1003e02e8007009e11840128073007e01ec004807501163c841468063091201846818483010a036c238806e800f009400780071f42051468b400f801e00b415a8ade801f34341648ae6800f00a41678ae68007026c011800f004a0e84001801b0bde16242c5832b072e001c01a81b48037014c10b800f0036007c1dd80250132044a019c01f0036003c1dd82170b01000e00180530136008c01283a1003e00fc52b81b500f202dc068808d007602bc05d81fd0bde1184019814702fa066c13a803680f3014c011800f1665000e065809b004600941d08097003607ec1fb804f018a000c15a802915c1014e029800f0046006c5be808d0076078c05f82dc80a7025c00f80ff014900ce01f803314ae03242348ad1004a17bc053808f006e362c2bc805301be068c068860c80a706740cc8580806710d401280ab015a008c00d800f14ae014c23080a3015e01e40198b8901a5014e52b800f0b1610bc02940df954e07f200bc017065d034e00b80d280d7005c03540dd802e0dc206dc017093d035e00b8f9e800b0ccc00240d1802e03da063c531000902ee05d8004818b005c0ae40c3802e186a05fc017184502de00b8fa481632dcc00240af98520012053c5e70009028e2ff80048123178c002408f8bc20012046c5db0009022e00b836c8113005c4984085802e1eda041c017067d020600b833a80f7005c4a74079802e0d0203bc01710b501d600b885c80e7005c4a94071802e22d2036c017116d019e2f4800480cb17ac0024061802e203202ec017129501662f2800480af12ec0024051802e128a027cc9115ca04345ed404d9f422e02024c0170526139c122885c808f22bc0024045802e0db404a88d1009a230a01dc2f1000900e67d080b917aa0b245ed402b80c61c12013c4a91afd005e002801701ce00e425f4017800a0be4002803b004e005c015808508221ae2015c005002e180435c823306b5005e00286010e86001401d801703ca0acc35c4017804e005c015804500ae1fd40728782808b0014015856b008a15b400280e70076009c00b81e5008e20e43f987fd022a1dfa023c375008e1c1441d4047800a12a415c854500922f343e6810d0e490116002802b0ad6009c0f2834500ae013c07287b11e321e02015c0050076009c073801703ca12a402385db021615b45f5904700ae00ac022805080af001401d856b1f422f6c02ac0b117ad01463f28791175a1eaa015c0050ada039c01d856b1f42009c00b81e509520d14027802b00a20ae43d84051800a15b407380270952151465682d701ca06c434a404f800a039c013801703ca13b415c804905ae3fa40a18682808f00142b68005002e00ec2b58fa1004e0794023804f00a21e4444d818105623232028c05111ce04543f240519dde3ad407287a2809f13b44708eef1399012600284a904ba1512023c00501ce178c00b803b0ad63e84245802703ca12a41a2802b0f620ae468a812d195a0ac4307402b805603945ed8bd71d6a0ae4396402b89da0604015404581ca3684276403f8ada001201dc03f000a079401d403f800a15ac07385e9008e046201dd03108c100de79f8460804f001430081e5004e00d60648460806300c41004027800a020407380350bd215ac2f18601002e04641db81cd004e3e9c1ab4035800a1ae4002856b01ce178c2f48e6309160b5c01b803502b201541fa4037800a039c2a185e3091615540964035800a180409581e8806700cc01a8aef058a34ca01ac2b702962bd2019cd2f15da0b2c69440318322052c01b402b8572142a012c56b000900463ee8004800f00142ff903b14c60412002c00900620014003801107122a7a008c0070066001400881cf007600c4292872304221c4c287861d007e0124012802b1f4208d40a98fe9002b0ac42758106802300c42b48015000a00442d4802b0b2e00d402285f8806b00142cb8035002a00440d68906808b0014027801500b900fe0188a9f000900ee31480308067005430280050c2e00c2002c009002a00cc002893312ae00c4003838b0b1e016403c40058066005440780050f72255c42f801501d2037a002c01512ae1c6401880071ff202dc6bb8375007611e40de8004807712440034033807e014401980b7108601143f64033807e00d40188007006608c402880651046266c3e2900d0076241c46480c503250146028803f0f0a356c3f640518062001c0198231008a1fdc421900d0076201c40080c502d501262b48030807f00d40748049007e0142024c807120e0934491403f80662dbc0038117011a081a01ac0330062001c1188e1a806713ac23984c91e660f4c31e8031802a00c40088071001200d43fb8967006500d6030803e806700cc0248823027a1c02018c009006a00c401f803300a31fdc0328d5b113d00c601a803f0066014401888231626266a018c04901d6012409e8031016e08fc04440518066))) (q (q (ReplayFast.packedGroup 5 0x2c003803f018e00341c98001004a2f5403180bd15aa03344ca8597009e09cc5f0400d8016028c0644001800e002c01f8025018e0024000887b10fe03c43034001800200440054001800e002c063803f004a003c0008829104e03c44154001800e002c01f8025018e0054000803900aa033c194804e8003002c00a800d000e00fc01280c7000207c402880c507da0ee45df8be117ae06c42a689ac801b001c0468beb007e009400490350072033a000c00d0001003e00580130016001c01280c7002a20a400782b115c100560058015000e031c045803f004a09b456e81f703e201440628ac307720b4c0d889ac802b001c01f8025018e002433289af10562b840d883b703ae2b0a009c007004a031c045803f000612a40868103002619944d989af04ae129c1a54013804a001c063808b011a2cdc67c88291006021c64d400b804a002a006cbbf04462f3a005c015009e003429a8007011a00245f58013007a005c02d800b0032007402f8d37008100560068535000e002423080150566399401e401588c2001c006853500120bd401e400d807e0034003808d00122fac0098017007a002c00c801d0126027404f80a11a6e321400a4017800612fc0038009040e016c01e4013800e002434e803c801b001c00487690079001e5c28dcd02a62e141da802101fa02ac0018f6100b22f346e683b3000e2b4453181db00ae004c06a8e130061001e5c283b501b2000c7b0809102f6013c2958b85076a008407e80ab0766005c006801f0152000c06e8bf500b23734035803f000e384c5d38dbe802f000c02c8b85076a03f4006809700fa01fc2c98dbf016212fa007c0a3155d001e67e82e519fd001628f8f350e0a111c1ba8c3f073e06d2001c003000e013c00280bb15a2158c240800f051a1c82007c00f000e013c01280b9000a02ec4e882b10cd2345a007c007009e001405d8ad10ac600fc01280030902003c3348d2309ce08ec4e5400f800e3cd2001c007009e001405d8ad10ac6000c3348721057d000e00280bb015e001c02784610bde3994568808d17da000c0f1829d08d20b7405684390066020a002c007009e00145688022800b003c003804f014601942e285c3004602a4531804702f205dc5508017000e013c01f802500e2103c2c581c109d20014025848d00d2022a011c0fd005d005e01180b7000e013c0618017014601942328047004a302c2e182d51c59008e011899d005231145e680470cd100a64ce8007009e009405c8355059612645798a7a804709a400385b3001f001c0278023002e003c01a80290cd20c846814035805200fc01288e711d600ae01588d28053) (ReplayFast.packedGroup 4 0x3400c800b007e01a443d887f0e0a00b479a400d8032002c03486068017009401f80070042002c4258015187a2252005c025000e0034005801b0039003600c8001019208b2005c0190022002c006803f00420004007802301920e4a011ccf515f6333465b826d04860634532863b1b8a1c147074021809213b40518075001e009420e8076803b226c00985f88037127419080748033003c0038c450149004e00d8019000e004c2cb800f002200fc006800b093a239c158823f197233dc66781b1080d006e003800f0026165c2a585950352006a00cc5950a96165c0098007003206a4007801b809a00ac4734019807e006c00380130b2e165400e81ab093a239c00c8fae803b165c00980070102002c03688a9063e007200dc0110016006a00ecaef0a9a2b2a00dcabd0a9a2b12009c009002e004c2cb8074802f0c8407a823f056202d200ac03f112d004e2cf85970b42007400b83210026010c00a8e10802f005c741800f08da006c00b801f80c618b200eceef002d00660b490171b8e084c06b85cb0f95005e2cb8133007e01ea00ac34b0692057c06040138512360a000c0a7000100460fc8000801f019c000400d83f60002005c1f30001001e01d8000800702cc3fe4001800e000401f800d0012002c01380028017018c05e8872800f)) (q (ReplayFast.packedGroup 3 0x400280030016001c04a800c801f001c0058001001e3d8c472400f803e002a006c01911a1001600c89ac8007006404587790015000600c803f000e002c0008003000a239c469851f00c639bc66488c701661ffa002c003000200fc0058005002e01ec77780b300c1001600c800b000600fc0028779135d001600c80030a3e005c0458e6f0111000e0058003000a0064045803f000e152c022800c800b00447ba800a8007003c002800b002600fc00080151e4a001c6158002802b00643bc808a8023002c0348019000200fc0038011135e234c77781cf1055004600c808b001e00fc0038005001b30f4467400b804a) (ReplayFast.packedGroup 0 0x2401f8025001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22718 : (runProg 6 (evenMask 217) (s22718,get4 s22718 0) p22718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h68 h74 h80 h84 h94 h100 h107 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s22718 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5220 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z6070,Z1025,Z1025⟩,⟨Z1951,Z7182,Z1951,Z1951⟩,(R u126 Z3303 126)⟩,⟨⟨Z296,(R Z5380 u60 60),Z296,Z296⟩,⟨Z1222,(R Z6752 u68 68),Z1222,Z1222⟩,⟨Z2136,(R Z7417 u80 80),Z2136,Z2136⟩,Z4056⟩,⟨⟨(R u12 Z547 12),(R Z5527 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6865 u68 68),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2463,(R Z7735 u28 28),Z2463,Z2463⟩,(R Z4412 u120 120)⟩,⟨⟨(R u12 Z771 12),(R (R Z5696 u60 60) u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1726,(R Z7041 u74 74),Z1726,Z1726⟩,(R (R u117 Z2767 117) u125 125),Z4932⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z6430,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z7238 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R Z5419 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z6772 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z7470 u80 80),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,(R Z4115 u60 60)⟩,⟨⟨Z626,(R Z5579 u60 60),Z626,Z626⟩,⟨(R u63 Z1560 63),(R Z6894 u74 74),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2515 57),(R Z7760 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5765 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1766,(R Z7059 u74 74),Z1766,Z1766⟩,(R u63 Z2843 63),Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5305 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z6614,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z7274,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R (R Z5452 u60 60) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z6795 u68 68),Z1370,Z1370⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7590 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,(R Z4248 u60 60)⟩,⟨⟨Z654,Z5626,Z654,Z654⟩,⟨(R Z1604 u127 127),Z6925,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2589 116),Z7799,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4567⟩,⟨⟨Z899,Z5823,Z899,Z899⟩,⟨Z1822,(R Z7087 u74 74),Z1822,Z1822⟩,(R u121 Z2952 121),(R Z4996 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5352 u100 100),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R (R Z6733 u68 68) u74 74) u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7347,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3645⟩,⟨⟨(R u12 Z443 12),(R Z5491 u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1391,(R (R Z6841 u28 28) u68 68),Z1391,Z1391⟩,⟨Z2401,Z7669,Z2401,Z2401⟩,Z4339⟩,⟨⟨(R u7 Z713 7),(R (R Z5661 u60 60) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z6996 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2651,(R Z4663 u120 120)⟩,⟨⟨(R u84 Z944 84),(R (R Z5958 u68 68) u74 74),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1900 117),(R (R Z7136 u28 28) u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u116 Z3102 116),(R Z5040 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5235 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),(R Z6126 u74 74),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z7195 u80 80),Z1957,Z1957⟩,Z3319⟩,⟨⟨(R u7 Z307 7),(R Z5394 u120 120),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1239 57),(R Z6756 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7438 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z4071⟩,⟨⟨(R u12 Z553 12),Z5544,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1484,(R Z6874 u68 68),Z1484,Z1484⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7742 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4427⟩,⟨⟨Z782,(R Z5714 u120 120),Z782,Z782⟩,⟨Z1746,(R Z7045 u74 74),Z1746,Z1746⟩,(R u126 (R u117 Z2803 117) 126),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6506,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z7249 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415⟩,⟨⟨(R u71 Z330 71),(R Z5428 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z6779 u68 68) u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,(R Z7502 u28 28),Z2242,Z2242⟩,Z4200⟩,⟨⟨Z632,(R Z5592 u100 100),Z632,Z632⟩,⟨(R u63 Z1568 63),(R Z6898 u74 74),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2542 121),Z7769,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4496 u100 100)⟩,⟨⟨Z859,(R Z5771 u120 120),Z859,Z859⟩,⟨Z1771,(R Z7064 u74 74),Z1771,Z1771⟩,(R (R Z2876 u120 120) u127 127),Z4971⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z6674,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,Z7283,Z2031,Z2031⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R Z5462 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R Z6808 u28 28) u68 68),Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7599,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4267 u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5632,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6936 u28 28) u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,Z7827,Z2611,Z2611⟩,(R Z4584 u60 60)⟩,⟨⟨(R u84 Z904 84),(R (R Z5835 u60 60) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,(R Z7110 u74 74),Z1829,Z1829⟩,(R u121 Z2961 121),Z5015⟩⟩,⟨⟨⟨Z270,(R Z5357 u100 100),Z270,Z270⟩,⟨Z1182,(R (R Z6737 u68 68) u74 74),Z1182,Z1182⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7355 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3670⟩,⟨⟨(R u12 Z456 12),(R Z5497 u60 60),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1422 84),(R (R Z6845 u28 28) u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u43 Z2412 43),(R Z7692 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u7 Z720 7),(R (R Z5669 u100 100) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z7003,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R u84 Z2696 84) 116),Z4676⟩,⟨⟨Z969,(R Z5978 u68 68),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z7145 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u116 Z3117 116),(R Z5048 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5247 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R (R Z6310 u28 28) u80 80),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z7203,Z1969,Z1969⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z5400 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z6760 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7448 u28 28) u80 80),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z4091⟩,⟨⟨(R u12 Z561 12),(R Z5563 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6886 u74 74) u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2488,(R Z7747 u28 28),Z2488,Z2488⟩,Z4447⟩,⟨⟨(R u1 Z823 1),(R Z5736 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z7049 u74 74),Z1758,Z1758⟩,(R u126 Z2816 126),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5286,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z6538 u28 28),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z7254 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3449⟩,⟨⟨Z334,Z5435,Z334,Z334⟩,⟨(R Z1336 u94 94),(R (R Z6785 u68 68) u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7528 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z4210⟩,⟨⟨Z644,(R Z5605 u120 120),Z644,Z644⟩,⟨Z1582,Z6905,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7776,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R (R Z4508 u60 60) u100 100)⟩,⟨⟨Z882,(R Z5777 u60 60),Z882,Z882⟩,⟨Z1788,(R (R (R Z7072 u28 28) u74 74) u80 80),Z1788,Z1788⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4984⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5328 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6714 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z7298 u80 80),Z2044,Z2044⟩,Z3522⟩,⟨⟨(R u1 Z389 1),Z5468,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z6812 u68 68),Z1381,Z1381⟩,⟨Z2332,Z7637,Z2332,Z2332⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z5641 u60 60),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1650,Z6950,Z1650,Z1650⟩,(R (R (R Z2635 u52 52) u59 59) u179 179),Z4628⟩,⟨⟨Z908,(R Z5844 u120 120),Z908,Z908⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z7120 u74 74),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u126 (R u121 Z2992 121) 126),Z5029⟩⟩,⟨⟨⟨Z288,Z5363,Z288,Z288⟩,⟨(R Z1203 u20 20),(R (R Z6742 u68 68) u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7359 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3823⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R Z5509 u100 100),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R u84 Z1429 84),(R Z6850 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,Z7699,Z2431,Z2431⟩,Z4383⟩,⟨⟨(R u71 Z745 71),(R (R Z5684 u100 100) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z7023,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2746 117),(R Z4699 u120 120)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5998 u68 68),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,(R Z7155 u74 74),Z1925,Z1925⟩,(R u126 Z3204 126),Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5253 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z6382,Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z7221,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R Z5406 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z6765 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2198 43),(R Z7461 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z4104⟩,⟨⟨Z609,(R Z5569 u120 120),Z609,Z609⟩,⟨Z1553,(R Z6890 u74 74),Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7751 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,(R Z4464 u60 60)⟩,⟨⟨(R u65 Z843 65),(R Z5745 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),(R Z7055 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2831,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z6554 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z7262,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3473⟩,⟨⟨(R u7 Z338 7),(R Z5441 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R Z6789 u68 68) u80 80),Z1341,Z1341⟩,⟨(R u12 Z2257 12),Z7548,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z4235⟩,⟨⟨Z650,Z5612,Z650,Z650⟩,⟨Z1591,Z6919,Z1591,Z1591⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7783,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4543 u120 120)⟩,⟨⟨(R u84 Z891 84),Z5817,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7076 u74 74) u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2947 57),(R Z4989 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5344,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6719 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z7337,Z2053,Z2053⟩,Z3610⟩,⟨⟨(R u65 Z427 65),Z5482,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z6825 u68 68),Z1387,Z1387⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7649 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4315⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R Z5653 u100 100),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6989,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u116 Z2645 116),(R Z4643 u60 60)⟩,⟨⟨Z917,(R Z5855 u60 60),Z917,Z917⟩,⟨(R Z1894 u53 53),(R (R Z7131 u28 28) u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z3046 121),(R Z5034 u60 60)⟩⟩,⟨⟨⟨Z292,Z5375,Z292,Z292⟩,⟨Z1210,(R Z6748 u68 68),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z7383,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3868⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5518 u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1438 84),(R Z6858 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7727,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4396⟩,⟨⟨(R u71 Z751 71),(R (R Z5690 u100 100) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R Z7037 u74 74),Z1715,Z1715⟩,(R u117 Z2758 117),(R (R Z4722 u60 60) u120 120)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z6014 u68 68),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7164 u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5210 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5225,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z6074,Z1044,Z1044⟩,⟨Z1953,(R Z7191 u80 80),Z1953,Z1953⟩,(R u126 Z3306 126)⟩,⟨⟨Z297,Z5390,Z297,Z297⟩,⟨(R u84 Z1225 84),(R Z6753 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7424 u28 28) u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z4060⟩,⟨⟨(R u12 Z548 12),(R (R Z5529 u100 100) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6866 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2472,(R Z7737 u28 28),Z2472,Z2472⟩,(R Z4415 u60 60)⟩,⟨⟨Z772,(R (R Z5700 u60 60) u100 100),Z772,Z772⟩,⟨Z1729,(R Z7042 u74 74),Z1729,Z1729⟩,(R (R u117 Z2769 117) u125 125),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5266 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z6434,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z7242,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385⟩,⟨⟨(R u71 Z327 71),Z5421,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z6773 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z7471 u80 80),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,(R Z4116 u60 60)⟩,⟨⟨Z628,(R (R Z5584 u60 60) u120 120),Z628,Z628⟩,⟨(R u63 Z1562 63),(R Z6895 u74 74),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R Z7763 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4491 u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z5766 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1767 43),(R Z7061 u74 74),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R Z2848 u53 53),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5310 u60 60) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z6634,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z7275,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3500⟩,⟨⟨(R u7 Z343 7),Z5454,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z6796 u28 28) u68 68),Z1372,Z1372⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z7593 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z4259⟩,⟨⟨Z657,Z5627,Z657,Z657⟩,⟨(R Z1605 u127 127),Z6926,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2598 116),Z7804,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4571⟩,⟨⟨(R u84 Z901 84),(R Z5825 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,(R (R Z7097 u28 28) u74 74),Z1823,Z1823⟩,(R u121 Z2955 121),(R (R Z5000 u60 60) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5353 u100 100),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z6734 u68 68) u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z7350,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3649⟩,⟨⟨Z446,(R Z5492 u60 60),Z446,Z446⟩,⟨Z1392,(R (R Z6842 u28 28) u68 68),Z1392,Z1392⟩,⟨(R u43 Z2402 43),Z7682,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z4343⟩,⟨⟨(R u7 Z714 7),(R Z5665 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z6998 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,(R Z4666 u60 60)⟩,⟨⟨(R u84 Z945 84),(R Z5962 u68 68),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R Z7139 u74 74),Z1902,Z1902⟩,(R u116 Z3105 116),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5239,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R (R Z6130 u28 28) u74 74),Z1051,Z1051⟩,⟨Z1962,(R Z7196 u80 80),Z1962,Z1962⟩,Z3321⟩,⟨⟨(R u7 Z308 7),(R Z5395 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z6757 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R (R Z7444 u28 28) u80 80),Z2164,Z2164⟩,(R Z4076 u100 100)⟩,⟨⟨(R u12 Z555 12),(R Z5549 u60 60),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,(R Z6878 u68 68),Z1485,Z1485⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7743 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4439⟩,⟨⟨Z811,(R Z5715 u60 60),Z811,Z811⟩,⟨Z1755,(R Z7046 u74 74),Z1755,Z1755⟩,(R u126 (R u117 Z2806 117) 126),Z4944⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5274 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6514,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z7250 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z5429 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6780 u68 68) u80 80),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2243 43),Z7513,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z4203⟩,⟨⟨Z635,(R Z5593 u100 100),Z635,Z635⟩,⟨Z1574,(R Z6900 u74 74),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7770,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z864,(R Z5772 u60 60),Z864,Z864⟩,⟨(R u43 Z1773 43),(R Z7065 u74 74),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2888,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z6690,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R Z7294 u80 80),Z2036,Z2036⟩,Z3506⟩,⟨⟨(R u71 Z370 71),Z5465,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1377,(R Z6809 u68 68),Z1377,Z1377⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7601,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4271⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5635 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6937 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7833,Z2613,Z2613⟩,Z4623⟩,⟨⟨(R u84 Z905 84),Z5838,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,(R Z7112 u74 74),Z1831,Z1831⟩,(R u121 Z2962 121),Z5016⟩⟩,⟨⟨⟨Z271,(R Z5358 u100 100),Z271,Z271⟩,⟨Z1191,(R (R (R Z6738 u28 28) u68 68) u74 74),Z1191,Z1191⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7356 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3690⟩,⟨⟨Z459,(R Z5500 u120 120),Z459,Z459⟩,⟨Z1424,(R (R Z6847 u28 28) u68 68),Z1424,Z1424⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7693 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4371⟩,⟨⟨(R u7 Z723 7),(R (R Z5670 u60 60) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z7005,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4683 u120 120)⟩,⟨⟨(R u84 Z998 84),(R Z5986 u68 68),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1914 117),(R Z7149 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3120,(R Z5049 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5248 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z6358,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u110 110),Z7204,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3353⟩,⟨⟨(R u71 Z318 71),(R Z5401 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R Z6761 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7449 u28 28) u80 80),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z4092⟩,⟨⟨(R u12 Z564 12),(R Z5564 u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6887 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2497,(R Z7748 u28 28),Z2497,Z2497⟩,Z4451⟩,⟨⟨(R u1 Z825 1),Z5738,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1759 u100 100),(R Z7050 u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z2818 126),(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5287,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z6542 u28 28),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z7258,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨(R u7 Z335 7),Z5437,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z6786 u68 68) u80 80),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7531,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z4211⟩,⟨⟨Z646,(R Z5606 u60 60),Z646,Z646⟩,⟨Z1584,Z6906,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7778,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4527⟩,⟨⟨Z884,(R Z5780 u120 120),Z884,Z884⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7073 u74 74) u80 80),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5332,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6715 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z7300 u80 80),Z2047,Z2047⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R Z5470 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z6813 u68 68),Z1384,Z1384⟩,⟨Z2334,(R Z7646 u28 28),Z2334,Z2334⟩,(R Z4305 u60 60)⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R Z5644 u120 120),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6965,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u116 Z2640 116),Z4631⟩,⟨⟨Z909,(R Z5845 u60 60),Z909,Z909⟩,⟨Z1871,(R Z7122 u74 74),Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),Z5030⟩⟩,⟨⟨⟨Z289,Z5367,Z289,Z289⟩,⟨(R Z1205 u20 20),(R (R Z6743 u68 68) u74 74),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7364,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3824⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z5511,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u84 Z1431 84),(R Z6851 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7701,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4384⟩,⟨⟨(R u71 Z746 71),(R (R Z5685 u60 60) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z7027,Z1706,Z1706⟩,(R u117 Z2752 117),(R Z4703 u60 60)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6002 u68 68),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1928,(R Z7160 u74 74),Z1928,Z1928⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5255 u100 100) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z6386,Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z7223,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3378⟩,⟨⟨(R u71 Z322 71),(R Z5409 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z6766 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2202 43),(R Z7463 u80 80),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R Z4111 u120 120)⟩,⟨⟨Z620,(R Z5570 u60 60),Z620,Z620⟩,⟨Z1554,(R (R Z6891 u28 28) u74 74),Z1554,Z1554⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7753 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,(R Z4471 u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z5750 u60 60) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z7056 u74 74),Z1763,Z1763⟩,Z2832,Z4956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5293,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z6586,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z7267,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3488⟩,⟨⟨(R u7 Z339 7),(R Z5448 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z6790 u68 68) u80 80),Z1358,Z1358⟩,⟨Z2280,Z7572,Z2280,Z2280⟩,(R Z4243 u120 120)⟩,⟨⟨Z651,(R Z5614 u120 120),Z651,Z651⟩,⟨(R Z1601 u127 127),Z6920,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7787,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4547 u60 60)⟩,⟨⟨(R u84 Z892 84),Z5818,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1817 u107 107),(R (R Z7077 u74 74) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5347,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6720 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z7338,Z2054,Z2054⟩,Z3611⟩,⟨⟨(R u65 Z428 65),Z5483,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z6826 u68 68),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),Z7654,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4316⟩,⟨⟨Z705,(R Z5657 u100 100),Z705,Z705⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6992 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u116 Z2646 116),(R Z4644 u60 60)⟩,⟨⟨(R Z938 u20 20),(R (R Z5860 u60 60) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1895 u53 53),(R (R Z7132 u28 28) u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z3048 121),Z5036⟩⟩,⟨⟨⟨Z293,Z5376,Z293,Z293⟩,⟨(R u84 Z1213 84),(R (R Z6749 u68 68) u80 80),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),Z7389,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3955⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5519 u60 60),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1443 u76 76),(R Z6859 u68 68),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7729,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4399⟩,⟨⟨(R u12 Z759 12),(R (R Z5691 u60 60) u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1718,(R (R Z7038 u74 74) u80 80),Z1718,Z1718⟩,(R u117 Z2761 117),(R (R Z4723 u60 60) u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z6026 u68 68),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7167 u74 74),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5230,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),Z6082,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,(R (R Z7192 u28 28) u80 80),Z1954,Z1954⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z298,Z5391,Z298,Z298⟩,⟨(R Z1232 u120 120),(R (R Z6754 u28 28) u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7428 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z4067⟩,⟨⟨(R u12 Z550 12),(R (R Z5530 u60 60) u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6869 u68 68),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7738 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4416 u60 60)⟩,⟨⟨Z774,(R (R (R Z5705 u60 60) u100 100) u120 120),Z774,Z774⟩,⟨Z1743,(R (R Z7043 u28 28) u74 74),Z1743,Z1743⟩,(R (R u117 Z2770 117) u125 125),(R Z4935 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5270,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6494 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z7244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388⟩,⟨⟨(R u71 Z328 71),Z5425,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1282,(R Z6774 u68 68),Z1282,Z1282⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z7479 u80 80),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z4191⟩,⟨⟨Z629,(R Z5587 u100 100),Z629,Z629⟩,⟨(R u63 Z1563 63),(R Z6896 u74 74),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7765 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u65 Z854 65),Z5768,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R Z7062 u74 74),Z1768,Z1768⟩,(R u117 Z2863 117),(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5315 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z6638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7280,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3501⟩,⟨⟨(R u7 Z344 7),Z5459,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z6799 u68 68),Z1373,Z1373⟩,⟨Z2295,(R Z7594 u28 28),Z2295,Z2295⟩,Z4263⟩,⟨⟨Z663,(R Z5629 u120 120),Z663,Z663⟩,⟨Z1606,Z6929,Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z7808,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4579 u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z5826 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,(R Z7101 u74 74),Z1825,Z1825⟩,(R u121 Z2956 121),(R Z5010 u60 60)⟩⟩,⟨⟨⟨Z268,(R Z5355 u100 100),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z6735 u68 68) u74 74),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7353 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3651⟩,⟨⟨(R u12 Z452 12),Z5494,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1393,(R (R Z6843 u28 28) u68 68),Z1393,Z1393⟩,⟨(R u63 Z2404 63),(R Z7690 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4359 u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5666 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z7000 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2665,(R Z4667 u60 60)⟩,⟨⟨(R u84 Z948 84),(R (R Z5970 u68 68) u80 80),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1903 117),(R Z7141 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u116 Z3114 116),(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5244 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z6138 u74 74),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,(R Z7197 u80 80),Z1963,Z1963⟩,Z3325⟩,⟨⟨(R u7 Z309 7),Z5397,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),(R Z6758 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2183 u110 110),(R (R Z7446 u28 28) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z4079⟩,⟨⟨(R u12 Z557 12),Z5560,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,(R Z6884 u74 74),Z1487,Z1487⟩,⟨Z2485,(R Z7744 u28 28),Z2485,Z2485⟩,Z4440⟩,⟨⟨(R u1 Z814 1),(R Z5730 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z7047 u74 74),Z1756,Z1756⟩,(R u126 (R u117 Z2807 117) 126),Z4946⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5275 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z6518,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z7252 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3446⟩,⟨⟨(R u71 Z332 71),(R Z5431 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6782 u68 68) u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2244 43),(R Z7526 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z4205 u100 100)⟩,⟨⟨Z638,(R (R Z5595 u100 100) u120 120),Z638,Z638⟩,⟨Z1580,Z6901,Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z7771,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4506 u60 60) u100 100)⟩,⟨⟨Z869,Z5774,Z869,Z869⟩,⟨(R u43 Z1779 43),(R (R Z7070 u74 74) u80 80),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4977 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5324 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),Z6698,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z7295 u80 80),Z2041,Z2041⟩,Z3519⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5466,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1378,(R Z6810 u68 68),Z1378,Z1378⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7608,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4276⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5636 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6939 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,Z7843,Z2632,Z2632⟩,Z4624⟩,⟨⟨(R u84 Z906 84),(R Z5840 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,(R Z7113 u74 74),Z1833,Z1833⟩,(R u121 Z2963 121),(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z285,(R (R Z5360 u100 100) u120 120),Z285,Z285⟩,⟨Z1197,(R (R Z6740 u68 68) u74 74),Z1197,Z1197⟩,⟨Z2083,(R Z7357 u28 28),Z2083,Z2083⟩,Z3696⟩,⟨⟨Z465,(R Z5501 u60 60),Z465,Z465⟩,⟨(R u84 Z1425 84),(R Z6848 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 Z2415 63),(R Z7696 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4376 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5680 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z7006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4687 u60 60)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5990 u28 28) u68 68),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1919,(R Z7152 u74 74),Z1919,Z1919⟩,(R u126 Z3200 126),(R (R Z5054 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5251 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z6370,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z7209,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),Z5403,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z6763 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2194 43),(R (R Z7450 u28 28) u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z4100⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5566,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6888 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7749 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,(R Z4459 u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z5740 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1760 u100 100),(R Z7052 u74 74),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2825,Z4952⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5289 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u94 94),(R Z6546 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z7259,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),Z5438,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6787 u68 68) u80 80),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7535,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z4226⟩,⟨⟨Z647,Z5610,Z647,Z647⟩,⟨Z1585,Z6911,Z1585,Z1585⟩,⟨Z2560,Z7779,Z2560,Z2560⟩,Z4531⟩,⟨⟨(R Z885 u20 20),(R Z5781 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z7074 u74 74) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2945 57),Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5338 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z6716 u68 68) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,(R Z7301 u80 80),Z2049,Z2049⟩,Z3545⟩,⟨⟨(R u1 Z398 1),(R Z5471 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R Z6818 u68 68),Z1385,Z1385⟩,⟨Z2336,(R Z7647 u28 28),Z2336,Z2336⟩,(R Z4307 u60 60)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5645 u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1654 u94 94),(R Z6972 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 Z2642 116),(R Z4639 u120 120)⟩,⟨⟨Z910,(R (R Z5850 u60 60) u120 120),Z910,Z910⟩,⟨Z1873,(R (R Z7129 u28 28) u74 74),Z1873,Z1873⟩,(R u126 (R u121 Z2997 121) 126),Z5031⟩⟩,⟨⟨⟨Z290,(R Z5371 u60 60),Z290,Z290⟩,⟨(R Z1207 u20 20),(R (R Z6744 u68 68) u74 74),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),Z7365,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3854⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5515,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1433,(R Z6852 u68 68),Z1433,Z1433⟩,⟨(R (R Z2450 u107 107) u127 127),Z7708,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4391⟩,⟨⟨(R u71 Z748 71),(R Z5687 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z7028,Z1712,Z1712⟩,(R u117 Z2755 117),(R Z4704 u60 60)⟩,⟨⟨(R u84 Z1007 84),(R Z6006 u68 68),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z7162 u74 74),Z1931,Z1931⟩,(R u63 Z3231 63),(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5256 u60 60) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z6406,Z1077,Z1077⟩,⟨Z1977,Z7227,Z1977,Z1977⟩,Z3380⟩,⟨⟨(R u71 Z324 71),(R Z5410 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z6769 u28 28) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2204 43),(R Z7468 u80 80),(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R Z4113 u60 60)⟩,⟨⟨Z621,Z5572,Z621,Z621⟩,⟨Z1555,(R Z6892 u74 74),Z1555,Z1555⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,(R Z4475 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5761,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),(R Z7057 u74 74),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u63 Z2833 63),Z4958⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z5296 u60 60),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1128 u94 94),Z6602,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z7268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3489⟩,⟨⟨(R u7 Z340 7),(R Z5449 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z6793 u68 68),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7582,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R Z4246 u60 60)⟩,⟨⟨Z652,(R Z5615 u60 60),Z652,Z652⟩,⟨(R Z1602 u127 127),(R Z6922 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7791,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4548 u60 60)⟩,⟨⟨(R u84 Z894 84),(R Z5820 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,(R (R Z7078 u74 74) u80 80),Z1819,Z1819⟩,(R u121 Z2949 121),(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5349 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6731 u68 68) u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z7339,Z2058,Z2058⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R Z5485 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R (R Z6829 u28 28) u68 68),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),Z7657,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4319⟩,⟨⟨(R u7 Z707 7),(R Z5658 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z6993 u28 28),Z1659,Z1659⟩,(R u116 Z2647 116),Z4651⟩,⟨⟨(R Z940 u20 20),(R (R Z5866 u60 60) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u53 53),(R (R Z7133 u28 28) u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3059 121),Z5037⟩⟩,⟨⟨⟨Z294,Z5377,Z294,Z294⟩,⟨(R u84 Z1219 84),(R Z6750 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z7396,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3967 u60 60)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5525 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1447,(R Z6863 u68 68),Z1447,Z1447⟩,⟨Z2454,(R Z7733 u28 28),Z2454,Z2454⟩,Z4403⟩,⟨⟨(R u12 Z764 12),(R Z5693 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1723,(R Z7039 u74 74),Z1723,Z1723⟩,(R u117 Z2764 117),Z4929⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z6030 u74 74),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7173 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5233 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u53 53),Z6086,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1956,(R Z7194 u80 80),Z1956,Z1956⟩,Z3318⟩,⟨⟨(R u7 Z302 7),Z5392,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R Z6755 u68 68),Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7431 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z4068⟩,⟨⟨(R u12 Z551 12),(R Z5540 u60 60),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6871 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7741 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u12 Z777 12),Z5712,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1744,(R Z7044 u74 74),Z1744,Z1744⟩,(R (R u117 Z2771 117) u125 125),Z4938⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6502,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z7248 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390⟩,⟨⟨(R u71 Z329 71),Z5426,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,(R Z6776 u68 68),Z1288,Z1288⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),(R Z7483 u80 80),(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,Z4199⟩,⟨⟨Z631,(R Z5588 u100 100),Z631,Z631⟩,⟨(R u63 Z1566 63),(R Z6897 u74 74),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),(R Z7767 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4495 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5769,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z1770 43),(R Z7063 u74 74),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u117 Z2864 117),Z4966⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z6658,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7282,Z2030,Z2030⟩,Z3503⟩,⟨⟨(R u71 Z363 71),(R Z5461 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,(R Z6806 u68 68),Z1374,Z1374⟩,⟨Z2310,Z7597,Z2310,Z2310⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5630 u60 60),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1614,(R Z6934 u80 80),Z1614,Z1614⟩,⟨Z2605,Z7823,Z2605,Z2605⟩,(R Z4583 u60 60)⟩,⟨⟨(R u84 Z903 84),(R Z5830 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R (R Z7108 u28 28) u74 74),Z1827,Z1827⟩,(R u121 Z2957 121),Z5013⟩⟩,⟨⟨⟨Z269,(R Z5356 u100 100),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z6736 u68 68) u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z7354 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3663⟩,⟨⟨(R u12 Z453 12),(R Z5496 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1421,(R (R Z6844 u28 28) u68 68),Z1421,Z1421⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7691 u28 28),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R Z4363 u60 60)⟩,⟨⟨(R u7 Z719 7),(R Z5667 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z7001,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2694 116),Z4675⟩,⟨⟨(R u84 Z952 84),(R Z5974 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1905 117),(R Z7142 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u116 Z3115 116),(R Z5045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5245 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,Z6202,Z1054,Z1054⟩,⟨Z1966,(R Z7198 u80 80),Z1966,Z1966⟩,Z3326⟩,⟨⟨(R u7 Z316 7),Z5398,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z6759 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7447 u28 28) u80 80),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z4084⟩,⟨⟨(R u12 Z559 12),Z5561,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1490,(R Z6885 u74 74),Z1490,Z1490⟩,⟨Z2486,(R Z7745 u28 28),Z2486,Z2486⟩,Z4443⟩,⟨⟨(R u1 Z817 1),Z5732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z7048 u74 74),Z1757,Z1757⟩,(R u126 Z2815 126),Z4947⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5285,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z6530,Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z7253 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3447⟩,⟨⟨(R u71 Z333 71),Z5433,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7527 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R Z4206 u100 100)⟩,⟨⟨Z641,(R (R Z5596 u60 60) u100 100),Z641,Z641⟩,⟨Z1581,Z6903,Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z7772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4507 u60 60) u100 100)⟩,⟨⟨Z873,(R Z5776 u120 120),Z873,Z873⟩,⟨(R u43 Z1782 43),(R (R Z7071 u74 74) u80 80),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4983⟩⟩,⟨⟨⟨Z194,(R Z5325 u60 60),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z6713 u68 68) u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R (R Z7297 u28 28) u80 80),Z2042,Z2042⟩,Z3521⟩,⟨⟨Z387,Z5467,Z387,Z387⟩,⟨Z1379,(R Z6811 u68 68),Z1379,Z1379⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7614,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4283⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5640 u120 120),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z6940 u80 80),Z1637,Z1637⟩,(R (R (R Z2634 u52 52) u59 59) u179 179),Z4627⟩,⟨⟨Z907,(R Z5841 u60 60),Z907,Z907⟩,⟨Z1836,(R (R Z7118 u28 28) u74 74),Z1836,Z1836⟩,(R (R u121 Z2964 121) u125 125),(R Z5019 u60 60)⟩⟩,⟨⟨⟨Z287,(R (R Z5361 u60 60) u100 100),Z287,Z287⟩,⟨Z1202,(R (R Z6741 u68 68) u74 74),Z1202,Z1202⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7358 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3756⟩,⟨⟨Z493,(R (R Z5506 u60 60) u120 120),Z493,Z493⟩,⟨Z1427,(R Z6849 u68 68),Z1427,Z1427⟩,⟨Z2429,Z7697,Z2429,Z2429⟩,Z4379⟩,⟨⟨(R u71 Z742 71),(R Z5681 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z7012,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z4688 u60 60)⟩,⟨⟨(R u84 Z1001 84),(R Z5994 u68 68),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,(R Z7154 u74 74),Z1924,Z1924⟩,(R u126 Z3201 126),(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5252 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z6374,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),Z7211,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z5405 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z6764 u68 68) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2196 43),(R Z7455 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z4103⟩,⟨⟨Z599,Z5567,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6889 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7750 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R Z4463 u60 60)⟩,⟨⟨(R u1 Z828 1),(R Z5741 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1761 u100 100),(R Z7054 u74 74),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z2830 63),Z4953⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5290 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R Z6550 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z7261,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R Z5440 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z6788 u68 68) u80 80),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2253,Z7542,Z2253,Z2253⟩,Z4227⟩,⟨⟨Z649,Z5611,Z649,Z649⟩,⟨Z1590,Z6913,Z1590,Z1590⟩,⟨Z2570,Z7782,Z2570,Z2570⟩,Z4535⟩,⟨⟨(R Z887 u20 20),(R (R Z5786 u60 60) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7075 u74 74) u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2946 57),(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6717 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z7326,Z2052,Z2052⟩,Z3546⟩,⟨⟨(R u65 Z424 65),Z5481,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z6823 u68 68),Z1386,Z1386⟩,⟨Z2339,(R Z7648 u28 28),Z2339,Z2339⟩,(R Z4308 u60 60)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5650 u60 60) u120 120),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6983,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u116 Z2644 116),(R Z4640 u120 120)⟩,⟨⟨Z915,(R Z5854 u120 120),Z915,Z915⟩,⟨Z1893,(R (R Z7130 u28 28) u74 74),Z1893,Z1893⟩,(R u126 (R u121 Z2998 121) 126),(R Z5033 u120 120)⟩⟩,⟨⟨⟨Z291,Z5374,Z291,Z291⟩,⟨(R u84 Z1209 84),(R (R Z6745 u68 68) u74 74),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),Z7366,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3866⟩,⟨⟨(R Z540 u76 76),Z5516,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1435 84),(R Z6856 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2451 u127 127),Z7714,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4392⟩,⟨⟨(R u71 Z749 71),(R Z5688 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,Z7035,Z1713,Z1713⟩,(R u117 Z2757 117),(R (R Z4721 u60 60) u120 120)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6010 u68 68),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1937,(R Z7163 u74 74),Z1937,Z1937⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z5206 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z6418,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z7232,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R (R Z5415 u60 60) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z6770 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2207 43),(R Z7469 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R Z4114 u60 60)⟩,⟨⟨Z625,(R Z5575 u60 60),Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z6893 u74 74),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),(R Z7759 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5762,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z7058 u28 28) u74 74),Z1765,Z1765⟩,(R u63 Z2842 63),Z4960⟩⟩,⟨⟨⟨Z88,(R Z5304 u120 120),Z88,Z88⟩,⟨Z1129,Z6610,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z7273,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3491⟩,⟨⟨(R u7 Z341 7),(R (R Z5451 u100 100) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z6794 u68 68),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7589 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,(R Z4247 u60 60)⟩,⟨⟨Z653,Z5625,Z653,Z653⟩,⟨(R Z1603 u127 127),Z6923,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7798,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4559⟩,⟨⟨Z897,(R Z5821 u60 60),Z897,Z897⟩,⟨Z1820,(R (R Z7085 u28 28) u74 74),Z1820,Z1820⟩,(R u121 Z2951 121),(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5350 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z6732 u68 68) u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z7340,Z2071,Z2071⟩,Z3642⟩,⟨⟨(R u65 Z431 65),(R Z5486 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R (R Z6840 u28 28) u68 68),Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z7663,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z710 7),(R (R Z5660 u100 100) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6995 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2649 116),Z4655⟩,⟨⟨(R Z942 u20 20),(R Z5954 u68 68),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R (R Z7134 u28 28) u74 74),Z1899,Z1899⟩,(R (R Z3069 u107 107) u127 127),(R Z5039 u120 120)⟩⟩,⟨⟨⟨Z295,(R Z5379 u120 120),Z295,Z295⟩,⟨(R u84 Z1220 84),(R Z6751 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u107 107),(R (R Z7413 u28 28) u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z4055⟩,⟨⟨(R Z545 u107 107),(R Z5526 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R Z6864 u68 68),Z1461,Z1461⟩,⟨Z2459,(R Z7734 u28 28),Z2459,Z2459⟩,(R Z4411 u120 120)⟩,⟨⟨(R u12 Z770 12),(R (R Z5695 u100 100) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,(R Z7040 u74 74),Z1724,Z1724⟩,(R (R u117 Z2766 117) u125 125),Z4931⟩,⟨⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7176,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3302 126),(R Z5219 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22718 ok22718)
