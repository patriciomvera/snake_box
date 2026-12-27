import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s25399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548748828) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 134699570495500) (lf 15369281699) (lf 15369281699)) (node (lf 14698569875) (lf 747680008495218710) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 918828891648401540) (lf 918833287144243252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 134704670638112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029675210) (lf 909831590145146928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 774704900767711243)) (node (node (lf 99516071190661) (lf 8043735284817523802176) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557179428) (lf 1103512763341062206) (lf 3557179428) (lf 3557179428)) (lf 60480119693410) (lf 1117012562409111563)) (node (node (lf 17594132414484) (lf 8412724223781565628506) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738289045536) (lf 6272559594774731063308) (lf 35738289045536) (lf 35738289045536)) (lf 2056419) (lf 8412670144302153367576))) (node (node (node (lf 1409392645) (lf 8412580083304722071596) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1103500665894404116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827033) (lf 972867685371379744) (lf 1827033) (lf 1827033)) (lf 3244321)) (node (node (lf 1140957193) (lf 1008905279691817012) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1103478676869480486) (lf 16040468655) (lf 16040468655)) (node (lf 6510338139) (lf 972881979022901310) (lf 6510338139) (lf 6510338139)) (lf 1008900880973791243)) (node (node (lf 10671562903) (lf 1026926275002662976) (lf 10671562903) (lf 10671562903)) (node (lf 3355754518) (lf 1103503968992739416) (lf 3355754518) (lf 3355754518)) (lf 15906480301) (lf 136347495776267)) (node (node (lf 2080595991) (lf 1026943867457142880) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 7010456379322219577356) (lf 15369609413) (lf 15369609413)) (lf 1153058410315284664) (lf 8855464059666025971736))) (node (node (node (lf 188423) (lf 9150539918246993887276) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 138002266505238) (lf 101166882259080) (lf 101166882259080)) (node (lf 1549304248956297240) (lf 13556645920) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3309873)) (node (node (lf 1812111379) (lf 8412580091001303466042) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 1130522265135022122) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 53332622901328) (lf 102261426962443)) (node (node (lf 119309428007061) (lf 981896875798642764) (lf 119309428007061) (lf 119309428007061)) (node (lf 34088820293658) (lf 6125012661583527231496) (lf 34088820293658) (lf 34088820293658)) (lf 16108085422) (lf 8412490000317058220056)) (node (node (lf 53328528777241) (lf 1117024657037197414) (lf 53328528777241) (lf 53328528777241)) (node (lf 1671371) (lf 111060070301708) (lf 1671371) (lf 1671371)) (lf 7449862207) (lf 810733701947621404))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641803820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1130525562596212762) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368537) (lf 101166210482214) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 29139004497941) (lf 8412724206189379584058) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 16845979832) (lf 16174686353) (lf 16174686353)) (lf 15369789603) (lf 1080976068271767563)) (node (node (lf 102814874558611) (lf 9150566961834990714964) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592287) (lf 909820592344350728) (lf 4362592287) (lf 4362592287)) (lf 1153054011731837104) (lf 8264979098121896673304)) (node (node (lf 11476967587) (lf 1103512759717183496) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 101165002522644) (lf 7449747535) (lf 7449747535)) (lf 3318163) (lf 9150503880653881835548)))) (node (node (node (node (lf 155659) (lf 7822230229749414133804) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 1130488178797658132) (lf 12148121765) (lf 12148121765)) (node (lf 48384216547396) (lf 111063023665174) (lf 48384216547396) (lf 48384216547396)) (lf 3227925)) (node (node (lf 253969) (lf 8412670159695316156468) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1103473179177041956) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956382669815962) (lf 8781623053369664536624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 918820090991050763)) (node (node (lf 117108525670533) (lf 954868681233039424) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1103500669115629636) (lf 99517816152213) (lf 99517816152213)) (lf 66528037642341) (lf 123152416636939)) (node (node (lf 86322065875085) (lf 9150593986731289870426) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 7231790286609372577804) (lf 106115624272048) (lf 106115624272048)) (lf 1728691) (lf 9150539907251877609496))) (node (node (node (lf 4630683653) (lf 7822338316140471222316) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1103512760522489876) (lf 11208532105) (lf 11208532105)) (node (lf 1777815) (lf 855777391849848864) (lf 1777815) (lf 1777815)) (lf 3211559)) (node (node (lf 2214731785) (lf 1026919678201331764) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1103486373450989606) (lf 12819226791) (lf 12819226791)) (node (lf 6376087583) (lf 972881980096708670) (lf 6376087583) (lf 6376087583)) (lf 864790088797028363)) (node (node (lf 13745439023113) (lf 105560230641728) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184565) (lf 1130534363252768862) (lf 136902151184565) (lf 136902151184565)) (lf 7584211051) (lf 8264843990133075312664)) (node (node (lf 6375596055) (lf 1117015860944093280) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 909817294077853708) (lf 15369543813) (lf 15369543813)) (lf 2056411) (lf 1080947480969691160))) (node (node (node (lf 9739988966106397196292) (lf 981879283881033772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 1130534358420930582) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16711885013) (lf 122052770775072) (lf 16711885013) (lf 16711885013)) (lf 3227973)) (node (node (lf 10134659219) (lf 9150449853951027707962) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 1130507971886301232) (lf 132503030849709) (lf 132503030849709)) (lf 1153045214564942040) (lf 1116994970222805003)) (node (node (lf 7969822186296669536392) (lf 1026932872072429644) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 747672307484590088) (lf 102816351084699) (lf 102816351084699)) (lf 1974385) (lf 6862999526919656341528)) (node (node (lf 53330676293657) (lf 134699301470216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 1071967771384725516) (lf 1679437) (lf 1679437)) (lf 7382745150) (lf 8264979100320919928860))) (node (node (node (lf 86321394720901) (lf 837768493851426868) (lf 86321394720901) (lf 86321394720901)) (node (lf 26391299309604) (lf 134701314785312) (lf 26391299309604) (lf 26391299309604)) (node (lf 136904298930329) (lf 1071957877524906022) (lf 136904298930329) (lf 136904298930329)) (lf 3342697)) (node (node (lf 46732801187861) (lf 9150593969139103825978) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 16443179112) (lf 434227) (lf 434227)) (lf 57731139018789) (lf 1008922871206674439)) (node (node (lf 120409073868947) (lf 8855446078252865290324) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 101164197216264) (lf 106115691405487) (lf 106115691405487)) (lf 140753663525040) (lf 7822284261949826400280)) (node (node (lf 12013854883) (lf 1103466580496564236) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502292496) (lf 909811797190721558) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260681) (lf 8855392004271011168284)))) (node (node (node (node (lf 1335429) (lf 8855247897879028072492) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1103478675661520916) (lf 15369412773) (lf 15369412773)) (node (lf 121510330671253) (lf 1071939182068891670) (lf 121510330671253) (lf 121510330671253)) (lf 3277079)) (node (node (lf 647199) (lf 9150539922645040398388) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 138002266619940) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 104465953521726) (lf 14832853149) (lf 14832853149)) (lf 85768752300043)) (node (node (lf 7822122132367603810436) (lf 8412697187890150195264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 138003609108574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 60480320978986) (lf 125351439925259)) (node (node (lf 120956816408716) (lf 9150612001129799385178) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441873584) (lf 8191020978444014092300) (lf 140750441873584) (lf 140750441873584)) (lf 2007253) (lf 9150566928849641881624))) (node (node (node (lf 13221568645) (lf 8855355984270085161004) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 1130494776001740822) (lf 12416589989) (lf 12416589989)) (node (lf 2023575) (lf 13557497888) (lf 2023575) (lf 2023575)) (lf 3326247)) (node (node (lf 5436088337) (lf 1080962874132447284) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1130522264866586662) (lf 1450033) (lf 1450033)) (node (lf 15101321375) (lf 1071978764487606352) (lf 15101321375) (lf 15101321375)) (lf 98962892029963)) (node (node (lf 48929945346057) (lf 1116998268758081600) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 6272523563778688778248) (lf 12953526425) (lf 12953526425)) (lf 7584211023) (lf 8855139800492854706200)) (node (node (lf 14966579355) (lf 125351439941732) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 7010528436916257636364) (lf 125908377182341) (lf 125908377182341)) (lf 2056413) (lf 774704904928591900))) (node (node (node (lf 1122437) (lf 1008900881376870444) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 1130494776270176282) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101272217) (lf 7969786163542802956324) (lf 15101272217) (lf 15101272217)) (lf 3260753)) (node (node (lf 10403111059) (lf 954865382429720634) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 138000521101360) (lf 12953460909) (lf 12953460909)) (lf 140752589668568) (lf 1008911876090232843)) (node (node (lf 50029725442067) (lf 1117004865827815500) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 1071931485487104008) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129454063665) (lf 8043591147639215128600)) (node (node (lf 87046201075363972919820304) (lf 134702523547656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5167939596) (lf 855765297221861396) (lf 5167939596) (lf 5167939596)) (lf 17248952545) (lf 9150422815860589019164))) (node (node (node (lf 112710479126669) (lf 8265006135112823734324) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 16443179040) (lf 97318390292645) (lf 97318390292645)) (node (lf 6308978770) (lf 909831589742493738) (lf 6308978770) (lf 6308978770)) (lf 3219847)) (node (node (lf 99516071190675) (lf 1116994970223165498) (lf 99516071190675) (lf 99516071190675)) (node (lf 417811) (lf 138002266832958) (lf 417811) (lf 417811)) (lf 125909316706469) (lf 116555078336523)) (node (node (lf 981886983818403986) (lf 8855464092651374805076) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565935583390) (lf 7969849198544423469064) (lf 105565935583390) (lf 105565935583390)) (lf 6577340466) (lf 864774698184474648)) (node (node (lf 8338730055520019054755) (lf 1103478675124649996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 855766396733489174) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 1008892085552283676)))) (node (node (node (node (lf 872488965) (lf 7527136367765052981292) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 1130507970007253012) (lf 125906229436549) (lf 125906229436549)) (node (lf 9003002017000365523092) (lf 828753601236353050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 1433745) (lf 8855419039062914973748) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 137999715991588) (lf 7449600047) (lf 7449600047)) (node (lf 14832804045) (lf 118760813297752) (lf 14832804045) (lf 14832804045)) (lf 810742494416699403)) (node (node (lf 7822230220957885309060) (lf 8412724209487914467392) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228276247) (lf 134704670638160) (lf 4228276247) (lf 4228276247)) (lf 16175177933) (lf 131948912361483)) (node (node (lf 2214846491) (lf 1080983764853407834) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 6272568601973985820684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8121024600) (lf 8855446045267516456984))) (node (node (node (lf 11074183301) (lf 8412670155297269645356) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 134702523662358) (lf 101166882275492) (lf 101166882275492)) (node (lf 53332287332377) (lf 104458973855776) (lf 53332287332377) (lf 53332287332377)) (lf 3178801)) (node (node (lf 11879456905) (lf 9150666023434607001652) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 1130507971483648042) (lf 62126769446957) (lf 62126769446957)) (lf 53332690018385) (lf 864793387331960843)) (node (node (lf 84122774184073) (lf 8412670172889455689804) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120764056) (lf 7010438362724686807048) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 7449927759) (lf 7527046284777389129752)) (node (node (lf 35736342749213) (lf 1117018059967381604) (lf 35736342749213) (lf 35736342749213)) (node (lf 1777801) (lf 7969786150348663422988) (lf 1777801) (lf 1777801)) (lf 2007277) (lf 7822230220953321111580))) (node (node (node (lf 221195) (lf 1026915280154820652) (lf 221195) (lf 221195)) (node (lf 102266259734699) (lf 1103486372645683226) (lf 102266259734699) (lf 102266259734699)) (node (lf 15101272277) (lf 828759099599880230) (lf 15101272277) (lf 15101272277)) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 8265123232001670463546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1103512762401538096) (lf 132504104607917) (lf 132504104607917)) (lf 7181475939) (lf 1080969471201902603)) (node (node (lf 85232590957989897477251082) (lf 8412697198885266473044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 7969732104954111623176) (lf 4362592315) (lf 4362592315)) (lf 62129386946608) (lf 810731502924365848)) (node (node (lf 2617548835) (lf 134699301863432) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097464516) (lf 7010528441314304147476) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3162371) (lf 864776897207730204))) (node (node (node (lf 112711552835717) (lf 8855301945472603127860) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 134703328296992) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610245066955) (lf 999910179359932458) (lf 122610245066955) (lf 122610245066955)) (lf 981868287690473483)) (node (node (lf 117110136283283) (lf 8043699256020504772672) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1103503967247908926) (lf 12550824099) (lf 12550824099)) (lf 9003074083391570215076) (lf 1008926169741606923)) (node (node (lf 18143888236557) (lf 1117009263874326612) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 5682263784414951669772) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 8412634115505134338072)) (node (node (lf 29140078338053) (lf 134699570298892) (lf 29140078338053) (lf 29140078338053)) (node (lf 14698586323) (lf 6272631657866327261206) (lf 14698586323) (lf 14698586323)) (lf 3162383) (lf 8855464061865049227292))))) (node (node (node (node (node (lf 155653) (lf 1080949679992946716) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1130534357749841932) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933972369429) (lf 6494019608349008805910) (lf 48933972369429) (lf 48933972369429)) (lf 3326223)) (node (node (lf 918828892453732493) (lf 9150503893848021368884) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 134705073340448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224371956933029675162) (lf 972874282441506864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 810733698323546123)) (node (node (lf 117108257235077) (lf 8265096213702441074752) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557179412) (lf 1130534361105285182) (lf 3557179412) (lf 3557179412)) (lf 62129454243941) (lf 1026943867054456839)) (node (node (lf 17594132414476) (lf 1008926170144309338) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362469408) (lf 6493920523659648335884) (lf 4362469408) (lf 4362469408)) (lf 2056371) (lf 954846690732048408))) (node (node (node (lf 2483134469) (lf 864785693300752428) (lf 2483134469) (lf 2483134469)) (node (lf 11678310562) (lf 1103503964429336596) (lf 11678310562) (lf 11678310562)) (node (lf 16577716441) (lf 101166210138144) (lf 16577716441) (lf 16577716441)) (lf 3277089)) (node (node (lf 2214731789) (lf 8855446060660679245876) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1130500274633703462) (lf 11745452199) (lf 11745452199)) (node (lf 6510338127) (lf 999903577189777470) (lf 6510338127) (lf 6510338127)) (lf 94565113888779)) (node (node (lf 86871620378770) (lf 1026926275271098432) (lf 86871620378770) (lf 86871620378770)) (node (lf 4161060886) (lf 134704670769240) (lf 4161060886) (lf 4161060886)) (lf 1080994217999302828) (lf 1117024657037197323)) (node (node (lf 4228112411) (lf 8855464099248444571744) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 909811796519632908) (lf 13758931077) (lf 13758931077)) (lf 9445854497302812229816) (lf 9150611964845915668504))) (node (node (node (lf 319495) (lf 8265123224305089069100) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 134700241387542) (lf 1400875) (lf 1400875)) (node (lf 12691900407449987481624) (lf 6979977248) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3326257)) (node (node (lf 5570207763) (lf 864793389882146874) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 134701583761450) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53332622901280) (lf 102261695397895)) (node (node (lf 828746454143238280) (lf 981896876067078220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34088820228122) (lf 828747002958528520) (lf 34088820228122) (lf 34088820228122)) (lf 16108085422) (lf 774702705636900888)) (node (node (lf 35736342732817) (lf 1117024657037197418) (lf 35736342732817) (lf 35736342732817)) (node (lf 14631403723) (lf 972888579582394380) (lf 14631403723) (lf 14631403723)) (lf 901214) (lf 8855247889082935050268))) (node (node (node (lf 81000833945388945089052676) (lf 9150666019036560490540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 134700510019610) (lf 26941055131661) (lf 26941055131661)) (node (lf 136903762026649) (lf 972878685722574886) (lf 136903762026649) (lf 136903762026649)) (lf 3342687)) (node (node (lf 46731190542357) (lf 1008908577958264890) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 16443179088) (lf 132504104607889) (lf 132504104607889)) (lf 15302680738) (lf 1117004865827602443)) (node (node (lf 120407060603027) (lf 8412724220483030745172) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 855785093397463048) (lf 4228341807) (lf 4228341807)) (lf 132507124990128) (lf 837753100688637976)) (node (node (lf 12013838499) (lf 1103463281961631756) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 999900282278887444) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 8412670146501176623132)))) (node (node (node (node (lf 548883) (lf 8043591158634331406380) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 134700106776596) (lf 11611185285) (lf 11611185285)) (node (lf 48384216547348) (lf 972878684648833046) (lf 48384216547348) (lf 48384216547348)) (lf 3293461)) (node (node (lf 253963) (lf 954862083894837300) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1130494776941264932) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 111063426596926) (lf 15101305051) (lf 15101305051)) (lf 954848888546885643)) (node (node (lf 117110136348821) (lf 8855392024062220468288) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1103512763743715396) (lf 101716973625493) (lf 101716973625493)) (lf 1621357445551800420) (lf 1080987063388209163)) (node (node (lf 121506572230805) (lf 1026940568653824090) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119024) (lf 909808497984700428) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9224480056518695862450) (lf 8265123213309972791320))) (node (node (node (lf 4630814725) (lf 8265060173910305767468) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1130488178931875862) (lf 12416589991) (lf 12416589991)) (node (lf 1827027) (lf 111062083256352) (lf 1827027) (lf 1827027)) (lf 3227943)) (node (node (lf 3288473609) (lf 8855464075059188760628) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1130507971215212582) (lf 16040452263) (lf 16040452263)) (node (lf 12913153249393756454942) (lf 118754235842640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 981883680853491719)) (node (node (lf 48929945346069) (lf 1080969471202213952) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 134706147213416) (lf 12416622745) (lf 12416622745)) (lf 62129856929871) (lf 8412417942723020161048)) (node (node (lf 6375858207) (lf 1080987063388291168) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 7969732107153134878732) (lf 125908377247941) (lf 125908377247941)) (lf 2056379) (lf 1116976278525526040))) (node (node (node (lf 1188959098322862084) (lf 8855419034664868462636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 134700509429786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564368537) (lf 828753601907441700) (lf 14564368537) (lf 14564368537)) (lf 3342661)) (node (node (lf 10403094675) (lf 9150503897146556252218) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1103489672657010736) (lf 12953460911) (lf 12953460911)) (lf 123709958095064) (lf 918839882200645643)) (node (node (lf 972878684850667656) (lf 8855464088253328293964) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 101164196823048) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 62129856913489) (lf 7084360455804573614104)) (node (node (lf 87045020344130017658339344) (lf 1103472077786349576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388872717) (lf 76972793921548) (lf 44535388872717) (lf 44535388872717)) (lf 17249018097) (lf 8412553052910864777244))) (node (node (node (lf 95117487743109) (lf 8855274923874838855732) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309580) (lf 137999849668640) (lf 26391299309580) (lf 26391299309580)) (node (lf 16711884953) (lf 1071947978161913894) (lf 16711884953) (lf 16711884953)) (lf 3285391)) (node (node (lf 46732801122309) (lf 1026922976736215098) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 134706147819630) (lf 3959857203) (lf 3959857203)) (lf 57181383442500) (lf 1008922871206674443)) (node (node (lf 837756402579759250) (lf 9150593983432754987092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691405471) (lf 972878683709308936) (lf 106115691405471) (lf 106115691405471)) (lf 811091) (lf 8043645190834743672856)) (node (node (lf 15235080355) (lf 134699569905676) (lf 15235080355) (lf 15235080355)) (node (lf 12396716465226540220432) (lf 738672804677025814) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335443) (lf 7084387488397454164012) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 134702523645972) (lf 15369281669) (lf 15369281669)) (node (lf 9003002018649834406084) (lf 972859989864153110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293463)) (node (node (lf 647215) (lf 8265123228703135580212) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 134701180911652) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 1071961177267748926) (lf 15101305045) (lf 15101305045)) (lf 85769020735499)) (node (node (lf 7822230220957885309074) (lf 981890278728876096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 16443326568) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7382851626) (lf 1080989262411497483)) (node (node (lf 990878240020267148) (lf 119853881802842) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570601027) (lf 666609717644263436) (lf 5570601027) (lf 5570601027)) (lf 2007221) (lf 8412724187497681911832))) (node (node (node (lf 10000375941) (lf 9150503889449974857772) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1130496975025029142) (lf 11879620745) (lf 11879620745)) (node (lf 1108007568621060246) (lf 12348686368) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162411)) (node (node (lf 5436219409) (lf 1116991671688282164) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 134701315325990) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070879) (lf 999917871512141912) (lf 14967070879) (lf 14967070879)) (lf 98963160465419)) (node (node (lf 18143619751945) (lf 9150666030031676768320) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 6493884492663606050824) (lf 16711688377) (lf 16711688377)) (lf 7449960551) (lf 9150287705672744402968)) (node (node (lf 12819095703) (lf 1080989262411513956) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839556) (lf 909820592612786188) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2105589) (lf 9150359765465805717532))) (node (node (node (lf 1187977) (lf 1008900881645305900) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 1130496975293464602) (lf 102816082649251) (lf 102816082649251)) (node (lf 2040025) (lf 855785095276511268) (lf 2040025) (lf 2040025)) (lf 3293521)) (node (node (lf 12013723795) (lf 954865382698156090) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1103500667773452336) (lf 11879686289) (lf 11879686289)) (lf 140752589652184) (lf 1026926274868150283)) (node (node (lf 50031738724379) (lf 1117004865827848268) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 6272631650169745866760) (lf 1564735) (lf 1564735)) (lf 62129789796432) (lf 8264952076524132401176)) (node (node (lf 87046201075363972919787536) (lf 1103486371437723656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 43985633050636) (lf 972858889278324756) (lf 43985633050636) (lf 43985633050636)) (lf 17248952513) (lf 7822284264148849655836))) (node (node (node (lf 112711552868493) (lf 8412580087702768582708) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 16845832224) (lf 97318390292621) (lf 97318390292621)) (node (lf 51683154083866) (lf 7969849217236121141290) (lf 51683154083866) (lf 51683154083866)) (lf 774702701744422923)) (node (node (lf 117108257235091) (lf 1080966172667363386) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 134702925742142) (lf 12550840499) (lf 12550840499)) (lf 1099008066820260036) (lf 116555346771979)) (node (node (lf 981886983952621714) (lf 9150611997831264501844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299262110) (lf 972852293282758664) (lf 864796144299262110) (lf 864796144299262110)) (lf 2023669) (lf 864774698452910104)) (node (node (lf 1351717) (lf 1103486371706159116) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 999881586956828694) (lf 6107586627) (lf 6107586627)) (lf 3244301) (lf 8855446047466539712540)))) (node (node (node (node (lf 1409359877) (lf 7822284272944942678060) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1103489670777962516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9003002018649834291348) (lf 909820593552310298) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 1433759) (lf 9150566944242804670516) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1103512761596231716) (lf 11879702699) (lf 11879702699)) (node (lf 14832803997) (lf 13557497960) (lf 14832803997) (lf 14832803997)) (lf 837764092583575563)) (node (node (lf 1237015) (lf 1008911876493148224) (lf 1237015) (lf 1237015)) (node (lf 4228177943) (lf 16442523728) (lf 4228177943) (lf 4228177943)) (lf 16175177901) (lf 136347495743499)) (node (node (lf 2214846487) (lf 1117012562409242714) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 6493929530858903093260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 991336) (lf 9150593950447406153752))) (node (node (node (lf 13221666949) (lf 954857685848326188) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 1103486372377247766) (lf 96768164659336) (lf 96768164659336)) (node (lf 66526426865689) (lf 972881979022753824) (lf 66526426865689) (lf 66526426865689)) (lf 3211569)) (node (node (lf 96766755176584) (lf 7822284280641524072506) (lf 96766755176584) (lf 96766755176584)) (node (lf 62126769446929) (lf 138002266669098) (lf 62126769446929) (lf 62126769446929)) (lf 53332690018337) (lf 954865381221548043)) (node (node (lf 101715094462613) (lf 954875278034370636) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 675614716265152520) (lf 1531963) (lf 1531963)) (lf 7449927727) (lf 7822194189957278826520)) (node (node (lf 35736342749209) (lf 9150666049822886068324) (lf 35736342749209) (lf 35736342749209)) (node (lf 14564237449) (lf 855785093665898508) (lf 14564237449) (lf 14564237449)) (lf 2007261) (lf 8264952078723155656732))) (node (node (node (lf 352267) (lf 9150611975841031946284) (lf 352267) (lf 352267)) (node (lf 102266125508770) (lf 1130507970409906202) (lf 102266125508770) (lf 102266125508770)) (node (lf 136904298930389) (lf 855785095410728998) (lf 136904298930389) (lf 136904298930389)) (lf 3342681)) (node (node (lf 1220629) (lf 981886980193992762) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1130534360165761072) (lf 132503030833297) (lf 132503030833297)) (lf 7181492323) (lf 1116998268757737483)) (node (node (lf 85232590957989897410068490) (lf 981901273845153876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592303) (lf 828753600028393480) (lf 4362592303) (lf 4362592303)) (lf 132507192107185) (lf 8855247886883911794712)) (node (node (lf 2885984291) (lf 1103503963624030216) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464460) (lf 909820593149657108) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3195139) (lf 864776897476165660))) (node (node (node (lf 112711552966797) (lf 9150449850652492824628) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 16845979680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066907) (lf 93465468338218) (lf 122610245066907) (lf 122610245066907)) (lf 1008889885857349643)) (node (node (lf 86321931657349) (lf 8412634137495366893632) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 1130525565012131902) (lf 12550824083) (lf 12550824083)) (lf 1099008066820014244) (lf 119853613269003)) (node (node (lf 15944730714125) (lf 1080980466318524500) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 666609712812425228) (lf 35738356162593) (lf 35738356162593)) (lf 2023651) (lf 9150503878454858579992)) (node (node (lf 55528894341157) (lf 137998105182220) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 6493992586751244533782) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 286725) (lf 1116978477548781596) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1103464382010146836) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734814781461) (lf 7010528442413815775254) (lf 46734814781461) (lf 46734814781461)) (lf 3178773)) (node (node (lf 918828892453707908) (lf 8043735278220454035508) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 16442523680) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 96764003221552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 837755296490422283)) (node (node (lf 117110136316053) (lf 8412670166292385923136) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140413874196) (lf 138002266882116) (lf 29140413874196) (lf 29140413874196)) (lf 66527500755045) (lf 1026943867054456843)) (node (node (lf 15944663597068) (lf 1008926170412744794) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691389105) (lf 828743704692031500) (lf 106115691389105) (lf 106115691389105)) (lf 1859795) (lf 954846691000483864))) (node (node (node (lf 4630618117) (lf 864785693569187884) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 134700107366420) (lf 11879637157) (lf 11879637157)) (node (lf 14967054487) (lf 91264834125856) (lf 14967054487) (lf 14967054487)) (lf 3326241)) (node (node (lf 3288473613) (lf 9150593965840568942644) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 134702523793446) (lf 12819226795) (lf 12819226795)) (node (lf 6510338079) (lf 1071961172301447230) (lf 6510338079) (lf 6510338079)) (lf 1080958476085461003)) (node (node (lf 1253401) (lf 8855464081656258527296) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1103512765085892696) (lf 12953526453) (lf 12953526453)) (lf 1957999) (lf 6641530511643681980440)) (node (node (lf 6375596059) (lf 9150612004428334268512) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 8781343810401557757964) (lf 15369674949) (lf 15369674949)) (lf 1121531563521802424) (lf 1080947480969658392))) (node (node (node (lf 1122313) (lf 8412697176895033917484) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 1103500666028621846) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101272277) (lf 118754235842592) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 1812127763) (lf 864793390150582330) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1130534359763107882) (lf 11879702701) (lf 11879702701)) (lf 53332622835744) (lf 102261695397899)) (node (node (lf 972861642219094152) (lf 9150566957436944203852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 32438948806682) (lf 7010456377123196321800) (lf 32438948806682) (lf 32438948806682)) (lf 16108085422) (lf 774702705905336344)) (node (node (lf 53330676293661) (lf 1103464381204840456) (lf 53330676293661) (lf 53330676293661)) (node (lf 14631403723) (lf 999910177346666508) (lf 14631403723) (lf 14631403723)) (lf 901182) (lf 9150395794262824747036))) (node (node (node (lf 81000834017446539126980612) (lf 7084387492795500675124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 137999044902938) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 999900283486847014) (lf 16711950553) (lf 16711950553)) (lf 3228009)) (node (node (lf 46732801155093) (lf 1008908578226700346) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 134704671424600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1876069) (lf 981901273039798279)) (node (node (lf 120409073885339) (lf 1008922871609426004) (lf 120409073885339) (lf 120409073885339)) (node (lf 516155) (lf 882806691161735176) (lf 516155) (lf 516155)) (lf 1153054011731837104) (lf 8855274908481676066840)) (node (node (lf 15235063971) (lf 1103464381473275916) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192783) (lf 7969849205141493235732) (lf 62128917192783) (lf 62128917192783)) (lf 3211529) (lf 954848889755303964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742497772208172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1103472078591655956) (lf 15369347237) (lf 15369347237)) (node (lf 46734747664404) (lf 101165136936982) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 647179) (lf 954862084163272756) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1103478676735262756) (lf 7449485359) (lf 7449485359)) (node (lf 14832853205) (lf 104465953325118) (lf 14832853205) (lf 14832853205)) (lf 981870486713761803)) (node (node (lf 117110136283269) (lf 9150539929242110165056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 16845979728) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1621361844068098148) (lf 1117015860944044043)) (node (node (lf 121506572230797) (lf 1026940568922259546) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441922744) (lf 666609716033650700) (lf 140750441922744) (lf 140750441922744)) (lf 2040053) (lf 981868288764755992))) (node (node (node (lf 9463472261) (lf 8412634126500250615852) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 134700240994326) (lf 11879637129) (lf 11879637129)) (node (lf 2023647) (lf 104465953177632) (lf 2023647) (lf 2023647)) (lf 3260711)) (node (node (lf 5435957257) (lf 9150611980239078457396) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 138002266636326) (lf 16040583343) (lf 16040583343)) (node (lf 15101321435) (lf 1071975465952673872) (lf 15101321435) (lf 15101321435)) (lf 1008905279020367883)) (node (node (lf 18143619768329) (lf 1116998268758048832) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 5460866824533992112136) (lf 16711622837) (lf 16711622837)) (lf 7584211047) (lf 702645111598841880)) (node (node (lf 10671579287) (lf 1117015860944126048) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 828753600296828940) (lf 117111747289221) (lf 117111747289221)) (lf 2105595) (lf 9150666008041444212760))) (node (node (node (lf 1188963496369373188) (lf 9150566939844758159404) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532267569981440010) (lf 137999044313114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843417) (lf 909820594223398948) (lf 1843417) (lf 1843417)) (lf 3178833)) (node (node (lf 12013707411) (lf 8265096210403906191418) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 138002266718256) (lf 16174686383) (lf 16174686383)) (lf 1153045214564942040) (lf 954868679756480523)) (node (node (lf 972878684850651272) (lf 9150611993433217990732) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078618) (lf 855758700152094728) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129856913457) (lf 7527082313574408159256)) (node (node (lf 87046200935750735069642768) (lf 1103473177297993736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5369339972) (lf 1071933684510949388) (lf 5369339972) (lf 5369339972)) (lf 17249018081) (lf 837755299711893532))) (node (node (node (lf 112709673787525) (lf 7822284277342989189172) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741830492172) (lf 134701985955872) (lf 24741830492172) (lf 24741830492172)) (node (lf 1794139) (lf 7969786166841337839658) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 9150611983537613340730) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 138004682702958) (lf 483379) (lf 483379)) (lf 57181383442468) (lf 1026937269984591879)) (node (node (lf 981871590655615122) (lf 1026937270118940756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144299262110) (lf 101164197412872) (lf 864796144299262110) (lf 864796144299262110)) (lf 811059) (lf 8265006119719660945432)) (node (node (lf 12013887651) (lf 1103473177566429196) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 747680004065984534) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326217) (lf 8412724189696705167388)))) (node (node (node (node (lf 10872832132) (lf 837764095804915756) (lf 10872832132) (lf 10872832132)) (node (lf 99517413499013) (lf 138001058529300) (lf 99517413499013) (lf 99517413499013)) (node (lf 9003002018649834406036) (lf 8781623039076013375510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 8412697181293080428596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1103500666968145956) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 111063829250116) (lf 15101305037) (lf 15101305037)) (lf 1080949679992307723)) (node (node (lf 7822230218758660702340) (lf 981890278997311552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296204436) (lf 16845979752) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7181451306) (lf 1117018059967332363)) (node (node (lf 120956816359564) (lf 1080983764853375066) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 8781316788803793485836) (lf 1613893) (lf 1613893)) (lf 2040055) (lf 1008889886260592664))) (node (node (node (lf 11074117765) (lf 8043735273822407524396) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1103478675795738646) (lf 12416491657) (lf 12416491657)) (node (lf 1777753) (lf 118759604551712) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 9731940489) (lf 1080962874132480052) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1130534359494672422) (lf 62126769446959) (lf 62126769446959)) (node (lf 123160269373598) (lf 1071975465952804952) (lf 123160269373598) (lf 123160269373598)) (lf 1080962874132037643)) (node (node (lf 48930482233365) (lf 8043735291414593568844) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184537) (lf 6051207670890045292552) (lf 136902151184537) (lf 136902151184537)) (lf 7449960527) (lf 6641602569237720039448)) (node (node (lf 14966579351) (lf 1117018059967348836) (lf 14966579351) (lf 14966579351)) (node (lf 1777861) (lf 7969759128750899150860) (lf 1777861) (lf 1777861)) (lf 2105581) (lf 6862999529118679597084))) (node (node (node (lf 1253513) (lf 8855446056262632734764) (lf 1253513) (lf 1253513)) (node (lf 837765199746654370) (lf 1130500273828397082) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1777817) (lf 101166076461092) (lf 1777817) (lf 1777817)) (lf 3342673)) (node (node (lf 12013756563) (lf 8855392020763685584954) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1130525564072607792) (lf 16174686381) (lf 16174686381)) (lf 1859683) (lf 105559961894923)) (node (node (lf 85231410240267290920763402) (lf 9150666036628746534988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 6493992579054663139336) (lf 4362592315) (lf 4362592315)) (lf 62129789796400) (lf 8412526029114077249560)) (node (node (lf 87046201075363972785569808) (lf 1130507969201946632) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 112713566560397) (lf 909817294614724628) (lf 112713566560397) (lf 112713566560397)) (lf 17248821441) (lf 8265006121918684200988))) (node (node (node (lf 95118293049477) (lf 864790091347263540) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 134702925594656) (lf 95119232770189) (lf 95119232770189)) (node (lf 6308978714) (lf 8191210146121038413866) (lf 6308978714) (lf 6308978714)) (lf 864774695634010123)) (node (node (lf 99516339626131) (lf 1116994970223198266) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 138001460625470) (lf 12148170915) (lf 12148170915)) (lf 1099008066820260004) (lf 1117009263874179079)) (node (node (lf 1286173) (lf 116555346919508) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 8781623031379431981064) (lf 105565935485086) (lf 105565935485086)) (lf 2056437) (lf 8855301930079440338968)) (node (node (lf 29140078338083) (lf 1130507969470382092) (lf 29140078338083) (lf 29140078338083)) (node (lf 6107586579) (lf 82470351667222) (lf 6107586579) (lf 6107586579)) (lf 3260685) (lf 9150593952646429409308)))) (node (node (node (node (lf 2483101701) (lf 8043645201829859950636) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 138002266488852) (lf 1368103) (lf 1368103)) (node (lf 14967054547) (lf 909831588668751898) (lf 14967054547) (lf 14967054547)) (lf 3178785)) (node (node (lf 11678236816) (lf 8412724202890844700724) (lf 11678236816) (lf 11678236816)) (node (lf 11879702695) (lf 1130534359360454692) (lf 11879702695) (lf 11879702695)) (node (lf 14832738461) (lf 130855441203310) (lf 14832738461) (lf 14832738461)) (lf 864785690750451723)) (node (node (lf 10256524826167014998022) (lf 1008911876761583680) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4161159206) (lf 134706147213392) (lf 4161159206) (lf 4161159206)) (lf 15906676941) (lf 131948912394251)) (node (node (lf 4228128799) (lf 9150666044325327929434) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 909809597496344588) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 991320) (lf 1026904284770107416))) (node (node (node (lf 13221798021) (lf 954857686116761644) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 1130507970141470742) (lf 101166211170440) (lf 101166211170440)) (node (lf 66526963769369) (lf 999903577189629984) (lf 66526963769369) (lf 66526963769369)) (lf 3244337)) (node (node (lf 1204243) (lf 8043645209526441345082) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 134701583564842) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332689952801) (lf 981886979388424203)) (node (node (lf 101715094462601) (lf 8855392030659290234956) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 675614717875765256) (lf 34638576050203) (lf 34638576050203)) (lf 1966319) (lf 8043555118842196099096)) (node (node (lf 53330676293663) (lf 131948912394342) (lf 53330676293663) (lf 53330676293663)) (node (lf 14497120392) (lf 111063023583244) (lf 14497120392) (lf 14497120392)) (lf 1941725) (lf 8412526031313100505116))) (node (node (node (lf 1155085) (lf 1116987273641771052) (lf 1155085) (lf 1155085)) (node (lf 102266259726498) (lf 138002266538010) (lf 102266259726498) (lf 102266259726498)) (node (lf 123709622493337) (lf 882806693175001126) (lf 123709622493337) (lf 123709622493337)) (lf 3162463)) (node (node (lf 29139004465171) (lf 981886980462428218) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 134702926594110) (lf 12953460881) (lf 12953460881)) (lf 7181459523) (lf 1026932871938015243)) (node (node (lf 102815008792731) (lf 981901274113589332) (lf 102815008792731) (lf 102815008792731)) (node (lf 532543) (lf 747672310303211528) (lf 532543) (lf 532543)) (lf 141303419363505) (lf 9150395792063801491480)) (node (node (lf 2886000675) (lf 134699302060040) (lf 2886000675) (lf 2886000675)) (node (lf 1062970472097415308) (lf 909823891684589588) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3252619) (lf 9150449837458353291292))) (node (node (node (lf 774704907479523460) (lf 8043699249423435006004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693907620) (lf 16442327072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610245001371) (lf 1071950177185366058) (lf 122610245001371) (lf 122610245001371)) (lf 83569729011723)) (node (node (lf 99516339658901) (lf 918839884214009920) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 134702925938750) (lf 1482805) (lf 1482805)) (lf 61029942616103) (lf 119853881704459)) (node (node (lf 18143888187405) (lf 1117009263874359380) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584112) (lf 6051198665889813790732) (lf 4362584112) (lf 4362584112)) (lf 2023635) (lf 8043735262827291246616)) (node (node (lf 11611185315) (lf 1103500665357533196) (lf 11611185315) (lf 11611185315)) (node (lf 1794259) (lf 7969732112650693017622) (lf 1794259) (lf 1794259)) (lf 3244303) (lf 85769021341724))))) (node (node (node (node (node (lf 155655) (lf 9150666010240467468316) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 1130485979774369812) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933972254741) (lf 855785094336987158) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 139275) (lf 8265096207105371308084) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 138004682096672) (lf 3288719403) (lf 3288719403)) (node (lf 9224362949183415074970) (lf 972874283515314224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 864776894657298443)) (node (node (lf 99516339626117) (lf 954868680964603968) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557064724) (lf 134703328395332) (lf 3557064724) (lf 3557064724)) (lf 66528037642343) (lf 123152148201483)) (node (node (lf 17594132365324) (lf 8855446081551400173658) (lf 17594132365324) (lf 17594132365324)) (node (lf 141300197695665) (lf 7010429357724455305228) (lf 141300197695665) (lf 141300197695665)) (lf 1859763) (lf 8855392002071987912728))) (node (node (node (lf 2483200005) (lf 9150449846254446313516) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 137998642249748) (lf 12416508069) (lf 12416508069)) (node (lf 2023641) (lf 972868784883023904) (lf 2023641) (lf 2023641)) (lf 3162407)) (node (node (lf 5435957261) (lf 1026919677932896308) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 138001058676774) (lf 16040452267) (lf 16040452267)) (node (lf 6376087631) (lf 8191327250706466537534) (lf 6376087631) (lf 6376087631)) (lf 1116987273641295883)) (node (node (lf 18143619768341) (lf 9150611986836148224064) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703129) (lf 134705073422430) (lf 106115288703129) (lf 106115288703129)) (lf 62129856929895) (lf 7084252369413516525592)) (node (node (lf 4228112407) (lf 1080987063388258400) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 111060069908492) (lf 14295801989) (lf 14295801989)) (lf 1153058410180837560) (lf 1116976278525493272))) (node (node (node (lf 9739988966106397196292) (lf 981879283612598316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 134700241584150) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777877) (lf 1071975465952673824) (lf 1777877) (lf 1777877)) (lf 3178821)) (node (node (lf 5570224147) (lf 8855301948771138011194) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 134702523875376) (lf 106114751783085) (lf 106114751783085)) (lf 53332220182560) (lf 1080966172666970123)) (node (node (lf 972878684850667668) (lf 1008918473831350348) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 738665108095631368) (lf 105015911211163) (lf 105015911211163)) (lf 1958062) (lf 9150359763266782461976)) (node (node (lf 35736342700049) (lf 1130488177992351752) (lf 35736342700049) (lf 35736342700049)) (node (lf 1786059) (lf 111060070498316) (lf 1786059) (lf 1786059)) (lf 770110) (lf 7084387479601361141788))) (node (node (node (lf 81000834017453136196747268) (lf 8264979113515059462196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 1130534358689366042) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272217) (lf 101166210678822) (lf 15101272217) (lf 15101272217)) (lf 3309929)) (node (node (lf 29139004465157) (lf 8855446063959214129210) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 134705074077790) (lf 1466419) (lf 1466419)) (lf 57731139264549) (lf 981901273039798283)) (node (node (lf 120409073901723) (lf 1008922871877861460) (lf 120409073901723) (lf 120409073901723)) (node (lf 516143) (lf 111063023550472) (lf 516143) (lf 516143)) (lf 140753663541424) (lf 9150422813661565763608)) (node (node (lf 11476983971) (lf 1130485979237498892) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 8781623037976501747732) (lf 62128917192781) (lf 62128917192781)) (lf 3227913) (lf 954848890023739420)))) (node (node (node (node (lf 1204357) (lf 810742498040643628) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1130494775867523092) (lf 12148056197) (lf 12148056197)) (node (lf 48384216432660) (lf 7969849206241004863510) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 385055) (lf 8855392017465150701620) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1130507971080994852) (lf 3154468903) (lf 3154468903)) (node (lf 14832853197) (lf 972881985465417790) (lf 14832853197) (lf 14832853197)) (lf 1026906483658555403)) (node (node (lf 6641530511650192507012) (lf 8265123235300205346880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 138003206455384) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7382851682) (lf 125351171489803)) (node (node (lf 120956816408724) (lf 8855464095949909688410) (lf 120956816408724) (lf 120956816408724)) (node (lf 140750441922736) (lf 7969660049559096819724) (lf 140750441922736) (lf 140750441922736)) (lf 2007269) (lf 8855419023669752184856))) (node (node (node (lf 10000343173) (lf 918828888829296684) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 1130493676490096662) (lf 12416508041) (lf 12416508041)) (node (lf 1826967) (lf 107764488110112) (lf 1826967) (lf 1826967)) (lf 3309863)) (node (node (lf 3288604689) (lf 98963160875060) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 134701315129382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123710025195679) (lf 122052770775120) (lf 123710025195679) (lf 123710025195679)) (lf 1026919677798285323)) (node (node (lf 48930482233367) (lf 1080969471202246720) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614280857) (lf 6051162634893771505672) (lf 136901614280857) (lf 136901614280857)) (lf 62129856897103) (lf 702645111867277336)) (node (node (lf 12819095707) (lf 9150666047623862812768) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 909818393589497868) (lf 125907840311429) (lf 125907840311429)) (lf 2056429) (lf 8264916049926136627228))) (node (node (node (lf 1188963496839159814) (lf 8412724198492798189612) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102816082665643) (lf 1130493676758532122) (lf 102816082665643) (lf 102816082665643)) (node (lf 16711950553) (lf 7969759141945038684196) (lf 16711950553) (lf 16711950553)) (lf 3244369)) (node (node (lf 14161191059) (lf 8412670162993851039802) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 134701986218032) (lf 132504104607919) (lf 132504104607919)) (lf 140752589668572) (lf 981890277923356683)) (node (node (lf 1269787) (lf 1080976068271980620) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 74773770272776) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 62129856716849) (lf 7822230218754297856024)) (node (node (lf 87046201075363972919820312) (lf 1103478674856214536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5369339916) (lf 101165002129428) (lf 5369339916) (lf 5369339916)) (lf 17249018049) (lf 8855274910680699322396))) (node (node (node (lf 95118293082253) (lf 8043645206227906461748) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 138000520839200) (lf 26391299260428) (lf 26391299260428)) (node (lf 52232909905947) (lf 855785095679164458) (lf 52232909905947) (lf 52232909905947)) (lf 3187075)) (node (node (lf 86321931657363) (lf 102261695758394) (lf 86321931657363) (lf 86321931657363)) (node (lf 417827) (lf 1130511271360757822) (lf 417827) (lf 417827)) (lf 55531914428452) (lf 1026937269984591883)) (node (node (lf 981886983952629915) (lf 1026937270387376212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105565935583406) (lf 855758701360300040) (lf 105565935583406) (lf 105565935583406)) (lf 679987) (lf 8412580072309605793816)) (node (node (lf 15235113123) (lf 1130494775330652172) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 101165136347158) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 1008892085283848220)))) (node (node (node (node (lf 1089541) (lf 9150422824656682041388) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 1103486372243030036) (lf 125905692565637) (lf 125905692565637)) (node (lf 9002984002601856041108) (lf 999883785980084250) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 1302673) (lf 981883681927544884) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 134701181108260) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 13557497936) (lf 15101304989) (lf 15101304989)) (lf 1116978477548142603)) (node (node (lf 7822230220957683957892) (lf 9150566950839874437184) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228276263) (lf 138004682850414) (lf 4228276263) (lf 4228276263)) (lf 16175177957) (lf 7114375179)) (node (node (lf 1302559) (lf 1117012562409209946) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 6051207673089068548108) (lf 55531042086981) (lf 55531042086981)) (lf 2039929) (lf 1008889886529028120))) (node (node (node (lf 13221601413) (lf 8265096202707324796972) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 1130500273559961622) (lf 12416589961) (lf 12416589961)) (node (lf 66526963769429) (lf 12348882976) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 11879456909) (lf 1116991671688314932) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 1130500274902138922) (lf 35737416605713) (lf 35737416605713)) (lf 1843297) (lf 1116991671687872523)) (node (node (lf 48930482233353) (lf 8265096220299510841420) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 828744803935240200) (lf 16711622809) (lf 16711622809)) (lf 7449960495) (lf 7084324427007554584600)) (node (node (lf 14966841503) (lf 1080989262411546724) (lf 14966841503) (lf 14966841503)) (node (lf 1613961) (lf 909823891147718668) (lf 1613961) (lf 1613961)) (lf 2105565) (lf 7084360458003596869660))) (node (node (node (lf 106507) (lf 9150593961442522431532) (lf 106507) (lf 106507)) (node (lf 95669055742114) (lf 138001058578458) (lf 95669055742114) (lf 95669055742114)) (node (lf 16711884953) (lf 828755801064947750) (lf 16711884953) (lf 16711884953)) (lf 3227993)) (node (node (lf 14161240211) (lf 9150539925943575281722) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 134701986414640) (lf 106114751766673) (lf 106114751766673)) (lf 6913040483) (lf 105560230330379)) (node (node (lf 85232590831888008332066826) (lf 8265123246295321624660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 828752500516749320) (lf 35738356244511) (lf 35738356244511)) (lf 62129789599792) (lf 810731502655930392)) (node (node (lf 1335331) (lf 138002266390536) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 828753600833699860) (lf 130305886871693) (lf 130305886871693)) (lf 1157561459784024256) (lf 8412580074508629049372))) (node (node (node (lf 112710479093893) (lf 864790091615698996) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 138001460477984) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107578394) (lf 111062083567658) (lf 6107578394) (lf 6107578394)) (lf 954846689523597323)) (node (node (lf 117108525670547) (lf 9150666026733141884986) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 1103500668712976446) (lf 12148170899) (lf 12148170899)) (lf 1099004218327990436) (lf 1117009263874179083)) (node (node (lf 18143888236565) (lf 1080980466318491732) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 5534689831825006821388) (lf 105015844126878) (lf 105015844126878)) (lf 2007251) (lf 9150449835259330035736)) (node (node (lf 55528894275619) (lf 138002266423308) (lf 55528894275619) (lf 55528894275619)) (node (lf 1745107) (lf 1071939182068498454) (lf 1745107) (lf 1745107)) (lf 3326221) (lf 1026906483793362972)))) (node (node (node (node (lf 4630585349) (lf 8265006130714777223212) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 134700107169812) (lf 6912598055) (lf 6912598055)) (node (lf 1777875) (lf 101166075904032) (lf 1777875) (lf 1777875)) (lf 3211553)) (node (node (lf 1187857) (lf 1008905279423381556) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1130496976098770982) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 118759604682840) (lf 1826911) (lf 1826911)) (lf 954857684640038923)) (node (node (lf 10268893331) (lf 9150593972437638709312) (lf 10268893331) (lf 10268893331)) (node (lf 4161159190) (lf 138004682096720) (lf 4161159190) (lf 4161159190)) (lf 15906676909) (lf 136347495776263)) (node (node (lf 6375612447) (lf 1026943867188707424) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 6272586616372495335436) (lf 14295867589) (lf 14295867589)) (lf 1153058410315284696) (lf 1026904285038542872))) (node (node (node (lf 73735) (lf 8855392013067104190508) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 1103489670912180246) (lf 101166882275464) (lf 101166882275464)) (node (lf 1549304248486494232) (lf 111063828299808) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3260721)) (node (node (lf 1543675923) (lf 8265006138411358617658) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 138000118448170) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332287299617) (lf 1026922976333217803)) (node (node (lf 119309428007063) (lf 8412697194487219961932) (lf 119309428007063) (lf 119309428007063)) (node (lf 34088820293674) (lf 8781325793804024987656) (lf 34088820293674) (lf 34088820293674)) (lf 16108085422) (lf 8264916047727113371672)) (node (node (lf 35736342732825) (lf 136347495776358) (lf 35736342732825) (lf 35736342732825)) (node (lf 14631403723) (lf 909831587729227788) (lf 14631403723) (lf 14631403723)) (lf 1153058959936815324) (lf 810733701679185948))) (node (node (node (lf 42334217805837) (lf 1080958476085968940) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1130522264061280282) (lf 1417261) (lf 1417261)) (node (lf 16711885013) (lf 111063023796262) (lf 16711885013) (lf 16711885013)) (lf 3277151)) (node (node (lf 46732801122323) (lf 8855419042361449857082) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 138001461477438) (lf 16174817457) (lf 16174817457)) (lf 7181459491) (lf 112157300195339)) (node (node (lf 120407194837147) (lf 8855419056655101018196) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 6494019600652427411464) (lf 4362592303) (lf 4362592303)) (lf 140753663541484) (lf 7084387477402337886232)) (node (node (lf 11208532131) (lf 137997836943368) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 855785094202769428) (lf 6376005711) (lf 6376005711)) (lf 3260675) (lf 8265060165114212745244))) (node (node (node (lf 918820095555379332) (lf 8265060178308352278580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907596) (lf 16844980256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410684874907) (lf 855785096081817648) (lf 120410684874907) (lf 120410684874907)) (lf 1116976278524854283)) (node (node (lf 117108525703317) (lf 9150503900445091135552) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 138001460822078) (lf 29140480991253) (lf 29140480991253)) (lf 61029808365607) (lf 1080983764853276683)) (node (node (lf 144131132739452940) (lf 9150666041026793046100) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4362584096) (lf 6124985642184786214924) (lf 4362584096) (lf 4362584096)) (lf 2023603) (lf 8265096191712208519192)) (node (node (lf 12148056227) (lf 1103503963892465676) (lf 12148056227) (lf 12148056227)) (node (lf 1728659) (lf 828753600967917590) (lf 1728659) (lf 1728659)) (lf 3260687) (lf 1080949679992913948))))))
set_option maxRecDepth 524288 in
private def p25399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c6ce4859878e2bc240acb030a9e2bd2361c5ad06ba0e3c315464185d60d12315c5ab06ca23122bac2af1b1a360c52a42af855e15d46c682af0aea16ac1b7838514ad15d631583650c820ac457f837d0b0215d411885af09ea1b0c412892305aa24bc28189288d870b4419982df10be216428488608c8318ac1b28ade8c5716ac40a82d505a20b1446286410c5616ac47985750b0216bc11884f511d60d7457f850311dd19062d58373035e1b0a157c6411b1a19041578d890d87295c5268d910b5635b411b8d5b14561d8a320c2af1b1216ac36186410b5a0e32361c2b10aea16042d785ab046213d4475863b118a0ccc19282df11ea21a454c88f28c770d741be42af9b1216ac69082af0c762b24361835d11891b0e2d6838e8c7716ac2d6863b138e0d7415b82b304be0dc468f85ab0d8a1b0c51e8ab91b3e09841318aab151e27d40ee82351b1e09344ea8a190c6e364c094866d0bce011a4e3c5ad0b560e2c320c8c50c570d7456f42af94ae29546c48d2114b616ac2d6862b055e293c1308a53054e190447982b90c770e3c46242af9b12348452d8a550c5616ac12f8227046a271c0558d9b14a2296c52a828b0b561b1452982af03ba093431a86710c760d7416185490a7918ae14585ab1b121b14361825f04b2294c1308d95149e271c11380ab14a229940ee824d0c6e18d433686710c5618ec6ac835d09fa0b0c533853f8a9214fa690c25f0b5634846c88d8d14a6295c6b68d5b1b2a1d8c5268a2b945604b44e34da195be367e113822b151e09845644d9d9a762bc21b8c5ab06e1366e0f0825a9b3306bc1bb437184b60964009809b06e12a660fd85091531365e17683409b2b08dc11a8a5504c2293a68fc1ad1a3d363e2d485ab1b1d364e2d485ab0032006c4fa8a191b1f032c0c481709b1b36442d581af1b1a363c1b94d91855a0a7c2ee4d8f835e16ac6aa82cb06ed36360d785ab056217746c5c2ad06ed362617683650681361e17583409b0b0fc42b84d83856216b42d785dd1b030ab46bfc5690a85357e05a8d5e9afb032c6974d7b812e34526bcc1b3024518ce33786329aef16a46b8c3c7157535a63108d4f8cda179a58ac12d03952c1605e80c51ae117762ee8d431ad117766a785dd1a2635542d785ad1ada2c1411a85611a7629044eb8b150a9a13f43d2812d14f535d61758300960b35546a18d130b5e16b42b08b051ae734ec5484b058b0215d42d784f5047616a41e38b150a9a13f44d984e9076e2c126b8cd2f14a135be1e38aac9adb16ac198836e9ad7153427e89bc8bbb350c2ee8d699a762ab22f8c6710be1346e68d82be8bbb344c2ee85a909fa0f1c58a4d41806a01f22eec5a9078e17746a08aba8bbb06cc6898d551a8617726b3c05b008607746ac824b0c5219c431a4d65808635622eec05b085e16a41e38d1f051a29745568b11008635641f181a50c5617742fe809501662c322f7c5f90cde17ba6b1c037010135860528267057d357e016807c9abb17f404a4d41836635026adc1b31a5135660ee822094df02a45374d418b5635026abc2a504b935562d483c71599354e2a787a50a661ea2300c601012935462f886710c75350e6a182271a9f16b42d5839106dd3536336860e8c8316bc2d685608c03180416085e18bc219026a5c3c71481352602c805b14a52036299880c9a8f19bc3064d35808234d26a2c041003a02a40968047012a345e68b85e28c3719ac30d4d438552350c68985ab0b520dbc1bb8379032e06dc0d983c715762904020829300b62b345488a7b1622098405783e31a39350e2d581e704b934de2d58d369a830a941bb46278cde189a69fc6710c2d34f614181e104b934ee2d483c69a7316ac2d4816e9a6f0e141b74d35818a34ce04a85fd1a631774307811c9a5f06bc1b84d2d8192048a695c6110cd618b2303c61f0ce2181a694c5ab06ed349e26c850e9a4b02c40e5462f8c5e02542f086009a4716ac1b74d1f8b5616a468f4d218b560a9412c4d1f81a205ca68ec2bd1a37025468cc6391a2f19bc2fc4d15806601f2689c5a9078e2c5a688c09701320dda687c21112950dc62d585a902e50dbe1b8809b06dd34362c8839f0932104a685c5910892168a0f5c1e903d6162a2cfc58d08be167a684c2dd0721341e2b784729a0b054c0c04d0385620df2680c58d0b96168267fc58d0b96167a67ec1e5002933de2c683f7089233da67dc3f108e533d607e8cf499f307241bf4cf78216105267ac58d05e60cbc1874cf38b220fdc225849b01fe1052678c1c506fd33be2c6859e85c716ac1a6834f05f2095a167c2e3059e0272676c01309c533ae24e8ce980e20642673c2a504a93396151825699c7163c27985bd082533861ae831c83c7078c0f0835099bf0d341a881e112ab0a9412b494f86120334087494b8b260c9418649499292252c281850912a1252e4aa8505129d25264a6894b0a0e25222d3c5cd0b4d0d462d5835099bb19ac3084cdb85e60c320f2c1e303ca162a66cc5950b3d335e2af856919ab0a8404e4cd38b9e169a32ec66f0cb933460648110999f11942d34ccd8b1a169a665c66f0c9933261508544998f164c10884fa840f08641038014998b10f42ce4cc3893a16fa660c2a704b132fe24a85be81af035c0b64cbd87f6005265dc4610eb532e61768355067d32de0f382a30445) (q (ReplayFast.packedGroup 6 0x25430885fb0ce218d412684db062d18b618d8aac80c3069402c8d3b161a0f7c030461986ee2bc2301c5a9078e180c02385ab1b162bc2301c33d1aee179e153854684ef0a9c12e4061807e16ac53d8abb01522b7c153825d155a078414a8a91012a0074317404794fe16a402383c7118d011e3168a4f036e01842d485ab04ee011c1e38af1067a237429a8d12808f09dc04d8047149e06dc12481b500c2351456f8d49032e00fc2d480950bf619c430b83c7148203140ad833d15e109de13b80468a63180c04a41518b822c42030c047032e16a452781b7036a054413b83c715e20cf45208061007e186213bcadf1aed09261248291052623ba124cadf1572151c40a4151949e06d42f38061008e2b7c6bb809302a2054c0ba85311a8a35240cb817702f234ec5208a1d13ee09dc6bd8a9104be076c12486370cda183c50445e7949e06dc0238adf0c5a179c4f3c815145d179e5278d45008e2b7c6a48197007e16a404a85fb0bfa19c433686350c1e0f1c53d815102a605d40da85311a8a011c56f8d49032e05dc0bc8a09140e279c13b85e6949f011c56f8d771a8a293c3168d130526294c6a481970b520f1c53d8a41025a34d231ec03f0c79294e04d85a90a8e369c6b74a4f836616a43168d6f1b3a17046894a2f95720a4c581407d806e01f22f3ca3313ce28bc6bd81db0bcd282601f812d0239231e6a28a5c902b0a446d64619825a1862315c4bd199518066a7864e8a63355403080470136293c2a18d430c0214c41bd88148a63293c023809b0a86350c2d6838f0c0218ac56f8a091a2635140238adf1a92065c01f85311a3918ae04d8543102a0ae4315809b0a86011c56f8529158a098457646018b5a011c04d8a4f0a86350c1c78adf0b56180452988c7125e091c1b28ab894a72b7c1bd8da1157118060238adf0136293c2a18d43141216b41c78d45032e00fc5298d490b561804463892f0a6a299c5814a5386f63672528c5f90129204e1b28812949f16b4507c5af0ad128266cd828b1571011e04d8547008d280e68c82c291b30cf446c460d8c1a0a5c14c8aaa8c1b2ad414a8b02808f344c306804713eb16a46b749ef878e297231ec0950c5f17e433785e30095011e2d4804703660f1c2e08af0862f0c5c2b8462d8136151a308c62f0441011e0238d4a8c1b011c0da8d4a80c316a46d2404780c20c6c306804714ed18360238d23013629cc1c2860d0a8e2a1a306c5250bb9179e12f82488a5f0f1c586406194d6011e0308db1008e2c146db4363807e36f40274047825a02a401f83630c4219b42f3860f008e04b40cb803f000604721b1c363036e04b40548197007e074c0e581750c7a1834308866f0cd6178c31c85ff0c5a011c00b8001000a00642978ad5097a2b42297c197012e026c14482bd05860254110825f0a9214bc03e8543140518f60cb80a9025a072c0ba81d30c7a16b42d5836f06c60e440db8d45007e27bc5278a610976297c08e80bd017e282401c830b0282043a31ec5ab06c604b40548d45013600fc18c85e30bce19bc336860d0c7a27bc52a8289057a097c130825914a527be0cb80c502390d8e69b8daa863300fc6b640619a8a36c409680a9032e026c01f89f514a22aac02c80c5063201844f7836302ea05dc5078d7b04be2bbc54f8291067a36e413b8a8b03b6092469886369b7335145288aab153e0cf45078aa70b5a16bc2d5838f04fa0c2c181886495df097c01f8d8d04ea2a8c545828b003a0af40238a5b9a9e18f21b1c06113de35145288db1025a02a40cb809b007e16ac0e586190c460d8c19e866b153e18fc12c8d8d04be0af455140619a8a294402c8db1025a02a40cb809b007e16ac0bc81cb0c32188c19e866b153e17d412c825f0032018230cc0c500b218624facd45025a02a40cb803f0636296c06289f502ea36ec0e549f58636025c6df80170032007c4fa8aef00fe0f545784db186f236e46d84dbf9a8a296c062812d0152065c01f80491b7b178c337860d023936ee69886209b7335142d5836f0636296c0628db7825a065c01f811d0c1a19bc2f1812d1b6b02a46d9c03f009d36c61bc85ab06de0d74555461982aa34c430c4d6d803a011a54ecac51ada2a726b8c5a900b635c26cdc291050e2b22515c03f145529fe05480ad14fd35160d885a91a8a35be1e38b109a8b366c2d48d451add36be01f801f0091351604d8d4507c6151c6894dad85322b126d5cd3b15c135ce1bd82c29a8b026c6a28d731b3f077c1114d45835e367456f8d7700b6367c0cb85a9052235146d24aed953a089c5764da9897a0fb26d3c3e31a2536961e38a7a9b37366c6cf4da386ca1ae26cfcd1f1a9716a46a54d9b863606bc6ce4a3795920c6c51b4d958542151a533cd9514cd35b60f08d6c9b2b0cf456246498cda19226c9c1e104fd363e0648d789b1b16ac13982588bdf17bc04a4ccb812a0fb466585f89b070a842af4ab7956e0cf45644d6d8b5609c412d4d5b9ad2072a6acc03f014201840248d419a9e17ca690c29f06e5345e02d824895ff0d641be4adf8b56295a54ccd4d0c412a3e21a84cc94cb195432285f684ef02dc13b8d4094af079c151825c949b293407080e50fcd29363c280e90e5d28ae68b804894330fc421d840a938f114426646c3824e0c0a2bac2eb06050abe15785750d8523be2a38b028d87) (ReplayFast.packedGroup 6 0x23760558db291b70684062811c918f0ab404e40d38026034c187821a86db0cec1bc836c8ccb178c6a38664917b353c0254859855a0dd240ac5cb19991f1e1d083d8809f00fc02743eb80ae0faa308c0430c2119c605683e88cdf0f7c6d4466d851635ca335c0571ab119a62c68cd88ccf16ac66f466583362822331c28f1acd19862c68cce809700fc025404d807e0132024c03f0091055602c815480cb015c032406780ae019a125c05b0495055e02c815682b301640ac411d80820472031c05700c5197e1f383cc82e716340b9465b8cda199232bc66d0cad182633686088cb319bc52845d98cde1762322c6450cd1195632286628c97191432d46378c8a195231ac6450c9518be33086668c5b19ac32f46238cd619622efc66b0c45176e33885da801b177c00645db8bb600322ecc5d90019186624d8cf68c2f165468545a78b1a169a307c039129d18362c68cd289eb163c27a43118b260c42189c59306250d362d5834c882b164420a44838b52120a242c5a90909121e2d48486890316a424044f38b1e13ca27dc58f09f513de2c784f689f3163c27c441b8b22106a20bc591082d104e2c884128833164420c430f8b260c3a18ac59306290c362c9830c8b4316342d045a58b1a16922d1c58d0b450d3e2d5834e869716ac1a544898b521222301c13b1b1d17fe2c98cda808f011c4ea45fd808e277a2fdc51d0b7d17e609b81cc809f12fc02745b18a4209f20b9c45319b1056e14580af06f60af2030cae100c2011c4eb822f155a056c578406180c205cc1178ae080c329740308af0849b15441f64095812a153c501406180c216c4556824d162206d451745b18b5a01842d885a9049a1864588422180860882030c5f900c218ba2fcc5f90136150c2d68061141d17e60308abb067a2b342d885a90b5a0e3c53d837b0c3216a42d588bd0b6216b458884a1117e17be22684cc8b5f17fc04a452f8c9a0fa2237c46709a50fae2f7806485870d743e34249859602720d1c2cd013905ce02389d682a302e404e4061808e275c11b8ae0808f01846c885ab008e0ddc030c5a910b216a41e380611a3e068c161824915be01842d485ab008e05cc065815107d6347c40a803f1482287455d801b0252016c51580950c6a2c32161c151140e09220a8c5a910b2011c2d482c3053a05441e38060858716a41e3824980c2347c31641518b6216a42d5815080c3018452e41a3834e29020a8cd3902e6032c0a8809c82b7347c5174151816e0652030c151015602b4568806102a202a4530406180c2054405580a1015a056c2d485ab15a22bd458f8603067a237429988da82b7054405680ab013e011c66a8ad082a314bc0a8815b07c2344c31a8a4914aa16a41e3842f0c5a2bc20adc15108de17740a885ad0b5e11bc2b2806100b200fc2d485ab04920b0c56f89e71b3a068c04a85fd0cda183c0ad854f0b82237c4fa833d118d056e23782c315be279c02c803f1b3a068c04a85fb0ce2185c2fc866f0bc6053c0ad42c38c6e3674237860d00b200fc04a85f90cde18e412481510b5a16bc2b280610b5216ac477854f0586237a477c46f1a25056e533815a849305442d685af08de15940308ac915b6092456f8aa311de170456a48ef885e28da31bc1a3034229ac2178a3c88df05442d685af0ad214f2161c3550585056e0308059007e056a124c5a90b562adc56d88dd0a52237a0a8c151049214bc1f086371a2509260a8829d008e16ac1bb824902a20a742a38af508de23ba124c151053a011c12481a3146509261248151008e0a746944249849223be02388ef13e9231e01f8a308493016401f8151053a092404a85a914de231c42c4a6f8c6e0542463c49f0b82231a0adc15b0006012a535c1a3034a2bea0a8c0470b56293c0a84a61808e0a7c2d58373070a29ca0a8c1510a5f16a4297415182a2011c4774a5f853602720a8c5a914aa054442c4a558b520f7c6b741519b2a183402c81a3007e02542d483c702a2231a002c03f012a17e433785e3009600143084a5385b6027246cc03700fd231e2d685b1099e01842d485ab16522a1c46384bd11b1293e14f8376949316b42d78d80940f16b42d78a06946716ac0cc837714ed0a4622684d280c30a4403089fb893e171a148ca7f0521180e4fd8603157d18d62d685af07c2281c68942919a760184148842f0c5a18dc5198b168c5b18b4520404f809e35a40e942918c6a0a440d1806100b200fc04a85fd0cda183c2178a41018a108408e8131161d281e1558d7e8c6b34ec31a8a0714670f845864a07940e2b7c55d4a31885e28cc0628421023a04c45604a078c6a0a6402c81a3007e02542fe866d0c1e0184503842f145f0c6c5204a07807e10bc51880c5084204740988ab091df16c42d485ad0c33186425a463580c218d458b48c78bf219bc2f18ac515be2ad402385ab153a0a6c18c825d024a004c18d8123149118d631a86378556151a31acd95085e18bc54f831b146518be2d685af054e35fa30cc42109a501862d483c700c1180e14d8d8c80c30184588446f8b822c7a1f5c0ab14dd018669d806107d609346c88af087d7018458b80470b56170430c424d8b822c5a030c5a9078e2c442a382ad1b3a151c155828508de069430180590b5201841e3824c862f02542fc866f0c9a0faa126c03f161a2ab405683df03ba))) (q (q (ReplayFast.packedGroup 6 0xa3c6b24e4d8a3616fa725c12f0336074a724c499150d391e24c83f70831199633283189c8b174c70e4e43893230fa6acc3f7093235626b3c5211acd07660ec8e2a9c830fc42044e3f8a320f0271ec51709e538ee28f85be9c7316547094e3794b60afa71ac52d0b852dae5b5812f166d38ce1ae85c69c6312440b2818e9c5f0ac411d4e2d892216fa715c2890c2138a60ec82970441389e08a810f0936104a45ec3e9117a193a712c0990a8d388e23e83be8ac7158c2da85669c4306fc1bf4e1f9c3e388439580e50fc5388607080e90f01387e3aa87bd01c6222270ec5ab0b7d386e2ea85be9c33117c6864e17892e133a70acdd10ad6143a202c56b080a13ba709c3330b4138462de8e0f8322063c01980809c1b135c2754e0b8a4201ec13f4e0987520052703c00f076538161ae837e9c0711743874e0187de15c26ffc209062937f602a82409bf7136c2b84df985da0d946e44df789ae15c22d0c5cf0b4137d602a814a9be7145c2df4df185be15a26f7c455086537b607283029bd703a41814de988b2104a6f3c2e91bcb03841814de385d20c0a6f0c0db0325377e2498445187d377626c84ec9bb710e46db4dd987e210e4072840a999b0cdc6664dd7866a33326eac2ed1b91374e1f88dd1894211c26e7c4a108e537361fe84868b47165422b85cf0b45372e29985c49b93091c19f4dc78b6616b40f6c1ed03de162a6e2c58b03de0d426e1c3c1078e37062478b109b7f0c9c080c101062936f614d827104ab078412a4dbb8a0e166a55cc497088a0fdc55c4db989b213ba6dbc3f1081536c615c837c9b5b1654515464b971e04c45bb44418882192c2f64d9d80720452515c44f1b39277e00c80a1145500a601489de9b570a9404e4da98bd201226d3c0bf018a2de2535ca6b009134ce0208d329b3b1734677424b850e076c130824a9b3706bc1a38cd29b1f017c1e94d358a222bbe1a98243069509e613c80b70101129e25385350b851c6e24e807b03291c6624984d28e2f135c2764707865a0c3a37dc3330c191bc607e830e8dab082418646c186560c3a348c4930b7d19f624984128233032c0b541138232003c089445b8a521712197cd350e32116c197870715de34a222dc0570e2e1a4402c8183030a1b0438d845b0e0e07046cd432f80b2015c38b8691030a036c1978cf70de21c3c37d445b8e2e1a44360871b08b611a437880e30cf91ac61d084f2865f1c5c34886c10e36016402b81850306036c07480e30daa1ac433e857f065e0c3a38bc7170e0e1b0438d85cd1b3a363a38bc0590e2e33dc37d4da5882616142794d9d8e2e367437d4da186a60e326cec6c10e36342c22787069b37115c33e4d9987f234326c8c2a506e92afe1fc84128e2f12442d4805b0e2e2afc6988718957f1b0438d858d0b962afc2df46d58d821c6c56281c10daa19f42e783350b45363e2ca86c119de1c6a6c6c5cb0b7d362e02b805b1b0307ec1364d7f8ada13ba6bdc5170ad135de17483009ae71284261470f891a0fe420a46c18e2e1b043874d6f87f210626b6c3590685359e03d83dc9ab30eac20c4d238ba60b7c2b046c1961a348c38386c10b3a10dc3788d55874a352e1fb84169a471b045778b0d1a921bc42ce8d23087619f26a4c3a50835351621d859c9a8717542644d418ba216fa69cc055029934a62e884d29a471b0402a814d028a0cc4195811b0daa1ac468cc2e906ba0c7a61fc3f708292bb61d584f88d831b0437d80db00b2015c55b8477030a1bc42b78c3f0d211b063608d3515d91b061fe8d190e0e036c245805900ae06143488d230d8234a40b285c7093e120a69ac05b1a6934de284859a9a6b1c5c698c5290a2534a61a9848b0b5205941a685790b7e17541ae86d49a4701646c44d1f8baa0e32689c4911a25346668c86f11a3b10dc2ce4d1981b6016402b8d19030a1a4268cc0ff198a19f2689c1650905338e1d28ce29a17016467bc4a108e9337e02a83bc99b7016455b4cd98ba60b7c1c84cd3854a0dca667c5d30b7d30fe08583030d612ca62708014963f0fe42404b1782ca2c461fe848294a70b245294b0f888a1332586c4350b392c1615c826a960703a40c24afb84220c32577c0590916124c5774af586620e42578c58f0b7d2bbe3788ab70df52bb655f871895c3117c67f4adf83c2095a387cad10e1d2b6e02b8ac895ab0c942ff4ad180b62aea564c3e7079d2b1602c8057158307140c14abf80b6145c38787171577136428a4ab98216105255bc3f108ed2ad615283471b312ac62478486955b02ac0254aab892e0652551cba7079630fa54fc02d00fd11ee0d680d102d5035e23d80d689a3119c265c4d10b6e132a54ec1ad0276048a54cc3fd091612b42404a9189c6162a545c49b0b7d2a1e1fb841294ff0fc42384a7787be1962539c01907960124537cd4100c529ae2f6863707d9299e09d810e94c306d40914a5d814200640244a55893216fa528c36b013929260db88c69483044408c80cd061928f622383f71a1928de2128c98946712fc518cdb31ad20732278c4f10b1528be1e580629457012450ec5e31a8e236a507c4bf0399282666e800c940f0bac19f4a038976073454c811c93eb004c10d49e781ea07fc00a49df880e03b24ebc2ad0a8921660db885893ab178c6d9494f83ca086a477c01d0095237e2c9858d0671) (ReplayFast.packedGroup 6 0x103a033cea30f9e271403349e580aa05124f1c1ed09c6162c06a8014938b0044007825d013605aa3e7c099012e0974009816a80cf123c2d48af100cd1ed606581168cd7071449943eb83de13d2033c7cb091e0f7475185a90792019a08cc7cf1d0d037e6b3887680cf0e540a782430b7e0fac0338ea105aa15a2033c2a508f6097c08c829b04ba004c0f3811713f227fc01080e501d2037c0334119854a11ec12f82830ad207842a0825d01360a141518015023202f43da80eb01ca03a44f180678cd6019c2f98d4d13ca2c841dd89db1cbe27124f2caaf15e60c6c52149e393e6279418d89ec8f6b288c50f8a1713c628a45088a0507be029c0d5854f00820c5a1f5c5bf04be0fac14d828318f207cc4448db911190fae152847b04ba004c0f3809d022e065c4ff89f900420fac0be87b506ca2bcc25e8af887d729f45418a75145a29a405383df00820a541f54c79848615a42a08c789d471f2c74ec48f02d2094470a801507ba00f4505c2d3050527fe5118a1f097a282a4fcc9f913fe12f44f547cb829e123c121805d07aa01e403987cb1c2a3a746c488669d3b3a745818e989d3b19044664e998c821f223f3c89d157622823e5c27304ea01743e58e9909f6053c1218e9b1d3a3a8c3f38abb0fc62b044824ea38ba63a864698e9f8c8234c446a4e9d854a053c121838f0fce15a43e78641158222ea590cb21097212fc54147e78fce2b0448442a5854a06bc04e48d38c82234a74dc8891576223274cc1691d23094400a47cb84ea13ec3e54cc18a6622c23e5c05d0f963302746c56f06051f3e3208d310f9d3a1e32087cc8f97053c1218e15160619043e68abb0f953856127816701393306139805d08fe053c2d482431982004c0b4825d054e31e42b18d8b1c2a39645608d310f85396669888789c2b1f0443b81c503061f0263cc5bf0aca163463c4cc184e6090c2f38cc10b66158c00a81ed1b16375e2ca85d69b17173c63c4d679ada21a2660c5bf0aca16341218c7998f23302590ca81097a2c8263cc43718f133062ce8c79917234c445b4c2b886e10e43ae48bd815a22f24f3c20f13cd280e0cf8a02946702b4519404f815a013a069c0c901a517e6282859a80cb02a42fc4023804601922edc0430bb52f1e2948e14945f029c5174bb78ba215a25b0c5190ad129ce0538a728cdf02c4337466d815e19b258bc4931bd12a762468d8a93df06c473447178042396236ec49d1acd1b4e28187168d4b124458b46a388ae375a34fc0d115391a7602c85a913dd05be2d485ab02de0f1c0d780608cc30bcc1a545a38b9a19822b3c3350b45035e0d880d68ab7156c02b805b04da1a7a2adc69f03f61bba043ce8d1d0e1b741e486a3010e1a9428f8e8e810f021c74c86d30ab6015c043805b1d322ecc28d851700b22e8c74385b50132095c12c81e1068e2ea4170869c8ab7015c5e280570a36016c5d98e870b6a156c5d481e104ae0a9c14d85668ab7015c02d8bb300b22e8c2da855b1792159c52f81af0b822efa2adc5170a36016402b8ba300b62ecc2da855b178e3302043ce871d1a1b4c35186dd07923a6474886a5010e16f42da84cf016e1a8c748805b0a2e2d8463c8c77185612f4568870496c30264672825704b207845db408b8ad611da043c6a31d221b741e48081006600b40418175010e0004045805700b63a6c63c8b6117b630ac09980490bd2177c0e684bd079d3a6e1e480810022339412b829b07920204016803504753a4e0b28e67890616241a846a380ae016c3514a87888e2a1a388c05900b61902369ce8d1d0e015c02d86d30d471c7435185171b021c42369ce871d1a3a4c74c86d300b2016c60d81b100ae2ecc73380b70345399e02d85b50ace149428946d39d323a1c7468e931d223394369809904ae09640f082e1176f145c2da805900ae2edc5d18ba9178f0d1c34e4bb7816a08ea369ce871d1a3a4474c8e931d361b4c02b8ce51cce156c5e38bc909fa0cba369c05700b22e8c0d88563054e027234ec057177e2edc5d3838f06f61b4c34e4e9b99ca1b741e48081002200b401a8257053608ea74cce870dba3a5e1e483c09d2b136c28a4e938dba3a441e486a58d4a148c02b805b04da0f4428a81f3072a135427b4e918a3e146c747cad10e251a8e38e851b0d453a367438e8b0dba16f42da8adb05221c22369c1fb0da5362e0b28e748dbb016c36e85170a3a1b8636f8d310dc11b766c586dd0a321c4c3888e8b80b634c26c5cd8b1d1a14847454e8d95a21a8a745cad10dbd3a2622384129d0f3a1c35a85170d662b443574e8780b634c43594e8585e60d320adc26102b5150615385409d0706dc25a4e818a12141c4d84e7f872e36e273ec493082939ee4bc839712a119ae00c866a9cf302d44634a9f816a2a7a73bc02f019204e4088484f909e0e5c41b4e7587f2120a739c1b1023139c621b85989cdf174c2b24ce583ce3392726c4970ba23932665c551199539b617485708c53126420c42218c520882735c0db1bbd39a623e816c9ccb066c7324e6780ae2eba732c0af1a65398e0cd8e61817e047272fc1a90239397615c83829cb7123c1ed4e5982fa39622edc05b03ba176a72cc0a300c5019613380649caf0e1c2df45318a6219542554e558a5a394e1ae85c49ca302ac1448e4f8cb234cc2f18003009118460ee86109acb)) (q (ReplayFast.packedGroup 6 0x1ec675b86b30782123c03387bd0ffa20345478ecf0f61203624787fd1d26123c3fe8ee90fba0b3e2e98e450aee349c2418525059d1ff62d587fd1d9e27fc2e989268ffb1f5c77b87fa8f7b3adc35983c1091e019c3de880d0d4a1ec63e087b1100a07ec2e587fd072a2d84775c3dd0562017413747bd9d6e1acc03387bd1d263be47688eea9df3349c29987be8f7b1a943de4ecb86a6171a3dec7bd0fda1a3c174835d1c0a394c18f830306fa072429b8535017e399275bc6b30782123c7658efb1d6d3b8e16f8b609d6f1a9475b4ecd85c20272765cecb0d660f0424780671df63b347718e939d363a4a771c59d086e3b443d74ecd8d4a3b32765c6b31d961acc1e0848f1dc63be477dc5d11dbd3be626c851504863a4c68e87ba9dc71a943de4ec183f6234a547c5d30b9624c2406c5ab13fe26e2359c06707822814359456f860e0c0c2b7840d09d2166a359c48f101a1acc45b858d0b963872359c48f0b2e3b042ce8a8f0d653b062e88ec0901b203476d8ee2859f059c16785609def16347224ee39db2123c4398e450aee15e42418167059e1584292851315de171276cced91ca520362e885d30b9620344388d1d10f5068e17081a2901b3bdc55d8d2704863b8c0a7835d101a3be4299889e9df30714560826307013bde4568d1d11393bd6768896e9de73b444204ef188060c0a76aced51a4d3bbe1748ce09ddb349c13785250562158a3fec4ef09ae1ff2775c7b31dd3172c76d4ee7872e2aec1e882651cfd3a4e2488e929dcb172c0b94ee38b6e399a770c14f09053b7e547859c9dbb136c299850e9db7349c76cc5250abd3b5e2e5855e9dab14946914ed382ca0642768c1fb1aed3b3e0b28e1d0aee120a766cd1d0fd93b2e35287c09d93017c1e84ec7806a01fa75ac2e91d693b160e28e049d870b5413e4ec18d6622da75fc5331ca53af61cb88cc9d7723ac27c4eb986a60df275bcd1d0fe13ad60f983009d3f2a7c1414e8d880205a42414ccf8ba615a2033c0670781233607487e79d1a103235dc59d13711ace68e88a08d5f083413e468586ea0d2a033c067091e399c0b381690d091ab603c827e8d0b294c13e827f00f207f400a4067878e1f9c1e386af091e16a403388cd0d66016412186ad0d0a163c6a046ad8d66016412186ad0d0b3ad434286ef1d3d1a1602c86410d091ab62c78ccf0d5a3adc38886ba9d6f1bbc38886848ddf016402b8b028d5b1a0c3568ac50d511abe03386b300b2015c12186af15761bbc581868e8d67016402b86b30d262c0c37946af95761aba75acd310d6923361e388cd1b813ace0e281bf0f253ac665e841501ee0052757c4a10b8d278e4f187d69d5b03cc00a472f838a1cba755c59d13493aa6065810e9d4f12641cf8ea701961062753c499073e343420c8461021d3a9606d85749d470ba41824ea18b1a17342df4e9d81b61c6a74dc24315753a6606d83029d0f053c55b4e6f85aa0a0a72fc5d51c2d1b761d086dc9cb305740c8408b81161452579c88515e6223270ac4a11c69375e1a985c49b9f06b46dec0d102d936360f984f89b1707cc1ca84f89acf34744464d3d9ba6266a63cc3a109e12f8e0e2818697c3135c28184ea979f0fc42064af985ce0d32579c88f178e221a578c3f11cd92a0e541897a955f32dc11c4a838a5a25d253ac5290a6625da526c529198128b607480e50e4d28a651489ac80cf019c1e34a298942266a511c959142f12847194a0b81660c5a4ffc58d1b1927e61f88dce938b0b642b4406780ce1f9e247807b0322058c0af807b0fce0a0c1698a5e91e706bc0c847e783c21576105801480cf123c0338b1087d714a42e1411986b223b206fc2d10505035623284c880cf090c0a7806701aa17542e885cd119a037c1f58e9f138a04621f5c2430aba08343f3828305360fac12e47e787aa13ea2aec9ff0fce34dc2ae47e78c8223ca06fc24301be396469882430fcd23361288169091e23324e2c0e90a2a15b418148cd9c2a0054039886b87460f723f3cd6d10d51f2e29685c4868b0b6473740d5891e133a033c14f04861f2c03387e7068a035474c86410a2a271446643458486219c45085150ada0d123f3c9f90fcd28160748de293f309440b4848f002a27b61d783dc8fcf09440b4848f04861f9c70a8015140a27b44b387f101d227e2502c2db07ba00f414149f9941627ce0f9830693db2aec69889a28fcf090c3f349c58ada37aa06ac64111c9019e3e580d500cd23ae26a851491a703a418347b586b20dfa2aec64111d513c610684fa8287166c45b40d588fe053c24785a904860f7474e89c5028613c406a857b0aba3a84121888f1a622232278c14f04863a6c4698abb0c82233a0a1ce9d138a123c1ee847f0b52050c27880d48abb15742b18dbd09e915762ae82a71a7913c62bd820d09e911ee2b5851481ab16cc6e3825d0536005414180d509e1050e23f85a902861ed423d8dd693c707043b747b5938a16cc4f1447b85aa0a0c0f0825d028f0a9c2b1414393da173c2e989c50f6a11ec1ca814f048627e40f08283070e27cc0a181471576387c2074147949a051a4ffc64111e9051e5f08bcf097a2f8a0a1c1470776050a4f9c435086e10e40a389f293f3295c1ca824304ba0a6c4fc87cf023127e621b8439076e08fc19889f38f462aec3d549ed8486174c6c547cf81d2) (ReplayFast.packedGroup 6 0x243c3518d8b0b9e053c55b82e9066a25044c385291b4125062e789411b4336842e24335866a0c0c072878a9283149475b46a38b9e259c17486a31bda1e5a487c165029e0e047958941121e362a708c5b502e5243e55b86f9121e0ba41ae8e531aee38cc7028ce11b960df429a819f1dad362e4ab8f1d1dca25a24a0c91d1dca1ba61ae8f22870307d435886e91226250445c8381116d256e1988d3c9283250479581f50d621ba448986a5093e256a13cc2790721256e68e895a9a7b16d41c846b39e2e1aca4adc88d07d6223a4a0c6b103ea1ba448988a30702228249bc2e90dd50e061c086a48d67384404c86b28aaf0ae41f385290aad1ba60b284910dd1244e0fa86a5093e059424885c706a60d3417386eb9e2a0c0a374c5171e7e1624373c3c1090d0e0624f83ea83eb07d41c0889b11263cac372cd1d11090e060fa8381116e36544524647872a39021c0c1f51e560e046ca8d6687033cac44383f111423cb40a78381113d18be4508f2d1e3a053c451861b8a2e07e679f87bd05f20bec70441f583ea07e426f460b9de237ea26fcefd133507e60fc84df1ba63b8a26fcd3d135907e67958f4312d507d635881f909be34740fa45d99a6a244a1c9cd35128107d679584df126a20d437286e712ba05d427282e9198a166c1818301004e07d430d80c301da181430585d90c5e0e4c76e865f0a15186e4ae8dfb12b5137e4c28f2b12ae0ba42ce8303080637ec4c141f98d62137c0fc438189b63a542b88243070115ae24f85c289bf0fc4174857106020c0c26a81f301b613d42de84dd9d0e063a006cd77004e0ba473684df001911c628b84fa83f307e47958d9509420ba42ce85c7060610d421e835d01b61e14484805507eb0cc40a6439b83920e0a0fccf2b02ea139419d86eb0dd220dc4b3893705d20c0c18081f903ea00342b583f307ea14542ec82650c8e0e6c1e8400d88e215c423b81a509ba0304006447b879a0f4425c826508f611c20aac4d51b1500360aa861b00193d0e6ca897c9e8316f40c74f3f9e6e199c27a4f3d842613ea0f1cf370a3a13d40f18ca68d6314744f68f390d6127b624e851d00ee27b270ace1512f53cee174831c9e7313846534f378b0e13844aa4f3593120fc44b54cb39956311425e8cb284a73c9c1a541f183e2094c04e4f338942225a293c4db0a4e1442798c8991b2a22d2797c38d04620e3a796c47711253cae1d28e889e533c9c1a64ca79e4e0054651c16112a930f66538ca3097e30f2653c4bb097230e2650cc3b194212f46534f2785f20bec00a4f2580220202791c9ab10a636c448e4e8987ee126c7444d3589b614cc69a85c4898f090c2634f21893603fc230841a9e3f10d420d4f1d8a52144c22d850f04860d4c2b5834f029e11da3dec4f30f7a13ea32dc65b06013c6e698824306963c661a9845a9e130fdc78449f381b627ca78bc09b036e0b8a6e8c58f0a3a1ff26cac4a119ee37440a7856b0a2a171c1218d949bc30c14136805d1bc13c5606d818e9e273b444294f118a5a3c3e15c85569c2b257470a89749e1b099c1834f0b8a3a13ca784c45f082506060e081809e0f14644ff4f058a363872781c5470ac538661fc8e189dd707ec6dc4035806a3bac1e24eed83f63bb2780c35d122d3bfe768884c9dfb3b744cb4895912a21cc50b889c92ab0d444aa834c9df7164428c84991c893be61748eed860a3bb42774ef781b6378a77ac4e1040213d2102c4e1040a13d2753c419072a36e2560c05f158100d61e0803507f2123454e84830a320e7c753841900660f72776c39501b61062775ca3d00693ba622587a29dc73b744d44ed7815e076276acde30b3a036c21a84149d9f3b4441e4eb78a2e3b5a749c5d31be10d1628d83449c7f053c6cac353069d35fe26c8e6c9a0735fc18047fd8b56330a3bfcee711051bd629985c28ddb10142b842ff880e0bfc6dc46b386ea0b8a32dc2e70695156e0bd83d0898f053c1a744a59ba6265a1c0c2e706a100d601a83c686c314942b1435f80be3bb201ace3f00690b3e1ae859d19c20df4702832308760bc473240d585c215a2033c437113d00d61e0848f1d1a00d41e0848f0b5627fc06a80670d4a1f8c3f5859b0a0a1f92033c3c1091e1ff4033424586a6340a033c0d50782123c2d5806713fe174426484350702167476d897280cf0f0424785ab13fe019c1e080d5048a0b3c1af848f1dea0d840fd8d271b7214941ca8eeb0ac50d8648285d31dc50d7e41c883d1daa206a167c067078203542478245111a2224167886c848b36541228ec512cd091612284a5086a05d4247855b06be25cc0fd8db9072a1aca1afc4350b363b742a484c706fe0e0c1af836105620adc2b185251a4e170c37689630a16128c32d8d5c898f06fc0e2877f12c607ec6dc839519bd129641c883d1a4e14cc41d42458792152412283818b3a25f2122ce930ab616744b986f512d62aec69381c50986091429a84c7094a170418b82b707013a4e2ce88409b2b22344448d270a66222a6c1c1c507052a3e6c18568901b36542b440d581aa0f0424787fd9d1a00d624785ab00691ef62c386668cd3115c33447b1886a19a2359c3dd1abe0ef201ac58f07420f7427984fb0b0a15ec01a8cfc81ab1acc1e0848f1d6e1ec42e88ecf0ba21ef43fe80d510091ff62e88eda8f7b1744264844f0ff5)))) (q (q (ReplayFast.packedGroup 6 0x251a383c84d142e209a30cc00d0c060bcc30c893106ba1c1a30cc6191d36198230cc61905e60d4c48b8667029e27e46e58996922f0bcc18980db01fa245c1bf85c7039226062508790922f1ddc6ed89168c330bcc0b28e8506a20d4c1218abb0e0d180e00688410c0618624b0c49102ca0ba46f085c70486127c7334603801a25ac3018961130226360a78cf6930b174c194498189423b2c742460385e6180c4a3c1650cce252a301c00d12d6180c49fcef31121180e4868603142e2582301c2f302ca3a141a98602843b0c741be821d1c5d24be53283e8921f18bc3c541f985e60c4c06d80fd03f1213e284884e90ff3bfc44d48539da222da427cddd0aaa09844ae470792620dfc0e4862f0f551c0e31787688d67167421e862f0ef9186676888908c0724341bf81c90c5e1e22206cdb9080e0c1a19ac2e10ac50ca628c87fc83eb37ec4cf400d865207d40f1800d12c6126c383889d05d20c0c06d8556801b0ca40fa81e313421c14381817506760cd44c083f1156e053c487889d05d20034181432983ea180c42983291da22282194c3290c0607d467a8797123a1acc4a38335130a103430c8966881b0fc41cb8e41081a04d470246b38c0607d42d5849d1e0e1aca301cdc50c060cd40fa81e3109e21fc693859f0a52172c42a487f89363c241ca859f0b9636e40fd88931e3a228a427c59510fe210c415884f106e3c747208855086a33fa43fc92f1dce3b4443f492f91fa221a301ce390b56127478381f5125e37140fa85ab093a3c1c3018ed11145180e6e285ab093a165419a81f50b1a180c48084d90bb2240c5788870925f207c2ec8854922b004c65149019da2224a47eced1106d23e624881651093264c79348458b8e15c41a98af883eb38e40fa4825829e063a2abc449187d0ca62ca83290b41131e17d8954898300e44fa41f583c60cd426381f50982285c422898d127e155c772898e8983248c6ca891083eb209450b81f5104a36542604825866a07d477288fc8b3f16542cf476b83923812260cee5125d07d626383351b8a07d450b8335098e37140fa8825109107d647c876b094216542a48bc710ee07d40fd84c5098210d44808afb0ee5240609a830691f323e448a886f103a07ec6dc8e7f02e60e5448085b71e11131e19a81e30b56127478384c71332249450b898e9333131c0f183351332285c2ec898c9333248c5e38910898f16ac24e8f07066a131c47e8a170b563c1c6ca892e91fb212c47e8ed1113123f6179832d061a279c18744c791fa128471984c691fb131c19a88fd1093176442448fd9b8a131c19a88258bb23b4444b460387ee112461f80f702122664793801502ba07b447e834b0c061692263c5951b220cd4263881d0ed72f1c41244c79b8a0cd43b584a11bda131c43b8dd90ee5131e19a8dc50ed612846f684d90a52131a2e4c4530b49131e25085c913f214441a984c69bdb0fac51e89088ed71dac43781fb147a240407283069b8b1654229832d0b49368622b859515f526662ca858d07ee042479389989b23115c57dc3370b492bce1ca84ee866b05942488335092205942c6859507fa26647938077032126662d58dc512a9264e07d807703251c1e179810b0e0d257626c8510928707ec180483d99e620f24a0ccf30eb124d63b5891381ca378a487c2f30cce0cb42ff48fd896a10ca43ec3951c791ac60c781910c3700cc08a41f5925e0f9c47e41e383ea05940f181f502ca124419ac3fd0dcd07e650c876c83eb07e42cb81f50c360cd479581f90b2e07d417986b112ce1ba62ce843b0c5e1e5a358c33503f2165c0fa890f05e63c6a19ac1f90b2e07d430d83351ba207e42cb81f505e6343c2eb433583f2165c0fa8f2b066a0bcc68e8d0f12b90cd60fc859703ea186c79581f90b2e07d419a86b105e614a468e8835126a0f9c7878d0f12011ac668e895e866b3cac19a81f88c5f0cac37843359a3a12841f5833483f307e431786b1114226b430d8e390d671ba448e46b18d6218bc35981f50c3618bc35981f505e6266c2508f2b12fa254c4e183e710fa24c442387ab0872130243ec95313860f9c4308f0f101714b44df46b383f21acc7998e3903f2191e71988768c5f07e4317864711261acc4c446478d6218bc32381f5128a2134405861b1339202e179852907ce3c3c68789168c8f07e4359887d0c8e3b9444c46478a520f9c71c880b1e1e21ba317c6470c5e07d430d82f31e3626ba317cf2b03f21acc44383f10c5d211e19386f08c8f3cac32381f51ba62f1c30d897e8c8f07e479586b30c8e3b945794647908e15fc2c38bc71e6233fc71e84350c8d211e78d8ee51e611ace17988468c370bcc10c8f390a2e186c35984f4908f0cb457d46b382c2081a351c21109ed0e4e250814f19f50866083821906250e061998cd883f30bf44898e3903f10cd66ca895e83f30cd40b286a503c61acc0fc43358d46250419a83810d6236541c9858705f20bec0b985b51c1213ca2ecc5291ca50e4e1c985d91a6a26542ab884692830cd41c08ee51e561ac470a8943029e3cdc4a0494393f2250c4cc8993122a21241f38f1092bb257450b89089b170d446c8834c92830ba46bb830303e6036c7a084f4866b0cd41c08e111e6e3ad427a490f9dba269a3dec49f1c651a8e772838083c714743de83af03c50cd61c08f2b02ca) (q (ReplayFast.packedGroup 6 0x126c48b83f70952180e76a889489530f44085849b187e10d4206c59d03dd0f460f7819303c61e14178c59d086e288c48242b3887a1e020f7c1e3032600340f785890c06064c0f1800d0c3107be1598193001a078c0f786028567064c00681e3124e0acc1ae856f1d5e2642159c193001a078c49382f1122e0f420fccaef06f9064e0c981f905e60acc78988a085670acc0fc85890936103421a841502120be4653440d8b3a00340c981f905e622942c482b30936215c17386e885670acc76881931dba2142159c4d9032607e417982e7110e0acc6c28892856707e417984a8832707e417d82f90b120acc24d840d0b3a1b940c9800d10c20acc24d81f90b12226a372c19303f20bcc00684a78b3a22da159c19303f20bcc17882b3086e09e6767888c832707e417d82f90b12129c41e870703261b942538279087a10dc768873b106a1284427470783f20bec17c85890e0e1d1413c47078dca129c0fc82f304f210f421b88090e9e11ec39a42798b3a129a0c9c4a703f20be42c481650922121c13c81930212167421a8eb084f30594248893703f2129c179870703f20bec17984a702ca12442bc86e50d62063c07d819108f63b7419888b1130a174c13c8e448dcb129c0fc86e505f60be42c4883d8b3a1d1624d840d886a103420a46e583f215bc25386e50e8a2214250859d086e25023a2c6e503f20b9c4a147079a3a2022372c1f90ade0bcc25386e50b3a10dc50b886c8adf0bcc2b784a8894f1c1c25382f103f20b9c2c4800d0e8a3654426474589361ba2383c1f905e6003476e88b2894f0bc424d84a703f11ba626c8eec8adf126c253c2fb05f205940c7840d821200520c9c49b0832064c167c3d5078107e616781f909360ba42238e99187d0e4e28c839f07b10b3e0fc83931e260acc16782f103f20e4c47e82ff094e1bb469b885485ff07ec20642cf872607e417889930566136416786e907e215c417f856e8dd30bf44808842859f0e4c47e81f88567167417841f987260b3c0fc810b056507e61c981f91142259c37487068de305941a641f9872607e4167c7450e0d07e63838393108a07e44238325059e0c32253c83708761cfa0fcc8450e0e0e4c0fc830d0de20b3e0f98ddd0a0a259415bc43b0f2907e6383839310fe07e4159c313122a1aca0fcc0db01fa0c2c41e81f90b3603f406d84d90a0a25941f88a190ae219ec177835d1c0a0df42538e33033e0acc15b8e2b059d21fe4228707072621fc09280fd0626199c0b2890e90ff1e144ab843b0f1521162ce870683f307e4481483d8e7e286441b47458bf2227a39ec10b128d1c1e1c9800d114a0e4c00682f1135a042c18981f309361c1a1c9c8450e7a0e4c4b0843d086e257c250887f107a1d124afcd950e79213e1f5884e928338cc40d487f83f6171c1a9834d0602053c683484f8dda20fa39ac6ed111d11ee294884e872721141c98961087a10dc39a847b1282359a39ac80919e61cd223dc4d9108a258421e84350e7a0e4c43f849b19e60fdc2098a3d072a1d3423d84ee90ff21144b084370e7a0e4c25086f511151cf6422887f03de257c24d8cf307ee26244b08435087a104c39e878d072a3baa4c4c39310fe07bc4af8cf30ea23314422495f90fe07bc4228961087a10dc3be86ed1a6e257a4b0c59d108921fe422887f0f0a221424d8cf312c20fdc44d48859da2347441a487f908a0e4c3c28d1d110a33cc43f478582ca1e143524961998a1cf248bca9d02ca1e1243fccc50ea1211643f84a1131a211244dc1fb060e0c0406d856d15e6106243fc2f1001a0e4c43f81ef113621344cd81fb09b20fdc24d8ef890ff0e4c006887f05e200341a88d8b04863c5c54e8997133614cc4ae487f82ca21fa3c2c4b31b150e4e3c282f11a3a0e4a3c2c10b0eff126c381470787ee3a9a381c447187d1ace0ff820f00290e4e1788393108e1acc66287848d670e4c17886b3129607cc6ee46b38a0a14241928cd912ed0e4e1c982f10b3a10f4381835d1d5e1aca29bc1f312950bc600681e305e226944dc85370b12180c30cc9b91a26127c37a89b48a6f078c00682f11372269429b86039b2a264229bc2f1001a078c4d2853703de249a29bc39307a3285c4c8439382ca12441a683510d4a0ff478b84871b5633a41e042f1801a0e4c42b82f11da222921c9c393001a218476e885c83e301741e841ef82ca0d44333895519ca05941a881ef069a0dac24883fd090e07c467583c0872714dc30182f1072615e417385891286003445b84d90c32361444d4619801a22dc689849f0c321dfa376c33119b10e4e30182f1001a1c1c376839313351bb626c891703f60ba43768304922f003444d839387261284422cecb06991c1e0b2834d06a61c1c45b81fb12c11c1e0b28e9b06a118664c283eb117114de00685370e0e00341788853001a180c17885370c32053c4fc887e8c33003430182f10a6e136443f83f10942211229bc2f1132612a624881650b120bec24386b111f20f02178c6030c320bc456a82f30cce053c0068917156e2622178c00d0c3226b426c885705e6180c48f899913123cd469a82f087bb14641ee42f18e1a0d747198e530ae2129c1be837f095214dc17782f1056e38ac1918d33024e04bc205499985e6264e0b28d8b1e2e1a9230cc61905e6251c4f38ad4928f0c94187491785e6) (ReplayFast.packedGroup 6 0xc4401d80f100291cfe18e8321034e047239dc5a9092227fa306c5890afe10ca291c5230e7e10dc39d45a19082215c21c87468a4710f421d883687031f543dd8aaf18aa1fd41c087f30fde16d42968ccf0562148c3ef851d0fda140c2aa4523879216d43f78ccf05a214b42a483330a461684306857f0af613dc2e2835306ca1f241dd834b196e08f2667c33307160d4c3e54c558fde1eec62a8dbb0fe5315628b85f90fd92abe66787d48f771f5455787af199e3a4c3f987bb0fea36ec3f747bb866616843f7857f0af6252c27a87bb0fda07ec2818c54999f07cc3f78e390fea17e43f682111aee1eea557c2d1155e1fb46758ccf0fe933ae19985cf0fde0e2c1a987cb0ad21fca667c59b0a12333a557c2d1041a09f455787f50b361fbc2838ccf999e1fca557c333155d33a616c85d3071d339601e80148ffb146c72242e3869a15e43fe852105c5285e00d80c102ee02a40ab8a170091329e0d48e6080cb12ec0cf8064994703444f744c587ce131264cc48d1ce92ff60968bfc98db318c18d8c8e818f07cc11d40bf818e02fc2054c51874a38f2627c33102952f7e246848097730bb41aa831c976b01fc1414bab824e398a426c49110990e4e24c839295f3147c2784aed8a3a2bb2052c1b71cf1008e052802292df122c4b7447b892211ea102c51f04092afe2468abe8e33175438c496792ce0032579cf0d07052bc616a820904812bbe16b82c701392b562798ef51c112a761f880e308152996165838894a320342af4a2f8136150a1d7c517075e3cf24c2cf27002a03bc0b083ff1309288e05a80809433145c1d88f3c942f34fc2f249f58242052a479c8f319a526660ca8191019636724c9c893002926362708956931300540b08f28930b047c06c496f895a2c424b3c5ab0d752586121814f0685257e130837c92b3098450349578a2e13d24a3ce250ac5250e0db834c928325046368bb904ca31424a0c94104c2099c5da49419756098c627493f893e2c4223dc16308f524de0128a2e922f0bcc1874915835a0344091490f848e1902480c11d0012196247ec0131a5e23e669d8060912b0ab42a3484f909e209a449c4910802058c373485f82be120a408c35d1021213e4648df912610dce04c809706e5107620e842303c9212e27a858709c20c4c07ac0f50029212617a82f7002920f60218e50906b04dc519481186ca23223d8c3590b8d1e1647a853311e11bae24d8eb08d77125c6a0464781fa0c52317cb6317be04cc616461986ca22ea301c0cd019e162a2b7c5b7031d1376037819088f71004241446586ca21921f5c36914a109e6006849703c610d4442827885e30ccc2d1427983c610d400684971a52078c21a800d0c0611940f1800d0ade09e426e82f11a6e217a178c4d90c5e0bc423d84350dd60faa23dcaf110950bc669b881084f315bc23281e3001a09e41788ed10c8e0bfe24f84d085e3003413c8435092e134424f82f10d76186417f814f1092362a17fc47b19f60bfc44c42798f621e1413c47b1886a1ec421d847b1da21d6a3d8c00d0996127c30cce330c3118be69b883e8adf00340f1846505e610d4265849f0c5e15ba3c2c43b1a6e1ea22b7c56f087634dc71987748adf166c282850912ed11960f184650ade10d40068603107a136400684a9127e1e145788efe8f0b21ec2ec88b88d77003424b81650f0a1aec6c54785801a3c5c26546039b32213a2b7c00d0b9a1ec40f144658f0a0bcc0f18435001a1194265856f093e0bc46c586031c6624c2301c14f095233ec30141e3801a078c41a8445001a221e24b88858baa134a43fc4971a51214e28285091161213e24b839f109e16d41e383d8909f125c269484d82ca121a423c00d092e211c6944835906a213442381e3001a33cc2548339078e3262426c00d092e1734269884783c6111400648458132025c1ba484390ba07ec459483d90a6218241ac1e30f0b2ae40064745864a336239ec29f06e9078e2ce81e28dd31acc186461988f6242a26ec4a90019078e37481e288e7119c69441e388e6078c00684a905e6125c49f86191dfe0fc420580db09b91cd62da83d88c3322dc30c88b88d770bcc17d816511f21ac20f1c00d0b9a15fc0f144a9895a1a92239c4a90d7611ca383c86303f622e235dc00d0523175424b829088e7003424b87850ade1aec4cd83f10816036c226818f07e2053c23986eb893e132a35dc6bb0dd3003424b86e5889a34a235dcd35138218662948d268c073c0422d899c8adf243400684970ade180c694897e8c0717644be456f889a0032254cdad00191196006832d0b450bc60ae8f1683eb01540f7c4670779078e2328cee83270d746d8400d801a10d40c981e303de2684178858905ce0bcc44e830301b607d44b1840d893610520fac40303e90f461fb8ed485e3064c0f181ef134234d44cf400d8326078c0f7800d1d5507be0c9800d03c607bc4dc82f1086e10f44b78cf30f3d0bc60f1800d03261aec0f7c2f103de126c2068435187e042479341ef83c607bc0c983d10b3a10dc6ca895887a3078c17882f305ce07bc0c981650922103421b86eb11110bc617881e307a2126c0f7819307ee33cc206843d1daa1d52178c2f10e7a0f460f7819303c6167421b8d3512d90bc60f7819303c60f442c482f30ade0bc424d860287a307bc0c981e307a2))) (q (q (ReplayFast.packedGroup 6 0x2a12531c79b07ce1dea441c883112128ce2d985b90ad1280628287a493c3214c45385071155220e1cb888280d302b40558ace806f28040348037080e2784072859b0b1a163c3d18e0d0f4d27862c7858d0b2627844568e0d116527862c9858f087627843aa4a01806e01a42c685911402166c3c44a01826a01a454249e18b2616343ae85f90ead05ee0348ae8806f05ec02a80db086a051403485bb0b1e16442bb8a8513c205d40bb8a63035a36f42178481077a00dc1ea83b293c30494034805513ba006c02685e90bbe10d406d8145085e27820bdc05500d22774589805501b610d40a2812500d2006c02685e90bbe28040bd8a63150a06645198b1a9403036c2dd819519462a14500817d13c32c9c0328a84919f02b46d7443f8ae615dc21942b38b6616e466b406980d20354159843f0fd716cc2dc8a50856710d46ed40d5886a163c159843b0fd6378406a879d0fe7141c3d047eb887610dc15b85050f250ace21a858f0b222c846f087990a0a0acc4b1479992ca10f43c146458eba07ec3d142b7886e0ada21fc58f0b1a1644286858d0b2610fc61588a48c471fac07287c481ab2c84284850501a917be21b843b0f3114364b9897f0a0625e221fc58f0b1a377407287ad0a061e8a06ac43b0f4901a606d8069086a01542c6859301aa10fc45983f5125a0876174835d1aee07cc10e443f886a036c02a85bb0b1e16cc2c68591087e2c8421b85ef0c620fd428689208bdf036c2dd85b30a12269c1fa892b0a1b1ef4266443f80aa10d42d985910b72164c6f082cd0ac20aac11d81f301d703ac6bb888a81d710dc6bb889e81ab01a406a805500d203ac28185b30b1a16e42c9843f151e22e221fc0db086a01541fa806901d6140c26b8645087e273427e850d13c110fe092801b009a17a4311843f080617ba322c5b30b1a16442dc82ab053a15844bf84031cd917be174805500d237dc075450d8b1a164c1508eb5047103ae2c7858d0b22164c4b988ad01d6143429685c50b1e16341a9835d124e0cc4532450d824a163c2bc85b30b1a16e44dd850d059a19142b085ed054e0ab4026834b13a60d9447640d580aa141428380d50b1e15e42d985910b72164c5908889059a158415382ad05560d2c11d88cf03e635d206ac0db086a01542c785b30b7210dc06a8a8f134503562dd85b3028a10bc266406981b601a421a80550fe6163c04e8ddb01aa2c8421b8e15134614142f74e158b1e16342c885070a1218c2590c58f0b222c84708c5070a1225b2590c58f0b222c1e4b8850512ed1fce090814481ab16cc2dc80d48bdf01542dd85730b6616e42bb8e150866048404e85ef01aa269a038c7f3086e1fa2034c055086a036c2dd858f0b1a16442c98b0712e622b407487fb032a0514090809d00e201a41d983bc960f10d42b985b30b7215dc714843302422c1c7088ecd0ad12c1e2b984350aee10cc09080db160e140c02a83bd013a2c842dd858d032a02ec17088069643163c2d9858d0b2216e401b80b7076615a40388806960f15cc21a85770866048406d85bb0b1e16cc2c6859112f22004203809d0bde0654034807113522c841d98b069c53015406d8e15885e0512708c58d0b22164c708850312fe03a445c4e118b1a16442c9897901d222ca6f6c8010a06201a6f0c5bb1a5137762c685930f4e03944594ddb8b7616cc2694095816602526e5c3650b89091613e82450cc12a2e2c88a8a88f311e41e34dc59ce612026cac25106a1361601980849acf07ec6ba4d55841a250e28f84f4925312641d58412847308e411d80550671230e0d889429047208c494824711852fce0d08199034a2fca6a0c01104a5296e52d83189a6f14243fb4d2f8b2216a424685be944700b45114a6787ee30fc209803b14cd348e6ef8493088a341e01d841299ff0d94176833e99eb14a42884ceb8a3a13ea667c0cb019e120a5fec49b0831292e2dd818e93d70d9446149e98142012a0bdc17b149605f44f4417b82f605dc4f54b6b8bbe18fa5accb6b026e04b46054b35966a04dc5fe4b3596b204bc59a4cc78026043a650c2a904753156301810e987b03140ab4a5b94b60af2533c0c914cd28262498a08955f017c3a34a0f8bc219b2504c44509a5210602d8059173d025614680948c6b18d42fb48378fde1cb40e487d8906702c45074831987a3282417c02f022918c64cf896d086e26d2285c4fd1c5218c4322850a8bb7145c69143218082010c19042218bb60882416c33105a20e2c415c5b504f920a628d827c90330c8439f804114111f7e6a68e608e7302ac71b804a86670aac6cf41ef866620cc0f7857b105e1414283882d1062145c71e87df15aa13d41d28829103210dc21d882b0e722edc02a811f0462052a0f7c333106607bc4188507105d07be1998833105e141441687df106e07bc41588411aaa34744144841906e0ccc419882f0a0a20b428b8ef5108220a450c8eac90830ccc419882f0a0a20b441b81ef105610dc40c41ef80aa145c77a85d1176e07bc54782e11c1202741ff811f096237ba41bc333106620bc282882d0e72210441b882890830ccc41983f7074a2c5c662882a906f0ccc419843b10330ccc2ce88328fbf0ccc5868832866736b441585c9066e0ccc39c876b103117262ca85c88f770cac3dd40f190920054078830e8f77145c1088ef5198e) (ReplayFast.packedGroup 6 0x2e5409e8b8d05462e0402d82a9170e0a140f3808d165a06745be81df0496056e0ad8b908497023459680bd035614fc00b8014833b016c01f801d04c2076c02585e30bd618cc2f0824b1a2e067415e83570a5619620ebc005013906761438e78827b2e0c5c98ef9027a001427e8cd5172904f677c800514be2e047308d650c4e178c0468b2d1b66012c092801f033a2e241da864a81a30a346ae408d9d4e2e340688b930aa22dec0468b77027a190c31b866f1d0d04f65bd80bd0cda2e1c5c2813d1af102360eb85af011a2dec0cd828900862e4c2a881e70c562e44029829907c22e54524863f170e283c32942998512010c665408d96f6066c144804303ce2e4c04683b9171e04bc480824c83af2dec25f8b8f097a10845c8415b834210845c7803f000a2e0c2178b770c963bf46a781d702b602720ebced705520a8c1558b8717022e540d3805b0531056e52d8435017a00145c18b8507fe178c31981d7170e089c5be85eb0bc232dc5c0815b16f5075e04c822716fa027c0028223196e075c1b68b8094b73ac400e88dd813e012a0f4c1e9044518f60f38a5a87ff0494091864a833b02f4002812282a30a7411140d19d9e2dfa05ecb8d01a22ddc6d483ff172210840688151165a192c76b8b77017a0d8a0a8c3ff172210845c780d116ee392c05e863d16f62e4c0cd819d023a2e5430a81510c6e19545c188dd17150ffe76b83ff01a22ddc0208e4b017a127c0d483df19ba2cb41dc863d16f62e4c5c78433099634cc480866f0976165419785070e1933760688b771c9602f4775811d19ba34ca775c0d11dd53bfe0968b7a9dfb079c6d94da983362dea31ec3b90c7a2dea66eccdd000236a277cc1a116fd0346068842f1b862e2a52dcd4f171e296c6d94ef388da0f1a776c3c70782123c2414e759d0e399e1ef8b8c9cc33b5c5c64e4b850a392c00982229c970a14009800516fe0a5c144828f172a2e0c5c0825714a6150a6d3c19f0c550a661f082991ab9237625f8ed70c7e2e441ef819f118f0fa41e488c7077d18fe25f8b93049a0f845ca82b10c7e39d446e463f972618fc5c38053149118fe2a884bf1dae0dec336863f0bbe392c73348dd85622cb405d8137149239840274151800a0a840a848c788da12aa2a3c0a9026e01220eec22f09a506761f0819b00823b5c25f854b12020fb2002c1dd16fe2e3400283df118e2e42002cb8d1dae07745bf819716f600145968547033a2e1c0d981af16ee369c46e8d33052e171246ec12f0b5f0ee45c7419d971a3b5c0028b2d0a8e2dec0ee8b7f0086065c14a85af0bbe3bcc5bb81b5172212f446e81d30852067246ec37b1d4d06760ce8b8e8c7b04bc5c7454783ba151c5bf400583ba2dfc002854780b22de40d681af0c7900165bd8b8d1dae151c0ee8b7f032e23740028b91052a0a2425e8b871dda36cc2f485df06fa074a76bc0b116f5151e0ee8b7f01362e4c27e8547172906760ce8ed717293bce0ee8ef186362dfa776c1b31dd72dec0968b769dc707b412e48dd83ba2dfc463c1b5036e18f65bb863986362e1a0eecb7b03ba231a117c5bd0ad107760ee812d1dc610a45bb41e7815e2dea0eecb85045e07740f38d47032e06cc0d78b771b4e04720f3c5e3118e23740f3453f87be18f20eec1dd16f506765c78ee3165a026c5bd812f16ee2e140d6822f046e2de45bf8b8300b2010c057819d0c7214fc3364ed796f62e1409b8b2d035a2de402c81b51722065c1f18b93045e08dc11a8b7f17062df427e8ed69dc72e3c52dc13716f5231e7678b2c83cf06845c141dd8342026c5c18b2d170e0dec14580a91ca22df452d825f04c22e040f38256834308ac5c240ab813a36ac154829f17022dfc5c1805b03ba231c05581a11c550d6e1f381d306b60df2767c22f1709231e27e88c71729282e2a78a0a9d9b0e1442c4eb7824a04b40918b7686db0a1c1308a5b06da345a315c3df0c553ac65c2822716f93ab627e8b929203193c3268d4d120106760ce828b0cb13aae056804a9d4f2e0c11b8b84849b02cc1264e7984c20afa308c05b0c21366e5c08d9b16f106860d08b8a834b0f845c641a1878e39e45bc81a1034a3a4e5bb8e87885e2e4273cc47d1722067c5bd4e7596f602ec0ce8a49170d399e2178b769cc70c6c5bb4e6186f62e1a728c2271709391621d843d12c538de3d58dd50ecd2c4e28d82d51625046608c89269b3f20444f585f911830d741b288c093d70d744f5441f884e107c2c5481386ba204a215c42b085a07aa61acd9f04812fbe61a8b4b02622fba717c81117f70d7430c843717370d9445f4b1581522c525cbcb9704ca09845cd4b97972e098c5fd417b942605ec57247d5886e03a43ea45a19036207c21b88268a47148c2d0485f8922217a714c429025228e270ac03b022d29ae0568a6a9bef0d440d7834a8f7f1cb43f280e50f7d0c46359831088e7125c2394de1893a06426dec3551b9134a622c8d289a93124c22c8d489987116473e4b5f874a2a1a5aac5190abd2cce2908cc2966330b40968c06965f2cc45aa8b2f04c22cca5aac26304ca2d525a9c17903992cc65988b5304ce2d7a244c3fd091116962ca85a493ff146c4ff414981e6047c22581489b5f328c69cc25104a5328e00a81691e512c8614080b700fd2c4e104827c88df16ec2d9846e951f115469c4a658aa2)) (q (ReplayFast.packedGroup 6 0x3a43ae49e99b12219248ec8e70a0e238a468c8d50a0e234245bc9af087225fa3cbc9070a6624220a4c149123a1fc40df87968cd726bc3358806916b05dc3da48af86b2361a19fcd97067e236c6958d6482d705ac24348a981e6040c00a40a38332028a3ccc1990f31228600f8064912f066c58a488d88c22b52440c52118f118f62e9863c90ef0b644144841803227a2407c12b194d1f6e2468b1e8f83015c420473587ee348a38cc45d0e31013e09b804e81a7003c069472f986a08fa356c3f719e62f7c0b645f9807233f2051c0a316a5154e087811300762afa253c4950e6a134a14ac47d078d056e0978a02829305240e081c90fb5052639787728287056c45b859d101e22840a484a1112e056c45b8143086e223424688af16be141445441438286056e14a887702b61722157c51b15150a56157888d101e228425388b70bf222d451e888107ce22bc14a8552894f129c21a86fa855f129c40788a1086e10e415743498a420d243568f268eb3174c16f8d7a8bf30b7c71c88b70ba61f042b444a79c72129a2b3c58f1be509de0f08276855f159c45b415b901e22841ae8e3302b633e43ac415b901e22841bf84bb066e129a0a4c80f1142283c54787590cd222dc2ce8435086e22340a4815b115e17e44544149951e1d645078669116e167421a880f114210dc44683f715aa2bc467982af07ee1644719887700aa0b7c0a48cfd04812bc6719833110ed2b5608183a7082d19a62e58668951f2a3c40788a11c72331445b4a8f901e22843b58876941f22d471a88ae8acf159c3ac480f941e203c547482581b62092547c2950b35169e4cc82828aa714b42a9446988d20cdc2d34a778a42387252fc493161d296e2c78e3a942f146c70d4a0f9b5a22da434c14f12dd203e77288b7161a283c26547c18a36203c28c88810b7a21a4450859d086a10dc21e888d0eb22a1c61f8cf3072a036c3e0805f1b1e12fc0c348698b7a16d45078ede8a57164429542af8f8216ac2d482af10d2054c44b4a0f941e17442af856b8a4a15aa507c5bd0dc9271628f82d10d5d0a662e9829892530aa465b834a9017202c4e085331385202e294880a91f32cc45b1485f8966217a137c05f04dd23761d08e3c852f14b414b466f8cde2e5c5cc48bd86de323a41ecc2317fe04b45ad42a98552088a3f4c1af06e91f0e0df8d0481fb03f4547455987ce156231ac4bb06fd0e6601283990c6a018a2a1c7c3032206dc1568543096a05941bb45438f860ab437285428fa7066c0e647c38922125c74147bf826a00a23ccc133142d1a4607080e50fa512062718ced0022043a0b8c3a119d505ae0b5817103621202337c05d172e2fe41338c028cdb004400981108ccb0c2c6ce46538f7e194c07180e90ead194e3c180e11115192e2ea8e1c80cb01946b485468c0f04d441986070051191e0c88033031d190e067801486230cac2498105082a16241fd83108c7f179c44a834a8c7b146c69746399b8a3732319c0cb02d901fe019807e8c5716dc2de8df08c53164c42488f90b15189e257885e8c23172c66645af8656191a29fc5190ba232fa295c5d10d210ffe28d820b1cdd0eee56a8ef51652382479e436d8ba6146c4e2435b90920c4a1abc4f70b0e0c4a18cc3ad0c510ade121833e8557148414142a7854e038c07287c2854f1fa4070888e85470adc3cc429985b20e2a14bc5030aa50a56457850711690a3e147861083cf2d645f741d787ee24a20d5c44b187d06961d284170b0a38f20d0c51f09f106761958af082b715ec2be8ce2827b0854086831281a316dc39a40bb87761baa055c0af01a1024e1ae83650ebd02360588a76802f0f546b14005800a2dfc0d0813c800b2e1400b8295170e0a5c5ca80ab171a0a245c1800516ee02345968b7b025a024c047809f01762df400e83190bd217b42ef86371d9a2e4425e866f06b622f205dc017051208c45c14017811a005c05d80aa802f005c0028b77034a2e345ca83df02b62e445bf8b851d9a18e20adc08d165a0f7c0ad4017800a2ddc0468b2d1dfe005a05ec2f30625005e00b819d16fe02f402d805917022de41a38a56833b00145bb808d165a3bfc0028b770156027c0468b2d007e06741bc81ab0bc617a42ef8b7b03362c5432c81a780b206120cec017000a2ddc0ce8da9034d06ae055809f011a36cc59641a7834e2e0c0028b77011a20f459641a7802e2e141c280bd033b016c02c8d9a817b00145bb80ab16f6066c04f808d165a00fc7274017800a2ddc5c38ef1011a2cb40ce8017003a2df40ef80bd002906760028b77170e069c0468b2d007e02ac04f81ab0cb2178c0ce41ab970e00145bb81ab16fa0c6c7288b7e83572dec0468b2d001200145bb80ab013e04b4332419d811a2cb446e80aa800b023459680bd000a2dec75b8005017a048c0558b7b171a02640468b2d085210bc5c7814d1722067c1988375009e0d745c3413d8156023405d40ab827a2e1c0eb808d165a0014055413d83560a8c5c081d7027a06745bf8289011a2cb40f3803f000a0a646ae809d054e2e540ce8b7f1d5a0cba151c1d7027a06745bf8289011a2cb40f3803f00b6357414cc08d165a04f45c68d4f04962e241da863c8497007c75541ab834e06ac74940ab81562e4a0ebcb8d1cce2e440ce8b7f1cea398c5c383e114922e520cec1d70556) (ReplayFast.packedGroup 6 0x394c3eac53309fa3cec0a1438190e228141c047bb8a2e0eec15180550f76019c174821d06061f5448342cd8b3a2e8c3d782cd0a0a1686491853309b61bd42e2851106a6090c33085a10fda258c502889c8b4310dc25d8e0512090b362cb82a30c6201542d0806706560b322d0c5971da208742d047cd8422255406580bc859b0bcc48b87e90bfe00e404d82cd03fe199c494863302d208fc02a811080cf019c44544c782d2131a3d7c59d0b2e2e8c71785c50f5e141429984fd1246145c1dd8f3b063a050c17687bb118a1d8c71087cc9247268431a89228f5f165c71785c51ac61ebc6788965067e238a3ddc2f70f75358e48d84370f2d2e8e2e9859d05be1bb415185051af61e067228780968f2e8c6b18b469b8b0e9c4244dbd820e083c0ff87c890ff16743f8c43510fd03f619580fc820f0c3418a810710911f2607a8849061d1ebe161837f0b8e12ec3d787f11bf21f2256fc055020a11840a647e985e617fc56f87e90ccd2b7e17985ff15be0d2a40fc03900290c4e17a831283df3b440f78ed105d21674181843501b60c0438784e909ce15c41f78e7d1daa16f42db8ed9103e20742ad8cf6845f0b7c2e982e90602139c2b883ef045e3b526ccc3610b8935961ae8d6487270e4c6cc83c692730e5476444f18a360b54278820d12720a0a434c86904f936a61748dbc8bb714942ed4a2f92ee34744d346359c660d7431a45af842216ba0d5c8a903550dde51783769b4b044c002416b891605aa6cdc5d116c1358674f823a9a47180c0884ced8546141c10945ef874a17ba5c2c21106ad0806257820108252a660f984ae8bdf116458b84af04030fec10044fb8236052a27bc4f508763b744bd44f59dba1ea2109c5ef12d210f43c342018426080400a44e187822a62257c4f709f61614691435789ee0d5c2708d50883312bc26743b1801e0ec427a858f09e616142c0857b08312d5607b8bfc828f095c14d8146928f0e947904839874a118441c493991b223ee05b8946906f0f1c210847a8f2b20dc0df81c50f2921a6763827e907313cc2c284e1170913d627d84f507622ca2410c4e111511f8e22581d68ef333b4301476f92423b74491440b920a1f5c410876f11f610ec071805f08160fc40c2886912211d0670f8113000a1d046a287e31072017c49c47418e561de402f87408f0714143298b550fca222c41d8d610f052d56282859d08761cb43ab8ec10e8520362e88b550a3220323c0c793086e1e026cbc49102be383a42fc3fd10bd18e61fc848d0c71106e1d383bd005e106a6bcc25104f935460868d50875b12641d68d6f915210521d6c499197a22a41d6841a9ad303d40ca4b558ba22d52683cd07082935962e8837d056207722fcc5bd0b6e158220cc5f9083135860df8c20971b0b545c64d5d95de0e3a6a8c0f9002934ce1bf8135060534be12889889a57036c3814d299a3a25c2691c5bd0825345e179894b064a083c684c667122e3416065811099fb0e54677c3e71b1d338e19881d499bb06fc7024ccd9dee377a665c3651d5d297e24f8a5e951711145454cbf8ba212542694b11829e12445884caf8a363b0a656c07b1bc132661b285c7093e365c0a78c98992b3a646ef4c3b85a2303e2ea838e96e3303c5b8812d187532260f6825a862311741884c2195e6061a5f5c39501b63c7a2a9cccf0aa5073e20c81cf07f60854101801485a70b14169809c968f126c0ca4b35966a2d1c610813117d52d1e59a8b46990b325c64a83cb1779320e48a818e862719b4189424985ba092263dc0b7010531e672681e298db3a746f14c4985a20aaa623c52100f60a0219fc2ed06aa2ee42ce831f08760cfa621c589109930fe05b82e4986b112c3874c2786620e22605c251080103d608380f4965f0c9c68f4a558a3229520eac5d50721073e60583128113075404481ce928312346b7466f965e2504098866e982f17442b34c0b8b1210624afc35512be32e2155c07b0555300e0cf81cc980331b46054bf98b120c3a5f7c4931a512f7e1988d08979b07cc0b84bcb874a117c67785b50b6e36925d1c49b083515f62bd857d08be338a5ccc4610349157e2dc85b30abd2e5e2a585511911295e52b827c812b0f8404a4b95932212844d24b93989212fc6574b9180be00125c7c05717452e3628d8bb69717124c20d4b89872e0f4a5c3c9a5137626e45e38990970b22a420b458b8b52162c200c40100292e0e08d819b17e606a460b4b81833620ca5bfc3e10a9e0fb25bec26317992dee24585cd095a13221b1c13106c52de60988c4696ef04c46134a558b2229525acc0350fb52d4e5a98b5918852d7e020804318012d6625c8cb296a712ec6594731854e1cc4074875a94170f845054b3198f62f2c1318c84965b32b42a68c82963f0dbc58acf271b152c3e42e88630a06216a578c05b050e35721edc5bd0b6a134a10bc51f042e0814704407d87b601f41ec4a9d88b22c5c20d8cdf07f6043a432c4391539054e43787b702a62192309c0231aa235820d0c4d5072a068215fc39503e60682095c35505da0c7418f837f06fa166c0958bab015e0a2430985e1057e141c19f4ad582a6362210bc4f31652085c27d4a8f951e1882161c365058515760fe855c951f353446d4a8b87ee19f2507c59d0eb9280e1a98d868c47280c31180e301c22242501c7890e66))))) (q (q (q (ReplayFast.packedGroup 6 0x44c0a188b1111e1d6c398843b089a14f42998be6829b076c05d807113c217bc0fa83a9029a0bfc28382cd10e90bfe03881db017627842f781f50752053445888c510f10536233805502990b3617f8e32854f1d0c2838d3683b70a9c284850703b601c422c8493083602ec2cb85ef153a1fdc1ca839f1bc63b544a483ef07f2262c2ad8476854f01c405d81db092617bc3a182a705d20c0c0708484854f11642498055110a0ba405d85ef09263b541f78d770ae2139c16641db83b6141c153859d1bc610d406d865300aa0fd410e8906854f141c6a282a7140a1cb2153c50700e2119c02a81f5054e378c06d83f5043a1f62153c3951199076e15380bb03b602ec153859d08761e941f987a8854f02ec1538a0510061ffc1f9c2e90c161672153c07101760a9a0a6c33102990a9e174846700aa0c0c06d83f5043a242a0a6c3f5029a045a0edc787054e378a038c3f303b611841d280710a0e227c66282930ead11861f980710a12141c45343f383b60fcc0ed80710a12141c05d8597133e16842ce894907020a4c110c3950cbd076e03885070b5e01c428485070176165c0ed859d086a33b431883a119bd076e03885070176076c174859d1bc610d467680db19be0e5423089650fca24ec1f38d8f044220ea230c4371bd61fba0edc0710a12141c2cb80dd8c621672038c0dd00e20e9423080bb114633140ed446181ba01c41f9c3a50bcd01c605d876f0c6a02ec2ce807101761674174830301b610d41098cdf072a03746f5893d04423b2441f422180aa081470481f7823e05120edccbb19be1d6a06ec0bb0ad6037423840e7934614144d340dd81761d0c174859d07ee076c28289a7137a0cbc21e84d91daa378c2b8848d01ba039c6bb899503ee08820edc0bb07ee0ba44d989a3136e1c4c26d8dfb087a3b546f1848d01ba039c6bb898f07e6143c28a84fd03b62062149c46119bd08861f98abb1a4e206414982208edf223c68e88a28e871ffc28287f88e83036c4a046359aee2f3423845e78b3a0ba421a8a99060116be033859c8b43167421a8ef71c8515ae42988aa890b0ba43d487a109b2380476a447b85a2338a238c0bb07270e4c2828a2e87ff228c21b888e872734a44d1414d829a03240a54349980e04c45b142cd843a24920a9c1530a12242c10e888e82a7222410e89048177054c05d823985aa0b3458940eb888e352a05dc0eb02a6146c2cb82d506da15a42b182390b6e082c0fe8cbd05460ce41a4839301ee2ff405d8333047d0e4e0a9851b05aa165c1b6855d04710d267128a3d0bce21a2151c4611add03ae0a980eb05460b5470582cd8bce158a151c153072603ac28d8b8d059a0a8c1a4439382a6165c1c982d50a3608341b682388727054c07582cd171a0d262ce84350c560ecc66f423984720b6e65b827c859b01d41ff40eb81d602640a982db1e0503ae0a982cd01d5067616a851b033a2c4a166c88109e103ae0758153171a18d20ceccb704123582075c153171a165c1b682d50a3601540ce82cd06920e4c434824f044608e40f9859d08e2141407544718b2e1684318416782ce11c42428589118511c60b384868693054c16682d50ac622542f3834f06920d2a205ca5704750b360a98055033a2e341b682cc872700440fe8bb484c700d4242415382a60e4c13183b18a2e126c62883a5076216145aa8b2884c70e4c28b82630ba22942131c39302a6145c131847b066b0864151c2111095098e20584710726163c0a9851712ce165c2ce852305460cd41dd8ef5001e096c040875906de0ce45fd85c5177631bc27e826304ca316c63f822518a5102e1c981530b5e102a23dc58705ea0bdc7048e3c88170e4c2c781530a2e259c376859d17f6015420544718726054c46e89ed1652145c0b883a1093a1f1c23883bd04660f1c2b1856b08f511c628b849d106e1f1a1c9c47117de054c238849b001a167421a839319e60cd43b78741070234ac3a1476f82162d1a3a1c79f113a15d447047418a0a1d043a1843d10a11d06768889f198a1d5a238c15310fe11c431ac59d0c570a8c282878088e3054c07e815308e600343768055059b0b342ce840b8b8a1f5431a8d62859b23040d2c50513d5054e0a985d1034a145c52841ef889a132a0d2c15317de167421a8153101a06940f782cd08e214146b2840a88e310d46b2822e859b119c1958cdf1c0e1acc08083b283df054c5f781a502a6203419a808303de1d04282859d0f0608be483843b0ee107be0a985d108ce29440eec5bd09a506960a985d10b3a10d416f81dc82a70b342cb859d086a07bc28b8c5107763bd41d28201034a20e42c38b8508e22afc06581f312aa096c3158339045e23146bb815313d108be1b789eb18de30b43ca882283df1674166822f03de1d143b785051dba248a3b7c7930ee210f448d474586562b7a0f7c22f059a1dbc3a2805503de1e4e1ae879506fd1dbe28288c50edd1d16166859d045e18d40f7c1ef124118d631a821d113d07be51e887503de1f62117c59d0dda1d14166822f0a0a1e7c3f6889d1bce1e4a3cfc43d1dba1e7a117c6ed045e0e064cf843d0f3908be3a28381087a08bc44f43818dda08bc3ab43359c4a0cd2166c7af059a145c1dd8ef507020bec3e643819746167416687bb0f5e145c1dd82fb118a0e0469a8908870310dc1c048c586ba) (q (ReplayFast.packedGroup 6 0x2fcc5c18be8812b357c04d819704aa15143e08067884e2d7c0338523029a2cc404a8b7d18f9019e033855a8a1703b4192821503fe142a29bcccf093e3b2c1c4450b877213ea244c32501f204aa076c21513ce03b220fc5b703210dae5b68c37025a3032076c2150d66032c06783250412084406981ff041e118411282dd059608cc0f985c9013a0dac0768421085a06dc25981e70c52135420f8c010c5615542b887a2883f327c27687810f4503b610a86b301960b2c16e809d06d60c942e480cf041208440ff820f08c20ac4076841f1dda122220fc41f084f009c2aa85710a6d107e0a68c9e81db085435980cb05960b7404e836b03fe0c941078461042217241588309041207cc2c98435084e107c2c58dc101da252428585590b3a216c13787fa8ab3140c284880104de2172285c59d100e09bc43140ed842a08442b580ed0a1616642ac89a48ad70844076859913750dae1b58e84883f10d411981f3083e15ac2b8859d0a6d15c628185091002265c56a88f08ad716742aa441f886a17f420f84d509da166429b455b8b321556403897f133a1eb443289ae8a6b265c5e389be842b0c9429a8051042914d6192824109cf0c941658534829b05342aa859b101505360a6821309ce10e43d6421590920c32083c107040608543e445378ff6264456a88ec8a6b0c3411e82f5044514ae19282408a1716644a64363818a0d8a283c4130b7a13e227dc23f09ef0aa41c444d1900a23d456a899a88c32124230447797f2105a233cc4516e604b4609437794820c52156c2ad06ed0e2e11f82a90715074e05481d280cf019c65a8c870a9e32aa230cd51061d113e186830f0072334221bc80b1b95087610e8314883716a42488a5a88330aac623829b1dc5100e45788b50ae90ffe2258e4887f70ac435740ff81fe22a417c825107df0d446fb863287b70b542ae851b1af10f461fc86e687770e5472343a9848633fa1c9c70b158a1a521c0c89302ca1ac21abca2d0d221da219fc10901ee2ca210cc5170432212a193c5930d750a7e14f8eb313c6246207ec58901f90c662458418862302cc5bf42ff889e2dea177c059171d0b360208900858b0a34505408d833e023214fc7d70e5607243f6422f8ba23c1210ec03b1481081e28d852a840b37dc342420185060a04162825c83eb0f0431c41c380760eca080c20f020106e606e8b1682a70d7430c414d90aa26ac6fc88e682573544359831481fb0bd46a88319109103b626a85870a6e13b2073c3250b120fec37440dd874e354465e8cc28177009c2cd4067972e2cb2013c02701ba33cc1fb814d111a041442486c0804f02ec03380270a0e14241c0859c8177037405d831119e6053205dc0bb01ba019c24980e707a22782073c0270176037403385070a122ae43ce82a703ea337449040dd8b3a019c06e80270a12141c2cb863081bb039c2ce843501ba019c013814d0a0e142405d89e100aa221c10e892081cf03b406ec067004e141c284859712da037401380671d02141c284859d08761e74294845b1ca60d4c597892080e3025c6cb406781ce054c0388067074a126c586820080cf03f402a80bb004e141c073815300e2167421a806705d235dc6f181f301b60fd40dc89070256070c4ba412b84be081457c812b0752261446841c38a0e02ec006883b1b5223420dcc0270176141c073815300e210dc201891b0ae20cfc26a891d1286003207ec0bb01ce03f20a9c0bb01ce0b3417f80fd99da1672073c0e7004e141c07e8467029a221c0a98de301b6279408f83db0775054e0a185d910e903f62f780e701db053401385070b3a0a4407640e781ce118468782cd0b3a009c28380ed845e18ec2a68e5281cf0e946a4835701f2081a013c1c301ce33cc05d80e70372009c076805501fa16741ff8de3053e10dc0a9429f9356268c4b484031afd03f607380bb037203b402a859d086a0ffc77b83f481db070c07e80e68187047c4f24027817606e420d80e70386251c2ce83ff05d213940ba81251bc635dc013829f12f625dc26d8dfb018603b43028d470e7e142c287429f886e100c4d58dfb134d070e0a680e70e8a070c05d81b9072503c6195884901e2004c37441c381ce0b340a641b983860a7c0dc80bb01ce015417783ee864712b4265429f81ce06e414f814c85df08742388e52853f119c26883db085e0eec07789e48387039c0dc84f5029906e607380fd053e02ec073841b054e0fbc19580e701760154233847706ba381431d8e53038606e427d831f064635ac299853505de38aa14fc0e708ce1754597832707220a7c02a8bdf189e048404e44f588ce221a273c97b107e37e446a441b81ce0b36108846106560c32073c2cd09ce039a166c2cd1e56106a273c0bb0836139c1668ab91bbe036c6f189e089cf0b3420d845909360e941004485836e293a23bce8f0e3911c66608142883702ec20d44618b0e0bd417b8e090d450b3605d82cd029a0bfc20dc41b0b3a10ec27b8976883702ec1f9c4f50f490bfe1d28b84859b02ec15382ff01760b3466e83ef924a141449542ff829a0bfc07381f5864a377c39a80f903e9039e05d80e7198a0b3217fc59d01760bfc21d8b0685ff02ec166ca010f4107d642486e883b7083c6df414d83b602ec03889e10bde05340fa85070eae351444541f583b602ec03889e10bde) (ReplayFast.packedGroup 6 0x26412e41b98896352a0ceca9f028905260f28a90827b04f4186820308c103e64d287fb038a249a073c39501d5034e2778db909ae26fa05ec97308722692033c3550ecd014600a8643019210ca023c0bd00ce034c196805101f2011c10880bb1022255c2c384d50a2e0cac19a80e7042a05240ce8e21100a109c400419d9c421eca0a4c7851ca5039e05d8827125a24c421388c8817b08e407c404780ce034c0288047065a0c92023c14901f22e3407c80d3065a02ec0dc819d0a92011c073837f0376071c176837d0b8a171c14683e317720c8467f805b051e02f468d404781f2034c033805106de052410480470a320cb405d88f511da205c4658ee71572235a023c5d1064e011c11b8568841306e40ce80d3065a014405d806706560a7c71088051baa1eca0dcc0d306560cb405d805100ce06e20cec05101f2034c196806701762324176819d056e2c4a0cec06701a60cb402882f68293067403380d3065a014405d881101f205244d688e91baa086442b4149833a03e40a4820904332c4c1218cb88413067403380d3065a014405d881119f2034c196832b017605243d58df90e8d05260ce806701a60cb402880bb10220cac0a4419d80ce034c1968051017603e449888c9033a209c1d48b12833b20446ea88c8829b0d745cd40bd89ae17145dc895f0179052667c8766817b13f4276409b829a026c0e487f480a3014407c82090a360b5414180bd05e606740c48148833b014407c819d147a014410480bd01f2146c16a828300660bcc069832b1a0a05261a688950ac5014617980f900a205241088218829303e402885930b56003403380d3065a0c4c3f88c7880a30144179863e80a303e417980d306560cb4033805117de02ec18783091a6a05247024313817626e44da8ebf124d014606980f900a202f4118856280a30bcc07c80d306560c2c336892900a1026e3bb814d0fb9014605e82f30626255404d8d050346014204dc09b04ae37da07cc0d3065a019c05d80f9068224ca07cc06701a60cb418a80bb102203e218ac0bb01a60cb418a83419016394a184c3090f4d03e63e580f8862b019c05d80d3065a24c449684db0a520bcc2e283530696090c67a430f926234d4496430999ba200217bc0bb109d0146028823a85eb394c49342e585ca04dc0978b3885cb2d340988bf0853f1f443b38e21119108a649382b910b50876169823a841f1eac29487ac83ff139c39941e988c62052069cdbd01a5076e53a8a8283ab16a471640e781ce216a0d2c40f080a10220b5c2a105c905462e885c50b8e149424f85f909990406294897e81e32c8413e40d381a60404078410d960e25fa07cc0bb1016394c49640e79bf226e2069c0f901a60bcc2ff89170daa083c08640d381a6168c03380e70daa16241738151012602ec3b3873315aa171c3c8849f0682122c770415181a603e42d180e7041237fc1bb80510daa019c1b780bb102211340ed8d2d013607a411e40e781ce019c0ea40e781f2034c0a880e7041e019c1b7844d034a02ec37288110b7a076c1198bb681cf019c2c98315061a08741bb80db0b12160c17b80330a7e02ec1e0816b01cd05460a8821100ce0dbc6cf80bb0a7a0bd20edc349191d05460338151012603e4186837700a20c54069844d03b627ec306415181f2034c1bb8051062a11340ed81e681a717240a8820f041203e406982f31a110436682866681a70544104806703aa0544033836f01a6084407c810d03fe08cc6cc41ff91f2113c184862e81a70544107820901f2019c069848501361fa20a6c1c1037e247a095c5030f59034e0338151041207540a8806706de084407c820f01a608a409581a5021a32446008ced029a1f2c076410d9022054c21d810c82570dbc21a810d1922323409581ff0b8a152c47b89330cd61ed20ffc5050a1233144d3410d902204342cc40d380ce0dbc0a8821104120ecc069836b021a23e20d2c849089d054607c831302a20dda095c36f02550546028824102a208f2095c29f1859043646081a5102103e6086844708ee0c3c07c81ff025511de1848dc508ed139e3cd81c50eed04361868315021a2122242c2f3122e34146c540d381a6048a1d9c09b01ba1cba192c0bb10210bd64058c9281cf321407387e0842b38dc3a341db80ce113c696830901ba09020eac0bb03731d9c17680bb01261d1c3b38dc90f55039e46589450f8623fa06ec09b012e0b92033c06703b603c2033c32500ce0c5427b830e80cf06e40ff80f500ce06e419280dd0baa08cc1c840dd8372019c0ff80dd0412345c033832503aa06e4107806703fe037410880e7042a17542428f2e842b17541de84c9092a0eca073c44d00cd037624980dd01ce37a20dcc067064a164c4a585ff0b12160c2bf858705ea06e410a8d2300a214ac2c9894b0b0e019c2c482f5064a17fc0dc857f0b060854691805109cd08562ea8d1f03aa125c52781b7099d019e1928067061e085427bc20f1091122640585c480cf0c9466c8066884f091c299851080cf08540ff80f500cd095640585c2812b37e44784067842a082403380951a2d05363d38979087226a2076c8b70f59025610a81ff0911019e10a820f03fe03b4184821104120c941c885b709120444227850b0a6e13dc08880cb0722173c1bc84fb1abe025425a838913ae339c1e387c100ce))) (q (q (ReplayFast.packedGroup 6 0xe744d4810b1382254411081cf821627041ce89a905ba254432f81a1136a3a2473d41a1873a26a408589c1039e25441f3820d03e223c40068245048626fc1e681a10a2908360f888f1073a0832122c1f111e20e7400680471166091475a8c46848b020415f892d1d72091215fc1f111e20e74006851f07f509161ce8951021607c4478800d138226a4330834b1166161c6bb82bf0cbd073e0f888f102160e7404085d71ba1042e0f888f1073a00344d483d1021625e40e789b5042e224c25241cf873a26fc1e88951021625e40f888f1001a39fc74d81f3195d042e4df839d03e223c4006851b010224b411c89b51576090c163824502160ecc0e742c783e223c41ed8997058e2d641a989fa87b70e744d481f111e23abc71f8cf687a307c4478839d001a0b7663682dc873b0b741ce808106ba24b21cec2fd073a0f6c4da83d113822e3442183010ada13bc5f78e7a87b7125c0f888f10b56305c4e083d188b626fa1cec081125a0e744e08db110ba0e7e1be82b10e3627cc155439d85fa125c0f888f10b562e342e88567065229544da897908e6210c6ee8306864f3a9438d41f185ba35d4040892d06b2281c0f9839d0562090c130885d03e209ec623882900ba09f44a889c1137e147c4da83271cf613644bc8b890aa213aa1cec08115fe24b2193c081125a0d640f8849b06550b1e2488081125a1bc40b285890f7a120a0f8c8010102100c4964081864e020204ac24f04fd020602388b3010220046f387a7066202541c88388812b0b4404a408193820e4404a8081058e303c4d481f111e2093c1a781650a6902061c889c1008e07c447880950a7a0e740ae8081135232b44a883e7073d01de290807700290e7e0f888f1072205741a78cb7008e02044d4834d0b12202c6358ca5063630440da8d13196212844cb439d937e0e744e081f111e202544d48bc7132e12440b284dd01390e761c88c3b01290e461a9848883e307c44e0832786da02520f8c549086d05560f88190812b0b740aa80951002379c37687a682ab0e4404a880102aa26a442e89c1073a254402f83e7008e22cc17483d10f4e0e7c4da8843060a036c19383d287a303840e08186873f02540aa89a9072227041ce895107ce011c45982e910ba20044a8805f07a60e546f387a707ee112c0dc841301b6040c07985bd060a2ca46c6439d87220254400804711660e7c6f383ff0f4d0e4616e809503bb0f6c6f14155808e05544da884311660ba404a880103ba0e4407087190f4d0e4602388b305d205544da8843060907761ed830482ab17541ce845103ba0e444cb83d111e202542c780471166192c249897907b60fc41748e6d060a05545e743d1812a2b54400439d812a200402388b31bce1e9a1c8c48b0b5217542b3880b081d025604a82dc802f005c70b4095812a0e4466689788723025427a89130f4d025642e89bf001a02521c6c39503721e9a171c26f05620e4216ec0471165020660785d5092e191c0c880b705ba23c461d834f01020a6c17142dd9166125c752818e859702ec3114297808e050a112c755052e1d6a10dc8730a0621e20e5c49d05c9055e1e888ac8153004466340898152356c6da402b814a150a00bc02b002e0cc402a8b668057005c198812502ea0de40ab802b1b6617a42ef81cb0112325c25f8a3682af005c0ab80a9015a31020abc1570397005c1988c3082af04946d985e90bbe05d41bc88970662005c604402b815202b46194017849206c40db82d106620e342d685b30b6e191c16e841f0102005c01581b5008a052c0c780ef0396055c23c821b084607aa10dc2cb0445055e022804702ae08f2015c05506f20b440ba83310492065c0db81b1036a0e342db864705ba107c04080170056049410d8b37044a2d1418d8b40844b2a3c6928b4d06362d2210dcb5d16de0c6c59d41cb96523c2a0abc41d043500ae1e4849f024a08941168b4b16d22d5c5a18b65166e2db4058802b018a13a40e586210c3e192469f839d14fe055a106c20d0019136e05680a91871133e0ca8191019620ba12cc00d04b104c60978131169d13361b78060848f1d1c1238766862f12b42458d42816702cc68d831704be0f2451144af803e012446780a918490b961728b70893b19bc40941cf8936073a24cc6450e8d12162db839088ef004c007821a88c7334c690827e88c3298c3d64239874a08e427944598aba09ea227c45d03ad109e4e08edd1385020e0418746881f17542e1849f099d020e3bd81130c46020c5c88732881731444108b98875f145c77a83af0029102624e85fa880b2014074897c87b725e4074880087b3111c3758109074e2ff21e8c8b90a0622ca1d9c39503e6034a1d4c1ed01e10e061ed801486ef12641ec436b8072086a1aaca4d02850d261288d40854732f41514077893a01dc4354341922a10ca19fc249071d0cd606486b0865b10d4443432b8aea20946c3426983f609a2193c3950371080e101820086430cc41688dfc863312341e841e9866e07a218ac5d506310c4e2be8bca861f011c4a7430d8162369a184c3790f290bde24f8b5285e712342a9870e85db0e5454542b789262faa14fc49107010a3e2ea89c684bb0b5420542038066080a11cc585067e2ff20fac1f50e1d086616885dc842b24e45454211874a116425742098242313a101c0f100fe) (ReplayFast.packedGroup 6 0x945d68c23031230640cc8003096e05d405881cd0c42353c4678b5b0c3e34fc2368abf187a02d45ff40a5822e031462e8c61004a2eb461181891832066400184b702ea02c40e686211a9e233c5ad86250c6e187c69f8aa5154e0f2429f815b0996129c1f483e118d202942a08c5b18ae0cf4779815882b7045c0628c5d18c200945d68c23031230640cc8003096e05d405881cd0c42353c4678286818b08340128bad1846062460c8199000612dc08b817518c202c45184025800605d425b802516b6308c63080a1022e297406285e918ca177c601402582f200940538c60804b0e54001815b17fe00940da81a916b506d660c8003096e045c52e85e90bbe06be0518c2283532a2c05a40259846056c5ff802502ea000c25b811703520f2403185f50bbe07340cf80648353308c0128175000612dc08b81a900c617d42ef81cd033e078463241a9879631820adc17502b617d449b8c6082b705d400184b7022e177c3e98c22817329740508a6e812f015405c4065885e3192026c285013900ee5ad81170099000e630827718c6074c1098c23000602d416e8bfe80073184611800318ca025c62e803b04ee2d6c032816d175a056c062814b036a07720b6c001023b01fc1ea8c5e80cb2d6c6308c23000631940ba80c500ca2eb2062c0b1022e006452e85e50bd217c42ef806301460f24110406582ea2d6c13b8c6318c2062460c81991069000e13b8c6318c2084c062817500062ffc05a8b5b1846067c41a4003818a05d4630827718c6045c0d481af16b605b46a3811d1846000c03241af812e05e61db8c5c82db045c05689d4818b09dc10980c51bea02e20adc213022e34140bc8728818b025c62e82130192091204bc27718c63184109811704d2319425c83df1846025c5ff80b516b6233c45085ed02ea18dc1558670812f067c05883df0972045c15f84ab08da025c60c80c511b6056c30a81750c6e0aac1f44097822e032c04b82ab02da0fa40d782cd06ce316a04bc1750312025c5d642bf8162045c31686550ca218941f482bf0fa509a661182c704d102d6064802f027202d2163c2c716b60b7602a819b04ee318c6308213022e011c089882f02ea032c4198a8f18310b1e08d8c6104ee318c25f80b10426045c02288cf029617a42ef87d302ea02e213bc45504ed0afe0ba82aa84ef318413b828787722d6a13bc28704ed0aae00083c9079601fc5d64287822e0ed462e88cf0bd2177c61180b102ea29cc5d68189183206640e684bd0842319213bc213017109be25d84410a8d09160238e14842728f41e08c5e83a712fc611412b82561fcc3d1412b8a0a04aa08bc117184503b610980ec822f045c5ad81d317fe04bc0fc421187960e620e9c11716b6074c5eb813503f30ee463141d3824a045c5ad802f008e0324417810f076e3a2208bc045048902e60238112816b011c08a409f807e067c1ef8af11a9e36d204bc3cb125e24da048c7991831014e0238116800300045d6805318ba0b3c62f405380a6318c04b8b5b00022eb4611813718c212fc05b8c59095e17a42f685df0c6e084404881d306f20dec4228c5a8003308c04b8b5b0032014c631800118c212fc2a381370bca17a42f885df0146306405c83c903c1025e0008097016a2eb4611809f02fa07e204fc0b5175a31841db8c5d0796014c6318c23097e000404f89370bea17dc2ef863707d20244419812f04d310bc5ff4221983207867118c5e8173027c04b871703f2018a029c421000300046308c65097a308a011c54b18cd00066308c6507be317c0008bad016a02dc5ad8c590422193c1e08d4f07aa014a000cc6518c20f7c00085f30bee353c31b821118b202e4134400198ca000462f822116b602e462c8c23050e315c1e083c9078e008c38b848f18962f5c66781e1103d088662f808f18c20f7c04f82210bc617b432e8637118d05e60bc8c188443308c00c8045044109a66118b5b0032088652e8547044108361db8b5a80a7092c62e400198c231941ef8053175a02d405b8c59041a2d6c6118c61013e0004122c137044320f42148c62800300fc327864d1a9e0234000804884230834630405380a6308a106c24d18cd014e632819f00ae31841ef809f00a61964298864d08da0fa41e481f080a700fc0298b5a83f32f5c0eec1dd18bd07c61df8c5e83bb05d40bc8c19019639a20e7ca27144a16fa0d0c58f0811042e66482ab04ee382a040c1a113520204496810b1d8a20020d0c9bf03422e344e080810bb224b20d0c10b0342011c0ee88b283430204496885d03420ae44e082b1008e22cc0858801039e26d40f881f91b361f8c1848c2083f3217402388b3010224b40d082b91382073c4da8a190a2e3bd40f8810b10022544042805f000a22a40c381bf0f4d07c6085880101c2102c3d341cf808e22cc085880110860c04183856d01b603841c684ee8343011c459885d010224b408588010342254413781f3108626d41c181c5042226a20d0c081125a042c40081a10f4e06fc1c141a1810224b408588010342360c4d441a1810224b40f888f108ba113c1d689b505f207e4134410b83e223c40e78081125a042c4e0885d057206844da80471166210c134837d04860d4c32d41cf834226d404081f111e224b402388b3039e08344df84d9072a0e7c277835303e60e8c6978c46841b)) (q (ReplayFast.packedGroup 6 0x202005c00b17d9046e5a88b7917ed00f601e830e822f16ac4ff8491078500ee0b2803a82233b744dc40fd8a2e163c4b340c5819e031406785951c261d8c2ec875e81a3011c19c40cf8ece009c2cd8766818b3b943b240c1875601241bb40bd87f234340fa409786ba18ec1bf82bb012d02e62ab85b70c2d01b62e6806c809301241e040b1817622e2056ce450179029e0708180814b13fc18e40a38aae16dc2cf40a181d2234c3f381f3072a33aa04bc2e91ca638cc6bb8ce107c6067c0ec409586ca116a03fc09510e201fc04888a2812b02ec71c88a4812317640a1407f81763b94452407d87ee0f6203cc2c9012901ce023886700e6007c03c807d00fe1674474846b066e053445e407f817638e4474407380e6238405d831311d101ce05d807280fb239421a80bb11d21bec03e88e70a5205342e2407380e623a203ec0bb1dca23a203cc9130ec101ce471844900e6011c37d80790a063b94473407986de053445f876110ce0ba46998ca880e70cdc23588150df6239c0a6836f0a063242036c5cf029901962ba8022809b0d5c3db4049801e0f1a011c04d004601943ad831308be1d5437d874b06ba36b43a980490e9a38647578750804701342ca8a2b00450196772804d81761d72011c7530b2a384c3a5802306ba33c439285c7093e1284352875080931d4c1f384e50a9208943ab4045892a29da01ac1ef0ba235ec25881a280672dac16040318ef62abc399400f808a003c2e8800d0062123c28c804d00da01f402285d1009a003c0328033008e00341d785d1006a0a542e585d300222554173849f0b8e0d4c1a78243017601cc55d804880db01b41ee404d808e00c4022804d01a101ce49380f91c0900ce023848f00622504039803307b901ce0188519009a0dda018c48f008a00c400785d1001a146472d88fb00f900c6023800f008a174c0268035002200f4018829500e6051c1a74073836e0dd40d18ca080cb004c263404d808a174c01a84b3052a2c52024c805028637ac4be40458a322942007c049001e123c026816714a616c403c804502d21572024c00f091e01340b38073049e0272022cab10b123654200400f808a146424785a908fa003c02480650b7d01262bc82d511860d341a88dab00e60122032c2d5001e14642ae8053850620ac03c8e90801f011423e8013001e0bec65188c314a62d842e98b1e808b01142478e8d009a01e41c0404d8a32396a024c51904fe0a0c1ee825119c9011602380348077310c1a8402f8c463692014c24f06d20d3a012c0330196062408740238e961d243a7875300463b943ad80251caa32e45dc85d90cc500960c9875a804730ac507402193c2055a00fc021003e00940118964804b05cc01040238042172c72a8968804302ec4b5401f9c72240a005cb771691002617b8b931965001e4088c2c80070d1c6ab400198be308c0008021175900060038c611846000463284bd07be02c41e480030a5d00062108000800f00042108c2318c202c40038c5d022e31940cf84bd001207340ba8a9f16b6233c00185e280131874001c0011a8e10840118c648003000c5eb8001183200240bb8c228013002c5d683c107aa3174611800317ae318c0008c19018206643038c60800f002c1678bac8003000414a8c64800331840058bad18c6000c5eb81170972007c611819f016207343108d4d101e2ffc0d68001059e3172000c0b10972045c0cf81cd0c42182430e800317ae00043df800700120134046401f80162eb4630801f18c612e41ef800317ae045c0ba8a9f07920f5462e8407004a0fa432786570176110a012cc610162308a00fcb5b015a007a005c00317ae002c611402180062f5c005c17d0015007e62f8c6318c212e45ad83df022e000c5eb801b009217b431b83e907920efc2368b5b18c631840018bd7022e006c02485e31a8e203c5ff80210bda18dc25c83df003e319a010c00317ae06b40488c228017000c5eb8021022e317c0058b5b1d2e02e2005c3b718c2317408b8a7316b6000c5eb81f9126e17cc30480a7080e00a400582108047000c5eb81170852329c5ff401f80020fb4126854b18b233546344003800600940118c5d003e2ffc6308a8b1cee2d6c05283df00c9007e0118c5d022e00bc0658c19008a2d6c00f8a1d00750116017800304ee008c067867d012d00be08d8023004a000c0298c19008a00bc5ad40459846008c62e827718c6009400184b7022e000402280a1029617a42ef80a3175a00cc68a807f0222043c07e813c80a70314632827718c6008c62e80250006045c611802f16b6007c05d826e805f00bc5458052818b046c0118277004a000c06b8e730cfa03140a5802f00a503160898111007217fa050c01f0a8d025e0128096804708346308159175a006402280c5000612dc08b8a5d0bda18dc05083c918be0efc08e8a6b0a92056c0118c6882b712dc0008c67049a3164150809d062a05ac2ae823c823b0f7c2568c648143045c52e85ed0c6e17a42ef80a1004a000c25b83e907be319462f89ef035e3062062c0250002031408e8bac82b300940b640c581922ffc0658c19022e0edc4ef8b5a814b009400184b7022e0aac46786010ce1009600184b7022e05d40128bad0312308c60c8199018a317463080b1039a18846a788cf16b607e4052843503e2045c0628c5d18c2) (ReplayFast.packedGroup 6 0x3de0a6813901ee1b6402c805b023e018403d80751126051207bc07b01ed059e02c812b80b61ae432080470d5103de02d8adb01ed048e368807380b2016c6b6807280c3016c03085cb02ce04ac0b2807b024505ae02c805b1a161b3c6b686bc82d3016423a86f882cf01842e5814d80b604ac03d81051a162b6c37f414982ca048a09cc05b02571c24698870a8247041402c805b15b61b6408fcd6d0d8d041602d86e081ef34c436f4061831a163403080c30b7d018602b80611a7627da030c69d11fa16a403d8d7100060f0c03040bd817a0bc407b40ff82de1a72071c0e3004503de39080bd01e32b4438a80351d161c8a06cc05700b609aa05ec0d9017a38e4685870081b302f438686f90df6112466d801e817b38e405e40c3808e021a05ec0470d6e030c3908047017a1a5c248800d02ca00a426e8e8b0e461ff413185791186027205ec0bd01a7011c35b40bd80b2015c06986a716061bdc0c280bd0e81034e37786f700b618f43918d310e41033632086c881871c4436440bd872a015c02d8d810e2a3b241d586e280f3097c0064039915a224444181a4804b2b1434140158b561332004cd310f59001e03c8703008e02f401c83a7004a043c0658009000e005405d83a5072a28f42c880c30ffa0e4479440c38152036c04080d303e6080c28d8e0d17c200842ba88f680f301e42de8007004a00e41d38a3d01e232dc1688d6080f300e4004801501760eca012c16d000e05ac01c80470012005405d808107ee111c20680db072a383428180c2802b001c1b68039074a00242238015004a1c3c03c4025800e0b440668015001200e41d2807901ee001c0238039074e02f451e83191326009406b85b5071e2ad422c40d79b260a0a066c03900120e9400a8a3d008e0e9c05e810f01960c6403cc0bb170d005601c83a5000e011c1d380bd02da111c2c88ddf092617542648015021e1204216860280cb02ec04040158522001e0b68007040e002405e80d1088e28f405d880b0a7a0c8c1e28c9c800f00e402380150a36002405e80d1074e111c51e83f70176001c032840d00fa03dc1e280cd1e4e09440a28205004a01e2066c36f1022322a032c0090176001c05e809b017a034451e83bf1861001e05d8039008e02f406883a7088e1234387806505e6043c04d80d70966033458f8d8b000d0196223870f01b602ec02380bd01a228f407b885f02460c640b2836f102230b46038c8f025e0194067401581760054004804700720e941ca80bd0102036470680eb821a378a06ccbe10161005600480bd00720e94023844707ee005445687a305d20c0c06d80e1081a1fea00ac015134636ec4cf40158b3a10f408e859a8013011c01c83a7074a02f40b6844707ee164437d85951b5a2b840b985b50b6e1c0c06d83b7002a004c05481fd03da0a0413e8189056205140a380d914c20dbc0048de300fe0d7441840099bc601fc43a821b001103661b7813105ca23044f5814d0a060e6c6f18878802b00e41d3844702e616dc381859507ee16d41d2816d147a16443758015019a0524301400b89fa002a01ccaf901b202f454385b702e6034474480390b7a111c55f8a3d077e03ac54f8569190a252464d40eb888e0ef206cc44701b200e45438485046a0ef201cc2d11d1203ac2238abf017a0364307827107de08cc01c81f3150e16dc1fb817301a2011c71380c903ce059a06cca870b6e05cc05e8e8901b22a2c07f80bb0136034460f8af905aa034404d8c2f186e0474274812b008e379c45640ff85a2036654385bd1d1228f42238283153e0ef2061cde3016102f614983a507ee22346798447147a036408f80bb01861bec07f80bd027216f424980f119d2041209cc0d9018604e414785d50962357209cc0c3066233cc08f80ff074a036405d80c3088e1bec05e8299105a0416121817d09a2202c4ae40ff888e030c6798a3d023e03641fb888d1e52094c6d78dcf04a203fc151819d0b7a037a061c11f01b20fdc44680c3020a34e409c4105820a0d6a09cccf3088e02f408f80bb074a0e540b481390b2a02040be8be100aa109c28d825c8273111c1fb813919e628f4061811f017622340b68591086607b424f80f10b6a146c2cf8254827333cc2238a3d0186047c1fb888d02da164421881ed03d603c42de870314ce04e411e4169818606040b48ddf023e0fdc09c812102da16440f5821c8303111c061811f02da0fdc2c88169086607ac1db84b1043905a605d859510222e3424440c38356111c20880c302d105f64d2899102f3332c4764145802a3c9c6ca40d981b2047e1db81fd07ee223422388a903ee005206cca3d19e605140bc83f7111a3c9c0be82a3115200542de811f01b2000c078417d947a0fdc4468f27076e0f040b68591002609441a886ad085608720bccd11149e23646d5827a828b28f41db83c1088e06dc0d987db028a03fc104836e82db16ac51e85a9078a01841b78895043105ae2e982ae82d303ac1d380148293138c0a480110751059e062814b9aea008a04dc09b03fd04c623381310295056e311830682b3284c50a85be81af035c6838ea90829055e6ba80c482972cf409b8bf4828f008c2ba80c4827b0e5406d8b8a821b0474023802101ca043407080db027a1dfc153413d8efe04ae6f687fa821b0434708850c823b04ac3d2879d0a12)))) (q (q (ReplayFast.packedGroup 6 0x1e440238cbf086a01e40a38db70b5629543c44079808e036c6ef862280b701240038379008e008c033873300b6026c1c1828b00b20f243cd80610f12188c469861317c5019e024806711021dea033c00f0f2201843d680350f36012428d806704721e244c08a7e80cf012403087ad079213c2024c0610f5a1eac02383790e8e019c3bd8079010e1ccc0188ec9079e0e54045803500921e6c04d8aa317c6021450c862281171d1c02387a309320d7a043c07900ce1dec3d5874700c21eb40238023001a00d43d1849909b23b9c0f1830709de0adc3c440798f56091c74a808080cf1eac3a380610f5a011c011851900f21e8c2c7808712ce031417580671b91021e023802300c21eb403c87a30a321ccc05087890182356406d814680f31eac3a38047004613640fd807904f21ccc760830709de1e2406d83ba80f31d1c023802300ef359c0624073818a011c0a5400f801e1eb4030c5d90f55003e03080cf008e0de4007877b00ee00d43cd80730e8e03f4399803101362b040c3814f0632188a039c061019e003c03b8073001e13c203bc061019e003c3bd85a9008e008c3d180770e8e01e43998ebd0f12081c02c4079801e16a40238023092205944498059040e1ac203bc7a3008e3b440114061808e008c03084030e6501861ac8061091a011c195802280c3011c011806109220caa030c789008e008c1758deb0e65016e3bb809b06fd01663cd877b0f461eac02d8789072e016432f87ac80b71e8c3d582fd09b2001c24c830709de036c07340598f460bf473f81f30932146c16a827d04860d844ae4057823604bc09b8b3e800702ec00140258226164462a4003800602f40128675008e1aa402b808701c2069a012c047000601e4043806100b2015c19b818501b602e2001c077000600940238698804b021c03b8003004a2b1435040258006021c03b805900ae009433981bf0185009623480608007015c02d8b050006011c03080250cd21ad2012c06100060cdc0458087004a1c2c0f486111a023b4400f84350af61f3c43e8704804b2b1404340038116021c0018ac50cf5000e045804700060334012807e819b021c0df805900ae030e070817e811736b403040878006011c34180bd0d0e01dc34080871aee0ae434a805b03e607ec347895711d61a4a043c00300ee03643404079800602f402c80570d0e01e43544077810e022c03b80c3019a007c030805900ae061406d80a2819b336c37c408b80c2173403b808b00b21bf455b847514be1bca061c07700061a3402c8ab7000e1a2a043c077000601640438cf70d19021e5628077017a016467b86ce80f32c0c366407780c2000c07f8079010e01dc0668e8b0e12122c0618ea0819b2b6c562868880ef021c030800301fe022c349871d13fe122c03b408b80b63a54197408780f2018405e86cb010e3b9436c4087817a018456d82ff0da101e6030800301fe02f402d848f1e0e01e436b8d310db101e6247800301fe018478385211d4201e4001839280f3123c030800301fe14847508e8b0d2601de562870880c301dc05e86db00061a5c02c8057030a060c56280db037e1c3433f8e0300c101de0018697017a1b6c02c80570e022b14386818501b6336c6ef86f680c31bdc58180d28007000c390800301e2000c069800300c21a9c001805900b61c8455d87150dba022c38080739126085a030c00300b2016c03c80cc800702f46d68002802b039400f400380060034030800300b2015c02d801506de059c039869b06ba30746388bbf031a01dc36382b919020a6c61f407780b6172c2b386bf15761b12030c05902561ef402d806100ee021c35c836f06ba31d2043c05b00ee01841b7836518e901ce039805900b60d0a03bc0731b8601dc0c4806100b2016c1b78c2917b2021c48a8c05024e19d46b680c4810f016c22b8c730976048a03bc06100ae016c039836f176101ce1ae8da280c3370c001858d06e20f1c23f85951911000e030807305de015c02d8bb3000601dc5df8373054901de039805700c2021c5e4807701e9021e030807300ae016c5d98ee50a8101ce03983c680ef01cc030807703620bbc65683be80ef01cc25a4003800601dc0ae8cac80ef000c656800300ee0d1c39e8e0a80ef0d240b080770007018402b80f700b62ecc12882ef00062efc04380730212127c3348169020a2f041f3835d0db1042607b805700c22f14039810b174d021e03983c300c2015c043800500e601640ca8ba70936042c5e281090cf233ec33b410b80b2015c02d8bc1097a1be404587088213015c0938135173a10945e140f58b822f12043c0f700c20bbc0c5805700b62ecc1a38bbf04a203d44c48109010e169c5de869f04562e7418d8bae81ef0f0c039c06109223b4c023807300c214842d4849113fe03dc0af846300ae042c09c811f177e045c5e4411f8b5212444ff807300c203dc23f811e8273016402d86c50c82050a08fc5a9092227fc07b81630b1a16542ae841881ef124402c805700b62e7c2a088f3174a2e842e080f7022f14a408b86d881ef1b143d886d680e716a424889ff00c2016402b805b02ce01cc07b8b9f11e6047c5d040f782ce03dc039411f820a2b6c08bc3590d8d03de2d4849113fe0522030c06101ee047c2e5851b00f6016402d8117183609cc2b4411f81ee146c39d816b0245) (q (ReplayFast.packedGroup 6 0x14f459540c180c200041204061844e077c00085790b66163419982a912520e2c05d80c100c1036606c822713a103664ee80270b1a163c00089cf13b215444dd85930b72272c16d8706803b00742c685930a9e02c4146858f0b221ce455681fb0bda26ec4b886371ce20c42069ca93044e2b8a068c10112f9033e000823a819b15d447640c38b1e163408e40c18b1a202a055c71b0f8901864088b00800300042c9858f0b1a018401080c1015603aa030c0c1017616ec2d9858d0b2216e42c98ae9070a2bf4542822b046e0cc455989dd00120c6c0998a47039e032448a8060818302ec00080c10b1a14f44058b2a818303342c680bb010200042b985790aee030c115823111be332406082d3024237bc46184b31d06204455484fd160103062c680810b1e164c0108b0f018213f42968a8903f626ea060ca9b03f60302061c58d0185033623780bb0002163406880c39992202c57540ab88aa01541048248801f14cc007402f936214a44d9400f8a5a26da000c00f046e0004574805501aa1672000c02f001e08dc16f858d010215240008ae9008613f45758ae3043e02ac51c831b15ba2164573808714e102ae2c880b5085205ea007c02f0b1a02ac16f80c3001e0b5446f85bb0b1e16cc2c885b90b2608f44e884771b3a05ec71481588187030c0138a9704622ba2061c2df015600bc0f988df047902ae16f82e101560aca060c58f0b1a0bd2055c121032e157c2dc85b30ae615e42c6857708aa37bc42c80ab11860c9452c89d315ee28ec26d8362805f08b4060845504560b7c116829d0b7615e42d9858d0b2216e42c989d104460044009811502b20b2c0618a39025200bc1b7809315b9030e2dd8c8281830a741158223018227d40d140c1802600442c88593022a05ea05ec0e1060d000e72a80028173201405bcde7001102ce6ba88f4815706c466b40839ca638cc1f1835d05d20df41bf8d7719c202bc0cf8082814302840558d55120e1e5c2c389091b9634d445d40ab808e21b417480bb121a206c48480ab1b5a00341818da106ad02ae43682e91176054c6e440a1920e0284485852d120a140c26b850081433b9405d890c812f36b400f403d8b22079401e836b082d000e00180968137000c0594099800602aa046c0030119022e0018530810f000c186408580060b12041c00303b101e60018e6480ef000c32c40738006346a038c1791349019e2d9838f11bd0186358811280b3199418584c0809304fc48a4031823a03b431580ad0a060202017c29d196e0812004c0590f36003c3d6802f0ef6002432f83951592001c7448030801f01643cd87ab00921e8c26c800f0f2214541218cf71d5e053c1a9833d069e033a007c0490f4600240078777008e008c24683f90c7a226c3a340498012012426a8c5080931eac00787770bb6143a017ca3d0013002401787ad001e0db43bb402f805e090c3d58527010100be007877700121e2402c802f03e621dc02487a305a216c413d877b08c201745c44049801e1ddc4e28008805f0024017800f138a1dda017c00f0eee00243d182d10f561e2402380231cfe1dec1838e0b0c45002602c87ab008e008c3a380090092091c132802e80931eac02380610092126428a851309aa255c1074049808e008c024815680c3011c011805903e600bc0f9807280131d1c3d5800903e60184123826c80c307cc024c04700460164017c00d02b5002602c87ab005e003412380490012011c01187ab0e8e016400682471b021e8c28c83a100e21d1a024c3c10f560164017800d048e011c0248ba91766126412d898d08c22f02024c7ab00b200bc00682470092313402c802f00921eac0068247008e126402c800f0eee31dc3ac84608093003412c825b01323c92017c747008e188c089802f00c2012463d83c117aa09845ee4049808e188c03383d5009233ac24c4061808e00bc3a3806100ce0f5c1ea807184da1eac0238ebb0931019e02381130c462f540b8849880c3011c08986230106021404c801104ae0f045ed4059808e0164030806700ee01c43a3803100f2188c0898083005e026404280b7078600445ee8bd504ae09845ed407980e21d1c03080670e6608543bd4071800e019c3998047004628143c4406780c2003c3bb85d5092e019c03c841b11261d1c038808707f21b9c02380230e8e1eac007877702ca03141758dc906a60cfa043c04700461eac358814f02ca243c06240798f2201e43c4800f0eee397c24f8a7e80f317bc033c06705da019c00787770f56011c011807907f2189c043814f02ca0314487874715de280c607408792de01e624b80610ef60554033814f0f22003c3bb85d514be11d2033c06701b61e8c030877b0f120e5c03b8bcf0f21019e24b818f029e019c003878900ee2adc3c84077801e1ddc226831680cf003c3bb8497031e053c3d587a3008e008c3a3890f019e0cb40f1406180b2003c3bb804700460184624874700ce1e8c13c807680cf003c3bb805900c217542c781a10a3a07542c0879115da13e43c48395065a3902030c047004601e46f1405b80f62aaa02cc0471d6a008a024c047060e008a007c04700460124033800f00b631b402c405b80c21eb42e887ab00ce1e8c03087ad0092146c76d400f80ce1e8c024804700461ccc007877b1d7a001c3c4400f80c21eb402d85d1001e) (ReplayFast.packedGroup 6 0x269401c89bb09220b4419883891a7a0d4c00e805d1591018e00488ad000e25cc072829f019900e62e98038807f005c4934037800e25ca019c03306da2e1a019ce311126059407d8144802f011c2ea8033002e338a019c8ad0f4617544898a0912e5001624b89b9000a00dc4dd8f1918750016476806306f2011c45682e9000a097c2ea8497096e05d44dd803f19d20b6401c835307862b3453d80af063e0c740cd828900660742031c095137101864ac8d7480b70d9425b833b1b1205f42e3814f092224fa028c04706ba2694757835d06f2004c719849107fa127c028848280b338c40094051934a249c456814f1d5e004c0b288af11d9013e06688ac80972e544dc86f5010100e628d80388093011c4564045940a25ca010c521092a0082020c36511e900060008778807f000450b40398002075201bc001045d00c60008e4c805b0004599402b80020ca2013c0011cad00860008e1a803700040f540198662347a002c0010baa1484002805b166601ec65688fd1afa3cbc10040138032114c37d801b0026001c0508595008e2bec49a886e8027006422986fb0036207400c801b08a61bec0098911008e3b4443740138032114c37d801b06263684009401d8322258413f401b808e007400d80911131007e29481428037007400f8021004e00741ae80470d560dfc2e3863b0b8a071c0dd828d0035009e00f802a8043011c011401f8cd2006200ec01d004e1dac00f8ccd0032260c7728e55130d007e010801e80571dac013c78d00323b942ec878e803f0ba41ae801f0ed61df468c8ce106fa0dfc7198289094612ec05f8078803f007c489878a804336b400c401d9b42006200dc3e30115006605d84de8027011c43789350141001602280018032001400085b30b72159402a80270026163c2c6801b15b22c2c58e8b2b15d6154406a8235137613a454d401b8026164400c8055000a00042d985b90aca163440581db01aa10ec56b8d531635004e00280010b6616e42b0801b0032163c2c6859100262c8c02a80b5021a288200dc01b1502001400d8b2500022b4c591854d148a0104146801903360edc5848b1907c202141e5809b13f9006e2108013087d001600c801b046a00641dc8005006e2c8c00280bb00320edc01b80010b6616e42b4858f0b1a2b4c00e8a94800b02ec00c80010b1e16cc2c685b9000a004c5698a9516460edc2b4801d96322c242a884e91375004e1dc8018800b00740098005003216ec2c98591099e044a002c5b90002004c141801d017616ec2c785b30b1a16440e780050a462edc58740138b1a02ec00e80090002163c2c885b9004e00ac0188013141a13a40568bb70a79004e00c802d086a15cc2c88593022620bc009802100a100c600c85bb0b6616442dc81cf016a2a140978a46805700642c88a1b016a29e40978a3e804f0edc00c40058002283450882670009008600d8019000200ac033401b8032006c1dc801900aa2b9457480010b1e16342c88a330061007602a8018803700641dc8dda80331fac000801d047602ec00c804f009201bc00d833108de163401081f300720ad4013800100d204946d985e3007e163c02c89a5009603e40de807707ca287c077855c80b3163402c40398b1a164c05d8ea310f50086024801b066211bc092804f004e006400e8021017601bc0f9800100d2018412f80631aee036c2c8858f0b1a164c03f8037038a02ac01c406f94ca29f2031cdb30bd617842c685910b26028443d82bd01d2023c144808914d101860f9858d0096016636980808097163c2c682288037013c000802700d2006400e80590036012c2f1803f00c215442a78a8515660a2404685c280c3163c2c6810d16350166024804f0002009c0348019003a16442c9802100b229f450f8b1b1b3a0324521812d018501662dd858f0b6616442dc85930aa2153c54281cf15662cac0898d9d00b22664064827500de291c561831b025a027c57e8a49164d013e000801d018e16342c98d7701610126000801d047d009e01383bd13b200744e6804300320a24024804f0842276a027c0871391012600c89d90aa22772013c02103e60e544ec80190b1e16344ee8551004e270c6dc89ba80430074067401980022b3c4e78069004217a42ef80190092013c0ba8ac700c21634000858f023a2b5a030c001028204ec5698a35170229b2027c0490002273c00e8aa10b22164c0898001159e2b1c0a0813b15a628d4536831b03360df402740498002284456789cf00d201240008acf139e01a401085e31a8e00dc0008ac715a604fc0304049800228442c685910b260b2c0008a110042178c6a3804900c328d45d58a6c809300045638a111496012401b8ad2803300842f285f100020064508813314d9006609280010b1e16442c9811302ea01844f88019126e018c56583c90385018609285910b26000430d80c914da04b451a40218002163c2c8859304962b2c4778841009636cc54689f1003604945088ac700b2044c03d81c2803b000400e8acf01a600841308cb715790086000801d1636030411385b905b6039a00ec061003a32dc2c7858d0b2603640108d77004e164c2c7858d004200040fd89bb0aa2152c29e8ad881b3000456b8a9704c22b0a00eccb7000216e4030827d01ce007406c40e78b1e16340138b0e803b000456b8a97003a))) (q (q (ReplayFast.packedGroup 6 0x6e002809700223b1405040159b5a0012008ce390009003e00a807e801700741a64007800a028c2ca8d911dca001c51e80470626165422486fb07ee05cc6d685ad0b6e00f454383b7001601f46e3801b0476037439e8cc91a5a350421983c10022053c01280290262009c1728b35001e27ac28181fb08e100a601180c50126361a012c81305ca008c06288af0e6d002e22486fb008e16540b985b7150e16941db83f71a0e0c4c00385ad007a28f477280db004a043c5338d850152161c065802901ba08ac39e8cc91b16051c098802705ca01b44f582c30382002a014c23b196e0aa44948028800b001476e80648057053c4fc801c804b028c2cf85ad004900a60e58146804f015c08d8c15025a2dd2009c483002500862438012803f12cc009401d82ca004a00cc4910025005e1fe80128023373425a40098a4215741698052800b00140038016800b007c008802d000a00a415c837d00220d740164005802200b400c802f003e002421a80051d8a009a004c019005e0044016801f002e00240028027038a011c0a1801d0986036c3878032800b005c01a800500420a5a004c019005e0044016801f002e00ac01381c5008e050c00e80e108960022015c445002d006600f8019002e0ec4002801f001a211c21a80211572050a010c1fb060e04f468140178056005c01b802e802f008400f8017003300c400c401780420034008802d06ba008400b829680630044016835906fa011c03081428043097c008802d0042011c0a1835d0062009c1be837f0b8e17140018083015e06f4251853b00e500c600880390026011c0a185a9005a00c40018028802f0044016801f06fa36c41588029006a00140fd8d75002e00640f1843502a100e601583f1002200b41ae8047028639b404182e9014a171201bca05052d001605d8004801302ec0044033817628a2017c0bb100900b605d8930805702ec4be40298176270a013c0bb1359008605d871e803f02ec4304019817623d2008c0bb0022004c00c88f5003e2b54402401f817600440098291135a006466588f4803302ec00c801f0022004c14889ad1ba6009a00fc0bb008e050c40280191bce002400f847b1359007e05d80470286201400880191bce002400f814f0026128475785c306a614941a682f9004210140bb84c3086a0eb41a28953098a270a00fc04702860ba400f83028043011c6f18142803f02ec402804702860064070800908f602ec008801319ee26b2008c2970176007c05c80190642004400c8021091a00a40fe82a2805302ec00f8805008e050c0f980bd0011008600f81f3052e005e05d897d11a62012008c0290176007c4028047028600844d68017029e029c0048011091a06aa014c0bb003e2014023802f028500862d480190042138200bc2970176007c00c801700d60b5c4028de70012082c4ad80de802f02ec00b8019003e20141f58e850286379c00482d1184d007e00b80190922059401484dd003e01d472c809c803f005c00c801f0076302c426401f8032005c0b28cad0781005e05d801f002e011c0158142802f02ec47a8019005a005c00c8327028500b605d80190072270c00f8291135a12444be88f512a60f9c0238143005a01741e98b89072a2be4002402d9d4a065200fc0bb193223d200cc0bb008e050c430801f000a07ec00c80b2803f02ec00c801f006a270c02087cb0101007e05d801f003223d402080bb0b8e362424f8b111451007e05d8019008e050c00f802b880a15d447a401f803e102c05d801f100a21844e187e312a6017c38c8ac91359007e05d8805003223d4023814305d600aa00cc047017600b44d68033100a050c00c80091226378c735897c803317546798af50032007c6eb4033817600b44d68143017600cc6f380090e32007c6714033817617141a98de700320022016c297017612dc0068805005a00be502897c805b02ec17484b7001a201443083f7005a3794004844b005e270c01980db01e6040c18281f303f600140eb8b2912a633f428340338176112c0dc8e43072a33bc4a9402f8176174c3ac8efb000a254c0fd82e2805b02ec17484b7001a2014198802b9bca0022013c00712f9007e05d804705be007c0688de301b603940138008803f007c058400f801e00ba013c05508aa0fd200bc491002e148403d8107004e013a00bc2d10b5a16ac1c7821906da0ab2002c00500a200fc3fd8049008a0124016800500a21c644934005802e01444938005009200ac016c037001100ae00b802b00e2004c3fd88ed009200b47528c348057005c0288927000b00140be40178056011c00b402b8056002402388ad006600de6f387fa8067011c456802b001200cc48982e9192a25ca019c00d134a011c456802b001200dc009402b808e0144493802b0ff6016c025402b80a2249c031800d170e174c015803280c7014401f405b8baa114426988ad09260112028c0490222020a01bcdd9006d00b60238045115900765798be2802f005c3fd88ad016e005c3fd88ad008a049477488ad1dee1c3a00bc491000a011c456801711da04641954017800a249c2548050800b005c00289a500b600344764005803a011c002401d892216a403d802d0a4200740838387009f035c6b4401d803a1c6c06d804e803b05946564005929a018c1fe800511da0f044264005800a) (ReplayFast.packedGroup 4 0x2200dc007024a378c023807f0226006c21c801f0043012c5e940018096011c0168de30042005c0038047024a00bc2d68001122a0142000c0070092011c09282e5105e00041db8af8805b378c023807f005a012c5f2402d800e10e402680528043001c03f812502262f4400fc1c90382010200ec0430b89005e023801d1bc6005403f801f000e07240928e5d101238cc21c8016803f001c0928de3002a01fc02284391b6e004c24f83550b85003600a800c803b011c00a8de300fe1dac01a40179ae6127c0094009805e16dc00b8013003a007c010802d05f600241e04013802e012c01785b70025006600e80190321004e02483410025010e0238055008614b4002803480ab010c0238025004600543b5807e8087010c2968007008a001401289130075010e1ae837d0a723bbc0218d1905d2378c1ae837f03361b0c3ef809880a70dfc02240518b6e0cd42b7401186ba014400880e3008901360e4843900890046008804c80a300441ab404f8022024a002cee50009012e229800480931654002404580220282020c0110f6d00fe008836e807b0044393403b80221dd201cc0110ed900de0088772806b004443c403380221dc2018c0110e6d00be0b98004805b00446c5402980220d74232402780220d74050401b80361ee2012cda10009)) (q (ReplayFast.packedGroup 3 0x341748deb006e00f400a8039178e0022006c04f003a00ca005c001008e008c0038031008a281401e80371bf2003406240038002011c00180228003011c0038011001600040728045002a33e40074011800e002c00080e5004d002e003800b003200a409280010022005403f80db005e16dc015818e8017005403f81250b8e127c2508012800300540038de3008e01fc00080190872005c005801f024a044c010400b808e01fc00c843900520d4c092800b0059006600380268017001c03f81250392006c02c801900160bec30d401b800e01146e9807e8003378c023807f002e0494000803f00363abc004402d9ae6) (ReplayFast.packedGroup 0 0x14012800107e6000c0038001008e008c022803b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25399 : (runProg 6 (evenMask 217) (s25399,get4 s25399 0) p25399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5049 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z6094 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2128 121),(R Z7225 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨(R Z296 u69 69),(R Z5369 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1127 u94 94),(R Z6334 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2342,(R Z7699 u37 37),Z2342,Z2342⟩,Z4055⟩,⟨⟨Z480,Z5609,Z480,Z480⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6598,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2634 u35 35) u59 59) u179 179),Z4643⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5817,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6889,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2958 121),Z4862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5241,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z6154,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z7407 u80 80),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3471⟩,⟨⟨(R u7 Z335 7),(R Z5399 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z6406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2404 63),(R Z7787 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4227⟩,⟨⟨(R u107 Z526 107),(R Z5638 u115 115),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z6690,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,(R u126 Z2818 126),(R Z4715 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5839 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),Z6923,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z3119 u116 116),Z4891⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5275,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6212 u37 37),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R (R Z7474 u37 37) u80 80) u104 104),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3550⟩,⟨⟨(R u1 Z392 1),Z5515,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,Z6480,Z1206,Z1206⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4403 u115 115)⟩,⟨⟨Z588,(R Z5727 u115 115),Z588,Z588⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6766,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2874 u103 103) u115 115) u117 117),Z4778⟩,⟨⟨Z771,(R Z5866 u115 115),Z771,Z771⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R Z7022 u37 37) u104 104),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,(R u63 Z3231 63),(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5308 u117 117),Z268,Z268⟩,⟨Z1077,Z6284,Z1077,Z1077⟩,⟨(R u100 Z2283 100),(R (R Z7592 u28 28) u104 104),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3756⟩,⟨⟨Z452,Z5566,Z452,Z452⟩,⟨(R u84 Z1227 84),(R (R Z6548 u28 28) u37 37),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2542 121),Z4543⟩,⟨⟨Z631,Z5766,Z631,Z631⟩,⟨(R u63 Z1563 63),(R Z6823 u37 37),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2926 u116 116),Z4819⟩,⟨⟨(R u65 Z843 65),Z6026,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5198,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z6108,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7251 u28 28) u37 37),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨(R u7 Z304 7),Z5376,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z6350,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2347,Z7729,Z2347,Z2347⟩,Z4079⟩,⟨⟨Z484,(R Z5613 u117 117),Z484,Z484⟩,⟨Z1322,Z6614,Z1322,Z1322⟩,Z2677,(R Z4659 u117 117)⟩,⟨⟨Z683,Z5821,Z683,Z683⟩,⟨(R (R Z1653 u80 80) u94 94),Z6893,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u121 Z2963 121),Z4866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5258,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z6166,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z7425 u80 80),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3500⟩,⟨⟨(R u7 Z339 7),(R Z5404 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z6414,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2417 63),(R Z7792 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4263⟩,⟨⟨Z548,(R (R Z5643 u115 115) u117 117),Z548,Z548⟩,⟨Z1433,Z6708,Z1433,Z1433⟩,(R u63 Z2827 63),Z4744⟩,⟨⟨(R u7 Z723 7),(R Z5845 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),(R Z6953 u37 37),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5288 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1044,Z6232,Z1044,Z1044⟩,⟨(R u107 Z2271 107),(R (R Z7486 u80 80) u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3635⟩,⟨⟨(R u65 Z415 65),Z5519,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z6500,Z1212,Z1212⟩,(R Z2501 u104 104),Z4415⟩,⟨⟨Z596,(R Z5738 u115 115),Z596,Z596⟩,⟨Z1490,(R Z6780 u80 80),Z1490,Z1490⟩,Z2878,Z4785⟩,⟨⟨Z777,(R Z5970 u80 80),Z777,Z777⟩,⟨Z1924,(R Z7026 u37 37),Z1924,Z1924⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z4972⟩⟩,⟨⟨⟨Z284,(R Z5336 u117 117),Z284,Z284⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6298 u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2287,(R Z7596 u28 28),Z2287,Z2287⟩,Z3800⟩,⟨⟨Z459,Z5570,Z459,Z459⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z6562 u28 28) u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2576,Z4561⟩,⟨⟨Z644,Z5771,Z644,Z644⟩,⟨Z1581,(R (R Z6843 u28 28) u104 104),Z1581,Z1581⟩,(R (R Z2930 u104 104) u116 116),Z4828⟩,⟨⟨(R u65 Z851 65),Z6038,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u36 36),(R Z7182 u37 37),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3355,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5205,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z6126,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2180,(R Z7286 u104 104),Z2180,Z2180⟩,Z3427⟩,⟨⟨(R u7 Z315 7),Z5380,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z6380 u37 37),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4103 u115 115)⟩,⟨⟨Z488,Z5626,Z488,Z488⟩,⟨Z1338,(R Z6664 u37 37),Z1338,Z1338⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4679 u117 117)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5826,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6898,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u126 (R u121 Z2997 121) 126),Z4881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5265,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z6184,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R (R Z7447 u28 28) u37 37) u80 80),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3506⟩,⟨⟨(R u7 Z343 7),(R Z5409 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z6436,Z1182,Z1182⟩,⟨(R u107 Z2434 107),(R Z7847 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4295 u115 115)⟩,⟨⟨Z555,(R Z5648 u117 117),Z555,Z555⟩,⟨(R u84 Z1437 84),Z6719,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u63 Z2833 63),Z4748⟩,⟨⟨(R u71 Z746 71),(R (R Z5853 u115 115) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z6973,Z1758,Z1758⟩,(R u126 Z3198 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5293 u115 115),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1054,Z6244,Z1054,Z1054⟩,⟨(R u107 Z2275 107),Z7518,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3692⟩,⟨⟨(R u65 Z424 65),(R Z5546 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z6516 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2505 u80 80) u104 104),Z4443⟩,⟨⟨Z606,(R Z5745 u115 115),Z606,Z606⟩,⟨(R Z1498 u94 94),(R Z6792 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2897,Z4791⟩,⟨⟨Z782,(R Z5990 u28 28),Z782,Z782⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R Z7073 u80 80),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,(R u126 Z3304 126),Z4977⟩⟩,⟨⟨⟨Z288,Z5345,Z288,Z288⟩,⟨Z1103,(R (R Z6310 u28 28) u80 80),Z1103,Z1103⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R Z7654 u37 37),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨Z469,(R Z5579 u115 115),Z469,Z469⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z6580 u37 37),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,Z2596,(R Z4571 u115 115)⟩,⟨⟨(R Z650 u69 69),Z5776,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6852,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z4833 u115 115)⟩,⟨⟨Z859,Z6058,Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z7193 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z6136,Z910,Z910⟩,⟨Z2187,(R Z7322 u28 28),Z2187,Z2187⟩,Z3445⟩,⟨⟨(R u71 Z321 71),Z5394,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z6396 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2391 126),(R (R Z7755 u28 28) u37 37),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4191⟩,⟨⟨Z492,Z5632,Z492,Z492⟩,⟨(R u27 Z1353 27),(R Z6674 u104 104),(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R u126 Z2812 126),(R Z4699 u115 115)⟩,⟨⟨(R u7 Z707 7),(R Z5832 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),Z6905,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z4886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5271,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6194 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2255,(R (R Z7456 u80 80) u104 104),Z2255,Z2255⟩,Z3545⟩,⟨⟨(R u71 Z366 71),Z5415,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z6460,Z1197,Z1197⟩,Z2459,Z4371⟩,⟨⟨Z574,Z5711,Z574,Z574⟩,⟨(R Z1443 u91 91),Z6755,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u63 Z2842 63),Z4773⟩,⟨⟨Z761,(R Z5858 u117 117),Z761,Z761⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6988,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,(R u126 Z3204 126),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6258,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2279 100),(R Z7578 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3729⟩,⟨⟨Z436,Z5559,Z436,Z436⟩,⟨Z1223,Z6530,Z1223,Z1223⟩,(R u57 Z2512 57),Z4459⟩,⟨⟨Z623,Z5762,Z623,Z623⟩,⟨(R u63 Z1557 63),Z6802,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4795 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6010 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u104 104),Z7109,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3317,(R Z4986 u115 115)⟩⟩,⟨⟨⟨Z292,Z5349,Z292,Z292⟩,⟨Z1118,(R Z6318 u80 80),Z1118,Z1118⟩,⟨Z2332,(R Z7675 u37 37),Z2332,Z2332⟩,Z4019⟩,⟨⟨Z476,Z5600,Z476,Z476⟩,⟨(R u121 Z1279 121),Z6590,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2611,Z4623⟩,⟨⟨Z654,(R Z5781 u115 115),Z654,Z654⟩,⟨Z1606,Z6885,Z1606,Z1606⟩,(R u121 Z2953 121),Z4853⟩,⟨⟨Z881,(R Z6082 u104 104),Z881,Z881⟩,⟨(R u121 Z2115 121),Z7203,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382,Z5044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5051 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z6100,Z895,Z895⟩,⟨Z2140,Z7227,Z2140,Z2140⟩,Z3390⟩,⟨⟨(R Z297 u69 69),Z5371,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1128 u94 94),(R Z6338 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2344,(R Z7723 u104 104),Z2344,Z2344⟩,Z4059⟩,⟨⟨Z481,Z5610,Z481,Z481⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6600,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2667,Z4649⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5818 u115 115),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6890,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2960 121),(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5242 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z6158,(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R u107 Z2221 107),(R (R Z7413 u28 28) u80 80),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3472⟩,⟨⟨(R u7 Z336 7),Z5400,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z6408,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2409 63),(R Z7788 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5639 u117 117),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z6694 u116 116),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,(R Z2821 u117 117),Z4723⟩,⟨⟨(R u7 Z719 7),Z5840,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),(R Z6926 u37 37),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z3120,Z4892⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5285,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z6214 u104 104),Z1023,Z1023⟩,⟨(R Z2268 u36 36),(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3551⟩,⟨⟨(R u1 Z396 1),(R Z5516 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),(R Z6486 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4405 u117 117)⟩,⟨⟨(R Z593 u80 80),(R Z5728 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6769 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z4779 u115 115)⟩,⟨⟨Z772,(R Z5869 u117 117),Z772,Z772⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z7023 u37 37),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4949⟩⟩,⟨⟨⟨Z269,Z5310,Z269,Z269⟩,⟨Z1079,(R Z6286 u116 116),Z1079,Z1079⟩,⟨Z2284,(R Z7593 u28 28),Z2284,Z2284⟩,Z3757⟩,⟨⟨Z453,(R Z5567 u115 115),Z453,Z453⟩,⟨Z1228,(R (R Z6550 u28 28) u104 104),Z1228,Z1228⟩,(R (R (R Z2556 u97 97) u115 115) u117 117),Z4547⟩,⟨⟨Z632,Z5768,Z632,Z632⟩,⟨(R u27 Z1564 27),(R Z6839 u28 28),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2927 u104 104) u116 116),(R Z4822 u117 117)⟩,⟨⟨(R u65 Z845 65),Z6030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R Z7134 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z6110 u80 80),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7253 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨(R u7 Z308 7),(R Z5377 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z6352,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),(R (R Z7735 u28 28) u37 37),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z4083⟩,⟨⟨Z485,Z5614,Z485,Z485⟩,⟨Z1328,Z6626,Z1328,Z1328⟩,(R (R Z2689 u20 20) u36 36),Z4663⟩,⟨⟨Z685,(R Z5823 u115 115),Z685,Z685⟩,⟨(R Z1654 u94 94),(R Z6895 u37 37),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2964 121),Z4876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5261,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z6172,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z7428 u37 37) u80 80),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3501⟩,⟨⟨(R u7 Z340 7),Z5405,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z6416,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2423 u43 43),(R (R Z7844 u104 104) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4281⟩,⟨⟨Z550,(R Z5644 u115 115),Z550,Z550⟩,⟨(R u84 Z1434 84),(R Z6710 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2828,Z4745⟩,⟨⟨(R u7 Z725 7),(R Z5847 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6955,Z1755,Z1755⟩,(R u126 (R u121 Z3157 121) 126),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5289,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,(R Z6234 u80 80),Z1046,Z1046⟩,⟨(R u107 Z2272 107),(R Z7491 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3641⟩,⟨⟨(R u65 Z418 65),Z5540,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z6502,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2502 u80 80) u104 104),Z4427⟩,⟨⟨(R Z597 u80 80),Z5740,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R Z1495 u94 94),(R (R Z6783 u28 28) u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2884,Z4786⟩,⟨⟨Z779,Z5974,Z779,Z779⟩,⟨Z1937,(R (R Z7029 u104 104) u116 116),Z1937,Z1937⟩,(R u126 Z3301 126),Z4973⟩⟩,⟨⟨⟨Z285,Z5337,Z285,Z285⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6300 u80 80),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u100 Z2288 100),(R Z7626 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3823⟩,⟨⟨Z460,(R Z5573 u117 117),Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z6566 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4563⟩,⟨⟨(R Z646 u69 69),Z5772,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1582,(R Z6844 u28 28),Z1582,Z1582⟩,(R u57 Z2945 57),Z4830⟩,⟨⟨(R u65 Z853 65),(R Z6042 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u36 36),(R Z7188 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3357,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5222,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z6130 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2183,(R Z7288 u116 116),Z2183,Z2183⟩,Z3428⟩,⟨⟨(R u7 Z316 7),Z5390,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z6382 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R Z7740 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4107 u117 117)⟩,⟨⟨Z489,(R Z5627 u115 115),Z489,Z489⟩,⟨(R Z1339 u94 94),(R (R Z6666 u37 37) u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),Z4683⟩,⟨⟨(R Z703 u94 94),(R (R Z5828 u115 115) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1668 1),(R Z6899 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u126 (R u121 Z2998 121) 126),Z4883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z6188,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z2238 107),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3517⟩,⟨⟨(R u7 Z344 7),(R Z5410 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R Z6442 u116 116),Z1184,Z1184⟩,⟨(R u107 Z2440 107),(R Z7849 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4299 u117 117)⟩,⟨⟨Z557,Z5650,Z557,Z557⟩,⟨(R u84 Z1438 84),Z6720,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u63 Z2836 63),Z4749⟩,⟨⟨(R u71 Z748 71),(R Z5854 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u97 97),(R Z6976 u37 37),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u126 Z3200 126),Z4935⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5294 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1060,Z6248,Z1060,Z1060⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z7522 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3694⟩,⟨⟨(R u65 Z427 65),(R Z5547 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z6518,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2506 u80 80) u104 104),Z4447⟩,⟨⟨Z609,(R Z5748 u117 117),Z609,Z609⟩,⟨Z1553,Z6794,Z1553,Z1553⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4792⟩,⟨⟨Z783,Z5994,Z783,Z783⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7078 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3305 126),Z4981⟩⟩,⟨⟨⟨Z289,Z5346,Z289,Z289⟩,⟨Z1105,(R (R Z6312 u28 28) u80 80),Z1105,Z1105⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7656,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3983⟩,⟨⟨Z470,(R Z5581 u117 117),Z470,Z470⟩,⟨(R u121 Z1268 121),(R Z6582 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2607 u116 116),(R Z4575 u117 117)⟩,⟨⟨(R Z651 u69 69),Z5777,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1603 u127 127),(R Z6879 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2949 121),(R Z4834 u117 117)⟩,⟨⟨Z864,Z6066,Z864,Z864⟩,⟨(R u57 Z2100 57),(R Z7199 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5237,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z6138,Z915,Z915⟩,⟨Z2188,(R Z7337 u37 37),Z2188,Z2188⟩,Z3446⟩,⟨⟨(R u71 Z330 71),Z5395,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z6398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2393 126),(R (R (R Z7757 u28 28) u37 37) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4199⟩,⟨⟨Z493,(R Z5633 u115 115),Z493,Z493⟩,⟨(R u27 Z1358 27),(R (R Z6682 u104 104) u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u126 Z2813 126),(R Z4703 u115 115)⟩,⟨⟨(R u7 Z710 7),(R Z5833 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),Z6906,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z4887⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5272 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6198,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2258,(R Z7457 u80 80),Z2258,Z2258⟩,Z3546⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5511,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1202,(R Z6472 u37 37),Z1202,Z1202⟩,Z2461,Z4383⟩,⟨⟨Z575,(R Z5712 u115 115),Z575,Z575⟩,⟨Z1447,(R Z6759 u104 104),Z1447,Z1447⟩,(R u63 Z2843 63),Z4774⟩,⟨⟨Z764,Z5860,Z764,Z764⟩,⟨(R u100 Z1859 100),(R Z6992 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z3205 126),Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5301,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6260,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2280,(R Z7588 u28 28),Z2280,Z2280⟩,Z3732⟩,⟨⟨Z440,(R Z5561 u115 115),Z440,Z440⟩,⟨Z1224,Z6532,Z1224,Z1224⟩,(R u57 Z2518 57),Z4463⟩,⟨⟨Z625,(R Z5763 u115 115),Z625,Z625⟩,⟨(R u27 Z1558 27),(R Z6808 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2908,Z4796⟩,⟨⟨(R u1 Z817 1),Z6018,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u104 104),(R Z7112 u37 37),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3319,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z293,Z5350,Z293,Z293⟩,⟨(R Z1123 u94 94),(R (R Z6328 u37 37) u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2334,(R (R Z7680 u104 104) u116 116),Z2334,Z2334⟩,Z4023⟩,⟨⟨Z477,Z5602,Z477,Z477⟩,⟨(R u121 Z1280 121),Z6592,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2612 u116 116),(R Z4631 u115 115)⟩,⟨⟨Z657,(R Z5783 u117 117),Z657,Z657⟩,⟨Z1614,(R Z6886 u80 80),Z1614,Z1614⟩,(R u121 Z2955 121),Z4857⟩,⟨⟨Z882,(R Z6084 u104 104),Z882,Z882⟩,⟨(R u121 Z2119 121),Z7204,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5052 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z6102,Z897,Z897⟩,⟨Z2145,Z7229,Z2145,Z2145⟩,Z3412⟩,⟨⟨(R Z298 u69 69),Z5374,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1129,(R (R Z6342 u80 80) u116 116),Z1129,Z1129⟩,⟨Z2345,(R (R Z7725 u104 104) u116 116),Z2345,Z2345⟩,Z4067⟩,⟨⟨Z482,Z5611,Z482,Z482⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6608 u37 37),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2668,Z4651⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5819 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z6891 u28 28),Z1637,Z1637⟩,(R u121 Z2961 121),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5243 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z6162 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z2222 107),(R (R Z7418 u80 80) u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3475⟩,⟨⟨(R u7 Z337 7),Z5401,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z6410 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2411 63),(R Z7790 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4243⟩,⟨⟨Z546,Z5640,Z546,Z546⟩,⟨(R u84 Z1431 84),Z6698,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2825,Z4735⟩,⟨⟨(R u7 Z720 7),Z5841,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),Z6931,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z3121 u116 116),(R Z4895 u115 115)⟩⟩,⟨⟨⟨Z141,Z5286,Z141,Z141⟩,⟨Z1027,Z6218,Z1027,Z1027⟩,⟨(R u107 Z2269 107),(R (R Z7484 u80 80) u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R Z5517 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z6492,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4407 u117 117)⟩,⟨⟨(R Z594 u80 80),Z5730,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6770,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2876 u103 103) u115 115) u127 127),(R Z4780 u117 117)⟩,⟨⟨Z774,Z5962,Z774,Z774⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7024 u37 37),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z4950⟩⟩,⟨⟨⟨Z270,Z5327,Z270,Z270⟩,⟨Z1082,(R Z6288 u116 116),Z1082,Z1082⟩,⟨(R u100 Z2285 100),(R Z7594 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3795⟩,⟨⟨Z456,(R Z5568 u117 117),Z456,Z456⟩,⟨Z1232,(R Z6554 u28 28),Z1232,Z1232⟩,Z2560,Z4557⟩,⟨⟨Z635,(R Z5769 u115 115),Z635,Z635⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6840 u28 28),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R Z2928 u104 104),Z4823⟩,⟨⟨(R u65 Z847 65),Z6034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2038,Z7141,Z2038,Z2038⟩,Z3352,(R Z5016 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5203 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z6114,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7255 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u7 Z310 7),(R Z5378 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z6358,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2380 126),(R (R Z7736 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4091⟩,⟨⟨Z486,Z5615,Z486,Z486⟩,⟨(R Z1336 u94 94),(R (R Z6656 u37 37) u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2692 u20 20) u36 36),Z4667⟩,⟨⟨Z687,(R Z5824 u117 117),Z687,Z687⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6896 u104 104),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z6174 u80 80),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z7444 u28 28) u80 80),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3503⟩,⟨⟨(R u7 Z341 7),Z5406,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z6428 u37 37),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2428 107),(R Z7845 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4287⟩,⟨⟨Z551,(R Z5645 u115 115),Z551,Z551⟩,⟨(R u84 Z1435 84),Z6713,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u63 Z2830 63),(R Z4746 u115 115)⟩,⟨⟨(R u71 Z742 71),(R Z5848 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z6961 u28 28),Z1756,Z1756⟩,(R u126 Z3195 126),Z4901⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5290,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1049,(R Z6236 u80 80),Z1049,Z1049⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z7506 u37 37),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3689⟩,⟨⟨(R u65 Z421 65),Z5544,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z6512 u37 37),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2503 u80 80),Z4431⟩,⟨⟨(R Z598 u80 80),Z5741,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1496 u94 94),(R Z6784 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2885,Z4788⟩,⟨⟨Z780,Z5978,Z780,Z780⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R Z7036 u116 116),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,(R u126 Z3302 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z286,Z5342,Z286,Z286⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6306 u80 80),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2295,Z7639,Z2295,Z2295⟩,Z3854⟩,⟨⟨Z462,Z5575,Z462,Z462⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6568 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4565⟩,⟨⟨(R Z647 u69 69),(R Z5774 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1600 u91 91),(R (R Z6846 u28 28) u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u57 Z2946 57),Z4831⟩,⟨⟨(R u65 Z854 65),Z6050,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u36 36),(R Z7189 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3359,Z5036⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z5231 u117 117),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z907,(R Z6132 u28 28),Z907,Z907⟩,⟨Z2185,Z7289,Z2185,Z2185⟩,Z3430⟩,⟨⟨(R u7 Z317 7),Z5391,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z6386,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),(R (R Z7742 u28 28) u37 37),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4111⟩,⟨⟨Z490,(R Z5628 u117 117),Z490,Z490⟩,⟨(R Z1340 u94 94),(R (R Z6668 u37 37) u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),Z4687⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5829 u115 115),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,(R u121 (R u107 Z3047 107) 121),(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5269,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z6190,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2242,(R (R Z7449 u28 28) u80 80),Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u71 Z361 71),(R Z5412 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z6448,Z1191,Z1191⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7851 u116 116),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4303⟩,⟨⟨Z559,Z5709,Z559,Z559⟩,⟨Z1439,Z6750,Z1439,Z1439⟩,(R u63 Z2839 63),Z4768⟩,⟨⟨(R u71 Z749 71),(R Z5855 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6978,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,(R u126 Z3201 126),Z4938⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5295,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1070 u69 69),Z6252,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z7529 u28 28) u116 116),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3696⟩,⟨⟨(R u65 Z430 65),Z5548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z6524,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2507,(R Z4451 u115 115)⟩,⟨⟨Z620,Z5750,Z620,Z620⟩,⟨(R u27 Z1554 27),Z6795,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4793⟩,⟨⟨Z784,Z5996,Z784,Z784⟩,⟨Z1957,(R Z7089 u37 37),Z1957,Z1957⟩,(R u126 Z3306 126),Z4984⟩⟩,⟨⟨⟨Z290,(R Z5347 u115 115),Z290,Z290⟩,⟨Z1108,(R Z6314 u80 80),Z1108,Z1108⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),Z7657,(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩,Z3999⟩,⟨⟨Z472,(R Z5582 u117 117),Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z6584 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2608 u116 116),Z4581⟩,⟨⟨Z652,(R (R Z5779 u115 115) u117 117),Z652,Z652⟩,⟨(R (R Z1604 u91 91) u127 127),Z6880,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u121 Z2950 121),Z4835⟩,⟨⟨Z869,Z6068,Z869,Z869⟩,⟨(R u57 Z2102 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3376,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5239,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z6148 u37 37),Z917,Z917⟩,⟨(R u107 Z2216 107),(R Z7364 u37 37),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3469⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z5397,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z1161 71),Z6400,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2394 126),(R (R Z7758 u28 28) u37 37),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4203⟩,⟨⟨(R Z515 u43 43),(R Z5634 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z6686 u104 104),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,(R u126 Z2815 126),(R Z4711 u117 117)⟩,⟨⟨(R u7 Z713 7),Z5835,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),(R Z6911 u37 37),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z4889 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5273 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6200,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2261,(R Z7458 u80 80),Z2261,Z2261⟩,Z3547⟩,⟨⟨Z387,Z5513,Z387,Z387⟩,⟨(R Z1203 u20 20),(R Z6474 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2463,Z4391⟩,⟨⟨Z580,Z5714,Z580,Z580⟩,⟨Z1461,(R Z6762 u116 116),Z1461,Z1461⟩,(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),Z4776⟩,⟨⟨Z768,(R (R Z5863 u115 115) u117 117),Z768,Z768⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z6995 u28 28) u37 37),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u126 Z3207 126),Z4946⟩⟩,⟨⟨⟨Z247,(R Z5305 u115 115),Z247,Z247⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6272 u37 37),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2281,(R Z7589 u28 28),Z2281,Z2281⟩,Z3750⟩,⟨⟨Z446,(R Z5562 u117 117),Z446,Z446⟩,⟨(R u84 Z1225 84),(R Z6534 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2524 57),Z4531⟩,⟨⟨Z628,(R Z5764 u117 117),Z628,Z628⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6813 u104 104),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,Z2913,Z4797⟩,⟨⟨(R u1 Z823 1),(R Z6022 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1976 u104 104),(R Z7122 u37 37),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3322,Z4989⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5365,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z6330 u80 80) u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2336,(R Z7687 u116 116),Z2336,Z2336⟩,(R Z4031 u115 115)⟩,⟨⟨Z478,(R Z5604 u117 117),Z478,Z478⟩,⟨Z1288,(R Z6594 u116 116),Z1288,Z1288⟩,Z2620,(R Z4635 u117 117)⟩,⟨⟨Z663,(R Z5784 u117 117),Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6887,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2956 121),Z4860⟩,⟨⟨(R u84 Z891 84),Z6086,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7211,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3385,(R (R Z5047 u115 115) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5054,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,Z6104,Z899,Z899⟩,⟨Z2151,(R Z7248 u28 28),Z2151,Z2151⟩,Z3413⟩,⟨⟨(R u7 Z302 7),Z5375,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z6348 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2346,(R Z7728 u116 116),Z2346,Z2346⟩,Z4071⟩,⟨⟨Z483,(R Z5612 u115 115),Z483,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6610 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2671,(R Z4655 u115 115)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5820,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1650,Z6892,Z1650,Z1650⟩,(R u121 Z2962 121),Z4865⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5245,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z6164 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z7419 u80 80),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3498⟩,⟨⟨(R u7 Z338 7),(R Z5403 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z6412 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 Z2415 63),Z7791,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4247⟩,⟨⟨Z547,Z5641,Z547,Z547⟩,⟨Z1432,(R Z6702 u116 116),Z1432,Z1432⟩,Z2826,Z4738⟩,⟨⟨(R u7 Z722 7),(R Z5844 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R (R Z6940 u37 37) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z3123 u116 116),(R Z4896 u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5287 u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z6226 u116 116),Z1032,Z1032⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7485 u80 80),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3632⟩,⟨⟨(R u1 Z402 1),Z5518,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R Z6494 u28 28),Z1210,Z1210⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4411⟩,⟨⟨(R Z595 u80 80),(R Z5734 u117 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1487,(R Z6779 u80 80),Z1487,Z1487⟩,(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),Z4782⟩,⟨⟨Z775,Z5968,Z775,Z775⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R Z7025 u37 37) u116 116),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4966⟩⟩,⟨⟨⟨Z272,Z5333,Z272,Z272⟩,⟨Z1088,Z6292,Z1088,Z1088⟩,⟨(R u100 Z2286 100),(R (R Z7595 u28 28) u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3799⟩,⟨⟨Z457,Z5569,Z457,Z457⟩,⟨Z1235,(R Z6558 u28 28),Z1235,Z1235⟩,Z2564,Z4559⟩,⟨⟨Z641,(R Z5770 u117 117),Z641,Z641⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z6842 u28 28) u37 37),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,(R (R Z2929 u104 104) u116 116),Z4824⟩,⟨⟨(R u65 Z849 65),Z6036,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,Z7169,Z2044,Z2044⟩,Z3353,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5204 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z6120,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7261,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u7 Z314 7),Z5379,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2382 126),(R Z7737 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4099⟩,⟨⟨Z487,Z5625,Z487,Z487⟩,⟨(R Z1337 u94 94),(R Z6660 u37 37),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R Z4675 u115 115)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5825,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6897,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u126 (R u121 Z2996 121) 126),Z4880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5263 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z6180,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z7445 u28 28) u80 80),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3505⟩,⟨⟨(R u7 Z342 7),(R (R Z5408 u115 115) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R Z6430 u104 104),Z1177,Z1177⟩,⟨Z2431,(R (R Z7846 u104 104) u116 116),Z2431,Z2431⟩,Z4291⟩,⟨⟨Z553,(R Z5647 u117 117),Z553,Z553⟩,⟨Z1436,Z6717,Z1436,Z1436⟩,Z2831,(R Z4747 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5850,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z6965 u37 37),Z1757,Z1757⟩,(R u126 Z3197 126),Z4930⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5292,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1051,Z6240,Z1051,Z1051⟩,⟨(R u107 Z2274 107),Z7508,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3691⟩,⟨⟨(R u65 Z422 65),Z5545,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R Z6514 u104 104),Z1217,Z1217⟩,(R (R Z2504 u80 80) u104 104),Z4439⟩,⟨⟨Z599,(R Z5744 u115 115),Z599,Z599⟩,⟨(R Z1497 u94 94),(R (R Z6791 u80 80) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2888,Z4789⟩,⟨⟨Z781,Z5986,Z781,Z781⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R Z7072 u28 28) u80 80),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,(R u126 Z3303 126),Z4976⟩⟩,⟨⟨⟨Z287,Z5344,Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6308 u80 80),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2308,(R Z7643 u28 28),Z2308,Z2308⟩,Z3866⟩,⟨⟨Z467,(R (R Z5577 u115 115) u117 117),Z467,Z467⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6572,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4567⟩,⟨⟨(R Z649 u69 69),(R Z5775 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6851 u104 104),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u57 Z2947 57),Z4832⟩,⟨⟨(R u65 Z856 65),Z6052,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R (R Z7192 u28 28) u80 80),Z2083,Z2083⟩,Z3372,(R Z5037 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5233,Z35,Z35⟩,⟨Z909,Z6134,Z909,Z909⟩,⟨Z2186,(R Z7304 u80 80),Z2186,Z2186⟩,Z3443⟩,⟨⟨(R u71 Z320 71),(R Z5393 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z6394 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R (R (R Z7754 u28 28) u37 37) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4115⟩,⟨⟨Z491,Z5630,Z491,Z491⟩,⟨(R u27 Z1352 27),(R Z6672 u37 37),(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u126 Z2809 126),(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z705,(R Z5830 u115 115),Z705,Z705⟩,⟨Z1729,Z6903,Z1729,Z1729⟩,Z3071,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5270,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z6192,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2254,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2254,Z2254⟩,Z3521⟩,⟨⟨(R u71 Z363 71),(R Z5413 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z6452,Z1196,Z1196⟩,Z2454,Z4307⟩,⟨⟨Z564,Z5710,Z564,Z564⟩,⟨(R u84 Z1440 84),(R Z6754 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u63 Z2840 63),Z4771⟩,⟨⟨(R u71 Z751 71),(R Z5857 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 (R u99 Z1848 99) 100),(R Z6986 u37 37),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,(R u126 Z3202 126),Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5296,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u107 Z2278 107),(R Z7568 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3727⟩,⟨⟨(R u65 Z431 65),Z5549,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z6526 u116 116),Z1222,Z1222⟩,(R u57 Z2509 57),(R Z4455 u117 117)⟩,⟨⟨Z621,Z5761,Z621,Z621⟩,⟨Z1556,(R Z6796 u28 28),Z1556,Z1556⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4794 u115 115)⟩,⟨⟨Z811,(R Z6008 u37 37),Z811,Z811⟩,⟨Z1960,(R Z7097 u28 28),Z1960,Z1960⟩,(R Z3315 u127 127),Z4985⟩⟩,⟨⟨⟨Z291,(R Z5348 u117 117),Z291,Z291⟩,⟨Z1114,(R Z6316 u80 80),Z1114,Z1114⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R Z7673 u37 37) u104 104),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,Z4011⟩,⟨⟨Z473,Z5584,Z473,Z473⟩,⟨(R u121 Z1271 121),Z6586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2610 u116 116),Z4583⟩,⟨⟨Z653,(R Z5780 u115 115),Z653,Z653⟩,⟨(R (R Z1605 u91 91) u127 127),Z6884,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u121 Z2952 121),Z4836⟩,⟨⟨Z873,(R Z6080 u37 37),Z873,Z873⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7201 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380,(R Z5042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5240,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z935 27),(R Z6150 u104 104),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R (R Z7401 u28 28) u80 80),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3470⟩,⟨⟨Z334,(R Z5398 u115 115),Z334,Z334⟩,⟨(R u71 Z1163 71),Z6404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R (R Z7764 u28 28) u116 116),Z2401,Z2401⟩,Z4215⟩,⟨⟨(R u107 Z523 107),Z5636,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z6688 u104 104),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,(R u126 Z2816 126),(R Z4713 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z5838 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),Z6920,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z3118 u116 116),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5274,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6202,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2266 u36 36) u43 43),(R (R Z7462 u37 37) u80 80),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3548⟩,⟨⟨(R u1 Z389 1),Z5514,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z6476 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2472,Z4399⟩,⟨⟨Z582,Z5726,Z582,Z582⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6763,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2873 u115 115) u117 117) u127 127),Z4777⟩,⟨⟨Z770,(R (R Z5864 u115 115) u117 117),Z770,Z770⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R Z7003 u37 37),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,(R u126 (R Z3210 u94 94) 126),(R Z4947 u115 115)⟩⟩,⟨⟨⟨Z267,(R Z5307 u117 117),Z267,Z267⟩,⟨Z1076,Z6280,Z1076,Z1076⟩,⟨(R u100 Z2282 100),(R (R Z7591 u28 28) u37 37),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3754⟩,⟨⟨Z450,Z5563,Z450,Z450⟩,⟨(R u84 Z1226 84),(R Z6536 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2525 57),(R Z4539 u117 117)⟩,⟨⟨Z629,Z5765,Z629,Z629⟩,⟨(R u63 Z1562 63),Z6818,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R Z2925 u104 104) u116 116),Z4813⟩,⟨⟨(R u65 Z840 65),(R Z6024 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z7128 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323,Z5005⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5366,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1126 u94 94),(R (R Z6332 u80 80) u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2339,(R Z7688 u28 28),Z2339,Z2339⟩,Z4043⟩,⟨⟨Z479,Z5606,Z479,Z479⟩,⟨Z1296,(R Z6596 u116 116),Z1296,Z1296⟩,Z2626,Z4639⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5786,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6888,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2957 121),Z4861⟩,⟨⟨(R u84 Z892 84),Z6090,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386,(R Z5048 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25399 ok25399)
