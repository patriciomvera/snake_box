import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117010364392734806) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 1008923970718318646) (lf 29140078370853) (lf 29140078370853)) (node (lf 13289160840) (lf 1130507971215212582) (lf 13289160840) (lf 13289160840)) (lf 60480320979018)) (node (node (lf 80999653353768227677749252) (lf 1116978477548781596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 8486529206778466173004) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 134705073340496) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 46732801187861) (lf 1116985074618548264) (lf 46732801187861) (lf 46732801187861)) (node (lf 131953275011216) (lf 8855464099248444571744) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930391) (lf 8191075026037589147668) (lf 136904298930391) (lf 136904298930391)) (lf 3293453)) (node (node (lf 18143888236565) (lf 9150503893848021368884) (lf 18143888236565) (lf 18143888236565)) (node (lf 516145) (lf 1130507970007253012) (lf 516145) (lf 516145)) (node (lf 7181475939) (lf 972874282441506864) (lf 7181475939) (lf 7181475939)) (lf 3211625))) (node (node (node (lf 1335431) (lf 126450951569419) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1117015860944044086) (lf 125906229469349) (lf 125906229469349)) (node (lf 113263389532354) (lf 1130522265135022122) (lf 113263389532354) (lf 113263389532354)) (lf 61030076833871)) (node (node (lf 253969) (lf 9150395800859894513704) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 1080980466318393428) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734747664404) (lf 6125057697579801018376) (lf 46734747664404) (lf 46734747664404)) (lf 8121032793)) (node (node (lf 117110136283269) (lf 1116987273641377836) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 1130484879457419272) (lf 4228309031) (lf 4228309031)) (node (lf 52232909840411) (lf 8781505945485701529622) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 1302559) (lf 1008905279020679220) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (lf 1099008066820260036) (lf 1035913683047514123))) (node (node (node (lf 11074084997) (lf 810733701947621404) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 8855392020763685584954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1130534360165761072) (lf 121509793849485) (lf 121509793849485)) (lf 62129789796432)) (node (node (lf 1187857) (lf 8412634124301227360296) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 65427317907527) (lf 6051198665889813790732) (lf 65427317907527) (lf 65427317907527)) (lf 1941725)) (node (node (lf 14563942551) (lf 1116987273641672748) (lf 14563942551) (lf 14563942551)) (node (lf 991273) (lf 1130525561388253192) (lf 991273) (lf 991273)) (node (lf 6510338139) (lf 8781623044573571514400) (lf 6510338139) (lf 6510338139)) (lf 3162411)) (node (node (lf 12819095707) (lf 8855473082258443518004) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 1130522264061280282) (lf 14295867589) (lf 14295867589)) (lf 4353927054535982596134) (lf 1008905279020367883))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 1080966172667363386) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 134703462613062) (lf 7449731143) (lf 7449731143)) (lf 64877763379250)) (node (node (lf 11879587985) (lf 1035920280117788712) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 1117010363385987158) (lf 4228243495) (lf 4228243495)) (node (lf 8191327264458147414166) (lf 693631313797922828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 50031738724379) (lf 1026919677798301748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1130511268005314572) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7969786164642314584102) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)) (node (node (lf 1008894837821505680) (lf 963882476215304246) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504854511622) (lf 1130494776941264932) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 57731273498665) (lf 102263641817146)))) (node (node (node (node (lf 155659) (lf 126450683035659) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1080981565829988406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 137999850012710) (lf 1663051) (lf 1663051)) (lf 16175177957)) (node (node (lf 95117487743109) (lf 8264916056523206393896) (lf 95117487743109) (lf 95117487743109)) (node (lf 92919873962120) (lf 9150621000632472748108) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839151123) (lf 134706147213392) (lf 5839151123) (lf 5839151123)) (lf 8121147447)) (node (node (lf 14295408787) (lf 7896017206044386557996) (lf 14295408787) (lf 14295408787)) (node (lf 3557187619) (lf 9150621011627589025888) (lf 3557187619) (lf 3557187619)) (node (lf 16711885015) (lf 8191093040436098662420) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 17594132414484) (lf 8412670159695316156468) (lf 17594132414484) (lf 17594132414484)) (node (lf 4161142816) (lf 1130525562193559572) (lf 4161142816) (lf 4161142816)) (node (lf 15369789603) (lf 999895881279586352) (lf 15369789603) (lf 15369789603)) (lf 3285391))) (node (node (node (lf 1597603) (lf 136347495776267) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 1117018059967332406) (lf 125905692565637) (lf 125905692565637)) (node (lf 13826089154) (lf 1130534359763107882) (lf 13826089154) (lf 13826089154)) (lf 132507192058063)) (node (node (lf 647179) (lf 963862685005824040) (lf 647179) (lf 647179)) (node (lf 102266125508770) (lf 1008922871877861460) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (lf 1153058410315284696)) (node (node (lf 10256632915856606773254) (lf 9150503889449974857772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680279) (lf 1130493675550572552) (lf 34638307680279) (lf 34638307680279)) (node (lf 51683154018330) (lf 7010510433512864399392) (lf 51683154018330) (lf 51683154018330)) (lf 3178785)) (node (node (lf 6375612447) (lf 1080962874132348980) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 137998776467478) (lf 15235375299) (lf 15235375299)) (lf 1099008066820014244) (lf 1008898681950502923))) (node (node (node (lf 13221601413) (lf 954848888547098652) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774371) (lf 1008908577555562554) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062970472097464460) (lf 138001460625470) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140753663541484)) (node (node (lf 5435957261) (lf 8412670153098246389800) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1080981565830021206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4353827965996922093590) (lf 7010429357724455305228) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 7986733119)) (node (node (lf 14563844233) (lf 8855464070661142249516) (lf 14563844233) (lf 14563844233)) (node (lf 34638576115739) (lf 1130534357481406472) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087639) (lf 6494001601647080685604) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 14966841503) (lf 9150666023434607001652) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 1130493677161185312) (lf 14295801989) (lf 14295801989)) (lf 135805726941383) (lf 1080962874132037643))) (node (node (node (lf 1188972292462395396) (lf 9150548916650155622428) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288670245) (lf 9150539935839179931724) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 134703462809670) (lf 16040714443) (lf 16040714443)) (lf 2007251)) (node (node (lf 1812111379) (lf 8486511172588747358248) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 1117015860944044122) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 8191093036038052151308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 1116991671687888948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309039) (lf 137998105182220) (lf 4228309039) (lf 4228309039)) (node (lf 53332622901280) (lf 855775195645329446) (lf 53332622901280) (lf 53332622901280)) (lf 3195211)) (node (node (lf 3422855203) (lf 1035940071326974006) (lf 3422855203) (lf 3422855203)) (node (lf 14430101703) (lf 1130512369127571492) (lf 14430101703) (lf 14430101703)) (lf 66528037642341) (lf 963886877550231636)))) (node (node (node (node (lf 548883) (lf 136348502523994) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 126450683035702) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829979639883) (lf 137999850209318) (lf 58829979639883) (lf 58829979639883)) (lf 15906676909)) (node (node (lf 112711552835717) (lf 810740295527727144) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 8265105231896812109908) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916691) (lf 138003608305758) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 12147990677) (lf 9150395803058917769260) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8855473108646722584676) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 7969741119849947774998) (lf 16711885013) (lf 16711885013)) (lf 3178773)) (node (node (lf 88521223397525) (lf 9150539922645040398388) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1130488178931875862) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 8191327254005001420868) (lf 1876069) (lf 1876069)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 7527028272577902870556) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 131948912394294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336231399437) (lf 1103492971191943216) (lf 42336231399437) (lf 42336231399437)) (lf 16108085454)) (node (node (lf 81605370723245044590002182) (lf 1035920280117493800) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1026937270387376212) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 7969849198544423469064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105595)) (node (node (lf 84023517546408279781031942) (lf 9150539918246993887276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421737) (lf 1130500272620437512) (lf 3691421737) (lf 3691421737)) (node (lf 15101305037) (lf 7969849211738563002400) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 4228112407) (lf 1008905279691817012) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 1130494776270176282) (lf 55531042021381) (lf 55531042021381)) (lf 61029942616103) (lf 810742494416699403))) (node (node (node (lf 73735) (lf 1035913683047727132) (lf 73735) (lf 73735)) (node (lf 126455045701766) (lf 1080966172667232314) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 138001460822078) (lf 5436465227) (lf 5436465227)) (lf 140753663541424)) (node (node (lf 3288604689) (lf 963862685274521640) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 9150593984532266614870) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 666609716033650700) (lf 122609976631495) (lf 122609976631495)) (lf 7919616062)) (node (node (lf 118757994446996) (lf 1116987273641803820) (lf 118757994446996) (lf 118757994446996)) (node (lf 34088820293658) (lf 1130488178260787212) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269340878) (lf 792723701350400036) (lf 123160269340878) (lf 123160269340878)) (lf 3244337)) (node (node (lf 10625756950164884652048) (lf 102260621656118) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 1130507970812559392) (lf 125907840311429) (lf 125907840311429)) (lf 1108016365720846534) (lf 116557292929078))) (node (node (node (lf 106507) (lf 1008892085552283676) (lf 106507) (lf 106507)) (node (lf 7046766629) (lf 9150548943038434689100) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998051014) (lf 134703731048522) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056419)) (node (node (lf 10134659219) (lf 8486529186987256873000) (lf 10134659219) (lf 10134659219)) (node (lf 7583703081) (lf 126450951569498) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769431) (lf 7969849200743446724620) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 102814874558611) (lf 9150422829054728552500) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 1130534357749841932) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 972868785957175334) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211601)) (node (node (lf 11208532131) (lf 116554273030198) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1103500666968145956) (lf 127008023109831) (lf 127008023109831)) (lf 13282196226605860044900) (lf 1035944469373550603)))) (node (node (node (node (lf 1204357) (lf 123152416636939) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 1026943867054456886) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385855918090) (lf 1130511270018580522) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584211051)) (node (node (lf 918828891648401540) (lf 8412526037910170271784) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 9150548947436481200212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 138004682096744) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975)) (node (node (lf 14295670933) (lf 1008900880973873196) (lf 14295670933) (lf 14295670933)) (node (lf 29140413874196) (lf 1117019159479009382) (lf 29140413874196) (lf 29140413874196)) (node (lf 1843417) (lf 7969786155846221561878) (lf 1843417) (lf 1843417)) (lf 3277079)) (node (node (lf 990879889489084564) (lf 8486466143189543338036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277955) (lf 1130496975025029142) (lf 13356277955) (lf 13356277955)) (node (lf 57181383442500) (lf 972888577166475338) (lf 57181383442500) (lf 57181383442500)) (lf 963856087935844363))) (node (node (node (lf 2483134469) (lf 810733698457960476) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8486421110491804434490) (lf 1368103) (lf 1368103)) (node (lf 42336164282380) (lf 1130525564072607792) (lf 42336164282380) (lf 42336164282380)) (lf 62129856913489)) (node (node (lf 1302663) (lf 7896044225443127574568) (lf 1302663) (lf 1302663)) (node (lf 26391299309580) (lf 8855473099850629562452) (lf 26391299309580) (lf 26391299309580)) (node (lf 52232775721031) (lf 972852293282758664) (lf 52232775721031) (lf 52232775721031)) (lf 2105581)) (node (node (lf 963857191810515078) (lf 9150548925446248644652) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120623145) (lf 134699301863432) (lf 8120623145) (lf 8120623145)) (node (lf 14832738461) (lf 8191237162221244547104) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 10805829783) (lf 1026919678201331764) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 1130511268944838682) (lf 15369543875) (lf 15369543875)) (lf 56631493189671) (lf 98959670804491))) (node (node (node (lf 1122439) (lf 837755298638151708) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 9150611983537613340730) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1130525565414785092) (lf 5302214727) (lf 5302214727)) (lf 974899)) (node (node (lf 10805715085) (lf 963862686348263464) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 9150611998930776129622) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 8781316788803793485836) (lf 122609976533143) (lf 122609976533143)) (lf 17248952545)) (node (node (lf 1269787) (lf 954862082686631988) (lf 1269787) (lf 1269787)) (node (lf 137451705688234) (lf 1130496974353940492) (lf 137451705688234) (lf 137451705688234)) (node (lf 1008928926440472734) (lf 8781532974780047196196) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935)) (node (node (lf 10805813393) (lf 102261695397942) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 1103503965234642976) (lf 56630687883331) (lf 56630687883331)) (lf 1108016365720617126) (lf 123151745204235))) (node (node (node (lf 1155085) (lf 9150611967044938924060) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 1117004865827717196) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716465226540220432) (lf 1130525565817438282) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2040053)) (node (node (lf 14161207443) (lf 1035920280386322472) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 136347495776346) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 6125039689778361270292) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 102265185861787) (lf 8265060178308352278580) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564858) (lf 1130493676355878932) (lf 1564858) (lf 1564858)) (node (lf 1153045214564909216) (lf 792726999885283370) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342681)) (node (node (lf 15235080355) (lf 116555346772022) (lf 15235080355) (lf 15235080355)) (node (lf 14564253833) (lf 137999715991588) (lf 14564253833) (lf 14564253833)) (lf 61030076801099) (lf 1008923973335646294))))) (node (node (node (node (node (lf 155653) (lf 123151745499147) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1026938369496236086) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760544960648) (lf 1130511269750145062) (lf 118760544960648) (lf 118760544960648)) (lf 60480320978986)) (node (node (lf 81000833945388945089052676) (lf 774711498508697640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 8855464088253328293964) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107603027) (lf 138003608223824) (lf 6107603027) (lf 6107603027)) (lf 991351)) (node (node (lf 10182836931262867980292) (lf 9150666016837537234984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 131953274978448) (lf 9150612004428334268512) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101272279) (lf 7231862348601457147924) (lf 15101272279) (lf 15101272279)) (lf 3326221)) (node (node (lf 18143888236557) (lf 7896161325630509187124) (lf 18143888236557) (lf 18143888236557)) (node (lf 516129) (lf 1130512368053829652) (lf 516129) (lf 516129)) (node (lf 7181492323) (lf 999895880608383024) (lf 7181492323) (lf 7181492323)) (lf 3228009))) (node (node (node (lf 1597575) (lf 1117019160485757030) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 1035953265466703926) (lf 125905424130181) (lf 125905424130181)) (node (lf 113263389532354) (lf 1130525563669954602) (lf 113263389532354) (lf 113263389532354)) (lf 7449960527)) (node (node (lf 385041) (lf 837761893560401960) (lf 385041) (lf 385041)) (node (lf 102266125508770) (lf 1117009263874228308) (lf 102266125508770) (lf 102266125508770)) (node (lf 48384216432660) (lf 6493992579054663139336) (lf 48384216432660) (lf 48384216432660)) (lf 66528373178456)) (node (node (lf 7822230220957683957892) (lf 7527109346167288709164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 1130485978969063432) (lf 4228309015) (lf 4228309015)) (node (lf 50033349713947) (lf 8191327228716233981974) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 2214846491) (lf 1026919677798596660) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 137998776270870) (lf 14161600707) (lf 14161600707)) (lf 1099008066820260004) (lf 85769020735499))) (node (node (node (lf 13221568645) (lf 9150395794262824747036) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 963872580879171642) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1130511271360757822) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129789796400)) (node (node (lf 1140957193) (lf 9150503887250951602216) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 1026938369496268886) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 1153058959936815324)) (node (node (lf 14563860617) (lf 8486511174787770613804) (lf 14563860617) (lf 14563860617)) (node (lf 1405189058061565992) (lf 134699302060040) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510338135) (lf 999887085186564128) (lf 6510338135) (lf 6510338135)) (lf 3195179)) (node (node (lf 14966579355) (lf 9150620987438333214772) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 1130525562596212762) (lf 15369609413) (lf 15369609413)) (lf 131407143526599) (lf 1026919677798285323))) (node (node (node (lf 9740061023700435124228) (lf 8486421093999130017820) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 1116994970223198266) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 138001997496390) (lf 7449862223) (lf 7449862223)) (lf 2023669)) (node (node (lf 792721505079361672) (lf 92366091010088) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468967) (lf 9150666042126304673878) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 7969687071156861091852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 50031738740763) (lf 1035926877187260468) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1130512367516958732) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 792724800862027814) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 1335331) (lf 112156226453558) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1130496975964553252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642343) (lf 1008908577555300359)))) (node (node (node (node (lf 286731) (lf 9060565082) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1117010363385823286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 1130522264866586662) (lf 50032947060803) (lf 50032947060803)) (lf 16175177933)) (node (node (lf 112710479126669) (lf 8412490009113151242280) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002312) (lf 1117004865827848268) (lf 96768366002312) (lf 96768366002312)) (node (lf 6107586579) (lf 138004682096720) (lf 6107586579) (lf 6107586579)) (lf 974951)) (node (node (lf 99516339626131) (lf 810742496966901804) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 1080987063388291168) (lf 3557187603) (lf 3557187603)) (node (lf 15101272277) (lf 909808493958610964) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 17594132414476) (lf 8486457135990288580660) (lf 17594132414476) (lf 17594132414476)) (node (lf 1597507) (lf 134700107366420) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8781650074967428808752) (lf 15504007363) (lf 15504007363)) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 6641584557038233780252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436549) (lf 126450951569462) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 1130507971886301232) (lf 1679437) (lf 1679437)) (lf 131957436235982)) (node (node (lf 385055) (lf 92365016973352) (lf 385055) (lf 385055)) (node (lf 12483649698) (lf 8855446078252865290324) (lf 12483649698) (lf 12483649698)) (node (lf 121510330671253) (lf 747672311913824264) (lf 121510330671253) (lf 121510330671253)) (lf 136905708437720)) (node (node (lf 10256777031044682629126) (lf 7896161321232462676012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 1130494775062216712) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033282596890) (lf 7969741125347505913888) (lf 50033282596890) (lf 50033282596890)) (lf 3211553)) (node (node (lf 2080595991) (lf 1116991671688183860) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1130534358420930582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892455) (lf 1035920280117379083))) (node (node (node (lf 11074183301) (lf 85767947206684) (lf 11074183301) (lf 11074183301)) (node (lf 92370185240710) (lf 1026922976333479994) (lf 92370185240710) (lf 92370185240710)) (node (lf 8707854107422429315212) (lf 1130522266477199422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153054011731837104)) (node (node (lf 2214731785) (lf 8486457129393218813992) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 1117010363385856086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (lf 7449862207)) (node (node (lf 14563942537) (lf 9150611975841031946284) (lf 14563942537) (lf 14563942537)) (node (lf 34638576050203) (lf 1103463281961631756) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 747687705076613156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 8191210140627843104918) (lf 918836583665713206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543813) (lf 1130494776672829472) (lf 15369543813) (lf 15369543813)) (lf 135805726941351) (lf 1116991672695062580))) (node (node (node (lf 1188972292932182022) (lf 1026906483659063324) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 26940786647049) (lf 963882476483821644) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 138001997692998) (lf 14966972615) (lf 14966972615)) (lf 2056439)) (node (node (lf 1812127763) (lf 1008898682622050344) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 125351439925338) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 738667311682322444) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 85232590957989897477251082) (lf 837768492777685044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516151) (lf 1130525561656688652) (lf 516151) (lf 516151)) (node (lf 53332622835744) (lf 8781505954281794551846) (lf 53332622835744) (lf 53332622835744)) (lf 3244363)) (node (node (lf 2886000675) (lf 112157300195382) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1130514568150859812) (lf 15503843527) (lf 15503843527)) (lf 62129454227497) (lf 116554273030155)))) (node (node (node (node (lf 548899) (lf 136347495645195) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 7114276918) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1130534359494672422) (lf 58829979607107) (lf 58829979607107)) (lf 15906480301)) (node (node (lf 112711552966797) (lf 7822230227550390878248) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827026571307) (lf 8486466160781729382484) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134467) (lf 1103512765488545886) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 14295474325) (lf 918828887084285996) (lf 14295474325) (lf 14295474325)) (node (lf 3557187621) (lf 9150621013826612281444) (lf 3557187621) (lf 3557187621)) (node (lf 1777877) (lf 747680008495218710) (lf 1777877) (lf 1777877)) (lf 3195157)) (node (node (lf 88521223397517) (lf 963869282344288308) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 1130491477466808342) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264581) (lf 999907975907491910) (lf 57731139264581) (lf 57731139264581)) (lf 810733698323546123))) (node (node (node (lf 2483101701) (lf 7895963154052764991516) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 136347495776310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (lf 131957436235982)) (node (node (lf 1187975) (lf 92366090715176) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8855464092651374805076) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 8191246156226359771144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056429)) (node (node (lf 14429642899) (lf 963864884297777196) (lf 14429642899) (lf 14429642899)) (node (lf 8120623157) (lf 1130507969201946632) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 8191210140623480274976) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 6375596055) (lf 8855446060660679245876) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512599404548) (lf 1130496975293464602) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 65427989127239) (lf 94561624227851))) (node (node (node (lf 188423) (lf 85769020948508) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 1116994970223067194) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 1130534361105285182) (lf 5436465223) (lf 5436465223)) (lf 140753663525040)) (node (node (lf 5436088337) (lf 8265105207707556298792) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8486529212276024311894) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 7969660049559096819724) (lf 122609976631447) (lf 122609976631447)) (lf 7382745150)) (node (node (lf 118757323341960) (lf 9150666019036560490540) (lf 118757323341960) (lf 118757323341960)) (node (lf 34088820228122) (lf 1130491476795719692) (lf 34088820228122) (lf 34088820228122)) (node (lf 1008928926440472734) (lf 7969849213937586257956) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873)) (node (node (lf 10805829789) (lf 1008908577555300406) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 1130512368859136032) (lf 125908377182341) (lf 125908377182341)) (lf 1108016365720846502) (lf 117656804573238))) (node (node (node (lf 221195) (lf 8486529180390187106332) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 1008918473160212556) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 138002265931850) (lf 62128917192781) (lf 62128917192781)) (lf 2056403)) (node (node (lf 10403094675) (lf 1026913081131565096) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 1080990361923141722) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 882782499758440460) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 102815008776339) (lf 7822338320538517733428) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 1130485979774369812) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976714764448) (lf 8781623047872106397734) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244369)) (node (node (lf 11476967587) (lf 1008922871206674486) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 1103503965503078436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282160193960349040680) (lf 116555346771979)))) (node (node (node (node (lf 1335429) (lf 1117015861950873696) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 1035951066443415606) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 1130512369530224682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211047)) (node (node (lf 918828892453732493) (lf 8486313014205142695976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884478223274941366282) (lf 1008922871206723668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (lf 136356019618006)) (node (node (lf 99516339626117) (lf 1026915279751790636) (lf 99516339626117) (lf 99516339626117)) (node (lf 16376045732) (lf 9150666050922397696102) (lf 16376045732) (lf 16376045732)) (node (lf 16711950553) (lf 7969849206241004863510) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 990879889489084556) (lf 963869283418030132) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 1130500273559961622) (lf 13624713411) (lf 13624713411)) (node (lf 57181383442468) (lf 1071978764487688286) (lf 57181383442468) (lf 57181383442468)) (lf 85767946993675))) (node (node (node (lf 2483200005) (lf 7822230220953321111580) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546787) (lf 918836585679126586) (lf 30239321546787) (lf 30239321546787)) (node (lf 43985633050636) (lf 134701986414640) (lf 43985633050636) (lf 43985633050636)) (lf 62129856913457)) (node (node (lf 1695879) (lf 837761895707918376) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 9150621005030519259220) (lf 24741830492172) (lf 24741830492172)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (lf 2105565)) (node (node (lf 10805764245) (lf 1008900880974168108) (lf 10805764245) (lf 10805764245)) (node (lf 434217) (lf 137997836746760) (lf 434217) (lf 434217)) (node (lf 1008927826794610844) (lf 8191246169420499304480) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3260711)) (node (node (lf 12819112095) (lf 8855464075059188760628) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1130512368456482842) (lf 117111747289283) (lf 117111747289283)) (lf 65428391780391) (lf 963869285364187188))) (node (node (node (lf 1237127) (lf 8412553052910864777244) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 1035930175990972474) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 134703328591940) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 11879456909) (lf 8855401018067335692328) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1035945569153761366) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 5682272791614206427148) (lf 135804653068439) (lf 135804653068439)) (lf 141303889133792)) (node (node (lf 32437673631771) (lf 963869282075590708) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688218) (lf 1103478675124649996) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609909481630) (lf 999889283538616356) (lf 122609909481630) (lf 122609909481630)) (lf 3178821)) (node (node (lf 15100813469) (lf 1080966172666970166) (lf 15100813469) (lf 15100813469)) (node (lf 12027664488512300269574) (lf 1130525562998865952) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870067985174806694) (lf 131948911968267))) (node (node (node (lf 24740152582149) (lf 1035913683316555804) (lf 24740152582149) (lf 24740152582149)) (node (lf 7046766601) (lf 1008918473831350348) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298487312) (lf 134703731245130) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007269)) (node (node (lf 14161240211) (lf 8855473075661373751336) (lf 14161240211) (lf 14161240211)) (node (lf 132503030800529) (lf 1117024657037197402) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762043093) (lf 6493974571253223391252) (lf 136903762043093) (lf 136903762043093)) (lf 3195149)) (node (node (lf 102265051635858) (lf 8412634130898297126964) (lf 102265051635858) (lf 102265051635858)) (node (lf 12819316894) (lf 1130494775867523092) (lf 12819316894) (lf 12819316894)) (node (lf 1153045214430691488) (lf 7969849217236121141290) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277151)) (node (node (lf 15235113123) (lf 1080980466318344246) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 1130534359360454692) (lf 14564237449) (lf 14564237449)) (lf 61030076801067) (lf 1008923970718318603))))) (node (node (node (node (node (lf 286725) (lf 125351037190155) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 1035945568885194806) (lf 55528894308389) (lf 55528894308389)) (node (lf 14497136776) (lf 1130512369261789222) (lf 14497136776) (lf 14497136776)) (lf 60480320782378)) (node (node (lf 81000834017446539126980612) (lf 7895981175048344272936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002340) (lf 9150611993433217990732) (lf 96768366002340) (lf 96768366002340)) (node (lf 5704933443) (lf 16442523728) (lf 5704933443) (lf 5704933443)) (lf 8121147495)) (node (node (lf 10537312403) (lf 810742494550982700) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 1035951066711900256) (lf 3691421747) (lf 3691421747)) (node (lf 16711885015) (lf 7305649324896429572116) (lf 16711885015) (lf 16711885015)) (lf 3162383)) (node (node (lf 15944730714125) (lf 954862083089530932) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228259873) (lf 1130514567077117972) (lf 4228259873) (lf 4228259873)) (node (lf 15504023779) (lf 972874283515314224) (lf 15504023779) (lf 15504023779)) (lf 3309929))) (node (node (node (lf 1335443) (lf 1117019159478976523) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 125351439925302) (lf 99517413499013) (lf 99517413499013)) (node (lf 13826097355) (lf 134701583761450) (lf 13826097355) (lf 13826097355)) (lf 7449927759)) (node (node (lf 647185) (lf 918826688061030440) (lf 647185) (lf 647185)) (node (lf 11544125602) (lf 8412724220483030745172) (lf 11544125602) (lf 11544125602)) (node (lf 119311307530437) (lf 738665112659066888) (lf 119311307530437) (lf 119311307530437)) (lf 1153058410315284696)) (node (node (lf 1237015) (lf 837764094731173932) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 1130488177992351752) (lf 3691307031) (lf 3691307031)) (node (lf 51683154083914) (lf 7969849208440028119066) (lf 51683154083914) (lf 51683154083914)) (lf 3277083)) (node (node (lf 2214846487) (lf 1035926877187555380) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1103503964563554326) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436) (lf 774711497837576203))) (node (node (node (lf 10000375941) (lf 837755296490635292) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 8265105217603160948794) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 1130512370872401982) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129789599792)) (node (node (lf 2214731789) (lf 7896161319033439420456) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 1035945568885227606) (lf 130303739125925) (lf 130303739125925)) (node (lf 4353854988144777773126) (lf 6272559594774731063308) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 7986864223)) (node (node (lf 10805747849) (lf 1008900881645305900) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 137997836943368) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 8781650066171335786528) (lf 53332690001951) (lf 53332690001951)) (lf 3244331)) (node (node (lf 12819095703) (lf 1080962874132480052) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 137999044902938) (lf 13758931077) (lf 13758931077)) (lf 131407143526567) (lf 1035926877187244043))) (node (node (node (lf 1188959098322862084) (lf 8412670146501176623132) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7046766631) (lf 8265096220299510841420) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 1103503967784779846) (lf 13893198023) (lf 13893198023)) (lf 2056437)) (node (node (lf 1204243) (lf 1116985074618417192) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 123152416637018) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 8191048000041778364428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3252619)) (node (node (lf 50031738707987) (lf 98963160481844) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 1130514566540247052) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 7969849215037097885734) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 2617548835) (lf 1008918473160097846) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1130500274499485732) (lf 14430036163) (lf 14430036163)) (lf 62129454243881) (lf 102261695397895)))) (node (node (node (node (lf 548875) (lf 7114276875) (lf 548875) (lf 548875)) (node (lf 95119098552483) (lf 123151745499190) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829040083011) (lf 1130525563401519142) (lf 58829040083011) (lf 58829040083011)) (lf 16175177901)) (node (node (lf 112711552868493) (lf 8855211866882985787432) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768365985928) (lf 9150666036628746534988) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430150867) (lf 1130525566756962392) (lf 14430150867) (lf 14430150867)) (lf 974935)) (node (node (lf 117108525670547) (lf 8264952087519248678956) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 1117015860944126048) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 999880487445594132) (lf 136904298930389) (lf 136904298930389)) (lf 3293455)) (node (node (lf 15944663597068) (lf 954862084163272756) (lf 15944663597068) (lf 15944663597068)) (node (lf 4765294659) (lf 137998642249748) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 972881980096708670) (lf 15504007331) (lf 15504007331)) (lf 3252619))) (node (node (node (lf 1089541) (lf 756690502929416220) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1080990361923141686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 1103490772168654896) (lf 44535388921925) (lf 44535388921925)) (lf 16108085478)) (node (node (lf 647199) (lf 1008898681950617640) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 9150593983432754987092) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 7969786148149640167432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140754200461528)) (node (node (lf 10256777044238822162438) (lf 954857686116761644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65425170161687) (lf 1130496974085505032) (lf 65425170161687) (lf 65425170161687)) (node (lf 423388398255423514) (lf 7969786161343779700768) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244321)) (node (node (lf 4228112411) (lf 8412724202890844700724) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (lf 57731273482311) (lf 1116985075625295912))) (node (node (node (lf 13221666949) (lf 1008892084880850972) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 1035930175722438714) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472097415308) (lf 1103503967247908926) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507124990128)) (node (node (lf 3288473609) (lf 954855487093506088) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 1008923971389489238) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881943) (lf 7305577262904345001996) (lf 122610110881943) (lf 122610110881943)) (lf 7919747166)) (node (node (lf 87970997764232) (lf 9150620983040286703660) (lf 87970997764232) (lf 87970997764232)) (node (lf 32439015923739) (lf 1130484879725854732) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162959) (lf 7231889378995314442276) (lf 123710025162959) (lf 123710025162959)) (lf 3178801)) (node (node (lf 1318945) (lf 954865381221548086) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1130496975696117792) (lf 125908377247941) (lf 125908377247941)) (lf 131407143297191) (lf 1116991671687872523))) (node (node (node (lf 1187977) (lf 1035913683048022044) (lf 1187977) (lf 1187977)) (node (lf 57727649128485) (lf 8412679180088710447180) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 1103512763877933126) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 3422773267) (lf 8855446054063609479208) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 1080989262411497562) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 765688909446594572) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 85232590957989897410068490) (lf 8412553066105004310580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516127) (lf 134699570495500) (lf 516127) (lf 516127)) (node (lf 53332220182560) (lf 8191246172719034187814) (lf 53332220182560) (lf 53332220182560)) (lf 3342667)) (node (node (lf 3422904355) (lf 1117004865827602486) (lf 3422904355) (lf 3422904355)) (node (lf 15503909063) (lf 134701180911652) (lf 15503909063) (lf 15503909063)) (lf 66527500738601) (lf 1008922873824018516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 131948912263222) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1130500274902138922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1957999)) (node (node (lf 774704907479523460) (lf 7896017203845363302440) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831877675) (lf 963886875604074580) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 1130534363252768862) (lf 14430134419) (lf 14430134419)) (lf 16712130791)) (node (node (lf 12147925125) (lf 963864884029079596) (lf 12147925125) (lf 12147925125)) (node (lf 3557187605) (lf 1117018059967381604) (lf 3557187605) (lf 3557187605)) (node (lf 16711885013) (lf 8781397859094644441110) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 86322065875085) (lf 8265105214304626065460) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 1130493676490096662) (lf 5570650179) (lf 5570650179)) (node (lf 57731139264549) (lf 8781650087062056714310) (lf 57731139264549) (lf 57731139264549)) (lf 85770967105564))) (node (node (node (lf 4630585349) (lf 8264898035527627112476) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1117024657037197366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099844) (lf 134701986218032) (lf 43985633099844) (lf 43985633099844)) (lf 16040902862)) (node (node (lf 1302673) (lf 1080956277062287400) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 9150611997831264501844) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 909801898499457032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056413)) (node (node (lf 14429708439) (lf 8265105209906579554348) (lf 14429708439) (lf 14429708439)) (node (lf 450601) (lf 1130512367248523272) (lf 450601) (lf 450601)) (node (lf 14832804045) (lf 882793493264105504) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 6375858207) (lf 9150593965840568942644) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 1130500273828397082) (lf 13758931139) (lf 13758931139)) (lf 57731273252903) (lf 98959670804487))) (node (node (node (lf 319495) (lf 1116978477548355612) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 1008908578226700346) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 1130512371275055172) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 5436219409) (lf 8412679160297501147176) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1026938369899003990) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 8191020978444014092300) (lf 118211661586583) (lf 118211661586583)) (lf 17249018097)) (node (node (lf 118757994446984) (lf 837768490630168628) (lf 118757994446984) (lf 118757994446984)) (node (lf 32438948806682) (lf 1130493675819008012) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269340830) (lf 7305793448880598712356) (lf 123160269340830) (lf 123160269340830)) (lf 3326257)) (node (node (lf 123705863954589) (lf 1026922976333217846) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 1130514567882424352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071983720075411622) (lf 6040240139))) (node (node (node (lf 352267) (lf 1026906484061798428) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 1035940071327088716) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418129) (lf 1130522267282505802) (lf 62127843418129) (lf 62127843418129)) (lf 1859795)) (node (node (lf 14161191059) (lf 8855464068462118993960) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 1117019159478976602) (lf 97318390276241) (lf 97318390276241)) (node (lf 1549304248956297302) (lf 909804097522712588) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3293449)) (node (node (lf 837756402579759250) (lf 7896125296833490157620) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228309039) (lf 1130488178797658132) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191840) (lf 999890383721447462) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342673)) (node (node (lf 15235063971) (lf 1026937269984591926) (lf 15235063971) (lf 15235063971)) (node (lf 14564253893) (lf 1130525563267301412) (lf 14564253893) (lf 14564253893)) (lf 13282196226605860044840) (lf 1080980466318344203)))) (node (node (node (node (lf 1597573) (lf 1035953265466703883) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 123152416636982) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813212455107) (lf 1130514568553513002) (lf 113813212455107) (lf 113813212455107)) (lf 7584210991)) (node (node (lf 918828892453707908) (lf 810740299017388072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267570048622602) (lf 1035944469373599828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48384216547396) (lf 5682227753418909384712) (lf 48384216547396) (lf 48384216547396)) (lf 2039929)) (node (node (lf 117108525670533) (lf 1035922479140749356) (lf 117108525670533) (lf 117108525670533)) (node (lf 16376045716) (lf 1117024657037197418) (lf 16376045716) (lf 16376045716)) (node (lf 2040025) (lf 8191210135125922136086) (lf 2040025) (lf 2040025)) (lf 3326231)) (node (node (lf 990878240020267148) (lf 8855401024664405458996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1130507970141470742) (lf 14161584323) (lf 14161584323)) (lf 55531914428452) (lf 1008892084880637963))) (node (node (node (lf 4630814725) (lf 810733700873879580) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 8412670162993851039802) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 138000521297968) (lf 121509793849541) (lf 121509793849541)) (lf 62129856716849)) (node (node (lf 1695903) (lf 837761896781660200) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 1080980466318524500) (lf 26391299260428) (lf 26391299260428)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (lf 2007277)) (node (node (lf 10134659209) (lf 1035922479141044268) (lf 10134659209) (lf 10134659209)) (node (lf 991285) (lf 1130522262853320712) (lf 991285) (lf 991285)) (node (lf 1826911) (lf 999887084515360800) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 14966595743) (lf 9150611980239078457396) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 1130514567479771162) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 98962086723595))) (node (node (node (lf 1368199) (lf 837755299711893532) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 8855473085556978401338) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 1130534361507938372) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 10805715081) (lf 9150548923247225389096) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 9150621006130030886998) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 7010456379322219577356) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 32437539397651) (lf 98962086740020) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998013082) (lf 1130500272888872972) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 8781623046772594769956) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 123705863938193) (lf 1116994970222805046) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 137999447556128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129454243941) (lf 136348502523958))) (node (node (node (lf 42334217707533) (lf 8855473069064303984668) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121824421) (lf 8855446073854818779212) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716473473078771728) (lf 138002266128458) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007253)) (node (node (lf 945840594210685075) (lf 9150620980841263448104) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318323159184) (lf 8486529217773582450784) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564384981) (lf 7305631310497920057364) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 102265185853586) (lf 918833287144243252) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564830) (lf 1130496974890811412) (lf 1564830) (lf 1564830)) (node (lf 1859683) (lf 999892582073499690) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 1017906985415508131) (lf 1117009263874179126) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14497136836) (lf 1130496976098770982) (lf 14497136836) (lf 14497136836)) (lf 61030076604459) (lf 1035945568885194763))))) (node (node (node (node (node (lf 548869) (lf 126452897726554) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 117654858416182) (lf 55528894341157) (lf 55528894341157)) (node (lf 14497120392) (lf 1130514568285077542) (lf 14497120392) (lf 14497120392)) (lf 58830449360938)) (node (node (lf 81000834017453136398098442) (lf 774711500924616744) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792726454291169416) (lf 8855473095452583051340) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 16845176912) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 12147925139) (lf 7822230229749414133804) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 8855473106447699329120) (lf 3959857203) (lf 3959857203)) (node (lf 1777879) (lf 738671708118220820) (lf 1777879) (lf 1777879)) (lf 3211535)) (node (node (lf 18143888187405) (lf 8265096207105371308084) (lf 18143888187405) (lf 18143888187405)) (node (lf 401441) (lf 137998642053140) (lf 401441) (lf 401441)) (node (lf 15369789635) (lf 8781623053369664536624) (lf 15369789635) (lf 15369789635)) (lf 3342697))) (node (node (node (lf 1597587) (lf 136347495776263) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1080989262411497526) (lf 125906229502117) (lf 125906229502117)) (node (lf 13691871426) (lf 138000118644778) (lf 13691871426) (lf 13691871426)) (lf 110620845065368920025317422)) (node (node (lf 385035) (lf 954855485616865320) (lf 385035) (lf 385035)) (node (lf 12483657899) (lf 8486511196778003169364) (lf 12483657899) (lf 12483657899)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (lf 140754200477940)) (node (node (lf 47830836371475) (lf 918828888023990316) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307680295) (lf 1130491476527284232) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083866) (lf 8191327230915257237530) (lf 51683154083866) (lf 51683154083866)) (lf 3326235)) (node (node (lf 4228128799) (lf 98963160776756) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (lf 9003074083391570215076) (lf 92362600939531))) (node (node (node (lf 11074117765) (lf 918820090991263772) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 963872581952913466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1130514569895690302) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129386946608)) (node (node (lf 3288473613) (lf 8265096200508301541416) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 117654858448982) (lf 97318390243469) (lf 97318390243469)) (node (lf 4353854988144777773078) (lf 6493920523659648335884) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 7986864191)) (node (node (lf 14563942549) (lf 9150593961442522431532) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115755) (lf 1103512759717183496) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338079) (lf 1071944679627227168) (lf 6510338079) (lf 6510338079)) (lf 3260715)) (node (node (lf 14966579351) (lf 1116991671688314932) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 1130534358689366042) (lf 15369674949) (lf 15369674949)) (lf 127008828350631) (lf 98963160465419))) (node (node (node (lf 9740061023700435124228) (lf 954848890023739420) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 8855392030659290234956) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1130525565549002822) (lf 14966972619) (lf 14966972619)) (lf 2007267)) (node (node (lf 1543675923) (lf 8412724196293774934056) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1080987063388209242) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 8781343810401557757964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 1080962874132054068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516155) (lf 134699570298892) (lf 516155) (lf 516155)) (node (lf 53332622901328) (lf 8191210143922015158310) (lf 53332622901328) (lf 53332622901328)) (lf 3342663)) (node (node (lf 2885984291) (lf 1026932871938015286) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 1130507971080994852) (lf 15503777987) (lf 15503777987)) (lf 66527500754985) (lf 1035940071326973963)))) (node (node (node (node (lf 286739) (lf 131948912263179) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 125351037190198) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 134701315325990) (lf 58829979623499) (lf 58829979623499)) (lf 15906676941)) (node (node (lf 112710479093893) (lf 9150359772062875484200) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 963886874530332756) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 134705073422430) (lf 14295916739) (lf 14295916739)) (lf 974903)) (node (node (lf 117110136283283) (lf 810742498040643628) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 9150666047623862812768) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 7010483406417541988374) (lf 15101272277) (lf 15101272277)) (lf 3326223)) (node (node (lf 17594132365324) (lf 8855392017465150701620) (lf 17594132365324) (lf 17594132365324)) (node (lf 5033730115) (lf 1130534358286712852) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 999906875724660804) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075))) (node (node (node (lf 872488965) (lf 6862945485923151052828) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1117019159478976566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921869) (lf 1130512369932877872) (lf 44535388921869) (lf 44535388921869)) (lf 131957436235982)) (node (node (lf 647215) (lf 1026913080728535080) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8486529211176512684116) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 792708308187611144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056379)) (node (node (lf 10256777044239291965446) (lf 8855392013067104190508) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 450613) (lf 1103478674856214536) (lf 450613) (lf 450613)) (node (lf 15101305045) (lf 8191147090228696973344) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 6375596059) (lf 8486511179185817124916) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1130493676758532122) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616135) (lf 1116985074618007563))) (node (node (node (lf 13221798021) (lf 1026906483658768412) (lf 13221798021) (lf 13221798021)) (node (lf 126455112851590) (lf 102261695660090) (lf 126455112851590) (lf 126455112851590)) (node (lf 1695823) (lf 1130525565012131902) (lf 1695823) (lf 1695823)) (lf 1153054011731837104)) (node (node (lf 5435957257) (lf 9150539916047970631720) (lf 5435957257) (lf 5435957257)) (node (lf 1062944631225090188) (lf 8855446079352376918102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 7453151215494289850380) (lf 119311441649815) (lf 119311441649815)) (lf 7919747134)) (node (node (lf 972865490509791368) (lf 1080958476085968940) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34088820293674) (lf 1130485979237498892) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025162911) (lf 765702103586127908) (lf 123710025162911) (lf 123710025162911)) (lf 3211569)) (node (node (lf 6509830173) (lf 963872580610506806) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 1130500274231050272) (lf 117111747289221) (lf 117111747289221)) (lf 135805189808295) (lf 102258474139655))) (node (node (node (lf 1384585) (lf 85769021243420) (lf 1384585) (lf 1384585)) (node (lf 2751766537) (lf 963882477557563468) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 1130534361642156102) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 5570256915) (lf 9150593959243499175976) (lf 5570256915) (lf 5570256915)) (node (lf 7583703085) (lf 1117018059967332442) (lf 7583703085) (lf 7583703085)) (node (lf 66526426882133) (lf 792710507210866700) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 102815008792731) (lf 837768493851426868) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 1103512759985618956) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 8191327237512327004198) (lf 123710025179297) (lf 123710025179297)) (lf 3178833)) (node (node (lf 6644129827) (lf 963886874261880886) (lf 6644129827) (lf 6644129827)) (node (lf 127008023044291) (lf 137999715794980) (lf 127008023044291) (lf 127008023044291)) (lf 66528037642281) (lf 1026937269984591883)))) (node (node (node (node (lf 1106053) (lf 123154362876000) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 136347495645238) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 1130507971483648042) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856929895)) (node (node (lf 918820095555379332) (lf 8264952085320225423400) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831894059) (lf 8855401042256591503444) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972369477) (lf 134706147213416) (lf 48933972369477) (lf 48933972369477)) (lf 16712130775)) (node (node (lf 14295408773) (lf 94564040228908) (lf 14295408773) (lf 14295408773)) (node (lf 3557072917) (lf 9150666049822886068324) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 7010555464011580047382) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 88521223348365) (lf 8412679166894570913844) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644392003) (lf 1130494776001740822) (lf 6644392003) (lf 6644392003)) (node (lf 57731139018789) (lf 111057654382666) (lf 57731139018789) (lf 57731139018789)) (lf 954848888546885643))) (node (node (node (lf 1409392645) (lf 9150341751067296202780) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 918836584605384762) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 43985633099788) (lf 138000521101360) (lf 43985633099788) (lf 43985633099788)) (lf 1974385)) (node (node (lf 1695889) (lf 1116985074618122280) (lf 1695889) (lf 1695889)) (node (lf 26391299309604) (lf 1035944469642133588) (lf 26391299309604) (lf 26391299309604)) (node (lf 1761367) (lf 8191327221019652587528) (lf 1761367) (lf 1761367)) (lf 2105589)) (node (node (lf 118208171532435) (lf 963864885371519020) (lf 118208171532435) (lf 118208171532435)) (node (lf 991287) (lf 1130514566271811592) (lf 991287) (lf 991287)) (node (lf 14832803997) (lf 7969876233336327274528) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 10805829787) (lf 8486529193584326639668) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 1130507970409906202) (lf 14295802051) (lf 14295802051)) (lf 61029808365607) (lf 98965106638900))) (node (node (node (lf 581639) (lf 7527109337371195686940) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 8855464078357723643962) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 138001863278660) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 9731940489) (lf 8486466136592473571368) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 8855464093750886432854) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 666609717644263436) (lf 135804653068487) (lf 135804653068487)) (lf 17249018081)) (node (node (lf 118757994430600) (lf 918833285130797108) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911211163) (lf 1130494775330652172) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 882795692287361060) (lf 123160269275294) (lf 123160269275294)) (lf 3277113)) (node (node (lf 15100813471) (lf 1035930175722176566) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 137999447359520) (lf 1630279) (lf 1630279)) (lf 1108012517094375590) (lf 123154362794038))) (node (node (node (lf 614411) (lf 8855464061865049227292) (lf 614411) (lf 614411)) (node (lf 7046832169) (lf 112157300310092) (lf 7046832169) (lf 7046832169)) (node (lf 12396644407632502292496) (lf 1103503968053215306) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1126035163149254866)) (node (node (lf 10403111059) (lf 9150611973642008690728) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 131948912394330) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 8191327223218675843084) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 86871888846994) (lf 918833286070501428) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819316894) (lf 1130491477332590612) (lf 12819316894) (lf 12819316894)) (node (lf 1153045214564941984) (lf 8781650069469870669862) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277145)) (node (node (lf 11476983971) (lf 1035944469373550646) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 134701181108260) (lf 13356277897) (lf 13356277897)) (lf 13282196226605860028456) (lf 1117009264881107028)))) (node (node (node (node (lf 1204359) (lf 1117018060974129252) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 1080987063388209206) (lf 99517145063557) (lf 99517145063557)) (node (lf 113263389532354) (lf 138000118448170) (lf 113263389532354) (lf 113263389532354)) (lf 7449960551)) (node (node (lf 139275) (lf 8855247895680004816936) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 116555346821204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547348) (lf 8191029983444245594120) (lf 48384216547348) (lf 48384216547348)) (lf 8121147497)) (node (node (lf 117110136348821) (lf 94565113970732) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 1130480481410842632) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909905995) (lf 855766399552307222) (lf 52232909905995) (lf 52232909905995)) (lf 3162395)) (node (node (lf 990879889489035404) (lf 9150548929844295155764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (lf 57181383196708) (lf 1026906483658555403))) (node (node (node (lf 9463472261) (lf 8412526031313100505116) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 954865382698156090) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1103512762401538096) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665)) (node (node (lf 113260302041222) (lf 9150422822457658785832) (lf 113260302041222) (lf 113260302041222)) (node (lf 97318390292645) (lf 1117009263874359380) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 5903624713299868942348) (lf 52232641470535) (lf 52232641470535)) (lf 2007261)) (node (node (lf 10805764233) (lf 94565114265644) (lf 10805764233) (lf 10805764233)) (node (lf 8120606761) (lf 1103503963624030216) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 972865487422292000) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 10671579287) (lf 1035926877456089140) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 137999044706330) (lf 125908377182403) (lf 125908377182403)) (lf 65427854647335) (lf 1008905281637974068))) (node (node (node (lf 1630343) (lf 9150422815860589019164) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 9150620990736868098106) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1130514570432561222) (lf 6375989319) (lf 6375989319)) (lf 679987)) (node (node (lf 11879456905) (lf 1008898681950912552) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 1080981565830152278) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 7305604284502109274124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 50029725442067) (lf 1008905279020384308) (lf 50029725442067) (lf 50029725442067)) (node (lf 137451504222362) (lf 1130507969470382092) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332690018385) (lf 7010555472807673069606) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 15100813457) (lf 954875276826345526) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 1130534359092019232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66527500755045) (lf 136347495350283))) (node (node (node (lf 42334217805837) (lf 9150620974244193681436) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 9150593979034708475980) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 1130534361910591562) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 1220629) (lf 1080956277062713384) (lf 1220629) (lf 1220629)) (node (lf 131953275011240) (lf 1026943867457142880) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272279) (lf 720657309608706068) (lf 15101272279) (lf 15101272279)) (lf 3260685)) (node (node (lf 1286173) (lf 8855355988668131672116) (lf 1286173) (lf 1286173)) (node (lf 12819316894) (lf 1130500273425743892) (lf 12819316894) (lf 12819316894)) (node (lf 6913040483) (lf 7969849220534656024624) (lf 6913040483) (lf 6913040483)) (lf 3178857)) (node (node (lf 1351717) (lf 117653784674358) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 1130500274633703462) (lf 118760544960648) (lf 118760544960648)) (lf 58830516477995) (lf 117654858416139))))))
set_option maxRecDepth 524288 in
private def p39354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c186830705221c4c78f8e61164a39245d68e31034207145c8805302521c643c4873b1c5e0e1c5d8828117693c7e1568bb716663c645af8e33173a035c75e819317a2069478d8b8100a604a438a87190f1e1e24388873b1e3e38bc01d8c0104fe2f9a78cc2b305622f9c1418c2a8e273c645db8f2117a206dc72d8b5f01861c4a790c0cb0e2538ce0df8e328e273c7402882ad00c61bb4377878f0f221cdc3898e2f18023c7c5af82b305622f9c13e8c2a9e3f1abc78d8b81020605fc0bc817b016a006404a4f1b8d5e3c6a78ec6af005e00c45af8b811e3703cc0ca817a9e33014403a86af1cc20dec0d081c5039206ec5c88bc3175a032c09487190f121c2c0588f1788be116c22a8edd17793c56186836f06a13c4e06c8e749e232ecc2fe8bbc9b87370c5924f0f8d621acc2378ef89e1b09dc6484f0b8ce219ac784c5d70c693c1e16982d517f93c1623785569e070e4400a4ee788be116c7734f0184d62f8277fc0d71d793bf605a8e249df73bec77e8b4d03022d4277ec18703062dd277dcb77175a06145a94ef98ca618c273fc1a1179a068c0d28bb31c662e62312ce7f0c493bde09480eb01ce2dd2312c0550e161cec0588625048d1d063c787409deb30745418c1a9de707ac2de82469de31e3439c4eef82522e62776c78d0de13b5e02a825f1dad3bae2fe8c069dd311742308ee7980e2a0c6024ee580a602c474281309dc712dc261855b18193b8606a80b09dbf0c945154edd9506318a76dc0d1019a2c9a3a7c7430e9e0bca76cca310c3628aa76bc03100c53b5660385bd18bd3b4e3c886fa9c5738ac1794ed18b7a16c46354ecf97622ef42de8a8317753b3660285af18213b2e6318ec519053b2602380949d8f1e443a14e839d061ce2762c46b1d353b0e0d181830162020c760c7050f1e1be275fc04901313af601f80949d771abc30c8a5a9d731abc5798a5d02c221f236fc02f0dd2019c12086ed00261b7c3ae83dc9cfb11742308c5e8dd71d9c05886eb0e1d1ba639b873d0dbe1ba437687651cf93ade38480b09cef39dc16c86af1cf22ecc60d8c1f165a118431e8af314ba058c372c0b10e0a1c2436f86e50dda1d8473ece7d00cd3ad605883dd0e123ace3c687609d630b0c1534eaf984e1a846104ead8e7a1df43b24eab80aa015c6024ea983c60aaa753c1eb04813a961c883dc9d470e4426183e29d4316f41ee4e9f804a0aaa74ece5b179d3a6e26c855a9d3311742308e9798662a0c6174e958bfa0e44290841a9d272a0c6334e918e2e04a2747c063000604a23a7c7910e9d3a360dd837a9d173a140584e819d0202c2744c78d0e2d3a1e35986b10c953a1638b8e838f1a1c22740c70b1cff377c09447538dd21d4a73ec00707b939ee2fe8ba09cf301cc03a8bb29cef03540668b3a9ceb065c7124e738f1e1c52738c17f030202540228b789cdf014c01980cb1cdb018c735c0b11c5338a437647258f121c92734c6af1cc9399e1658e6583ee0aaa731c5ab07c539863578e5f83820dea72ec1ab0251396e0c98e469cb31e3c39b4e578f221c8272ac1f30555394e2288c8a9b9310ac541843f18de3174645805708a60e347278c9508ce155c2ad855d096e3722728c78f0eb9393e2298057035e02c438287090dbe1b943b7876108ee14fc1ed4e4d8162392e39087910e0d39260dd8e309c8f1abc0bc4e458dbe1bb40314e438dca3906378806a9c7f1c643c4873a9c7b04a40318e3b8e2a1e3c3764e398dd21cf271bc5810c0138d639e80b10dd21c32719c6af1c5908de35782a6845f08bc00d82369c631abc1bd4e2f83d608fa716c0f702f938ae058874d1c531e3c3824e2782fe06040c18b8f16e2389602280949113117c22d888798de2a0c63f48858ce619ac44385490a8222144448e238a06138a710c05d1c3f07c41254e1d80ba07c41264e1b8d061b3a70bc6b50ce6199470b4e198786110a70bc3c709593856357817c9c2711ac2ad4e118d5e0de2707c67d078214d42564e0d8cfa13ec3544e0b83f219da704c1610311381e34186d09c0b0444701c67f06391aae33c85050d55380633c86d50d4937fe33c86aa9bfb07d40154dfb8a7a0d846fcc68f0da137de0888679063937d608981989be719f424684fd0a6e044c2574df18cfa046418e4def8cf21a543534ded81c20bf26f5c6790d490d6e357835a8b1f0094013858e9bd319ec2d086c10959379e0f9835e9bcb0d7c6f1c1f305492a1e26c84d101f92a0e23283a108512a065408a830bba17a45444a83951a177c5434a81950a2a0c2f18a808d5b1b5c356435f8d5e0d7a6f0c7631bbf1e2438c4ddd817600aa0fac1f50ced376e23384289bb319246ebc46f017d375629884489ba706f42a94dd18d2a1aaa6e7c45108f50e761ce839f0ced3736298844c9b9719e43564dc987b611dc6e3c75d1b8b1e3c3b744e7820e084c01544e189ce19bc2704dc3966e14845a045558cfe08842d445518aaa02f42a84dc189261254334831b1b7f08ac10b802a9b7b14e43614dbb881e14926dcc5310d8536de207852a9b6b17346d34db381f605da6d8c6750cde092c2eb4daf9b5e2aac2778ace9b5f13c42798a969b5b123c248802a9b570874113889e9b530c341b1834e9b4f07dc1284da58a7e368e24385249b430cdc1a088ad09e222a26cfc337068222d26cec2ef056d) (ReplayFast.packedGroup 6 0x39a47c78159052207047d185fd1f4f0c8c60b4fa39f1e07040288fa31f4e3ea42d58ea31f5617341918c449f570c8c6294fa9817a02e4128863503e22fea7d3c0771cd23e3c0db81c1034202f47d4863500ee39a402885ab1d4617346228bd31f4e306a7d4cc5317be30a47d3c2dd1cdd3e8e05c805104a6092c12781f10b563a8c7ca8bfb04e632627cac5cd17d209cc6354f8f9c6607045ce81b71e830e0c5c94ea98b560932284c56308f9061e0db81c3038238cc0d080bd00a2061c2848b93173a2e9c06582e11f163e547c780b10e121e3439c8ea904b22e547b58b9903d6091c2d586351e813aa63578e2f047e3aa45cc4f959c6607042848b9d036e2e4c1c28b9a8a1306dc03085091f2a3b6e0658edb179d3e5628481870382056414881b70386068405e80511f2a097c12c8c2b18722f3c5f28f810f123e5c7cd4f95830e06847ca82e11c793e763578e2f047e3aa45e64e3d80a23a3c3be873d047e003c0028e3c8a13061c0e181a100a21abc2848f9505c23e8c7ce8e8f0efa1cf4717823f1f4b3aa46114e8f80a21bd438d8e8e9f4714247ca82e1030e06dc0d080510196030c5a98f1b1ef22ddc5e680e71c5e3e8671f81289f3b14247ca82e1030e068405e80511f3a1e24385873b047e091400585ab016218d47cfc46311113e762848f95030e3e747cb8f9e9d073a0c1224f9f830e19ac11c81b7038602f435a86710d621b2c2a4854117be18d42eb857707da28027cec5091f2a061c7cd4f95830e07040db81c3034201443578f1d17a2313c06580630dda1bc43c7878d0e2a1cb4094812f01ca150c7ca45098382099c62881b704b2099c284818702b20a440e181a1017a01447c98f810f123e6c0db81c317ba3e5c6484f9b8d5e0d9c4e84f9997aa2a0c5e94f978e5e1c640d080510d5e04a409780e50a7e3e560bd817f03a13e4e5fc8f6b184d3e1e5e68f6b179114260658bdc830f07040c3832b1f0e08ee1338c50830f06dc0e08e3317262e740c383851f05061e7198509169e00bc0e18ba71f1607045ce82e1036e2e4c06581a100a23e3c05887070f221b84382878f0dda1be40ac8291016a1abc03182530476061c0bd817f01023e4615682fc830f38cc0db8b93017a009c07280f3085200545b98ba1081a061c04145099c66070c5d38f8b03822e7417081b71726032c0d080511f1e02c4382878f0dda3c6c5b9803100c6094c12c8b950a123b227c7c07500e22e647c6cf79169d3e2e22d845f17422a0c5cf4f87836e070402886af06563c745e880cb00c61bb4377878f0f221c1438a86fb1f0e029c16a82db1856305c11b8f7905560ab45af8025010205fc0bd4f87838206dc5e880cb0386313c0d080511f0e2e04073812b098631145418c4700ee3e2622d80b09f0f07040db8bd10196070c62781a100a23c6c5af807101623e1622d845508be3b746234f8398560cac5cd45099c6614245ca4f8185b607ac03a870b0e7602c412385ab0c4218d44448c949cab03ac0d5807506960cac0b38f611d121c8a3a4c77d0e912f963578be51caa30527bfcf7f178d3dae0f98f6a9eff0d2c6144f7d885230ca7bdc7590ecd3de635782c1054d3dde76080b09eeb1e447b9c7070161392e1a580b11c96059a7b8c0b108fa3714382430f8196030c5e5830f16ad3dbe60a834b18553db61dc8dbe9ed71abc15f82a89e5b19c43358f2c9ed30d2c0b3485b8d5e0d9c42d4f6580a2030c7b24b79805e00c45bc8b4d1d922dfa7b3c0b505f93d9604080651ec73bb437e4f6181d604a27afc34b05313d76243853f0a4d3d6e03a82989eb318a47abc6b10d6619227aac6b50d5e0bf405a80db02f23854079819e9ea71acc3578f5185560b3a7a7c7190f121d8c1f04f4d8f1a1d841ee4f4b8eea1c0e3ac87028e031df43804f49975e3d1e06d82c705f93b2606d82c71d913d1628c85070aa13d0e5d38f418d962eaa79fc66b0ce613a40a084de9e6b02c4714ce2900c93a361c883da85233cc414845098d6a02d40db82fd058e067a148c509052122f674487448a131abc1bc86650cd61ac41a083351466284c35485090a36281c2a88549189d0a4633286af05223cd445e81b702fa03cc459832f063a227245ec2910d5e22f41b38f351d1a2eda79ec70d01613cee5db8e3317393cd63578291117a0d9c14888e30d6a1ac479a89011c0e14f42a0854911d6236428185749e6b199433586b10d52142428d88d91e4e23aa795c30706a10a461488f211c223cac7988f351e6f3cdc5e84f398852311a79bc38718553cd635781b702fa396c01280f30556199435982cd063a247c197890e9e670aac60b4f318d5e0d9c7984f2b9e563c861488e111e422edc1b38f329e4338cc7998f3505ee247c1b38f2117393cd679983670cd63ccc33286b1173a3c8448f8f35043a1a9c6288a25146617a45184f358cca0c6c5f3896506260d42790c6650cd61ac4192832f066e300413e831b1e413cce33286af1c223ccc71989d906d62e74192832f180225bc13e831a9e5b174c2eb846d0c610a461488f2c9e672edc3578f3186d62762797c33d14c53cb6332866b0d621abc4ec83370d4e298a795ce111e5339845db4f278d1a3c962a186d09e47311c22e8c529e431a9c4e3429186ce0a4278fc03500cd39861c08bb48e270c845d8430f836e396a148c35106a6)) (q (ReplayFast.packedGroup 6 0x1ac403286ed0f1e1b7438a801502560e2c25b84290aa2311c2bd838f0722310c1fa8c448e5b1abc0f181eb1e65074606581a102fe315c0e8872d0f1a1bc43974c57839a061c357837906562edc075812503960684028855d0aa212dc09587150f1e1bb4397c6b5039a061c0cd817f0d5e0de41958bb7024a072c29e80cb00a20194035803304a6097c3978f828e571c8c390878d0f221c5c395812b06d30744174c4b70aba1542149c6af04860de41918c008487032c0c381a100a20a4c1218bb100e63d8438a87190f1e1e2437c86ed0e160da405882e917c2300e019826f00c50ba606580b500a20ba4031802d005e2d5c764809517fe0b0c78342e9830e2ec403980cb016a094c1748bff1d920bf45ab82ad0c4300bc62b4369817a19c43358ee91dce304c6068635039230047cd8f310822301c54185d68487032c0c381a11caa0da45da8243175e3dac5d982db1c7a099c5e242438196061c0d080bd00a209640f28e3d1d1e0b8c3be8bc70e7a090a1b4c1a11caa0da4065805100e63d8438a87190f1e1e24376870b0e7618845ae8c03005e09640314e558196097c16a8e3c8c4301440d08f610e321e2439d87150f1e1bb406580bd0c42395471e806305c6001401986ff0487090c76dc5ab0c69395612c82671f25315e0c180808dff30a47b58bfa8c4301440d08f610e321e243a3873b0e1601cc06580bd016a07ac16d80b11c7a091c12985ab05fa18d4156829b05323e04310834b0392314a1b4c0cb034201441b480731ec21c5438c878f0f121bb4385873b0dfe094c12f825904ce300c7a38bf89807068405e8be503d60b6c05882471d3216ac187c63518810a4e0e681870d6a066c149836900e61ad40e68187033601440d083691ec21c543c786ed0e321e2439d86ff04b2097c12987170f1a1c8c075817f061e05a40b385210e5e2f9461c828f03923dba397cf791e8e2fd45f181c91caa2f9a37fc0cb034202f40288e3d00c60b5416d82e3000a00cc5f282431ef216ac31a8c2886d3032c0c381a106d238f416a82db176a3de45d94369830e094c12f825906d10c3e0bf80cb030e0684028830f0f121c643978f61025e07445de84b70aba2a0c2a88bbb09862f0a187c0cb0de60c3c1b243699e922ed2187c70b0d6a07340c3819b0196068405e80510d5e00d41878a83084a10fc0498c5518ae0a9c2298c1905b602c2187c03317d60da4129825f061d0da606581a11c7a0b847088c4686cb0144032430f9e8e30ca149c6b5039a061c0cd817f0196068405e8051176201cc0758f610e2a1c6438b878f0f121e34376870b0e46059c0b48293180e109421f8fb918050a4e03981a10a4230340e48c011e620d9420880b0830f02f435781c1038606dc0c38f8f06d20a4c1878c01181a2f2c7de8fbf17fa08dc15582ad004a00a40bd842902fe301c03b83851f362ffc7cb8f790f122d5c37f808085273e3c0db81c31c6602f47348fc91d223ed41494e918d6a19ac358867300ea01dc5e68c1d1dea2a0c26184e90aee307c2b187fa85273f2473483691f1e06dc0e181c11c6606840288293182e2f340658f6501621c2476d878d00063a427b2ce69179a02f435a866b0d621abc33982e5185218d42e68577183e13a460d856309860dc45224edb9f1e06dc7348bcd0196070460b8fc906d2068405a80510d5e1c14384878f0f1a1be4376871700c604a412980e5070a05ec60a817f05fa3f44156808085273f3c1b48f8f03820684028829300063c7409482dd1d150a4e7e78fc906d23e3c0e081a1017a02e402886af052605ec012802701ca10a409487150e321e3c3c486ed0e161d8c03180b104a60b7416f824d188e314c2d585cd1d463112149c1b700c20a4c76d81c105263f540bf8fc906d23e3c0db81a100a202c438287091fa21e3c3c68f650e521c5c158812f1fa62f3a7eac2dd05a630aa149c17f1f923e3c0ac8291036e070c0e08e33034202f402886b50cd61ac4357867305263f3c7e880b105ba0b7c14b8bd118a618d42e68577189213a46228563098629127e8c3691f1e06dc0d080510e0a1c243c7878d0e521c5c094812f01ce3f447e9c54303a13f465a98f1b16ed3f3e0db8fcd81963f2e0678bd6852705fc0ac8291036e068402880c31eca0ab414980b10e0a1e3c376806304a63d527e4c1b7038607046278fc787062f6a1b4cf8f038607041b48323189d3f1605e845908ba319c64a8fc38b9a18d27d1c5fd18f10da60c381b70382068405e80510d5e3e8c1878c0117963b9c7de8fbf17fa08dc15582ad004a00a40bd842902fe301c03b83690f221bec0408b571ef23f061c28bfe86d31c1c1b480b09f7f061c7de8ee70382300418781a100a201d416e8f349f7b00bc0188b571e362dea7ddc0511f7300d40324fa3817a3e8c7dac46308aa117c4448fb38c6a17346314fa3836e07040288fa30eba1e3c3768fb300663ed45e880cb00c609cc6284fb785ca30a27dac3231f1d3ece7c781c11f660c8c5f34fb383823e3c7348fa702b20a4405e80b90d621acc0f8824b04a209f47d98faf0bfa3be47d54fb3817a19c43358a830ba23ec67d686309f5f0c8c6234fad8d621acc3294fa39f1e07040288fa30646398a7d4c0bd00a22fac541842917d20e2c26183da9cc702f405c8c47150610a462280290716130c73182509f47) (q (ReplayFast.packedGroup 6 0x1abc5ee81d1175a032c78b8bf9055600a40f184291c6a01dc5de4bf99cf22ecc0f58e3483a32f7441a80bd0c4218d42d58f8b03720684028807303a22fe47e58e3508b6117c7cc4bf98d5e078c0f58e2283a301cc5ee81d1106a02f431086350b56068402886710cd61abc06585d707ae2a0c5fc81e3001e07ac1558ef508b6148405887070e121e443c687210e7205b41b7824497f338d422a845b18e52f760e886211f1606e47ce818704be09641338bdd178a30f405e86350d6a19c433586b10d5e175c5fc8577190e2a0c7b5856318fa309c2908ea1869629220e8c835017a188431a85ab1f1606e40e28f9d03a206840288f3b17a21cb4627807301963e1411d8e34906b02f431086311f1606e40e28f9d03a2061c35a86b10d5e3a8417082d505b63cec5e88c4f182e30ac1538f7905ee31440cd8b5f0aee312413388349d4302f431086311f1606e40e28f9d030e1ad435886af17622f2c6008c0d05ba0b5c5fe8bff054e3de47b582f71822066c5ab8be10aee302413988358306158c41a46219f160714310888991120b8c1728c009113304c1708c528c433e5c7c581b9038a3e740c381a100a21abc3108c13178e2f7c6298c95111201cc05887050f1e1bb47508c29055607cc62b8bfa9d43061c5e380730342014444480b10e0e1e443a18721017a02d41a581eb05320ab4713816702d600442908c7f15061094637842b1c9e322a310cf971f1607147ce81870c4230346278bc31e9a308c1a58ea108ba1184749ce9318f13a867a68c2303d6061c5e18073034202f402880b10e0e1c243c8878d0e861d8414f85fd18f22a0c2148c6707163a827a6c187178601cc0d080bd00a21abc155802903e610a45fa8c7904b200cc22e8e6c8c433e5c7c581b9038a068402884630c423f447a6807301621c243c687611fa63f6c5e58fc118013f6e7f08fdb04be09645f24fe1838a06e435781e303ca1cb41558be51fbb0e145e64fdb88c60684028807301621c143c7874d038a06e471a8fdd1fb62f547efc5211cd53f763578c1718560a9c156861b05e53f6e1c28e6b0a4230ca7a6cf8b038a06e40c38f4c9fa33e2c0e281b90c42061c7e88f4d976e2eb41c28bb48c43118c7cb8187034202f4028862105222ec47ed8e7917663c4405885fd150610a43848ecf1e9a2eea7edc187034201447bc8f6b16a22ebc038802f04b239b2722ce450e0918867c581b9038a18843658bd08c43118c7cb81a100a201cc0588fd10e0a1e3c37c8f8b038a1b2c03986af182e0a9c7bc82ad0c422d7a7ecc4bf0cc13f5e3658c169fa702f402886af081210a4014838b05562ff47508ef49fa33e5c05e8f8b038a06e423181a100a201cc05887070f221da47e8842907162a0c384878d0ec23f4c5e58ea117a53f4e7c580bd038a118c0d0805100e602c438387910ed23f44212842b0e0a1e3c3b786cb1892158c23b4fd180e6118c35786cb188e14842fe8a4f08363f261a68fbf8d8a3efa193c3270cc13e363578f8d17a13ed62fe8a4e9f2f3e2c0dc8fcc9f1b2f541a585fd0a42293a7c5cf9d03a2061c0d080510d5e2e445cb8ba700e63e5c7c58fb517320aac0f98b9504b23f245d582e31fa238d406680c31f1a2e6a7e8c5b117513f260e8818717223e745d380bd0d5e3ed45cc82ab005210a45d08521172e07cc5ca8259054e3e2c7cb80730342014435a86b10c6a18c42d58fcf1c6a0b8416a8b9d1736392417b8b93174615dc2b188de9c6b38d41204fb583a23e745d38f8b172e3e5c0c38b9100e6068405e805105b63ed45d586350b563f24120873d0efa1c340588fcf819e2e8a7e4c26717513ed60e88b9705b63e745d38f8b030e2e4403981a100a21abc7da8ba10a4217f452786c50d960d345ce8e491726032c05887070f221da420d8fbf872a0e5c3304fb59f2e02f40288a8308522e7c1c585bd07ba1d943be873d04c609027a6c38b1e993e760e881c703922e740de8f409f3711440584f978d5e078c0f582ab17313ba622e84611f31388e1558bcc83a307440c38e231f023ba45db8e4917593e060de81c917a13ba6774826303a2388c7c08ee91c220c9439680eb00e606840288f97047e1cf43be870d0e3604c42618c451506311c22d80b1019e31227cbc0bd0d6a1acc35782d505b60b8c6158c1718a60aac1538f790c6200a45af82f7085231242248c47085e22927c0cc4f1c922f6a711cee903a2061c7988e231e0e3e047c3832b05c2068405e80511f2e1df439e82450b56187c31a8c949f2f014438d8f608e030204380873c9f271abc7c7c36711453e1e1338c909f0301cc19582e1034202d402881bd1ec21c643c4873b0e8e3e74129825f04b22f3c7c382fd1ecb07ac1a58f49855a0a62783cbc3037a2eb2711c32b1f360d9c29e81250cd61abc33985410a92274c71189ce9dd307440928187017a19ac357867317622f2c72481bd180230347358521180e2a0c2148c0509d200a426182ab17fa0d2c747c36b139d39ae1b58f9a9cab0ab477e4c5780a20964019806285273bb43a8424381d601cc395816683a3032c0928187034202d402886af04860de4149832b176e01cc0e8872d18921b74016802f006600d45af8be71886025c764843f1f06311c12f82d508a21cbe735806a8dbb061c5db80eb00e6073409281cb0196068405e80510d6a) (ReplayFast.packedGroup 6 0x39567a7830f03a2061c05e80b91fd210a47e5839b17712de60c381d11cd239e47a781a100a20c3c7db80b10e121e3438b8b791caa30a47f08bcc9cab2de40c381d11cd239e47a781a100a20c3c7db80b10e0e1e443a18721069639540b34fef88561092738c0490129300e5e6818116f92de65bc818703a239a473c8f4f034201441878fb701621c1c3c887430e42300c1a5816d1cab003c14c82ad1ce1300e0bf818703a239a473c8f4f034201441878fb701621c143c786ed03de2f340c18b591d92300c5f14b7982fe061c0e88e691cf23d3c0d08051061e3edc05887070f221d0c0f782e702c23fbc7fc8fff000a00cc5bc8be316aa395414c5001885611da7ffc18703a239a473c8f4f034201441878fb71e693ff65cc8b4f172a3bf47a4c1e71e913fee028812a9ff3060c5e68bc903ce0acc14c4ff7817a02d4212809716ca14845b54ff583a239a41878fb71e9e07bc0c38e79034202d405c804d008a2d647f68b609fe70e6c2144fef83a20f5c05c86710cd607c413e8fee9fe3094c0334fef8ba20932738c18703a239a473c8f4f034201441878fb701621c1c3c887210e0a1e3c37681ef016a0bf4129827d00ce000c017803302ce2f247388b549fdb014405887090f1a1d8438387910e861c143c786ed006a0e341ee80670b56094c12681e31f220a627c2c051003600b47c24feb974e2e245b580eb030a059a7f4c1d11cd2061c7f3c2911e222f1a7f2c5fd08353f8e3658c7e9fc33f447edc18703a239a45d981a100a2071c5cc8f6106c6090a7e9c1bd1fa31b2c6114fb785ba3eda7e5c7090f1a1d84382878f0dda0e2c0148051006a019c1ee8ea984a63aa27c2c06704a609327a7c30f1dd311842298c8a861f0f5c05e8061061e11642298c7306eb10a41cd8400861f02f431886370c6a16ac0e881871cd239e40d08051061e0dd46138c8705ba02c474c870908f21e342158761084a0f741c88c7c86eb0c3c05e86350b56061c0e88e6900a23d3c774837507c20f74261838b072210a45d081b917a90dd673c81a10ec21d8c3c687890e121c6405882dd179a2ecc0dc8b9901d6130c1ba81309dd3014405e81a103a239a40c38e790c6a16ac1878e990c6218dc7c281bd18463ba46414f859e9e014405e81a103a239a40c38e790c6a16ac1878e990c6218dc5e68bd71dd30b7423e80b10aba1c3c7bd8ee89e9f014405e81a103a239a40c38e790c6a16ac1878e990c6218dc7a78f8508fa157477487610ec61e343c487090e3202c416e8bb31846071c2a88b991f8312dc7d2c0eb02553ba602883e107ba12dc1c885511dd13e167a7830f03de02f431a85ab030e07447348e79034201446418c1f177e071c1a582dd17461b94139824317de05fc0c18ec916d13d3e02880bd0342074473481871cf218d42d5830f1d3218c431b8509183e0b7413d86e49d331dcc3ba878d0eb21d8438783dd01620e2c1c882dd148b10a460e46dd8ac63dc2187c0bd0c6a16ac0e883d7030e39a473c81a10d6a19ac35886af0ce60c3c1488bb717662f145df81bb038a07245d6857709d22e445e1827b0ac6130c372829714890c3e05e86350b5606841878c51038a07245d48e9919210c3e05e86350b56068402886dd1e723d3c5e881b9173a03ac1874f4f834201440dd81c5172609ec07584c300d638ec0954f399f02313c0dd8bda8dbb02f431886370c6a16ac0d080511e7214f40e48e23189203ac36e83dd0eba1d8c3c787890ede1c6423e82e902551b7600380130db93ce605e86350b56014479c827b00d61bb43c7875d07ba0e447744f39817a18c431b86350b5606840288f39038a3d3c74cc0eb1d313ce605e8c490ac611f43b9878d0ec20f741c583911e713d3e05e86310c6e01445d1856304f611f40358eed0ee53a66028830e83df3e140f78e1118550c3e2618f4f025507be7c280bd0d621acc0f78e991df231020f7c1d11cd23e1460a82dd030e2ed41a58e79034202f402886af01621c1c3c88743061e30bc5418c331f8631042fe8a4f03db0a7c363852303de07b43304f7d85ba0d2c008801302da104c14f430f830e07447348e791f0a305416e81a100a202c4384878d0ec202f461e830f07ba0e2c1c88f7c861f02f42d585af061d3e761c18bce9f3303ac19181289f0b02f435886b31df23e127cbc2790dcb0144372432d88ba0cb27c2c051030e07441c38e111cd218841c08f849dd302f40288c79150610a4633838b07b90cb677484631f2d0ca619683290cc13e5e23081bd1d253e2e5418c789f0b39a473c81a11f022f445db8c53182e313c0dc8f85173a02c407587070f221c843b48e630bfa148420d839502da0e5c7c3c6c5069a1982731c1a11f0a02c4384878d0ec2398a7a6c4c31dc93b9e0e88e69182e061c73c80bd00a200cc0f3801505360e2c2fe8f389cfb39f4637845918fd388e62781c717392f7638280b0906b014403546219faa0b5c60b41d19f1606e40e88bcb0196061c5d88073106a06840288f9d181a3b9c05887050f1e1dbc05e86210c6218dc2848c0883a320d405e86210c6a16ac7c581b91f3a061c02881d117862f6c03980cb1c462f7478bc0bd0c6a19c433585d719062a0c2288c789c4707447ce8f8697bb068405887090f1a1ce43578e351d4e3e920e8c835017a188431a85ab1f1606e40c381a100a2)))) (q (q (ReplayFast.packedGroup 6 0x3d245278a830d963e8a7e9cbdf18a6389c1a582ad02da003c14c4fcb9ff2305a7e2c6cb18510cb638780b0865305740c381d11cd239e40d080bd00a20ca40dd81bd061e1ca40c28f4f01621c1c3c88743065a0da45418e431f2a3ea63658c789f2b0d2c0f6c5fd03d939ee5d385211741390e64a8521110d0da663786cb18cd0cb60c381d11cd239e405e815d065206ec39481a100a206f47a780b10e0a1e3c3b786311f8618dc6338c630a4211e47f78c5e865305740e881a1017a390c0e481c706521ca41b48e7b0e562a0c7e18f2306963da4121832c9ed32eac22e8ba084870144121472b838e07240ae818703a239a473c81a100a22f4c5cf8f6901d61caa73dce6918363f0c72a47298e520b7416f8c451f86314a394ce69182e306c7e18fb686d30ca472181c7039205740c381d11cd239e40d080bd00a202c438387910e421d0c7b48a831f863e341b48167001e03ac14f8e7b17550da672183291f1a1c243c687170e0a1e3c39481c90a7a06840b2834b06d22f427c6c7090f1a1c5c0e481d11cd2305c7ed8bcc9ed32e7c60d8c4501d63da2194c161065202bc7208f8d065b0cb45ef4f8d83a239a40ae8e55015e05840bf81ef030e39e4028818103063e3422b845d1dba2e145b28ec91dfa2fac156803303ce0a643a2878d0de201927c6ce53110d1b8e3c686e29cab3bd422e8c289c8305fc0ae81ef030e07447348e79017a014431a8fc317a6306c0c18f4916c61d14764878d1f2a3902194ce43038e07240e88e691caa0ca47c0cfb71fd50ca672181c9038e39540b0817f02ba07bc0c381d11cd239e40d080b500a202c438287070e121e3c3c8878d0dda1c843a187690e2e3e2c7a48a8306522f7c7c08bd51efa17f420b829d085601fc156809b16a50ca60af816102fe071c0e4815d03de061c0e88e691cf20684028818103063e347fd8f61090e3ea47e285fb0bfa0ca46234fc5830e07447348e7900a20a7c00280649f53314c4438f310bfe0ca27c6cb73169e3b247fe4f4982fe2f4c0c0818317062d8c7648efd1e922fa27c5c18703a239a473c81a100a202c4384878d0e2e2e647d38f609cab05fc0ae81ef030e07447348e79034202f431a8fc317a62e7c60d8c4503060b745b18ec91f2a39bc5f44e43830e39547d44b7983a205747a780bd00a23f0c5bc8c6b0ee609ec7214e5583a205747a78e69030a061c73c81a100a20714187834b05ba02c472a87070f221c843a181670006003c14c82ad030e07447348e790342014405887050f1e1bb40f780b51fe20bf27a7c0bd1e863e7c6338fc51f153d0e7e18c6708aa318a72ac17f03a239a40ae8185038a0c3c16e834b030e39e40d0805101621c14383878f0f221dbc3a18b791caa319c64a8bdb150606040c18c7917122dac2fe8efd055a0a7272ac30f0a42221c1c18bd315063e325bcc15d03a202f43188fc30c6e319c5e9850918c50c3e6228c4f1506148462341859dea1484611415d830e07447348e79034201441878f4f02ba2f1c5d98e5505be02c20aec185061e074473486af1fc205745bc8a4f1f96072460b8c531e863a562fe8c4696f33f840ae8e95030a06840288b791f9607247c0824317393f2e7f08fd296f33f8474a815f16f207247e54fe19d2a061418783d703a239a43358673039a06ec0de8f39182e314c7a18b9d09d2130c62385fd0a422b1a0aec15d1d2a06147a7830f030e07447348e79034201447f08ff701623fb47d44ff7830e07447348e790342014438287070f1e1e44376872102d23fd600180649fc3057474a81851e9e0c3c0c381d11cd239e40d0805102ca3f840588fcb1fdb07247f5cc1705be314a7f0c18503421c14384878f0f1a1ca438b8fd30a7a07247c083699c460da47fd4fd39d2a3f2e0c38fa98d5e0de40e54e95830a3d3c187818703a239a473c81a100a204940e28e23182e314c16f80b10e0e1e443b48f431d2a311a7a1c18703a239a473c8f4f034201440c2830f18a6305c16f80b1017a02e4731c4291f960e6c621415d830a0c3c1eb818703a239a473c80510cd619cc0b0815d1e8607340dc81bb037a3ce45ce84e9182e314c26182df158e17f47314f439c222de2773c4c302552de60bf81851e9e0c3c0f7818703a239a473c81a100a2305c6298bd105be06040c180b117022d7c3838ec91dfa1e445f382ad0dc21d0c77341859e9e0c3c0f7818703a239a473c81a1017201447db80b10e0e1e4439087431caa2de40dc81bd16c206147a181671ff2003c07480eb05322dcc1568fe11e262e541598b4e9e87074473481871efe0d2c7e94b619cf22d840b680eb1e852d867bf834b1fa106160bf818703a239a473c8f4f034201441878fb7016239545bc81bd03721c243c687610e0e1e443a1872103de05847fc8b61030a3fb47f58ff5055a0a647d481e717293fd605e80b50d6a1acc04a809b003a012421484429fdb3b247f5cfeb0d962dc20c2c079030a3fac3658b8e96c302e405a81a103a2061c7348e7903de3d3c1878fb700a202c472a8b79037206f47fc8fed0e121e343b087070f221d0c05e86b50d663f847ff8ff51ffa3fdc7d482ad1dfa2d847f9cff308913ea60c381d11cd239e414c829d03ce2fec5fa85fd1f513ffe05c81d103de0c3c7348fe1016a1ac43598079059e19241804ff99fa230a27f0c27d1c3d) (ReplayFast.packedGroup 6 0x5961908c068137026c0b28a8308d210942148c6708560e2c7df8c829fd33bb43a24fbf88a6033c31886350c6e16ac23c8dc71f553e5e2da8c909f1b033422c8f9682cb026c641815d0d5e05947c68c231fd206b47df4fe9813631e40ae86af1f9e3efa7f0c2671c693a9622880511d493f3e31a85ab08a2033c039805105ba02c438387090f221e3439087430ec21ce47be8fab18ce3f0c6068fcf19213eae02883dc9f1b18c40ae86b10d661abc15382ab004202fc17c865282cb026c63c8c8302ba1abc7df809b08da319c1c880b708a2033c0b2807300a206b40c08c2305ba02c438287070e121e3c3c8878d0ede1d0c3b083dd0b5618b431b84790856103c216842f053a31645b58ebf855a3afa0c0c0510d5e39a41558c0d03e60b840c08bf496bb03340618b5c9e0702c4382878f1c8b1dbc23c41d184be38d204dc15d0d6a1ac43598f030c62026c21281d10851026e04d8e449e07026c29084691f193aa61bd8c168137057435a86b10d66026c2348425085218c40e8c02307363eac05f409b83a20b747818521035e059403980511cf631cc07580cf08aa02c438287070e121e3c3c8878d0dda1dbc39087430ec21ce40b3809b0c6218d431b85ab1f9a317c7e18c07065607ac123409b98e6115406780bb016e11b462f8ea901360a620e8c521035e01cc52281d108d2008c2144fdb870a2f52781c05b02ca057435a86b10d66074416e8f0308d2109421480bf0c620e6c7d5cfab08993c0e29081af00e6014463980cf08aa02c438287090f1e1e343b787610e723c0c31886350c6e16ac7e68c5f1f86301c63e8fcf84ce3a9a7e6c455019e014423e853f07c13c0e039852118e6033c0d7805108aa02c4384878d0ec21c1c3c887430e421c143c7876f0dda016c05b846d18be3aa414c809b1fea059a754c05103c6004c00281eb07ba019c7548c06813705fc35a86b3055a3c0c04a809b0092110a781cc7308aa2d9403f854108ed074629081af00e629147b481d11de929166398455030d05960b18165148a05743578f031f7f0dec6274a458d66291423484250d6a10a41cd844d00463efa522ca451c8b14847c64a458a421abc1a58e450042008c05d82ab14893c0e03986af0696308c7348f690556303463c81e303e60b845fa82590066320c02880cf08a238d405885ab0e0e18d43c8846d0dc23c0c6334fbf82ba1ac431880bf1f57036c3294f8d82ba3e2e3578e5586fe311a722c52102c601cc357834b1c8a061473482ab03c607cc72a8f698d5e3d3e15580291d2b11a42144e5580a2317c6398c0717d611b4067845505c2096431a85ab1c6939161a5816303a3074422f852100e6057435a86b3030e11a4212842907361134121c0d9017d061e02886af183a31cc73480cf030d074622f852100e6057435a86b30d5e07442348425085210ac014838b073611341218e451c9f0aac60f4e4580e6033c72742438d5e0b5c05f82ab01b630520e8c0510d5e2f5460e80cb1cd2061e1558c0703e60b845f58181816209640198e4482bb061c0ae80cf177e057406781d1017a1abc0c081bb037a090c76e8e551f663d3c74a8c4f18f232541a58fb49d2b3d3c72a815d019e090c76e818103761abc7b48a4f1f161b2c74a4f8b817a07440ae80cf04863ecc6454f69830206ec0ae80cf1e9e0d2c6244f4f817a07440ae80cf04863ecc0c081bd037639a47e54e5582ba033c05e82431dba06040de81bb03a20c3c7d98e431f52090c0c081bd017a07440ae80cf1f66390c734818503760c3c720c5fd1e612de664a84c317551cae64586cb19050ca67d48c7e848719cc0c081bd0cd606e41eb84e90376057406781d11cd23f3c60f82430d5e3124641834b0986290a121c18102ba02f40de83d7019e030c0308c8316d214846398425087e10020c0cfcd02bb07440c380bd02ba06045dd8a831f863fa20c0c15d030e07447348e79034202f40288329030206e40dd81bd0e523d3c05887070f221c843a187690e563f0c3958a831f96090c7c580eb02da0d2c1a68c4f188e3efc7f242439756090c629472b973e306c622824381d607be1a5816c83030ca40ae818703a239a473c81a1017a014435781810392071c3948b7903de1cac5418e411caa1c843c8870701623da4791834b149e090c3118bde9cab05a40b580eb06962e72720c0bd03a205740e48729030e39a473c81a100a239547c680b083df2de40c081c703920ca40ae818703a239a473c81a100a21abc72081ef1fb62a0c7b48f2301d60d2c527816d0c461c8c3c687171f563d827edcc6f1cfa3d2622b8edc83df39045bc80bd03a205740c081c90e52071c19481ef030e39a473c81a1016a014405887050e0e1e3c3c886ed0e421d0c3b48fd31e922a0c7c580eb02da0d2c62384191fc93e2e5ce8ba11efa3f927a4cc4506963d22720cb79017a07440ae818103921ca40e38e691caa3e2a5bcc0bd03a205740c081c90e5239a47e18c1b0e5631141a58e40830307440c080bd02ba3844394418196f207440f7815d1e9e0ca40c38e691cf2068402880b11c2206027d1c0510833001c03241818e0e1e443b487430e4239e40d0818102d605a40088fcb069631146298a831fca311a0c0c1a1016a05fc7e58fd31f4631145e88a830302060c6238b8116be17f402284190856025a7d1c6af0696)) (q (ReplayFast.packedGroup 6 0x3e162ae847c9e93017474682dd00e606b402880b10e121e343b087070f221d0c39087050f1e1dbc376834b013605747be8f491d4a3ac41ed85ab0856103c21784b71f0a0a742ad82ad016e11bc04c8b709e130f5c04d86710cd640ec63f846f1e1140ee74682dd00e606b402880b10e121e343b087070f221d0c39087050f1e1dbc1a5809b1efa3d240ae80511d620f6c20784b7053e156c0f5846f18253d260ae805120763ba62378c8a9d6301441ed82e908ed3a3604d8e8d08123ac48208f691dd23d24443504188123bd42298c1e9d63119c21480290d5e0aac758503980a20f6a758c15d08ce155c2ae84290716109421584091dea400c3ae878f0ede11dc60f4e8d9d1a3ac422b845d18e53ac674682e5035a026c039815d00a202c4384878d0ec21c5c7588e69183a3efc60d8ec508d63f045cc500382ba014481d4fbf9cd2307c8018ea49d633a341728073035a014405887090f1a1c5c04d815d206a057c81c903f1f7e317c762846b1d622e827dfc09b035a0b94039805101621c243c68717207e148c7df503f82ba01446028ec508d62e5c7e0cfc10ab540f625b812a9f7f0b940288fbf016104be0288f83025e2e6a7dfc15d0d6a1ac435986af054e0aac156802103c607cc1688fbf08d6156c2ab80bf099603642bd4fbf8e121e3439c87050f1e1cc41728051185e2fa412f80330412090411f83051f7d40e61728073035a014405887090f1a1ce4382878f0dda0f5c2058c071daa30cc12f8241000a018a205c07300a202c4205903917fd40ee2ad84b707b540e6382878f0dda014435782ab03e62f84019826b00cd102e02880b10e121e343b086af0b7a3a941558c3703c607420afc07300a202c404d815d0d5e3dac7bc82a705560ab401081e302be3ffc2058c5e9fff1ad4358846b0ab63ffc2ab4b5581c215ea205c7070f221b84382878f0df201cc0288be916c600cc205415f80e6014405887070f221b84382878f0df22d540199037180e2d5c1c8815ea06f01442de82591c692d5638387910dc21c143c786f900e601445f58b55072200bc0afc15f010140d61728073035a014405887090f1a1d840ae8c1d17fa40c460d8ec508d63ac45cc50318b7a3a9460f4e8d81363a3463f9031206710447985031985239a46098361111206b4039805101621c143c786ed204631045fdc25f17f53ac62ad80eb065612dc7724bfb80a21abc033802f00662dc47588bfaa0471c143c786ed185239a46098c570dfd3a360d6807302ba11bc2ab855d204639a47e18631183640ac31b8e8d0eba1e3c3b7847d183d40be12f902d865638f2815d02718be40a62288c62a04f11642298c72a04b0b5c1708bfea04705748118f0e9d1b0574237855b096e01447468186a04711bc810c55b0aae1ad4338866b0d6218d42eb901d80be3ffe265857b10f7038405f45b781d60c9e1958ee48137026c43d83271ffe16dc80dd01b00e606b41a5901ca03f1ac435986af0c7a193c30f8a60a03b2a0c64a8c6708c20b7c02880b10e0a1e3c384878d0ec21c1c3c887430ede320c80e8fab0b5e324280ec2df0716004c213829f0856186423c4fff813621ec64a83271506319c230807318463ffc8028c4f035a0602193c87b064e406e0678c82a03316bc52d5017981a3254338866b0d5e319c7cac5db0b7716f452d432790f631e419385b7a00a313a193c09b10f6325422e807300a206b417280b10e0e1e443a183271cd23e546114327813621ec64a845d00e606b402882e501621c1c3c88743181a0c9c61185fd069607ac14f432790f6303404d8c9508ba01cc0d6805105ca02c429190171872097c193863b19210c9e17280b10e121e3439c86af1c560ab415481e31c6a08fc2dd85b7064d405e38387910dc21c143c786f910f601cc02886af1ef20a9c1558b6b055a078c017840b9ffa0204205815f82be005280ac0512002185c80a500180a2400280ac47d08f214fc21583db0716109a809c5af190d40067d583e1071614fc8008426a0230e04620500f816e0c0a75cc6cb191521ee75c887b2017032c0678fe3989237267248bd690f7026c7cf8073035e21ec75c8c5305be014405887090f1a1d84382878f0ede3f8c8058a8302ba1abc6e49006a01b0574357837b1801402e0ae86af20130dfc624500786f6311275cc09b1fc621ec0d780730d963ae27fbc39b01b6113275cceb9019e322a75cc2dd1f3e014405887050e121e3c3c6876f0ec22a0c6378f9f1916372602885490a820f6c23b838b0856109a43dc15d0d5e372443d8ea99cd23aa243dd007013637246298fe302ba1abc7ff887b06f6222243dc6af055600a4213842b03e60a9c156866b150619c42ed8f9f035e01cc02886b10d6602c4382878f0df21dbc7fe8ff71ef2024c327854110f63ae423d8c090b7a318a43dc6190c363aec0b0887a98a7384462950079b92305c802c15d1c613c7e0288c131882317412f8f1e9b93026c7ff8dc91cd23f12801c5af184d3ffe06680c3019e307c61b8f7916d1372604d836111123f8c7cf81af00e6014405887050f1e1be43658dc89ffb00bc0424ff796ae2d8c5aa8ff18b7a09643724dc980e605743578c29054e0aac156802903e6109c5fd842b1b9200cc0428b709fc7026c290815d0d5e3f8c72a4fed870230ca7f5c5af18f93efe2dd85b70cc1) (q (ReplayFast.packedGroup 6 0x3eac25b81690c47188c2da8c0d09862e5a311cc9109862ea220fc0bb02d304e40d680730d5e009407280f1055605b40b4834b1805057e0d6809b00e600441c8816d0696061a04dc623201640143118c4902ba1abc1bf862302be107c754900718a6115c394809aa00f05743578fc3200d40c627f84e49d5305743118ea918a6115c7189030a07f1dbc23e50319112026e20f809b02ba057c2ad84b70c4601cc028901f988a3b145ce80eb035640360588e8502553aa60af809b0d621acc77c8b5582ba408220fc623083e3aa2387c38b072210a4639441f96aa026c0ae815f0aae15742ad84b70c4601cc0288453083e39a48018c531c22305c61582df0c7a11f43b987750f1a1d643b0870f07c202c40b1901ea0131abc0d1837f17a13e5627f857a96ab057c04d815d0ab6155c7ca86b50d6240e427f8b54a007114c31886350c6e3f8e2d5900c9f2b0f5c0af8623013601cc0288f0b18a6118420f90031f2a1d843c687090162068c7f14e499c9231227cac46107ae05742ad84b700a23e541c5839108523b541f0500385c630227cac4612005107e31183d702be3c2c6298461013605742ab855d0ab612dc03980512012107c7ca85bd207e300416f8e490162068c5e54f9580a2057c04d815d0ab612dc2ab855d0c460f5c7858c532012107c230866b0ce2176c0398f95206140fe1eb86af1daa16f42148bfd00520aaa818c4611d7640361f08dc708f9107e23083d70e0a1c243c7878d0ede1d8423b83db07c210ac1c5841f1da9402631183d702be3c2c62984610cd619c42ed809b02ba155c2ae855b096e01cc028839107b61d743b0878f0f1a1dbc384847d1f163e560b180b105c640327c5c6370c3639da47fc8fb0c3e23fa0afc15d0d5e188c04d846b02be401a754ce111891057e0ae86af0c46057c8044e558e121e343b087050f1e1dbc02883911d4a0f6c2de84b717fe154431e8f8482bf188c04d846702ba1abc72a8ea90c46026c2378c5302be11ac35886b30d5e17f47c58a5b0c3619245304f8b8ce219ac2e84ea98136119c311815d0d5e395422780730c46026c2378c5302be0b7c028816301621c243c687610e0a1e3c3b783911d4a0f6c25b85510aba186c23e415f8c46057c7348e11182d057e04d846f0d621acc0af864f0c46314c233846b089e0564338866b0d5e176c51d82a7055a102c0b18e770b7a407c5ff4e778d5e3aec52e440b9cee01cc028840b1866301c12f863d1c5539de16c82e317fd28ee0288061182a2ff412f85bd1ced057e311815d0d5e3aa4311809b08de314c233846b089e01cc0ae80510ce219ac2ed8f951f1628e40af8f79182e2ff472482e3206239fc375415f8c462d7c0af8e4903462d4a51cc6b50d6601e421784490d5e28ec30f8a389f2b188c04d844f00e605740b181611f2a3b740af8f791c62305a0afc623013611bc6298467089e2d640af8b569f2b188c04d846f18a6119c2278c1d180e057e171815e9dbb00bc1c8842f01061bf437d878d0f221d843b88eb08c47026c0ae86230182033406180cf186e404c1a58f95206640e476e903ea0930cac823c5fd13b140fe819853d0d5e318c6398ecb1812017c1958f0913b217f4645503388d6318a7cac09b0c46032c06180cf16d2033461b9013069603040ae806107ae3e542ab9039206610945eb843f0ade0ffa81cc05d017d3e5604d84671f2940ce1eb8f0b1b9f31cc64585fd1b9d404e5b48f79183d3f066148f7916e13e5631180cf01860334052809b00a23ba46398c3716d20e447bc8c1f03da1e443af901307b907b63a181ec9b9f0f5c338866b0d5e3e5460446238136057431184091506119c2ab8dcf1f823a3463190278d621acc22b8ef9110d3f066e7809b02ba188c23385570d621acc230845319163be4746c4290736008c21286b3017e036c6e64dcf8c46026c233842902ba155c212842b0716156c25b8e8d05ba01cc0d6805101621c143c7876f0e121e343b090390aba11dc76e46239d1a0d2c0d6809b00e605740288dcf089e156c25b90271f82317c02f8ec5174203ac09587190f121d1c3118fc318fe115c63946239742113c16e815d180e07ac195829f1c7a188c12f8c7f1e1230ca7e0d0331b9d3c26338866b0c6a3ffc2eb4dcf9d1a0b740d6809b00e6057402880b10e0e1c243c8878d0e861c5c7848dcf03da317c762846b1f822e826e7cf091d1a0b7403981ad00a202c4384878d0e2e1c143c7876f013605747f5855b096e4104822903f1b9e16dc62f8ec5174141160ae85570aba410a820c15d1fd6156c25b80511f4a4102821cfb31fc318c431b847c9b9f026c0ae8feb0aae15742ad84b71d1a0b7403981ad00a202c4384878d0e2e1c1c3c887430e0a1e3c3b7834b0a7a40fc0f5829f081e16dc8208fe1208618ac31b8dcf1d973b2c5d1504380a216ac71a825f04ce30f2820cc6f1d8a2eaa2dbc1ad00e616da7f0cfeb00a202c4382878f0ede05748208fe118de017c7ff4fe180a218d42d58fe1190d41060ae8feb0aae40ee2ae84769fd711ac2378c6e9e133a3416e8073035a014405887070f221d0c78481ed00e606b402880b10e121e343b087050f1e1bb47d18feb1f5507b61a582dd00e607b27a4c6c70cc13c2674682dd00e606b402880b10e0a1e3c3b7809b02ba3c247a48c7f08de18c42ab863718e6) (ReplayFast.packedGroup 6 0x7342b18577052d407e73480510b563a94613875d04f61e3c80ec6ed00d5402e234846f02d239a404d807300a21c14383815f0f1e1e442d586ed0ede1c84316863708fa402c6278c2319220d2c13d816d0006019a805c4690e121e343b080511f92311c1c88ff58a860f6a7e4c54318053d965e882dd179938c662782dd18450a5e3578a4915ca0a5c1b88c1682bf1c243c687610e0e1e443908ea51f56057c623416982ba38c40b44e839d0602c2758c2db1c5d05a60b48b7b8e0631225b0cfc9149d201e6298c010ce219ac1eb85bd0bb6201c05f4b5598a60e442de8eb48e07026c73540ef82da17fc36480ed81de03b433041818b6a321a0b4c1690302113c229845708a22d544434181830230040b4809b00e6057402887030ab6155c5aa84b70aba2224629901f0ce219ac1eb83690b7a176c3ae8af10f1e186481f4703813601cc235846f08ce31146298c470b7a0e447528be90ebe10563c88768830305a40ae8181089e114c22b84512042221a0c0c16902ba1ad435881810ab6155c8108889203a05742ad84b7204201cc0d6805101621c243c6876106d21c1c3c887690e861c84382878f0ede1bb42ab855d180a31bc23b842b082a109462f4415813601cc5b0842f1fca2d8c7bc8c1a86d301443814181835a05a404d807300a211ac2378467111202c438287070e121e3c3c8878d0ede1da43b08181180a301c609839120163ac20c0c073035a014405887070f221da43a187210e0a1e3c376846f08d6119c04d818118be2dec5b08414830301cc0d6805101621c1c3c887210e0a1e3c376809b030208ee1a58ff502d9060603981ad00a202c4384878d0ec2408c81a85bd1ed61b94752825917d505a604d807300a205a40c08c5506d2313c6008c45035e017c5418c471eca222462980b10e0a1c1c3c787910dda1da411d8be89ecb05743188635072e16ac60b82db209d315622a84511d250da60c0816920a222241b4904b00e606b402880b10e0e1e4439087050f1e1bb40d6809b00e601447b2904d069605b40018c54a09b2a0c38387910ed2026c03990230d964132828c1ad013601cc0ae80510d5e3c2c318863500be18dc2d5839720a230345fe82dd069602c438283ed0f1e290c3b7854308f941460d6807305c2413e1318f8780a202c4382878f0dda019c0028e34872f1abc153839585f202fa0c0c169013601cc028844f0302313c62281af150611b4623888918a602c438287070f1e1e4437c87210ed22fa40038011072a0e5c0b6904f1f0e305a827c6af1ef20a9c5af82ad085e02125f4cfe5082a305c2178f7916bd08ee02880070476019a0c0c44f02d2026c0398051035a2fa444480b106d20604825504d98f2308c20a8f79085e2daa62ec7070f221d0c39081ad00e6221c8118f7d18b9412e60690378d96304a0c0ca830e0e1e443b48f6518ba1b2c0d6844f013601cc0c04c5d8e0e1e443b48721035a113c05b809b00e6221c8118415069610ac216842f02d631745b8817f1f47012404b4181830231e47f28c229ecb1c143c786ed00a2001c62ac26300cd2fa60d6844f00e61abc234846d18be301417080b10e0a1c1c3c787910df21c843a1876916f610540038f7d18363de41538b63055a02125bdc2e1016e01cc215842d085e31545b18f790092306c7b2809896c306b40398051000e3df40338c1b04b23dac5f44169813601cc02886710cd60f5c22981691e1622242ed8b61189e300462981af0b7a02c457887050e1218643c7878d0ede1d8423e85430e052d861eb81691e162224229807302ba01440d680b116c203845bd8429004602fa5bdc7090f1a1d8438387910ed20f5c229809b00e62dec7d58fa31daa16f420a900b9fca10bc803cbfd1ef22d5a7d1c7090f1a1d842298b7b1f563aa66098ea18b6a32625bdc39106512d8622983d71e161c243c687610e0e1e443b487050f1e1dbc3768a7316c21094214842b071611e430d8faa96c3114c1eb809b00e63e8c7d58ed50b7a106c6068bcb0c2e1422539c6b10d6a15dc04d86af192a2f7c81185631d411c0e1eb83db07c20e2c1c884291daa31fa0b4c45307ae026c03980510ce219ac0b48c4f180206bc3818c531112176c2de80b115e21c1438486190f1e1e343b7876108fa150c1f0470388a6026c039805108d2311c1c887031d4a1d9e2da8c508e071d7c3b087910f1a1da43848415016210bc16d818796be3de460b416988a601cc02881ad030e222405887050e0e1c243c787910f1a1bb439087610e0612dc3b381690276019400380311f562e3c2de8b7a82d302ec04d815d02d11d9e03981ad00a202c438387910e42026c0ac86af16c22de40c08f6b0556130c5ca81e3206e2e5a381c7090f1a1d84382878f0dda114c311c05108320f6a0c3c1ad08a601cc0288a73030e188c05882e1181a130c25c8b970282302a311c18714e611a422983d700c21c1c38487910f1a1c843b0815f1f56188c0a08404830f11a40d6845300e601443578c0301620b74170818717fa0e447bc82a707b62d5c1568767085e1c0c7fe4c0380a21c1c38487910f1a1c843b0815f07b529ce23481ad08a6026c03980510d6a1ac43598577180602c416e82e1030e30345fe8bcb1ef2158c2248b57085e29ca601c4690176114c04d815d00a21c1c38487910f1a1c843b0815f07b6))))) (q (q (q (ReplayFast.packedGroup 6 0xdec0af440b9872130c5cd415f88d203b403980510d621acc2058fd502bd102e23481691cd203b403980510d621acc60b8c1505ae057a0b4c3d701da026c338866b0d621acc0b4864f0bb6102c0d68c53147618f48028c2a94772bdc30f8af28817384407681691476102c147807300a202c41eb866b0ce2176c35886b30c9e026c5228bfb17ca30346008c1308ce0d2c72a8ed51ced2fee1eb866b0ce2176c3578bff1ede31042de8a4c948b0a3c0768a3b148a2f9481b8c0097cb01cc02880b10e0e1e4439087050f1e1bb404d815904be3e1c03385bd0006314c7bf816c948b30ac3658c4094773844444440b8d6603b4357815902d228ec15382ab03e60b44156802900e6014405887050f1e1bb43b78a4517ca102c5fd8c1297cb109c215843f08f218f478f4a3b87ae19ac33885db0d621acc3278a3b185129165ff8be51fe231020b4c15d0d5e11bc0b4872986f61c9a0b4c6af02ba0dec23780ed00e605a46068c39189e0b8412f8f971f0d05a623480ed00e60144357872902d20aac0f98a45180230ac5f382d504be00cc7364a4581da01cc02886b10d6640940afc0b102be16ac43dc6530c591ca623480b701da01cc0288fd501621c140af878f0b561dbc316863708fa11e47e4842b1802311c615842f085a097c7158b5f1d7e310a0b4c469016e03b404d807302ba014460a8c1717fa0b5c12f80b11f0e1c143838c030b561e3c3c884b7098618b4376874d0e422e6431b806705e6107c0178031055a2d6473a8b7c81db05740b4805d1cd203b4227815b0e523ecc7cf887b18a61174387487b9f3e026c0ae8a431ffe318a394c15b089e116422f870f990631cc746855682b7113c229845708a2315444385571f863a3462f40ed82ba056c07681ad1c924022076c15d0d5e0dec076815b02d239a404d807300a207bc7d9872901621c243c6871718923ae471841efa06607bc3878c490d96290a387cc8b03df11b463140eda00a056c0b48e6900e60144076870f1f0202c462481ef00e605a4734815b01da3ae4387c0510c6a307c2d58c490e1e0b7475a40ed82b605a4734807300a203b43b58f810162312438387910ed2056c3b581691cd2026c0398a4518ba119c77486f118e51dae2378c8281db056c0b48e69013601440768c4902b63ae21bac5f90cc103b603986af08d231cc62480ed183d056e0b4805d02ba056c1ba81ad10f6402220cc55b2062155a1bad00502b605a402e807302ba01441ba872901621c14384878f0f1a1dbc38b84190ed638c46278fff188938c6734805d013605743578a430ab6155c8208e8d14e60d2c52785fd1ffe317a539c4b700a2306c26c8fa51731290e3578c6718463254541834b1f6a31e23b5cfc3208a319a20cc07300a2056c0b483750e5202c438387910ed21c143c7876f1cd2026c357841914e6305c6298c4515061dac623441982b605a402e815d1f86410c2b1887b17a50dd60ad81691cd2026c039815d00a2290c1ba8f8101621c1c3c8876903de305c6298c4f0de2155c7468c4683df1c243c687610e0e1e443b4872102d239a404d807302ba014462e855b0aae12dc74683db083200440f74c5d813601cc64a8c2320361bc463c437587ae05a47348be906ea313a5f4c15d00a2156c2ab84b70aba400a1bac06118463f3c1ba8c789487056c0b48e6900ba026c039805114863e0405887070f221da45398c1718a61bc47318c4694e7056c0b4805d02ba21ec29e86cb14e5290e0ad81691cd2017404d807302ba0144318863714862d8443d8bd096c314f414b86dc948705a40ad86350b5618c431b8e6900ba057443d83d700e601440308a431eca02c41ba815e94873a64284415b82ba1abc1bd815a8de30e447f243718d5e29242a18a4282b7056c1b881ad0e4e11ac622437182b605a473483711f02026c03980510d5e02c438387910ed21bc460b8c4518a62a0c2358c47189e1dae2fe8b6117d11bc60b48e6906e23e0403980510162056c04d86b10d661abc62e86cb04760d2c52786190c92294211dcc2308d6306a0adc37102d239a404d807302ba0144357823b035a40243938c1718a6119c62383910bfa2fa4527876b02b61e3476e886f0de22d7c0cb8b81184f00c4032423b82d239a41b88f81013601cc02880b104761c1c3c88769184e313c6298467188e0e445f44c2782d239a41b88f8100e6014405887070f221d0c39087050f1e1bb411d80b7013629141a5816d0006003c033829904a63e42522ce691846119c20cc7090f1a1d8473490231f7e307211dc37100e608ec62984190b5e314220cc05101621c243c687610e0a1e3c37684191f5508ee039805101621c1c3c887210e0a1e3c376809b04761b2c811437182d239a404d807300a21abc237846908da1c9c1b88c451836319c62f80ed86960b7452780b10bfe1b2438387910e4203b40b64727835a06bc627437188de05a4734807300a2402c0588e3100e6014480580b108d211bc0b48e6901360a5c7b2837105ba311c1c88c5104f61c9c3c7875d07b6130c25c8b9d0282312a393c05120390dc60b48e6900e6014480580b1013611bc14b8f6508d2305c5228391203e18b431b8c2704f60dc42af8c21106a1bb43c7875d07b6130c0a08b9886e301cc028847d0ee61dd43c687590de21c9c033800306e205b214bc6b50d62) (ReplayFast.packedGroup 6 0x1c14384878f0f1a1dbc3b0900080cb01ac0ae86b50d5e1f840ad8bb71c8e05f400f80f30bf601ac79d8bb71e3a0144227846908de11b46238c4f188a0e44032415b82b639aa5f2c2e117f906062da8bc482b71f84035815d0d6a1abc0ad8bb71c8e05f400f80f30bf601ac79d8bb71e3a0a44028844f08d211bc2368c47189e2f94622415b8fc201ac0ae86b50d5e06040ad8bbf17d3391c0be801f01e617ee60180be82b71f840c0806b02ba1ad435785fb02b63f0c5dd8e4702fa40e40798c0282b71f840c08f0b1506017c2fd86310c6a16ac0ad82dd00ea01ac0ae80511e121c3c62a80b10e0a1e3c3b78be9209e301a5f4c6370fc201ac148840f08f117ee3f081810c6218dc31a85ab02b60b7403a806b00a2114c5f4870f016217ec38287090f1e1e343b787611f9a11e47f78c788fc301ac0ae80cb0186033c5eb8b691cb62efa0c0c06b08de1c3c2368469089e02ec0ad82dd00ea057402886af01621c14384878f0f1a1bb438b81811c622fac5df876b1c6605f43f08ba29c6301ac0ae80510d5e2eec0be802501e62e0c0188e1180c63726129824a97d701ac0ae80510d5e17ec5de8c791c6605f45d087e181ca3b9a0c0c15b00ea0b74035846f0e1e113c02880b10e0e1e44370846d08d21f843788c09030231ca3f0c07500d60a440ae80510d5e2eec6028c5f02fa07ac20980e501e600540188b828de301ac237870f08d2113c0ae86af0bf62ef463c8c071c6605f45d080e506563d320adc06b02ba1ad435786f10fc239a460f8bb302b6391c0be80f317d640e4601c0db01c2067a5f5c06b176638cc5cc86af02ba05f40798b7d00620a44028846908de11b43b48c23148a2f962098065898601945bdc3db14e739443764a5180d605743578bb70e52305a3f0c6f100d605743f08f0b0c6a18c402f83d70b560e5c77a8c1f17fa01dc22882e11ffe1c3c82747e18de201ac234846f08da1f8452287690e1e0b840c0c077089e01ac02880b10e121e343b085fb177e1dac0c08e331d462e8a522c06b02ba1abc5dd872918351f86035815d0d5e2ec43948bfc8ed301ac0ae86af177a3074394ce9f02f917ee0358291081e17ea387c1b1036a2e9c7198bc28bf701dc028809b016216ac382862d0f1e18dc7224169983a3dac5f5409b80a201dc3758ea480d7026c03580cf0196372204dc15d013601ac06680c3019e05a42fd47039802314c338866b0bb631142de8af08de3030c06790128bf71abc61b8c491916404c1a586cb149e320c2fe8c7308ce1c3a1b4ce570ebd05a603580cf01860334060809b02ba1abc61b8c4920260d2c3f080bf08de11b43b5806b019e032c5eb809b0d6a1ac479f83710a3215c2035d00500d5057e05b809481db3bac609406b96f603b435886b300d6194c22b845308a2221c2278630825f0d2c19589d080d7384407686b10d66057c327806b013601cc0ae80510d5e04bc37881691cd23e0439481ad01621c243c6871706d218f43658a5114860d2c539855a86d3057c0b48e691f0201cc028809b00d603b435886b30c9e04bc39481ad01621c1c3c887430e421c143c786ed02b21da20b4c6f1025e03b435886b302be193c035809b02ba0da42fd81ad035605a439346f1825e03b435886b302be193c035809b0de239a47c08729035a1c0a394cc53188a305c31e8a830e511c0e039805101621c1c3c887430e421c143c786ed1cd203b435886b302be193c035809b02b21c0c2358a430d961da66148f7f17c91c0e3578c6f183618f41a58a508de304bc07686b10d66057c327806b01360da423587270bf7026c035815f01da1ac4359864f025e0da4541888900e60144357870318a63004623863d04be2bdc71585fd055a0a9c60b43698ce219ac63785db18b904be07686b10d66057c327806b013601cc0288c2b185e310452281ad05ca39a40588bff0e121e3438b83690bf605742ad84d9096e04ba1b4c0ed08d617ea0afd00502bd05a674d8b9c82bf03b40358fb1013611b47358c4480d7384407686b10d6605a4327815f01360574028806b1cd229141b481ad0e4e314c2ad85570c7a317425b855d1fc50da60b4806b1cd23e0404d80ed0d621acc3278a4502be01cc02880b10e0a1c1c3c787910ede1da41b48c53182e18f437884791fde311a1b4c16900d639a47c0807300a202c438387910e861c84382878f0ede1bb404d80ed0d621acc3278a4502be05741b4834b17c90da6614863d08fa1b2c2ae8557184501ae07686b10d6605a4327815f07ae026c03980510ce219ac44485db00d602c40d68c5318ba30aa035c3d70cd619c42ed86b10d66193c0ae87050e121e3c3c686ed0ec20da425b855b180601ac62ec63d147501ae028806b1825300e6158bfb988217ee3658c3882d303b40af8fb080d7097c035415f81da026c35886b302d239a40af8e110c9e29142fd81ad0e4e314c60b84670c7a1ca662385fd15ed17ee04d80ed02d239a40af8e110d621acc3278a451f0201cc02880b10e0a1c1c384878f0f221e3437687210e861d843948be506960d34629863d15ee17ec30f8fab07c21a341c9866097cb026c03980510d5e05b45288003001e019c1768298948b1abc7b78c41149e186452847298d621acc3278c17182a30a431e8af70d96187c6118ea508ce30720afc15d0d5e11bc394815d0d5e)) (q (ReplayFast.packedGroup 6 0x3947198fb700d60a44028807702b602c4384878d0e2e102c81e855a88173edc028807701621c143c786ed00d60a44357815d02fa03cc723817f1c9e1d6c76e85fd070a39221d9ca450d5e05740be80e51c660f5c73e806b052201441d9807701621c243c6871702b6102c2fe8b790255102e0288ee71845056e0ad8baa8767014460e8ba118f201d4261900c86e730cc60a85fd188107461eb80ed00ca01ac44483731c6607443878b5d010e393a0e8c06501da22241b986af02ba05f407280250cd638cc3b483d70ce62fa420c80ed111201941b98e330ed21abc0ae817d004a03945f483d71cfa01443fe80b10e121e3438b87e101da019444483731c661ff4357815d02fa03943b483d71cfa07441d98237055a102a3fec6730cd60f5c27486710bb601dc63f8ba118f23b5426187fc8817097c1eb866b0ce2176c0288e8d1c5616f475d83631d050ece6198f831736102c03b8ee483a30dcc71987690d5e05740be802501ca2fa41eb8e7d00a20ecc7fc8beb186601d40f58ed503a12fa635782ab1d090dce1eb866b0ce2176c73e806b0d621acc5e38bbd176216f45f4864f06e639da5f4c5bd00ee01ac5da825f019a01441908e82970740b45cf4b7f8a3e19825b9cc07205e2e825aec06b02ba19ac33981b1034e1c3c5c9855b0aae15bc272476982ba032c0668e9d16b90ece1c8845900ee4094357815d02fa0394719805101621c1438387090f1e1e443c686ed0dc21c5c39c83b30ed21f865cb8ee302551da6357815d02fa03cc0728e3300a207ac00a803116fe2dcc12f832b1c5d0ece357815d02fa03cc60a8b7d1dae2ff2076c0ed00ca3ec2076c06500d6057402886af0176113c237846d0fc21c3c076817d004a03cc1558621076630bc62f8b8300ee00c405887050f1e1bb476b80631b9230121d9c0650d5e0574076817d004a0aac31080f300d611bc38780bb076609442d587688c433f543108c148ed339546438c1f18e630dc03a8f8c8eb71f8402886f1984e2df21d9c6af02ba0194076817d004a0aac07980e51c6601ac237870f0fc2113c02890250ed201d405887050f1e1bb41d987e118122e1c76b8c3687670194812806b08de1c3c3f086af02ba03b40be8025055638cc072876900ea1bc473540ed80d63982032c06b0522057402886af00ca03b45db8f3b18a605f478e8027076601d416f85fd188e10a422784670fc2313c0d98f3487672944076c06502ba1ad435980ed076639a45f48a45084a10a47fb903887670ecc03280ed02ba2fa43ad4e9b80a22eac6148c1303620cac73a87190f121cec717826719313a4e3658e929cc71abc0ae817d01ca38cc035829100a201dc22e85fd17fa2e6419581290e321e2438580b10196030c5e68e5b16b12fae035870f0d5e05740be80e51c6601446148c951cea01d47cf87190f121c2c73180b08eb701ac0ae8bbb178e017c2fdcfff0bf50ece032888901da01ac0ae80510d5e2fac2ad84b71d3610242128429085600a4013838b073638545dc8bc717623b3c01a846107c61d743b2878f0efa1d6c39e83b3055601ac148858100a22ecc753826704b2166a74dc0ed02ba2fac2ad84b70aae0f5c03288890cd619cc74d8e3320613a6e1eb8e7d00d601445e38bb1177a29142de83911ed60f8c5d7876503ca09643be873d04812fae03280ed02ba2fa45f54e8d8d5e05740be80e51c6601ac3878bab16f2304c1958ee51cc7032c0618e4897d31ad43578be8948b01ac7f340ed81da2914727c06b052205743578ee908ce2efc639817d0bfa00947274a4580ca1cac076c0bb00ca01ac0ae86710cd61abc0768a450e1e3a347348fb71cc605f401282511d362a0c2e84e9b87d611c2746c06b01da2914387806511123a32522c0bb00d60a440ae8feb1ffe119c52285fd18bd3a36067844f02ba01443578e631c6605f401280e505563a142048a831dea30145cf807506563a02742c44f00d60a44028876900ea02c4384878d0e2e39d42fe8c07064e2e8273ac05117560c9c6094769889e01443b48bfd173201dc19580b11d0a3bba731c0cf089e01ac14880510d5e2eec5e38a831e222ef47b58f79054e01dc5d78b51055a02c4019842f1d82021272ac0cf089e014404d87691c8b2e1436fc07500623cd2076c66b00ca1b7c04380bb0d5e05740be80250ce20f5c2e88250810f1abc0ae817d004a0aac0728e3300d60a44043846701da18960d88bab1742056e2fe8b9881db3edc067844f00d60a44028815b1c6201d405887090f1a1c5c07680510b7a2eac193c32b0251056e067844f00a2026c63f8c070ed20c9c5d040879c6619ac1eb86710bb61abc0ae817d004a0aac7db80e5004e391c0bf80cf089e01ac14880510ce61c3c23884e9084e10ac312815b1f9601d405887050f1e1be43b7847908ee15742b18371052a021c72286171c932f7c72d8b709c8b150c562462580d61c3c7db8051192a308c6068ba7064f01d40f5832b0c49056e7db80cf00d60a44028815b1c6201d405887050e121e3c3c6876f0ec211dc80a853f17560c9c6094e31985216f45fe415b9f6e033c0288fc500ea056a36fc06b05222f1c36f8e691c611b7e0358bc705ca033c2278291176216f436f8e319e22300e23385fa8dbf01ac0288f6b1ef22ebc5a882590dbd2fae0358bc70bf71b2c5e1415b8162) (q (ReplayFast.packedGroup 6 0x16c03380e1017e019c01880ef027e2c92077c46f00ce00c40c080ef027e2d020c0c031027e2cda077c0670476057473c80ef0f221d7c09f852108da3aac237844f00621ad435886af16662cd41a583911fea29240a0857081df04fc3a187210a4200c45958b3303d60d2c077406780b605740188067164a2efc5d680df0301019e11d815d1cf2019c78586351d8a16ac1b88c0d18f22f6c6418c9100aa07ac22886f184ca034c71a43719d8a016c01883710c4a370a1b8c6b10d6a3b142bb805b00620dc41a58b330c4b037c05f437180b600c43578a4906e202fc26780df167a157c59d406784760574237846d00ce106436f862517b6034c3b546df98e6034c5ea46258696102c35886b50aee19ac339852106e2107e0a184de883331240698bd081df03bc14f440b80622c9c0698b3a847700c4596813f04750ece31c8a2c847730741d98c2908ba2ff402a815d1cf22f3411d840b185211745fe80550e121e343b08fcb1d8a156c60d84b7072238c41f1423b979a3074614845d17fa01540ae823b081702c40698c1e847730a422e8bfd00aa1c243c687611fae08ec1c88e3107b90ece0188b2d01be016c05f8c1d1766305c23782a99fbe308a0c0c0d300ce02fa0aec15d05ba0b6c600415d97ca305a033c46d1d5611bc2278e790162019c0c0815d0e262eda0aec44f08da3aac05887090f1a1ce4237815d04a607446008c450ece3a9a0e8ce6b02ca14841908c0c82bb113c2368eab01621c1c3c887430e421c143c7876f08de02dc18182fd0c6e0ab40ae834b18922f442848c4e8303113c2368eab01621c243c6873903a22ec45dd81eb0302091a0e8c44f08da3aac05887090f1a1ce438387910e861c8423781d104a638bc6008c071fbe30320e8c46d1d5611bc05b82fd055a05741a58c01188a31440f585b5048d057614c800f03d605b46038521181901ae796862c80cf1c2c3c4877b0e0e1e44390844f182e30745d98c1f18462f3429085630a9612dc20f406588de3c2a018c6af02ba0dec035815d00a21abc0328031176e30ac79d8e3302fa1da4012802701ca019c6238a830852109c622844f08d2119c2158a5105563e046298c4f00ea06cc1d980b080cf01ac0188f3b176e1abc0ae817d003e009403287691e3a0a4403b8067180239a460b86210bfa314c076808703663c3c627408780a2021c05840ed889e11647e18c44810f0144382878f0dda3842033c07700d600c479d8bb70d5e05740be80f31702391c0bf80650ed23c746158ed70dde1e4437d8067034a2f446248e5b16be10bc041406780ca00c4615806b1e762edc357815d02fa03cc5c087691dae1bb43c787150e0a0b5403b80e500a202c4095844f08b612dc2ad8c4e80630194035815d00a200c454180671cd2188404380ed014202b438784670ab610a42128b5d096e0e2c2158e33176a2eec5e383db177e1d746e2832681db2a0c204806b02ba1abc0768887177605f4013842908ce3a4a076c15d00a21abc0e880ed02fa1da401380e501e610a4213844f08ce10ac5fd82a9076602c403a80711732308c5ac8e5b1d210ece02887050e121e3c3c6876f0e2e0c9c5d18ee719050c9e31e84788553014461486df171d03b6035815d00a22ed45c88e79178e033423080b10e121e343b080ed08520e2c1ed84b70986156c5e141d180d601447198bb51cf22f1c066846101621c143c786ed01da10a41cd8fb9177103b60358c03178d021e2348fb080cf00c4541806500d605740288087014202b438784670ab610a45ae84b707160e6c7198bb9176a2eec5d8803504be2dec033408780ca40940188a83081201ac0438e97177630140668e3304be2e0a043c06500624094076815d0d5e07440be80270852021c233872a83a34094076840900d601445e38bb517623b3c23080cd04be3e1c374800b048103b6541806b02ba01442348f690852009c1cd8e1517722ed45dd8bb1176600d4066825f00ce1bb43c7873703023a9a018c06b052203b41548e69148a38cc31280ed055239a452286af02ba05f407980650ed23edc0e88051064e2e1460e803100ea0ecc058844f204e31ca1d9c0511c510c9e07682a91cd22914357815d02fa03cc03287691f6e014403b8327081602c2193c06b052239a402887050f1e1bb419385fd0de10c9e382878f0dda01446138b8e85530744076806500d6057444482a91c66391c19381b1034e1c3c5cf8b9308d6076c2ab432780ca03b40e8888905521da4719832716e63a5a193c0ed111201940e882a907660c9c205c45d1ca50c9e11b82ad00ee1abc0ae817d01ca391c0bf87691c66014405887050e121e3c3c686f90dda1c5c73a832708163ef40408b5700c60b0c780440b80ee014405887090f1a1ce4382878f0e9a1be4156806b0522097c17986171cd638d4122840f000a07941958085172a0b0c5a7432780a22e6c1938bfe87671abc0ae817d01ca38cc7318e9a855301ac0ae8bc7148a2ed45de8bbb176201dc22e82a903621c3c7628b908553033402880b10e0a1e3c376874d04be033403586af0766009415482ad05e618f45df43b380be01ac0288c5700c62ebc016803503e600ac1cc8bb883a303b4032806b052207447348a451c661da41b98625148a1abc0ae817d01e63edc1eb8e7d00a20ecc2058e451839102e357815d02fa) (ReplayFast.packedGroup 6 0x31fc76a8c7316ca0cac5088a2b13d203242db875b890e36ea373c6b30d6a3de422486af054e0ab4155866b0ce2176c75581e3051e1b9c3a385bb06562e8c5a7836f14711d1e7bc828f0dfe1d6c803874718111bfe37f8a108eb716f46318b630e8f10bc30f89ea8dff28ac20789e88dcf01cc5d58c8b1f821bfc63780eb0e8d0ca6032832900ca01cc0d683750a47148c2098e6a8a4719ac33885db0a46304c6028c0d182214842d78a108a4719cc33584e9069228444ff8ed116f231ba1a4c6af0a42148c64a8ed11456275c2fc83491e910dd60328e7d1d561abc03382ab004a008415382ad1ef23dac14786b50d660dd422486e701be02fc09c813d028604fc2a6819d1df60e5c1909007181630245e5856510c210bc0b243978d5e0d9c422437580ca1abc03382ab06ea00c45a4807b8d962d02032c6af00ce0aac7bc80310d6a19ac3598673089201ec237846d00ca2f0c5dd8bb7177a2c945d88bbf16a20dd42178b9109d20cac26189e080cb019c03d846d08de1acc35a8f7908921abc155828f006219ac33980651666311c6248187189e31141ba842f0a422e7427484c314d501ee35782ab00420e5c318406580e601ec03386af054e0ab41558f791ed63aac032902b0dce0dd43ad8c071742317c6398b6518f20b8419580eb0ecf130c0648ee48eb7019475580731ef21abc15581e3054e0ab47b5873b01d63f7c6418c6717ea2dac3a3c391007210bc0648085002a1b8e37186fc8e771acc35a84490d5e39ec5d18b4f0e6f10bc51b836f13c51b9e01881ef166d0dd601280210cd619cc20f813883df00c45958b3b16522c7c1708039085e0324077cf770109019e338866b0d5e019c03d8fe7035a06ac3938c471802305c6298b9d1d8a17f42ed8c450e0616f40b18a5a80f703bc5db81b10e1e01ec5c840ef835a06ac3938b9d00f73b14032406782ba39e403380ef1fce07bc1ba807b188e30046298b9d0bfa0c94373472b87ae0c3c39b46e781d607ac02a83d714260c3c235855b096e04c438c87890e76091c2d88c5080f70574357834b00f6301c5d08c7f00aa07ac075832b13b21b2c30f8c79048e11ac2ad873d096e1df438d813080f705741eb834b068e037c03d86c9864216ea1b8c41314861b2c1b844138a4239ec1958c0c80f70d2c35787cf13a22764208852102b617f420980eb182632547f581eb0ab612dc2db81310e321c5c3c4878d0dce1d1c39180150532059c016807b055a05fc04a8b7086eb07bc077866b00ce19c42ed8375188e30046228c53173a16f42fe8ede86eb19ac07786710bb607bc7f380670d5e0d2c1ba8c07174231fc76a832b13ad0dd60f780ef1fce019c1ba46c786d621121bac34b06ea19ac33885db099616ee1918b9689971abc1958b9f1756056c2dd43758cd619c42ed86af13b2275c2fe8c131d4231ba1a3c0310d5e2cac5919049169107be0778fe700ce057460b8c1d17fa2e64614832b08ba04bc7e8846b0ab612dc2db846b0ab6132c2ab8031165a1ad435886b3183e15ec0648b5903de08ee1fb844283df00fc06f81db012d04be61486710cd61abc60d85db1c62275c5088a2b0692148c363837481df019c01880ef176e2ef45928bb300b2037c0c08bb117220cac14885ff0cd61abc3398065177613a45e184c3139e27fc364834716fd03be03380ef03de017c2368635025e0fb42ad412f8c4a04ba0f7c66b0ce60194274812f03de311c6008c45189e2e742618521064a27fa0f7c6730cd6019427486af069639ac73d81ef180e317c63c832b0986273a0f7c6730cd613a435a86b30d5e39ec2908c0d18ce0cac4ec89cf081e12f44e58c8d07f6110a097c0310d5e2cac5918b331b8604ba077c031165a305c60e8bfd1732016406f832b01de060623680be81df2e64335867300ca306c2748c23098614844ff40678476019c7f380ef027e08ec0338fe703de060476283d702ba1cac623830f0e9b314c2fe8737989e2f4435a86b10aee31242b18ae48e573b141eb8fe71cf21cac749834b1d8a0f5c09286af08ba17f43f28a4f0a4207b45ed87910e0e02c40698eca8e573b141eb8e430df3325435a86b10df10606077813f01de037c35a86b10302311c62288070a421cac62741818d6a1ac40c08c7f0d961cac63c41818d6a1ac40c0872b8aae156c266857a83030d2c0c085fd0d96405a0c0c66b0ce2176c6378c950a42060237cc5770df2322a0f7c067047603bc09f81ee8e2717f437dcf8b14c10dc61908c1283df08ec033844f02ba39e40f78ec51d560dc46238c0718be1b7c63f80b10e121e3439c81651de50dc60338e79047603bc0f78ec51d5614f4227815d06e23004622841916a90dc6755844f016e0494357834b0df60dc452785fd17be034c05887070f221c843a18fd302d51bee6e78eca86e30d2c33586710bb63aac22786af06e217f40f68a5b0f221c1c05880d3179616f45e94371889e02dc6098bdf03d6034c05887070f221c843a18299055a389c0b380e9027a2e3a0f7c47107ae0dc435886b50aee113c0ae81ef189e303464a8bdb1906290c02a80d31eea07b20f7c52103de1be45e88c530ac617f457246f98d5e0d2c3658a490ac62f7a1b8c329188d0606357834b0d963aa452640ef806219c433586af16562ccc59b8b49069617f45278dc31d8a176c2dd8b3480cf)))) (q (q (ReplayFast.packedGroup 6 0x6141478f6b1ef20a9c0c38be70b46112417b842f04b623041fb8597188506160338c471892114403280bd0c6a16ac6288c010e5a015403981a102ba06140de841903a106160ae8067030a019405e86350b5631446248c01188e00c4599812f039607bc5af823b83a600fc05a86b50d6608ea0f7c4510e5a015403981a1019207461328e34830b019c6238c4908a2019405e86310c6e3144600812f07ae01cc35a86b30d5e04940dc81c71c462f4420c830f030a0a3c7b58f79054e061c5f3844903360bdc217818304b620c20c2cc0100aa06845b040678ce219ac0338185180e31fc0e88ba1065607bc2e98c7d0b6205a41d98c7283df31fc338866b0d5e0d2c4ec861f0ba6275a0e8c067030a31fc1a38064830b1abc0328329054e0ab435a81d1037a3de40cd8f6b051e19ac0c28067025e01cc0d086650ce21ac435981ef089219242e985a307f21a941b186ff06de1d1c1958c091472401a1b1c6b10d6619246458b71193210bc540432980ca07440c28067111204bc19486710cd61ac435986af0c92174c3b5834b0e261acc35a8c1317560cac37841d1830a019c09783d703a20a3c7bc83d70ce219ac2e9876883a33fe41a583710d5e27644e885fd1c85061603281c70372019c444812f07ae068435a86b3030a3de4224819b03a20e5a0c2c0730d5e1b9c1a58185192a290c5ed8c8308ba17f40f680d30f221c1c3f280b0830b148436586f880cf04bc0398065034202f431a86310b5618dc0338c0718fa01541708185174203ac195816903d63e8412341698d5e30740b482a704b60bdc7c9418598e60f5c0d081b9038e2f5436f8c7918aa1b72033c0650d6a1acc03381851ed63de42248e6b082606f40cd83970b760cac1b18746872f39ac1a48161072d104e29080bd0c6a16ac03981a117ea1cec5b584131e2e30346418c9104b6014c17080c91d0506160338065025e01cc0d080b500621ad4359815d030a06f4291876b06961f3c5cb8b2b18122f2c02980eb007e114406980b10e0e1e44390816702fe08ee11d80968f9f06f419081eb00aa02f431a85ab03421ad435986af069227644e882470886104439e877d0e1a02c41fb840a8ed706f435a86b1183e2f345fe8b9908a2034c2db84b70aa21c0e28c857a8a471ad435986af0892066c381834b06921d1c1958c091796148c5ab47478d5e2e4c5d18523169d1c0e60f8bcd17fa2d645cc842f03060cac423418580ce04bc1eb80310d6a1acc7358dc3030a104c1a586f184760d22033c065025e1ad433286710d6606e40e386f11ed63de42d1819b00ce04f41fb8e6b1df6148442d8c9117ea165c62c406780e600c45958b1f16822cec593840b16520154170845b085e019a378c065038e06e409783d700e605743738fdf181a07ac02a81c7037202f431a85ab03423c5c5ed8c830de23242373c6b10d6a15dc3578c1f179a061461186e38ac628341b78a488bf71abc5b58bdb1906148e0c1842f10ad132e35886b50aee00c43578dc316822cec593856314910d2635789d913a2103c4e5412f80e601940d080bd1d563c2c73e8889025e311c6008c53188a1cb41c885bd06922e7407584cb0bfa305c0c38f6b17ce00e400a86e10f221c1c3af80b11d46031479c44cb86922e743358c01017a3c2c6298c450b7a19c42ed8ede8693300405e8f0b18a631142de866b0ce2176c35a81250372388c5e885210e0617f460b81871ef2060c0cd886c825f19ac03280bd1e1619c42ed86af025e301c63f8ed5099602f47858c7f068f071c7d4412f80ca02f478588890cd619c42ed8e7d1d5601cc0d086b50d5e0d2429181bd0bf604bc1478f6b1ef20a9c155819b055a078c1a386e7180a2e5c5e5900717c20e4407581830072031400a86e301011b9e1958b9f17262e545a785bd018a2ea412d8e34868f0d1c7668ed1068f1abc4eb8a1102c22142097c66b0ce2176c357812f068e30145fe8c11069617f480c45fb8cd619c42ed86b50d5e304c5d58c6f065632642da89d714223dfc0b08f7903362142291c34900ca02f47858522869319ac03280bd1e1619c42ed81c71cd6148460683210691132e5d0832b06eb0d9c4eb43478656132c1a58b98825f1abc097834b208d0ca60188b2d06960d1a033c0391d8501963578067055600840328329176e2f1c2fd866b00ca19c42ed8329178e2ec45de8bb700ce3de435a86b308920c843a3432980ca1abc03382ab004200c435886b306522ccc62980df017e0dd41eb8fff07d60c3c624864918a218e451d437580ce0a3c19481871ed62f9c01c8c0100aa01947918c4700e6222435782ab03c631141c88375173a03ac0d580150dc21e4438380b1019231221bacc0100ca314c62285bd0cd619c42ed80311666019c1478187188e3de435a86b30892312409e813f085e067477d8862865301cc03286af00ce0aac01082a7055a3de47b5828f035a0ca41eb8fff0dce037c1ba80bf07d61da47498c7e8ed31ac435986490d6a112439d87690dfe104c1958a3b181218e460846ff8dfe187c76c476998260cac6458fc11c8610bc4f146e7806207bc59b437580ce1abc155802106523ffc7bc86b5027a04fc0ce8efb03a20e5a0f7c03116921174595805503dd0ca60d6807300ca22240338f790d6a19c433586b31cfa176c1ba83290a7a11243738c071742) (q (ReplayFast.packedGroup 6 0xabc4a7406581a2019479b40d180ca034411d412f83e208c2033c38100cd034601c806501a239a409780671c820e1c5ef4163826a1392068c03901d2019435881ad1cd2188473c86b31f6211bc09781630532034438387090f221e3439087430ec23df443d8e6901d2058c0d685ab052e0f746338c6317a631ac29080d50c7e2d82032c1ed00720194018829d166507b60f68031166e00e4032829c83db019401c8e691cf20a740f642c787da139214ec6b10d66192406f8281060507b60d68e691f0200c43578b49165a11742fe834b149e1f940f687910e0e102c058406580ca00e4018846f01d218c431a86370b560a745998c4717a203b46248419188a015c1c883dd0eba1e3c3b7847d08f215942168c4b07f6310a14ec03900ca11bc31a85ab0c6218dc0748e691cf206b414e8c1d18e61b7c62f82dd00ae114c05887050e121e3c3c6876f0ec211f417483e0853b06b401c806508de18d42d586310c6e03a47348e7903a20a0406f829705fa0ab418782dd06520a741638bd717a603241c88b5307ba3d1c3af8bc90f22079c3a18f5e858f0b7415680e9052e18d42d580d3018a3ecc163839103ce3d7c3a58f7b07b90a761a582dd055a0a5c0d6863701621c14383878f0f221dbc3908743053a3d7c007800503ce05b420780ef08f20b1e5f782c716d10ca6074846f00a6015c5cf81c720710c3e14b8e69179a307c60d80d300ae0e441ee875d0f1e1dbc23e84790aca10b461083fb18310a9e1538bd701922d4a153c0d3018a2da214bc459205107460188b2d08162cec59a82dd08a2015c1c88eb480cb00e47348e790e4e01946238c17189e14843a68c4f08b600c45998bd11cd203a46248419188a0a5c2b1805701621c2c3c4877b0a96130c25c8b9d0286312a032c065030b0e0c5ea406580ca3f1c365838317bd059e1c18bcc80cb1c9c01c8e691cf2199433586b10d5e019406f80e902c6059c0c2828105fa0c0c15686370d4e0a9c0e880d3179a2f6c1a5852114a60d0445d42a787062f5a0e8c0b10e0e1e443a187210e0a1e3c3b78fc70a4207442848bcc83a30d2c7af800f02d9061616e8f651846307c290829682cf113c22c8f4282c71ac435a85770d5e015c60d8c6718c62f4c1a585630fc503a62368fc280cb00c4596834b099500e603280391e51019601c80310d621acc03980651666311c6008c2b00aa0b5418780e903a206f4624864f02c60ca40c2416398a63004338866b03562e7476285db188a31742de81631ced03a66008c2b05aa015403986710cd61ac435981d1037a11bc12e80e903562e74762816681d311bc0de85570aba312406a845100622ccc06e81850e0a1e3c3b780e91c5611ec0ed82ad085e0a9a0e8cc2b03a230021a3ca15066e2bea0e8cc4f0e4e00c459982d500aa01cc62481d106531c243c68717027e2e74075832502510c3e03280391e6d0aa63478660854f3af45af40e98c7e3142032c065007240441c086b10d66193c3578bff06423cc41b380e883df0d9c1a4416b806201ea074c61913b5019e1b98f3080cb00e40f78fed0d6600e403386af054e0aac0f982d100ca036401080bf08de0e040b54065807208ec35880390d66019c03280bd1df1019635986af054e0aac0f982d1004200c4074846f017e035c03242998d6a1ac43578bcf187214842bb86e3186d08ee7ed8c3280cf019c0f7c0bd0c6200e47d640678072019c7f641d181aa115405841cb8e1602c2074c16b01d239aa0b5cfdf187103a6290838517b501960328b3080cf00e4033838117fd019e01c806702d63c3c074418588a23b820b3c6530bae18aa074c055204a06b40c282a9069607ac7ef8c8308a203740398c3901aa02c438387910e421d0c14c82ad1d7a3c4c0bf8b8901d2059a0c2c6b50d661abc1668449030a0d2c0e881cb186e320c1588521124907467ef8b6a83971abc2178923146e0ac42908c38830b1abc5ac8c23183e148439b416b8072019c81286b50d6206140b5846f0aae3e542ad416b81ae01540d68073025e0d2c0f580d10e0e1e44390874305320ab475e81cb02fe05ac0b380eb1cf503460e88c3717ae320c0688f8883a3114405880d501a62f3a0e5c0d70d6a3af409e8198830b1ac401c86b50d6611240cd818508de155c2ad857b099a148a0c2c6b3059a1ad435886af0aee04bc1a585fb0a42216451b8a49124a01fc0e78b52825f3f7460a4067a04a06b4039803116562cec5968b3100aa0354228834b03d602c438387910e421d0c14c82ad05620abc58f8b29008e019c78980d916420254074817f02cd019e0188065870a2c9a01cc6af00ca06840338bb7177a2ec403b805505c204bc7f38bc71ed63de4153845d175e2d441568039030a03bc06286cb1e0d06162178bbe825f2ec41708055177a01dc0d080bd0d5e18d45e28bbf0b5611440978f6b1ef20aac5d78b5103c6096c0e5412f977a2efc22880bd0c6a16ac5e28f0b176200c459281a1025e03240698b5104762eb2097c2e100aa09945fc406780ca068403980671802015439681851112314c791812f182e061c7b58be718a216c412d8c490397032471a412f80ce061462980651802311c09786710cd617f40e58b9d0ba631442d88ede839706e40e3872a830b019c6008c4700622ccc0978065017a1ad433286710d661abc3188c4918a2) (ReplayFast.packedGroup 6 0x19c01285ab1e36036c70a817b02a20c0c05e81a10386024c1fc8637030a05641488e6b00ee10440f783231c662e8c5c98ba7173e034c28480571d31019e01d8e69007200c459b8b2d00ce17f45a4406b804e0f52033c031164e069c03b8e6900ba1abc07481d10b5618d412880bd004a05f201dc03902b200c433286af007606dc72d8e4702fa0644012807b02ba01ac0338f3b166630045af8b81182e0a0c78c831d17ce3d4c19280b080cf1abc0db817d004a01ec03340b1862e241203dc6af055501ae01c803b036e396c0ac86b50d6605740358f3b188e30045af8325189211242178c5104ca2292035c6af036e05f4033c0e501c2396c0ac82911c661b2403280d10d6a1acc224815b183a31fc5d08c7316ca01d40d8812908ae032474540658d5e05f4072801f02b238cc35a86b3017e1124227846f08da1c3c0f78c1d174231cc5b28c7918be01d43b3403b807238cc0688159006200ec79d8b33188e30045e881a500ee0194129828317ce314419281e500ce0a3c11b818705ee0314035888918a63c8c2d88e3480cf01dc600815d182e38bc39e877d0e1a312420c8f9a80cb00c45998bd11802056479d8e330cd61ad433286b10d5e19cc0328f790556009470a817b0386067c627814918961aa42ba84e3064a36842b08a2080cb01dc5e881591e7606946008e3301a20a440ae8c170bfa314c624841908a202c4384878d0e2e1ce41928064807700e4719803b1ef21ad435984490206061201dc03b04a601ea01dc03900ce00ec06f86b10d661924181415b82b607bc1958bfd0bfa304a033c06704a601ac17b823700f700e40ae81851cd638cc068815905221ad435980770822059c7a081b1064607bc2248f1b02ca38bc39e877d00f505961c18bca80f71c3438d80b10252039c5bb80d3170d019e01c8e330d6a1acc3578067051e3de41558449004a385405e863100f6040e7a080ef864607ba03dcc0702ca05a463e4067807238cc01d80df01a2056435a86710d6619cc0ae806700ea01ec0fe82fd059e3c6c01f815107f63d141fc83ab08861c3c7858ddd089e0394077832302521c643c4870b016207bc36f40ef80ea03445cb8ba317262e545d48b9f03d6034c12d85b51c6901ee01c8e330076037c0ae806700ea0564148830305fa3d1c31b82ad030a0a9c73580d10822103c7a081b1016201ec38280030f1e03bc3b7847916d103460298055172d01ee05887050e121e3c3c6876f0e2e11e4094832b1811019e7198c1d17fa2f3473f8b99183e01dc02a832b08a2034c05887090f1a1c5c39c806582520154072800f1c2a091c05e8eda807705641488e3300621abc5958b37164e2c8c17081a7065600ec5a485fd165a0aac0128e15038601ea01dc07700aa00c43578b3b0816114405887090f1a1ce401d824703c607ac1558b2c807700c42d5863508da2d142da8b34807300ec794803b177a00e47348fe701d22eec1c88459176e2ecc16e8031164a39e4332866b0d620a045df8bc500ca2eb414b8baf029605145e086a906362dd43508271062e2282032c057034e034c05887050e121e3c3c6876f0ec20f742d5862d0c6a18dc2378509178500ee01c8e690062199433586b10d66019401d8b33188e305c0338c2b020609fc3538be705960c6c157816b0a42313c7878c530bfa03420b5c90b067a2502081c03b007201940338e69182e311c0188b33027e040c62985fd18a61ac46158031166619943358e8702963124354863d1b3e2c72081cc2b1cd2305c02e86b3049607c45f382cb1e1e0abc1348885189d019e0188b330cca19ac3588281052e2f9c0a5814518961aa418d8b81062e314413886a1114100ee01c8e690cca19ac35886b30076040c1a5806702d609fc3538fed03da194c78783810d5e30f41b98c41186e18e453041ed8cca0c6c1a5838118721484174406782060d2c01d8065007239a40b5813f00ce39ac7878fed0d5e148414e8c391e1a228a0b5c03b00620e045984103807239a401d8381182900ee0d68065007239a473c805d03da3e0401d8103050205ac156813f0496078c7af87450f1a1c5c11d8e4117423ebc0298f60847706b45d580531f3105ae1408dec82070d2c02e80310ce219ac35886b30d5e2cdc5a4816b0bfa06f47ff86490ba21bea01dc065007239a401886650d5e2cb414b8be3027e2e640a2805301d63e9c7b0831b16fa1c5401d83170f1e25544ae871102c2040a0f6c065007239a401886650cd61ac435781ed18fa2cdc60e834b027e2e840a58c750d523ebc35089dc83db00e403280e1035a39a473c805d03da0b7411d8281027e0514125824f03c60bf41818e6b055a3d647af80bf0e8a06f43c68e7b053a1c5c0298ef6853b0c8c73d4299837202fa14bc2811c4108ee1a580e9052e038401886650cd61ac459a829907220a7413e86a7063608ec174c6af14a60cf44b5429d81d200c459a8b4500ae0d2c16e80e11cd239e433286710d661abc17e8f47055a2ca42d181e71ebe1d143c6876107ba16ac31a846f1b8622ec2f08a4a853300c459d80e10d6a1acc3578b1f089210bc51b823b9b8606f4237903883db00e403280311cd22cb40748c1b0cca19ac3588673027e2e640a58fa718421aa427284bd1d5e282a068cc531cd2305c615803116661ac4359827f0c9631445f382cb0c76))) (q (ReplayFast.packedGroup 6 0x1c4e2298713076516a62fe85a89113173412740819ec60202443c0e701d632f2442c053201921ee027802a90db074430786110139218e16981e7055e0a6a430c4610b5e0f7242dc1bf01ee04e242cc603104b0d84147815a902b205441288a10bd626f2412c5ef0bd2226240ac9c9113e17b44dd4809885a159a28dc51b052d1fc61918d108fcf15fc2cd47a1890213b424f475986d637e23a1c52f0d851cf6297816a82eb03cc0ba47398c321b3a0c6c18d104a1ce436b885910291ce639c87a100e601c40c581cd0e7a216440a87430af51ce642c88150a661cf4404807300ee01c439587f10eb2383c0b587390fcd216603b80730ed2202242bc16b108f19d40fe473d90120634412807300ee1dac40a850d0e79211636a86c29063182432948218d2e37aa0c6c18d104120762a08568900f150c79387fd870615a239cc3ad087106360c687388a5b152429647e5812611323f1c22702cd1f161e387ab891a06120c6c18d06820cf43d587cf0f891f861e381868f9f08840b3479181c215c40de8dd88f1f1b64361478d8db215ea3c5c06f02ad1e2624682368f0f14f470347858a1605aa3c1c3cd03a11d761138102831b202407f807300ee01c4395818d0eba1fc23bec4eb0ae11dee277849e8ef31864302435386ce0d4a3bbc36106b51dd6283876f80de101a3b6c3c71bd11d763ae87a08ed701cc03b87698a8214a23acc07300ee11fc3ac476780e601dc395475d823e1d7208ec11d02d11d862c4858700551d7619e87c48eb314ac404475783ba075405f474f85de0ae23a6c10103191d2e11081028e8f17a435147458a1615c23a1c07300ee14bc404873d8e561fc239dc30706a91ce640e873780ee01d4396473580e601c4399c1cf03151cb62c086068e57120c295472786ae397a390c0550eca3acc71c8eb70016090238fc07708ba0dca38cc42508520e6c6e6471787221c561ee871394e6018a388c46b036e13446d981dd0aa51c3e299819e8e1b00d41ee870b94e60d92384c03f012d1c1e0df80f702e91c1631c85af0c4d1c0619181288af314642b9c5790d7615ca37fc29703c11bf633b81f50056161c11a46fb83620cac09444cd827213340ab46f981e606dc0c881748de3380c11746658d4217d22d4c2af03ce16a2174c66505d11ba627f85708b9312ec09845c38b86172433b43a58a6e1b0a1d1c3a5074619da373c07505ba392a371c03300d11b8602d81c5017d1b7e37b835d08f90a6602d82988d9315fc2ce46b39c0608ca358c1c91bad1ab627c848d1c1d1aa61c683da8d4f03c409c46a5848219ce00983dc8cd711bc31946659d5a0eca315c325054d1886183834e8bf7130c09845d3873203122ddc5b50b6f0e341ee45a985a61d3c14d45a7864a0ba471f82a68b4b39cc15345a3868a0dda2d0cfe900c5148e0318e3b054d142636a8dca89cf3bb4031408780ba021a265c0551c6912d603b8f8c8137116404d44b380ae1ba2258c1a51cdd12be08a84e6895b01d47af447b88aa142220dc0771fc9106617085b6882f116c751441381c20c0a208c1a51ff5102e2298faa87e701c47fe406380a2018a034c05100d108fe02a823e810b01c4042429b80ea0a6a0b6c07302d90f7e02b83de87bb015c1ee408180e202021f1c077082d0f6e02b83da87c3015c1f143b380ae0f82123c055048d090602a8240848b0154122413180a604c2095c053025504b6029812c8253014c094408380e2020a14fc075053d0eae03b841a81a319e406843978f1a1e0a1b9c78f17b90dc63ac878686c71d643bc435d8eb21dd21acc77d0f150d263be878486531df439a431f8f121dea18ec7890eed0c6e3c48756802b1e4400a430f8f221cca00ac6e100290ba602a8eb0854f03ac0298e5c853b1a5c70642978cf21ab2148c6791ba109a633d85a284a301746da424b80ba092a127c05d04a1093602e824c8477017412742378cfa12ba09cc05b027107f633d85a083df19ec2d441ed8cf616920e8c67b0b4d061e33e84b4830b19f4258416b8cfa12b20b4c67d0965059e33f831e82cb19e4353415d8d5e0d720adc6af06b1052634a8e00820719fc18d40ef80ba369a018c031166503b60188b4481d31b6c36140d18a0a1a5c35240c580be0fca058c1bd0ab501ee0d58067864a38f2032c543126500ee3ac876c80731e3c38f4037807600dc7f68c46806f00e40ac8291007600c4357807700ce06dc72d8e4702fa05fc0c88025003e019479d8b3318562d7c5c0805301ba031c01b807b1cd2305c2fe82b118a6020407480ed0dfa02fc1288c450f1a11bc2d587611d46313a03dc03900ce06dc72d806516be391c0c88b81006e056479d8053007630ac357817d004a05fc03b8c01064a097479982d5018e38bc158870080cb00e4719803b00ce06dc72d807b00ca03ba03dc3811735019e01d8f3700760e047ce40658d6a1acc224403b807238cc0ac8031007639a403d82531e420a045998b3716462cb403382dd0bfa0c8c0db8e5b01c201945a4407b8076017401c86af00f606dc0be8025049501ee01d8e6900ba00e471981590cca1acc03d8f3b188e305c7aa82911c3e092c16785fd17ce0c6c0128f1b18a2314c70a8151170209c407481c30a0e0c5c6228c4f0986225203dc03b1cd2017401c8e3302b21acc3578f550522387c125824f059e) (q (ReplayFast.packedGroup 6 0xce441c4dc388520ea41d386790daa36d633b86951b6718d4324486d90da311a6d3c6d50ca5311e214839b188d34ce39689a3135a25842a081cf06d634ca64ac72d134626b46d28996908b19e44224c47889a1aec329486d8852009c0bb81b702b200741cd83a9074e1abc147840900f20b0c220886d1b3615dc64a8c2f0daa2a963968da7188e2a926d3c74d13ad368619e8aee8aef1b642bb4c95985e1adc36a8677192a219c3998aa8992b193431a86990e9a21c4429836b1929366e1478c2f0db2366c61c872d13462c7c4d64d9b931a269c4d88b1f89062c7a6cac72d1359227644e89c69807300c0aa4d93865e1f726c8c367069d363e0f981d09aef0d9c7934d75867a2962310c3670c4135b628b85709acf1b840a84d398c42217269bc1f304d134d619e8d158e5a1de458b4d118bd22dc2686c72d0ef22b5a65bc32f143932ce1978a28995f0cbc5194c9f98ea0cf47938ad8992b0cf464a4c99866e214a64acf2715c1324619b8960991b0cf45604c8b865e281a643c61b12d5320e0db80be98ff0f442264b018e5a1de45804c7d867a2c3263cc72d18eb0cf45814c738e5a2c02637c3c5005531ae2758dfe8adb073c2b64c67867a2ad2631c33d157d26ee39687791375232639688c9067e2ad262fc72d0ef22aca62ec15107f6053262cc1010945315e4218c55866e20e2629c9c718a30cdc4b24c4f92ce0cdc4e44c4b839e0622624c9ad0e5a26c2623c73310c930e64c4872d1319275e19e88788ac30cf4440449b89d615842af856513ae126c68045619872363c2b08d3486ab181c32e858106aa25b2622c35312dd310e27984ed133d310619b87b6913b0d0444e4c3d93921de44e34c39893634342b08cfe899b071c26646e7835a1b9a03dc26300f530de0678be68dd7117c3754623819e188a033c26300cd28de02a8a368e27033c389470588c21c1204dc0cf0135132634384c896e718645b94b83835e2e0a2e4c1b30b91276e01989da9477118451d4a43837a290a380c1b10e0114b6243852c98671b643294c2f8c16194a256c2dd095911ee069847a8837117420d441780ae105a3c2c52f0f092f6e0e18bda9857070c0bb47e58a721f92614c5dd0fcd309e0e4837c98471abc0bd802702f202f421481c1006d140636b85009843011c11a4c1f8b7a12ca60ec65b0a55306e2c186069833081c15d4c178a3a372a594c205165130562868dea98271a343664c1189f205aa606c50709c1302e01280190465302606684b2980f38ec1b24c0584fa3882601c6a702ad12ce38a84b29803079412b823e97ff0ebc45d44c989de12042644bfd8a5e08da5fdc0e10ae52fe62a4875a97eb0a0c5f7c0df06052fae55d83af15110206017808097d313447094be78aca11f2384c0d70e112f960f9823097c716340154be189e61a8a5efc1f705490206061808100c52f76065806297b7119c2ab4bd785fa18341814bbb8a661b645dd4bd58ba21a6409c4bd3838a0df23fcc1f1049d1fb616b80d50c7e3dc2375c07300ae12e40d786eb0d511fa63fc87ed09e21fa23fcc4f309de1fe25e8c3050cc12e262de8b88979f14d40b44bcd8cd2198c2744bcb8326025a5e4c48309392f1e0d98bc5898604aa5e1c67502d12f0602f805b0cea19b42744bbf8c360dac4b543f388560fca5dec1eb09952eee30686c297731d8c7598ddf1d6e00240954bb58b0a09a25cccb9919552ece33f8dbc976315fc2cc45d985c240b22eac5d90cda17525d7c1a519752eb6739812897571a0c36647e58c261f9251cc1ab14711c5600980050e292ea628e8b9e974f18240fe4ba38dda39441ed4ba1890212725cfc05f00b21012386c38d0e190a4e14982f2973b017c02d8059196e327c25e8cb296ab0dac5aa4131848e38fc0984b9b973635d46b685af1aed2e6e5cd8d930b6236525cdc5b50b7a366a5ccc255195d2e5e15f82fc972b16142eb46238de61d8c3114b9385aa132a259c4b304812e461ad82aa971f07945c4c2e30481139e2738772970f02dc31a4b859c16092a5c1c52102d919460d580eb0261193632686b90ca12e0607c84d50271090e12187188eaf1d5c5ba4b7f881218025bec05b017d2dee34286a296f314447074b778b0216625bac5330aed2dce5b2865b0c012dc634186a28933196c24c859c96d716140fe4b6980fe10ea5b2c5410a492d8e30b85830c012d861dc83cb005501ae00c806a813b012404e4b5f80de0a325aecd21064234525acc30d06de29225abc57f0cc12d5668e83251acd2d4e239856696a3145c6f545018a0220825a7c65b02ce2d2607f84a0968b18243614b418a72112259ec513046d2cee30a86ce966f01bc28383ed08052cd607f819c96671a641634b318a5e13dc3c44b2d8b02166a595c40f0c012ca62f5859a964f103c3034b25852a0d5238bc4590e2d2c8e14a86029643120c2a08dba963f15042934a619a4a34c40c18cf094b7120c24f4a5383ee0932528ce3b025129360f8827d0499292e30f896a94930a541a74a4583f619da521c56f0ab128ee2de83b2947303ac442445b80ee116c1b94a3785c206d475b49db84b2079410449d9822a059a4ebc9d70abe159469c49d79b22158c69b496b8d161b3a4a7c0e1124b06ec05f492381c223060de80be85470afc0f982a2917716042ce470b8e160f6a452c0d919a1) (ReplayFast.packedGroup 6 0x2b1c6068d010266124c01583c50fc9318e1aa886505420a3c1e88c63148f388c19e85390d5e21142048a471c4f1cb455a4a47948e1abc204872d0a722114204883d10762c0a711c2a107a20a3c19e85390d5e21142048d758e5a2bba631c3550a721abc42288651aea318c6d0ca471076368270fc1590e55368619e84830a721abc422840916ca2c326bac5390d5e211437088649a7b181c2c187791c2a270269cc68f06d61b3a68ac1db033532364c88c1d866e256252ac33712b9293e0e980be948f11a4214839b0fc921964328a3f87861f921e8c0930fca0ef41e88a3d817610a21e8c539077a0f44015817110ef04140ce4865851e102461c8409051e126c24180930a721cee3958159033a03fc2508561875a1f9224dc9a70e5a268a1aac49b051e10241aa85610e7621944b6872d0ef22acc43b8c8d14ad2196147840912da2176396877915d9214e19e8aa28e77126c1aa828f10ca1cec42e8d3906de214a39dca83051e102439d48738d2e137a39dc73b147e120c080849f094220f429284eb075a29542a48d15148d219624d8355051e18863108a4e8ac30a3c204896d0ac21cb460e8873147a1cec432487392da1584204828f0e5a30747a78e65150634f460d85d510e534f6204828f0e5a323469b8d74983b34dc6d0486784ae17022b0c96d051e30742b08a3f10ce1cee0b0873a8ac325b460e8d370ac210246468f2e9a6f1b547a78648983b3994527886f153e2bac0808307063207fc10288e305ee0a124b7cc1d0c0d0d5624d835512db07ec155483f87520e6c0fe41fb83f634da1aac28f081230e44b7872d06aa25b44d18161107d25be4b789a7108232360b0872a98eb11a43244c3d855600a4214449b893631d41478409187a34f4646833d0ef22afa6e7c495005534f661e849b18ea34f46d5c33d05420a3c2048dcf0ef236ac57c4e138d3217426d5cdab1c2a2c626d5c68b0c361cac0ac8b9106c21b3a61ec409051e126c63a8d3d187a384c3bc8daa9c2b0f0c5b54dab868236ac1e181ee9c2710241478c51187938460df80f702ed37a632f849e9b9f0cbc51a4d47866e257a69ecc7509362a0c14784091a7a34d669a89ba9a7b1d1c6298c63067a2be444084830202127c250852509d60eb42a48ae11a2b13842b9813f07fd261627f84de90d711a43184747930a1d1c62f8b011a7a34545b9872d10d534560808d150c0e13cc32d849e8e8f318c63e8dd11a8e22043a388749a8f040469984f314b634445754d33907a2be24c2cd471b9e34cc4c24dcf9b9e1de44d94dcf9b9e1cb45b989a29b9f20f44d44d47938e26e44e289b1131a1d1e34184f30e8d34be32d860698eb126c5418cfd016e02f42348dcf0ad60f0c63a4c8b82b20d6a624c585193115ae36b81e10d760a3c2048c8b089a01e41608d47189237a455e8aa9153e219c2a081cf0ad6351431e8d2e9bd337a4438874d1c1b05644eb4de9907a21bc0808dc5839e063a645c6d7150610246458d479602317c3bc8d3d8e5a20f45764c8b9892322c55e8aa9153e219c2a081cf1a8a34f431c8d4299170eb46a38c8b10e237145724c8b907a21bc0808c990cea1e846808c8a9a8f0eb46a38b0515fe2c2c6ebc57f0bba16626a3cdd1107a21bc5758af1039e186c2ee8d469ba320f457b4dcf8cf21abc54186c3087a31d26e4c21d03dd37160808da789061282624cc491b4e30e26dac9b1131a369e41e89a69b2b1a2c30d86cc9a67263c5b989869a031a5c28284de99fb10a41cd8cf9950631d264cc6950ba1325619d832f116931d628e83fc98df0b84033449b893611a419c86bb0c9131661b58f26919300ac44ec4950ced0ce6234841d017a02dc05d833910771b6432443398c9a0b0422686af108a2a0c147840910760ce444e83c3075a1cb46338c751192275e1be835a9193056407b88c909d613b427984e115b1232662c872b10d5227617b86af108a227219cc1e10582113417b86af108a0a3c1e1837d187221b4699833890db269c4d8883d89062d9241dc2c1089a0a8463746e1867a2be224dc28f081210a41d4839b09360afc17b81d10dc21aec35f883b107a21b444e483d851e102441e4899865e27d2436c72d065e0cec457483b88520e9c1d486af1b691b86214839b0582113224dc42907360ea40fe849b0586311a274c32f13f1126e214883b00460b440468cf908122a0c2148023074e0ea41cd8027003a048c41d86af1b4e0b44220808d017e33ec0d0828f085633f41b086e1093621b43968c7518ce18dc27489d701de172c326486d98fa318c31b842b113221b464c888090db04040e788c91e4e340407785410d322b1a24dc28f093621b433b8d9518ae0a3c64a81cf0e5a1a644d18635136e150430f8d44893726344d388411362126c2a08cff839e15a267ec2a1172133ee2bb8cf9924a0d6a64fc101031d30be1978a0a93af275c464c101039e340467e8cfb19f233fc22a805705aa035478144e989d2327a44ec33b067a240244cc67710db1adc617483d913a1cb44de8341113120ee214802707360ea4357828f081205641ab8177036e21b416082bf05ee1c640e88dc3105720ac0e8828f107a232441e828f0e5a20ec473833f160520ee41d89d6907b318c2b08c7d10770404625482b881220ac699883d0e5620ea415c98d0e56269a19cc8431056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34f432486150c02196c24f84eb104205244b64e6b82021b54734872d051e0d7c0ac872b0312073c5744e69960620f45774e63840e2cb270fc33d0e6531e621284270052009c63c82a5017a05fc3c94c79884e009c014842508d202f4399817f00461e4c147833d0c92102436c86d515a61cb45428aef164231e2333c6630cce17424dbc5310ae125ee70f835e8e6710244bd89b7013e1cb471b86150c921b64731828f06be056c0ac83610e561ccc4d04e63921620f448649b782fe26162048425084e02f4013872d051e1e4a4bdca83081225ec4c2883f085211a463a8db50db2265e69e89a5107a26ba4c2c9a3090620f429289ad0a9214c436c86e9132d25ee5418409084e0e9c41f89a312f6120c6dd883d1a7a15244d689b7132e1a644c24e618c2a193272fc4c319a939761a487649cb7197c18c4e558a861b32729c33d10a9393e1fa85d69c970a3c3034e499bde18d2723c3ad0edd337e66f864c9c8b07fc1344e018d2e3802721c67b078611340fe81ef0cea19b402386fc9c830bec3264e3581b61932719c28f0e5937a66f483189c630bec05f4e2f8d320fb426f4733839e1ccc15883889c530cbc5124e2789d60ff2154c3050551377630a8d389b870ebc396843905662ffa6dacbb51b571754602864c9b431a8424f4d9b866e241269ec5830c3e180269ac6d50c9133f6182831893731b5463a497d80fe0aea487c90f137225f467dc3af19f301fc21c4ce7983a1f0e3e18990983b0cf460e4ce399c60c623e0c33d0f8133961978a2099c7197c2504ce18eb228ca66fc2e70711337671b8cdb8c2a192264ec61f1c6d311e19e8c50987b0cbc4f64ad396c207f40f783a9045200aa552c28d0e120b42523c58504d207f4114839b1bba108a51ec9b9183626da4b6cafd09da2b4a471c481093d21960e784ed0fd52176240882b875e127240cc4f316e11fae2a185688f9311a431a47c7865e0cf44fe47c3865e27f23e0c32f10a91e8e1978a168f3f228419a89688f2705dc1af4747860a1cee24386608c4315041b58e068883185471b409f8882027c2b5c15b03820d7a220c09f087b0df40ad43d18a821b421aac15b015307040bb409f813e02a41e8896c8153027c1aa828f081202a421e86210fde1cb43f9443d8152217404f40a9813e024c1aa807300e202a47a7873b1d3e0dec0be8cdd19ce1b2c67240a9813e0d541478865148e20346d087f2813f027c4b680a886731e4c39a87c081530d5419c807300e20a3c20480a90e5a1fbc3a6879e867301cc03887c70f461d343f940a98e5a1f0a04fc0a906aa01cc14784090486027c4b787ea813f027c29886af0cf61b0c36c8409051e0d5447182431b561de43e4424380e6203439587f28153027c29886af11c60d5414784090152090c04f80230a620ce467d808d0e3102a604f85310d5e238c1aa828f081202a4121cd3510561f1a054c09f004614c42bb8339036e090a04fc09f06aa102440c828f183638540c6409f813e1d1c05480b719f902a621e809f8ad62a0c1aa8637154a027c00680a900e601c4215844119be338467284790ee63acc77683db0972130c6718cdb013e0004039807102860d9464e482b867a20a22b5cc39105610f63a3856b147a10f467c456b90d633f405e856a8e8f0a3c2048746947b0a3c2048d370cf21d1a415caa50d7620ac0138c75085120ae5528441187a28f41ab802305421abc1aa807302ee00ac05e8c47057e0bdc6e183a9087a0a3c204882a988f02f46234aa58d5e0d540398071051e102419c884508520e6c22682c11b362a9440cc819101a20f43f94c39816a30e269bc6af0d85345605b84289a1b181c2be81fc98e715242924c638d1a1524368480b8542008c048c0911b5a202a048c535079e02442264c5f817a0df2622c4690c9930f60db81e1187305dc05b8b01804e10a252bc543158528f600c801d137705dc05e8428823b14d41e7811c91270f043f2480b8a26383a24dc3cf08990d56541828f08120d5429c80931016126c39d8e9f02fa06740cd81db028e04ec2708621112625b462f489388122aa454f8da51529188654180930a721cec74f817d033a066c09d814709c2076c4498621051e10244b687790e5a2c046868d7714ad1cee05e8c3c8c430a3c39d862091270a3c2048893147a34f44dd4a3d812614e462281591a29224e4b6828f081226ec6da449b9016126c449833d12da0a3c2048d371c4e2afa449c28f081225b461c47298682224a24dc3551016126c19e896d08120a3c51e872918c61cb469b883d1605318e4b6828f081234dc6ba449b947a1ca41478409093620f4396896d1359126e147840912da126a51ec53903b615da394c729067a28f42048d37107a2c3251ecd3715f11ca60498539081236d438c8d15017a1ca2405c35510ca318c19e880a90bb28f4405c80b051e102442e83d118bd21761e8880b0d5e14e4147840910ba1de471488e3107a31ca714c72d162d388e19b8a249017202c51ec33d10c9202e40583d185420f42011c0231479202e43282a10d5e14e4204880b0e762afc4718aa90a822d943b4865702b22e441b086d091c719e436b86c28e77120c049853908121cea405c53915062a7c5758af90cf21b0c36b8ae510160cec4718317075a01bc28e8402862f128c24e83170931202e4058a8309da) (ReplayFast.packedGroup 6 0x44c0c3496d8c1a34da439c60903dd1e4e2a08a568bb7182c29a89b908520e9c1cd84998a2a05aa048c09f01221b542888dca815313ec4394091813e21b4054842707360e9c04f85db015210942138027017a02442048793051e12643968d75150a2c0c6a285411a0d12660548499084e009c306802900462b4a24dc65d06311266054809f0932109c1d3839b0bb512660548427005210941528027093502a604880a90931224e23f8b64893326d44d585410eb225a20cac1cf071102a604f80a9112602a404f8091081206542478429017a336c24c477d86d6285a24cc09f0922024424c8c671479126604f80910a6a182c01186af0812390c24c41958a6a10240ca8a3d0b021e8c6728d570efa081c41fc921101715043ac44999a7a2c4a0cac5350c160f3424c8169089a06541af40a9813e182c0488409107e02a440587a319ca15045b287690cae056469d86d081531024396828f01521024396828f12da14d43058169089a011477e80951872275a523c04501b6025241fc091013e182c41f880b015232cc29a8a4702d613ac2048c6709fa1e8c6058d3d10fe33fc5844c0b8a9215045684a47879a302a41fc09f012220fc51ecaef160626162a0875914510246048842707360e9c04f8a3d0bb6261251ec091084e0e6c1d3809f0bb60cf40488425084e009c67d80bd0f261834213839b004e00a451e8a47192128f61478409147a0a3c30684091a1933ee048842707360e9c0138029084a027c152849b0bb714dc0898168893702f43c94091813e02440128029085202f424d82a111261e4a24dc091013e0cf46a6860b1a12176c1e08409005210a423480bd0a6a2a0c2268da108fe19bc33a849b1a062d9467d4da1881205a40ca8e3306bd176e20486830bb6268c4d685410da20d8464587688bb7009429a860b00461abc721449b8bb62f7c21e4091813e008c3058091013e126c6844621934626b431089609b1f0dac368449b8a6a182c0118d5902e204746d6808f0935047629a811d00560e6c226819502d13566152835e9a13027c19e8409107e324471b872d0c2a0a3c054809f1a1225b61cd896d0851355e32f8b64937701bc20040a9892226ec054835e9aab197c3be4d4d8a6a182c33e86d91a6d351672587929a87056469dc36102b9342629a860b089a05a40228e35012926ee247849113760572436c52f10d9341e32d8dba9817182c1cd843f08520b3416780bd05ee302c3c9483f8a6a182c1e6883f089a10a405b80bd0932025400c87928efb0c643be859c99d316241088268993b18245b54c9985420b3a10ac589042a09a24c4c32f1241226634c867690db1b643a2477d875a03fc0b444e982b21dda220c609107d027e04f844109d22632220c86d0efa182c68384410efa21b404f84091312185471b88989313182c69a4441813e1df4305886d13122a0c20489b908520ea464e84411931327604f89891316102464e4cdd8c1234d23bec42510da02f4213837d00521df4152815a8efb11a436a877c89331264152486f886633a2436c09f10da21bc4cb840918ce0cf469e8aba98cf182454185851b6a07f423483bd0851265e304883f084d21be43789970db2319c2048425017a336e396828f0879319e3058b75881233724cbc09f10da0cf45518aad0a821d644fe496d817a10f2437c09f18ce21b604f8c8c90830cbc5094819839a0e223bec60d0c911b861038d591aaa355c6a6859f05be218438283590ec9164e575883d15fd027e04f860d0c16109421380bd00520526152843c813f027c2c986af12d9027e04f85930daa19e40a484090dc221c441e886e8dc31d5c3be45938292027c37086d91032164c44048198db20cf4420859383b62dd224cc5891b1d0c5e66d86cc861324fc4d38aeb15f22b94103868309e60c2440c8315062e12642c9866090332be440c8ae48dc3027c204886d0dc220f463e409f932e027a683c83f137210a24cbc6d50c9211a472447578d5e36f2399c5411ab5027e04f87330db2265c29885770eae11a441d4757804610a438c801d01b21d5c04a4997932e1cca04fc733013e265e36c877d98ea1092399c77d150620fc21484691b6a10244cb87329a0b34f4584499788120cf44cb4d039a7a26ba67dcd3d134925ee30f868b0d991df6204897b19f60cf43be8e6899f70cf43d1497b861620f44d6877d8b02181c147897a861729544d5424380de10120a4c149048620fc21484691a6a2a0c6da80bd016e05fc63a86d903c20c2c374c33d195d0c2e4d389b1137e073c2a08d3b1a8616bc6a24309921e081c18c865d0cbe36842cd424382fe052420482431c3e1ba43be89b9085200a4013801d046a048c4dc842907360e2c0808a831c5233ec1038d071a0a340c684845500ae0ec418c865f06160c2424f801509721d7c3544cfb865e247a4b6c9b912da10923bec10108120cf44a88b1515f233ec2418d3315162c3424f86d90a621df2487c93f107a2512374c409134e243c241883d0a4a26c42a486d90a621ba44cd4e1f82fe027c2138027084a02f40bb89d698f305640ae4a5b89e628620a4ca830812387c0a4883f085211a44dc8c751b6a1b64399cd3d161220f457a41499c3e31e439981010d5e10240a486d90a6215c4275896d19ba296c577496d8a6221120a4c101081239ac66e84091cd2)) (q (ReplayFast.packedGroup 6 0x56469d4d3394fe103c41e8d05193a2c3a404cbc9161a2a2c69985411011343667f8d0c9afb216453a4d7583fe356e2c281ec885f10bc3224d578dfa0fb434c85d717be0d7a6a6c609176934be30a853d175510e61f685d6886b103c21a84390abe0acc69785249a8b120c58f8bc9093e05641d680ff1a771bf46f28d5903a2006c3608d349a6f120c293444b94fe112c5748db7161934d60cc819d01b20262686caa3155a2afc6288a689a13120c6db4d038cae127263fc6fd1bca09a261cc22303dd2f6e2c485871871224619b834111212f06344868513ed023e29c860f011e31fa198c9fd0662233a19fc33f0666229a03ecbdb00f9027e68184250db60f0c04f46fd8b123562225cae909062ab204fc60f108e14e43078cff013e2f6c221409f82e214e4307867b0d5e027c225808f03fa07bc33a866d17821bf2681c3c31a0507ee0fd82a49a0f016c02c81529a07109429c860f19fe154436d8d01813e110a67fc3c713711efe3df8c3899f715044d34cdb934226544bc8bf9136132462a48dba94af14dc52b4c79823e380a639c6b903f9319e2a1854113251a6e34d867692ff25fc4d489c518a3103c4494c49934225e46db89b0987300ac0b88d58982725047ae8938982307640cf80d7029d2d9658e82ef12a12cd629f8dba960b183c0fe4adf867a2b4e197833b116d2b165068db713c92ade30c8baa9563103c5b946e18a6e1b82553c48d18212a762a18c1294f711cc23a48598b06187c42c8a4a94ef195c1b086030a4e0a3c63c4a5789d6295a537cf5d09d23c9a4dcc5370226144c0c3492d8c122112252c66f094a37aa487c32f141921be2a48c1290d734e44f248479bca07ba41ec40f0ef20a3c41e815a8e9b11fc0b54427878e327208ec46717b6155c074c1c906b501f603e811d088203a43a68409112611045418847084e2a723a6c44100fa0474074840911261d32429c60f1c291d3608e8852884b19ec307875681d32aac21280e91506109c4238aa6884f102469e44258c322a6c2048a650c02187432d8361191636da074c67b0d5e183c29c80e8823b1d34541807d08821024213886f023a10942348c49112634f45798a11158a18643478e54884f110403e874d0a6e1024449886b0c32047430084270afa19741d3839b02d203fc18c81ff03d9224e2a0876916ca056432d86570c0e1b44438c28f1a7521ae50a833315f5047630783cd02391d3603e844108121d34541882710de1baa423c86b18911bae3bc861d051e0d8463c86ea907b0d8430e4827865e0cf4510474d865e287a399c51505211bae1b58a0d0a5a2802370c51514ad187630c86010caa1b3a1d4c36110310c2618c82bb00f22cd2054c0ff039a066203ec409088201f4054861d0dc20ea4184890e8b27141414843098b26081c614883d15e20c24374c51d05211b9e34b8dfe8dc3110455e892d1562081c2048a83153e150437085251b4a11fc32d8657152a166c366869909be18e427585668c3b11040548aff067a2c344a282071616102457285db159a14146148291160902a6054839b0786109a23ac2ef0c8902a622080a900fa2a0c3738425084e02dc2348027003a02540918475067a1cca23acaa915ca2c2c4a2887114f6120c080807f19961d346688cd519b2333423a861d0dd6127a373c60f0dd22a0c20483a9067a209c3738d32904f2afc373cb6b0dcd1ba6541840915522b9443884830202176c566849f09d60cf45868697108e137a054c44100fa02a419e86e9084a11a4399ca8308120ea43998d3318921b9a399cabf18921b82374c0a90cf61abc30785390d862a0c20486db16d60ea4373c6e1107a2bc46ca8543158e14141fe46e1953e10dc55b43a99ba22af2054ca8308122aa457285db159a1cac0ac80a9067a340458640a98cea0e9c6f284270c1e074203ec44108122a0c19e807d0dce109421380b708d200a400e838b074e0e6c11a82a501321ba437080a907522bdc49f8aeb14ee2b1c10384730a86356a1d4c9b916ca121c56a8937075229ba374cae50dd22c32373c3c10a6a110419e807d0e661b9c0b4882716f22be2413c0ff08122de44a88b15040e355c18c46e788821024247848d085202dc234889315ee24fc56385430dcd1cce19e8a8308122b9458686e908822b94247848d08522b3405b84690a92251458586e786020bbc6c58d830c72362203ec07d079a12661cd842680fb2a0c204873309321094213844f08d200a41d3807d15ee2be462480a915e22b1c245c68b0c36395203ec2a51372369403e8c4901522b6c21bc5411b2901f64a88827151611cc2a08b650ed210dc6be8657091601f403f86e70da126e658e80a916ca121c56f486f891a02a2399ca8308122b945868499084e0e9c374c0a9159a176e2438c728933183c08ec847023a07f21d4c20708e61cca08ec535079a05a430780230b120ea46ac842901e602f408e81768883027c43680910882176c213839b1506027c24c89c70a220ff224cc44101223142220c5db084a11a404884410c1a0cf469a8cae8883176c213801d0052024404f8441046a0cf42128427074e32dc01482a5016e007404c839b071611a454186e113721b0424c46e195f2254458a8a8b040e1b842a0886f1ab5176e048809f0812176c4d389b11b4a1ab44cd45db8122027c2ed86e894af) (q (ReplayFast.packedGroup 6 0x129403289330d1a1b441b58916894b24dc37e86d5127a1d6450987bf13e214dc37084a512fd1efe5ff8207132613b43df493d8a86319c563820717fe22ec54783ad0dc124de4bb832f13c5249e2078dc289d313a4368491f890e2cd2282c0ff03fe059a23ac9a31bee11d435585048b2715040ad835f06c2056436886570a4d14162a0850514ce24dc34686d106d6247a282c54105de299c3ac8d9513d611cc2b384eb0a0a081c15b828f0b260a4456d45939eba350c7934505852226fa23ac9a31bee29ac23a8927127e11cc30c86410bba164c49e447588ea21044d3447585de186423a864308e61774282829114e929ae4d18df7155629ac30c89a7158e150c1978aa894d711d469c84731552150c5354a678a82160430c86d314ee1b32532c2f10bd6190a4efc40905de0af403c88bb075a11124d1c6ab13460564357853912e6008c53289df15da3d7456b49df94ca1abc29c8973134605644ef80231eba299c56a49df80461e4c57589df158529964d181590d5e14e44b98a7b14ca1bf47ae8b1f0a4e2a5c23f897e8dfb37dc37e89a894f72a6c0328a7b1557019449989df127d2a6e29c8a9b0a823d7458f852708fe195c4bf86cd0c322a5254dcdf70a722a6c3ac8aa993fe1a34366861914252a6e177854318ce2b1c1038619057a22ec71b8079075a10242224a918a3a37fa53dcf5d0eb22452532c5410a862b224d1c0230d5e14e44b989a30f26299453386d106d62892533c79314ca1b441b586cd0c32289a532c68d0d1e280a4efc68d0895268e3bb89a29373186449649a393460194368868d0d1e2452032c54100c9268e4d182070a720d7c4eb828f03a6066c03c82ba93471ddc6fb89a318ce1b424d1c68d0d1e256a184c207061125fe0898515046d25ce305884492cb19bc6ff492d8b02180a11ec23d0b81242e1e089b89127017c0c0486b83fe040a3dfc9a3132621744bb44378d2619821d1c3a30189108e1d78bc8829303fc275849e813f138c272846b0aad01f605b85588047008c34e8972804701f4011809f136237dc586409f804625cc03e8df719f601f43ac8964804701f4011809f134237dc574409f804605241e1808f0c1e299404f881110d505260118149013e29e44a088110846224c57d414980fa37dc4bb814913521b5430480d1086e264a0a4c61908e611d4485402380fa008c496808f0c1e0f0c0fe85890b0e05243df492d804624b404f8a7f1036224c41e8b0e925b33fc03e8df71891008e496853907861094047860f14ca027c36d84430046224a496c92d12e7381404f492d80fa33fc6fb8973090615046a284ed125a25fc36a80d11b7625d2496c541107a1d644ab4893908e2f6c3048ce1174e09a40b88f6c90d7183c63f8171108e2f6c0fe8269077a36fa0fdc52b093d052630781fb02b60d7c0e08103042e0522423c11b0456059a295c0ff1c0501f6188807c886f1a342a18316815334d4024819c80fb01f404f8cff086e211c295869510a602a437e86191a72245c53d89e28dfb0cbc50a40a98dfa224c2a08159081e02a4533864513bd14ae423843700fa14ac496886a94fb2bcc5088a318c3234e2496c8930a82103c4bd875913d121ae6be885915e6108c49e452b8c1e14ac0b781fb0879211e04f86d51bde1abc04f892d0a7210dc03e8cff19c2056437e832f10b2284237ec893163e1504207875913bd10de03e809f19fe10dc34a85850dfa211c37e886b163e0fb45098ddd1c25211e0ac88410153120c2a088470d721b046f584eb093e02a42b4484798d6211a21bca31065e10da532c1fd17522f6a518ccff0daa33840ac80d110d71bf458f8a1318b22b1a37eca9f101627e2362c2ef0c8510de5098a31086e28aa03ec6c500fa027c37e8ce119fe299453e861910d620f46994a7d99c22b9c53e84831b7615245678c7f0d720342532ca65155620f454d4945881e34f237ec07d19c2251458582ef19fe2aa437e8ae509060d7c14782b7057207fc03c826903da1b041d68b490339205e30d86428d8b01f4295c60f0786211a03ec159013e33fc03e8acd0a56243c241872b1b6e149c562886b0d8a205a295ca9b14ca36dc41e8487155614ac5484acd95522b94241852715ca152456686ab8d2e1aaa295c6d501a101f604f86af0c1e14e4422807d0a562f4430c8d0d1a6734e45064d0d8c32023c0ac872b081214e469c87d712322f6c1778d0c98d70eb46358bc897a3056457384830e56287c3478d39102f17e45e8452b8d5e14e43078845011e05645728945102e2c2c2418bdb05de14ac2048d0d8c1e1124134807903fe0af203ec07d0a7234163078e188c8b186434786cc88971864366442385de11cc30c86448617119c211409f88960c2c67f844b1a0a264404f8981136a120c4e3840f122236ec29f872b133e056437e8ce1139211cc5b182ef138619141f686151c25341604f844b19fe34144c6897309e633fc04f844b1a8a25ce6288972931b263467d84f30ffb1ff47034d0599fe31264c38483136225e4624883d02b226cc670c60918fd10e634c84388897027c19e844b0f452c862c2889890130fb4202444b9a1a20246708483089613b458f8159164229c442c8d571511112e67f8a7f0896103c6dd81591a0a355c6054ce1961a150467048099a1a120c24f80ff17920eb44048d33163e) (ReplayFast.packedGroup 6 0xeb424f80ff09fe1bac6f283a902ce1b845b246eb890614cc0ac85270e5614f4204857303261112048c08b0dfa008c30586d90dd61abc5d980910efa14cc24187bf17911df64a089ab040e008c29984ff0f1a2fc40c98de48dfb022c01186fd1282120c24e83ad09fe2164252894c8dfb022c3be80230a6624f4241849d075a216437e8b1b108313fc25246fd8c321bf23bec0230a661df4241849d075a127c07f81671bca056439584090886111435c81931f291df63be8a1715f61a3c39c408b92622afc3fb80230a661abc420890f15821b6430586eb0af615c45d981dd0a7a264404881930115243e55f8a3113f9210627f80228a03140401147039b261f2a032c06500f2210438184230b2629c2420ca990b262a8a03cc51b004501960328078902305bc074451780de031e28c840680f301e4570859315f101e601186af10821b643058bb300f20242045c2071bca0d6c5f981c91bb101e636c86af0c162ecc0458079018e14cc28b890f1531145e2c9807980f21b642998941102226ac28b820706be0a3c15d490f8c1612741d6890e9083008c2998841126e031c4b9859315c525ce30c886f0dfa24e249bcacb15f624d634686190d9e0d84495c93702b51bf637e849d0b2e24d248bc68d0d1e282a420ca9915821a34551844b8a92112a28bc16f032637642bb40918c16375404884670e31052634a884080cb052403280230a2e164c54a406580460524032851789061b5c2998d6d0a2e14f40de89d702b2149a032c6af004614cc4b980650b262a5a032c9170d2a1864437892b00ca2a4a28bc6d70a2e15ea48bc8410045241e05b855a90831b5c5a841498d5e008c299897302921a544208a1315ee2efc578484190b229f20a4c149108238144d3414980461abc2998973120e05241978917142a081c486c6190df9052648689ff12ba12040a4490d80461abc2998973121a195c2408ac906d61ce2486c0230d5e14cc4b9849f01fe380c51889a8920f008c29986af12e62a8454f8a3113e120ae55f882b15151c0e565885d14f10ec60ed870287530d6c1d48198818f120c2438a9880cb177430b89348047031c01183b100ca26b458146218a6e08da2c9c54912190ec61d880c70046381419e86208763031c032802307610c260898b3c818f164c184806518fa241c0638df312e9262e34c86771307162c5f149798c160f04221497580ca0c240638ae915a2121c6058dbb121629fa486c48718c60d8464585269213163412485d6818f031c483c33d0b27241c18485931be6242c66d490798f2164e18485931c0a26c22c9c3091c0a24344c38593120e26842418927086a25e44d985390dc20eb43508b76920f3814184890d130e164c4d08483124e2f2421a8979075a26cc29c86e08e9b0eb43a647fd877605a22c9c30900ca26d463c80c6861329ec18444358c322782184c3091c0a1ff427884f30b2610d44c68df31335164e4848df3120d10d618487fd14ee38142c98df30b0213c452b890b075a25d421a859c8b270c243fe84f314ee381403289830d0615042c98bdf12f61b34535898a8ffb29dc18485410ff9260e2788c43130529ee19e830894ef0c2470289a28613031c6f98a77018e14dc0328e0514f615042c9828f061205646098527040e11fc32d8d5486130d6c1b08c630da224e432c830894f729bc4cf4a779c0a019449e4a6d89f21e2251ec20f043e00aa4efc3371155261619b88a68f7f0eb4370c60b1a02110c29e84090a49031e0118065018e28f21d8c98515dd031e03286e1128e38144da8207161a29b40bf8ae90f7e2cb45ff853910b222ec1d683b1018e0a3c1af815913bd20fe30586488dc30194370883f12811b860328e0512ee01945368e0514ee01945368e0514f621640bf86e102b22c7c4d58af5040e398c45d83ad0762031c147815b06c23c9c5658507094b0fb41fe40c7840e129460c8d9d056e17d406380831da61e02370c0651c0a1b8253dcc5117fe081c4d54a77927a249c49f46e18a720d7c147835b13ae24f40dd854103361b8403c8c1912d1277e395840913be2c3c30584429133124c2c5889894eb18642f5893494db01945568abf154629bc54c859310b20a3c5ef8abb125a29ae30a8792935b381419e89ac94cf0cdc52ac33d12c127ae4358b2c93cb33944da49e3867a366a4f0c5e91269268e19e8a54932b01bc201497f931224424bbccaf138d24fe61e8980927b1e8c4d54505875e2ffc28284a292770d7c49bc28f125924d65968643055e24b2499c0d50c7a0b64715490f96ea110a3dfcb0d15d2251c4938a7e8dd7182c3ab406580ca008c3758a190dd601940118df7065e26b2375c0650dd637dc65b89b08f270fb42ea46fd93be38da375c6ab0dd5052670181491bfd1bae0328df70dd61bf43df832f13ca2fe450046fd9342257c3bb89948dd701946fb85390d5e25cc2c086eb121a24ec49a874712311bae37e87930dd51d1e34687468f7f243c4d0479393be081c518895e8eef15243ac46fd943e0cbc4d946e18eee37e221bc305086d11d629e86d080cb1aac01189a300ca11d43c986e118a21d6451246e194da1a34368836b13cd11d656187930d1a1b441b58a0e80cb01944d186ab08ea1504628875914de281a252c20705d60ada23ac5410eb229bc4f040658d5637dc23a80231346)))) (q (q (ReplayFast.packedGroup 6 0x30ae0378c1285830b0477f4c1f985e267a4c8c6b70d7a194a394ce3b02590cfe19e8c2e866319e433e867f067e0cc44c8433f8cfa0cfc33e867f0e5130661f484e4982b033c0668c34982719e433f8434982329cc034443f887e0f52604c10113012ff635f86b70ae12f8e35b86bd0c922f8c33186691bb202fc23684de97e702f435b86bd1bb12ad633d86790cfa2ad255dc6630cd206f40dc84e2956b2ad456085dd15752fc665989bc955f19ec33e8bf10bc617a45574bf18cf619f455ccab30bbe2ae25f1c6630cd2016c02f84e497b70fac2024bd18d6e1af4324846d08091e4635f86b70d7a1e425dccb410c911e4661987910f192ece35f86b703be15ea1f8c3f109c12c961838b24847b1a4411e4a9385ce2a4a1d2c67d07492e7614a8d9c9733080c59643a7874e10a25bac611044e2ed25b2c21d16a318441344b498a6a0f340b54b4188de248a59ec6090c9103a60e180e8966b2cd45cc8ca4966b2cd412f82591aa12cd66a5826b1ac529ae2878186807f00fc5354b118c32180a586c60f03dd2c2e29b816895ef0c84170824495e3118460f40c38186018a576c535030d2bae36b8c1495cf17a45bb45e78bce2b9c47b89030bba23f2574c8f71142081c44748f18402080c4de45e78bce2ba447a85e311e12ba62ef85e911f5179e2f385ed0bde2c42573cae7162e17945894ae78bc217ac58d4add80662b72572c27910692b86019836495bb09ac0314adb872211641ee4ad781f204e21a8c30d06a12b5630881fc95a707dc1254acf88ca0e840624acd8b622e3c39f83710be52b2e39083dd1593003400984ca958f403c3194ac5866e0cf44ab4ac38232059a149c0cd0526018a55fc45108f12ade027823495532aa40154aad80de2a2a555c58b07de175a3bdc4810ef52aa60838e028aab04642898184873f18241108ce90aaa09a40b3839f009a041c0154aa382223042550c49509c92a7e28c87c295271604549859a95370b5460449c3945e0cbc4e1432781aa0c9a54cc0511cd91fa6701822c8f7709fc710470388b20e441ed45fb81ee30aa0cbc1b30bf50646066806281771bcc1b2401795321c0c28e805b00b2054c05d80b90ab21f5c00f80171536048c3dd8543173a2ea43f4805b1a4601746b7805902aa098c1928191032e349c67b80c3005e148a3ddc7bb065e1f4a54dc0b90166016c02c811303c2055254cc33d188112260738489098d2a5e0b08f5c861314dc184481b878e2e9a3ebc81b0fad2a56110828890372ea419b881a952724b40ff828f05951fde1d684008fd312dc3f487f709da206a547c5cd049925e629a89788f07183c3c142158c220852385c0531d01111e0298bb8888b111c36084448c47188c6ef84110022000c3854a3980e628e24e3c9c700452a2e1f685070809086617b821905192a260fe8ce916c129f62878bfc940f086408149f993f213bc5034a7b8a8237e253cc3f10c52384a53bc66f01f929ae06b8098877f161c1df81fc8f7f1efc6bf83871a61295e4138d468dc31a0c3704a4f8b9619da4f1c13502a927860db817c9123302c4488ae893a300ac0b8835a8acf150c2b349c983220d6c0dd89d686a70a541a949c78d5e1e3a44ec699113927063048268935b2e1c32649a782e2042c0ce49a186ce0d424cec04f03f9263e5c382fc931b02dc17e44239596108c570497f873600aa4a0c94112210a6e2fe829a920f02d448346e18d1a1b824bbc4c3147125d60b880fd0282066249bc9371b7d25ce1b58f8e929b03e433b494192e20a544e349378216380a48bc2690b0e16240b3890f821600aa486c1c702a9234631a864c9123150c56548418d9e2104366488d8a6e36b4015810d046d1e3e299878e908334e41b389d30a82274241ec093168120ae088816690230d9c74747c383b615ca3dfc381070634b23d1c5430a8223423cfc36b06ce277207ac0f50ced1bae341891683b30764527450586ce321a21ac3470869112e19a8966886b2b4c3cf4347867a22420eac46b0809064e346844a80f30d1c6ea406580ca13ac011853300f21b64305857b0ae207544eb819308920d1e38c841d1bb501e60328079004613ac29986ea80f301e470289e31c0a01e4623802303b615e429e88110a0a383434e84351a6e0d1a282c5050d3a0ccc6464505956e27ea045c5ed111901e60328e0500f225fc27580230a0a25dc2c080230a661f0c04582070f46120c154890d14691df61f284048dfb378c0ad46eb9be6044c0ed86fd10b60662282c5330782383c0c3848f0a0a1ae42268443032e376c2b945058a6615ec2b881971bb61112032c0650a0a37cc01185330dd637d442d86fd82260542375c1db00451b863458adc8a0b019428580228a0302d41be4205840e081444744a583b615ea211c40f14e10196032802307631b641d4c5330761019603280231c0a108c1d4833d13521a0c2c9899d0d462f242ef83ad10822702211cd1100c90ea619e898e83bb28f4081408b939228c44b4406580ca022c28081dd07522be4241882a87530194045850103ba008c27f83a908462f241d68859094a2a221d4c94114f22ffc103850513550776032808b0a02008c5348abf15461fdc29984ff107a2b0436c878d0ae207740ea854d017d022e0328501011502464a982071391022e01185330116024457c84831792) (ReplayFast.packedGroup 6 0x1bb437a86f71cb20d241ae8ae11986173466c8cd704e618e42f98c37082e383e1fa8cd295c3079c16d82590481151666880b5169a2d2c228845308aa115c6678ccd19aa336426c8545159d134606f8c9b01c232fc66880c11c1e330c57084d1049d38567c2855895c3030406f8c9b01c232fc0d2805115c23bb46da8e138a023322268cb4d169611442298455199e333466a84d1159d383e0d282db00cd168e16982af0b463d6a706c5af19ad381e25b84c3095937e60d981a9197632fc09f845b19351c1603680c10e0937d6728825101de33346eec5ab0765375617381cd00da038a36ec4550db937460338cc28c4b01643124dc3870633222fdc70f0bf536f613d83dd14e729cc41a4db580ea0b7475b487b870632fa1cec39d10f536861fc8d9b8fda33325c9c1a5028632ea460c14319a5095612a81e505aa114c06a846f08d233546678077118232fc0d48d831725230603b845300ae366c7598eb7036623026cdc3911b270f746c1c5b519ad116e02b8cc701aa09ac01980630dda39446c18cc305aa352466c846f08d23354667845b0e0606cc0d784b71976362642d8cbc9b07331c06a826b0066018c37a87530dda39446c185ab1b123364237846919aa333c38184c3097232ec6c5c14119a53626663826b01aa0b64386863d14a60bcc1578cc49b073a946678469061633626b7c0330e2d12b609c8cba8593115c66c41f983e233046be81f719ae07e41fb81ed082e40e4665803d07f233140f182c9055a082c39887411ade06ec0db8cc9095a32f26b7ccd119a607dc65f856511ce15cc0e181c906be135c66442c983e207dc6608d7d19ae07e41fb81ed082e0bf46628cc1198e0b241578d6e9afb07e40fb8cc503fe037c66382c9055e0fdc66b81ed082e35be136888a9adb037406f8d63997e2df61c38cc690c31ac472f427f83e209fc12647ed99ae17c60cb8cd087b30e04664431d819e018a0cbc00d0087052c669400d801a0f5c713400d81ba01642298057008617c40068391199e218418e846916fa0f6405f81a1037a06ec66a8cc90abe1fb466381970e3a1a841b184f496fb114c5be486188a633642d7886116fb0ecc25e88c1827e32ea430c12f198e18e42d7876506921994132827119861ace6028cc08be3230466c85af10c218e43b283490cca1a84129826504e217c46618cc10b2207c435948c181ba114c18e83db097a12e465d8cd5037211bc5be431d81ba016422987631d66377c3b9831d032e331c4608d56832f037402c8b41129e02fc14c8cd5199206dc65d88870646065a18ec763063a11bc66a84b90abe1a8427a4d5781aa18fc23e48c18abe230466a4d558b5e105c4308e5d0be50e9e23383a69a9711942ea4bbd80ea2ef22a3c72719790ba61308cd68577097431e80d503fe0b8c2de84611596352c3a8877305e611f41b685470da21a3434782e90575352e2de84611d663bc41ee80131711352606a82e304be2bc26a2c45319a134ee5418cce926718ec2d8826105aa01540f1800b002600140f58cc5054a0aac156835705e632f43a88eb31dda21840318ccd193624cc66a8463035e34ea499c05f08d6072405f8cd101ba115c49981a3197d350e22b8cd09a770b5402a84cb1c56078c0f582ad054a331269ac54708f92e0603b84511f0d1c1641a8c9a8a8b2e042e14327a05a32ea185ccd7025f09dc2d782d90c7a03542298057025e0f743b28eb306920d643b985f30bea1c1423e873706163ada097c63d05b203542d7845300ae003409783b30eca3acc1a487731d6e17d423e830b86da151c703412f801a18f416c80d508a6015c09787731d6e11f42a2868d06da1b42097c38d1996004c003863d05b2035418582f3055a16bc7768ef1072e018c12085f31936330c2c88043025e33041578bdf198904be13f812e861716bc31e80d508a61d443aa8eb306ba21841d9832708fa0e2c1c885430856333c1858cd48e1b331c16c863d08a6094c06a8cd71a6a34ec3a982f3055a1c3269dc7650dea218400380628e1b2bc466181f10b5e0d242f985910e1a332c7018ab69a6b01841464d33870e32fa696c26519ad349e31c8cd09a47115c06782750c7a1b7c41a44d786d60d9c4ea437586d60dd2268c4d109ae382a685cd0b047522f625688bd0ca1342e3fc828c886314e4221442d885a342c2188cd0885b10cc2168cce89cf033c2738abe9a231adc3244d0d871a2182680c4c311a933ee33d867f03e208ca5f3c45317cd039e073870a99ef006c04b4ce585ee10d2670c48109de127266dc35706f532de02783d499670114091443f809219ec33e843e8ee310b455f85fd07c71dc420a83e2995f0134091443f873610fa55fc42d157d01a66ef86f300d132ae17b8c1288f33d2c23c4ca794a629341674ca388c612c2650cca31a9609ec6504ca384de09c46554c9f83ae15ca2bac1d70ae9322e0e1817898a3257c48c820714312cd61b3836b13a5096e59a825b18a2322c59a825b18a2328a12dcb3504da09cc12d8ca6991709846504b0d87862c3263fc609078e07ba63ec07f193d1e36285878c98d70f1c5534c678a5e142c3f04c5184ce09e41398d48882f33042cb8cca86d3105c1b48b82908b18344224c49821204cc27e8152978714d41e68bc30f05310e150815a98830b3c06d8096987b15c4617c6c10c91)) (q (ReplayFast.packedGroup 6 0x3acc3b98fe0827f00546c18cc2817333440108cbf08a6034c00a8cc305c2360c007402199a2114c00a8cc3001a06dc0de81bb193632f466a8cc9019e130c20c4015802a02e473981f9198e0a040108cc910f606e414c813e805332fc06e8c9a804302e47398015034207140e081d91976221c666802102563364014888883f30e1c1c08cbf037633220ecc1a1038a07040e48cbb110e2f1466a40b9802a1bb40ec80b91935076666b8015032e050c663827d0dc633020a1c0cd15c904fe0dc81b7054e32ea075c0dd1ac502e606e8447197d005607581430172005465d40b9849632fc0dd8cc9036e32f40cb80bd017207dc662815d069607640c7882e802b326c0cb80cb002a336412581f1198200cc03186ed1ce6370c0d081c10052221c09540159936032c0cb81a11a8600540fc8001000600cc3858cc105b204fa0fcc197002a032c0d081f900c6002452841f980a2065c0d080cb002a148c7368cbd05ca07046644143832e02f411d824b15a61eec0fc8ccd028632ec06e8c5d02a20e5c2838cc919ae356c0e484171a0233520a1ccc5038a06fc0e381350286332465e815d19aa334c1a584b911710f6666b827b193503ae0e281b901d5052e66a81c9037a03ae6e18cbe80d3130c1d9402184a601a40dd8021197d01a6664814b00d1028e3768e730e0101a664d8cc905ca370c65f81b7037a32f466a846300d200cc660827d01d603346634069836e221c12980690e0100860e08cbd00e6111c64d80a307b20084208444785022df21ecc1c919aa118c0e08cbd00e6068464d80cb014625dc1ec8ccc8147028c66b40158c2a02d41258ad3047607c46628cc100ea0b7c2118021002a326a211c32319910a9e1538cbc882307c466040eb81d601cc0d083230e15028e05e80b50172326c05182df05ca0b646628cc9198e07dc49281c50382072465f8cbb110e33546028cc1006609cc03186ed0dea39cc1a4824f08222f1c2d584bb199a334c1fa84171a4e17ca1ecc0731472021c25d803519a60fd466541e380be02fa093c2e304ce113c235846519aa334466780cf1a6a2e0204dc5af18220eca010c1bb039232fc6518cd4802b037400a8ccd07f20fac6b3401583ee331466c82df00ea07c42c680250b560f5c23080150766008465d81c517a9008606e8cbf034a111c0698cd0802b009425b85ad1976005426181c919a900566608cbb098633540f18021017e119c6688ccf002a326c1ec842319ad00561c8805700663a9404d875f024e0052014c1f7198a07c46608021005217343a98861199900a60fb8cc503e2330425b8029004217c466684c3097a3354669846f0d62134452180e28be311b406245b385be33641698cc70ea613422d6c1c5027112fe2338cd483d3114c019831d0dee0d743768e51019e07a466c86390b5e11f43898ea5199e119c2a18cd483d300cc18e86f706ba1bb4728846908de333c66a8ea50e0612e426184bf0b6616b46698cbb03d211ec0a08cbe83d302dc019831d0dde0c3c31b85dd0602198415681e90415172631c8cd68847037431c8c5d19960e346aa430b85020c2c66343f181ba34ca1ecc27119ad0e5e06e887a86e30e441ee4299864632ea06ecd9b01ba00340cbccd704e209dc660813f980a331a06ec00d01ba04fc66a81bd08d640e209fc197027d09fe3658cd8832f0034236819703f22a3a0cbc00d04fe33240a5c281186d04fe66c800d04fe1b2c664404387f23332006c04319a204fc6618cd701ba01640068ccd08da172466282db03d602fc14c81bd037606dc65d8cd5199232f425d832b1db6194209fc13f07f6334c66b83f7072d04fe66b8cc319b216c4171813f04a6052c6d08cd307b20a0c66386a10bea1dfc72c8af7048204c44998cc88297349c66b413f9986065c66c8cd70b620b8c0a5813f19a632ec13286a1064a091439f83710b62349c2fa43d99982105c5664197832e331c3f68ccd08da037402c83d9017d065e66b83f119a20fe40cb8ccc87e3330c669805919ae2d0466a813f197612ec6f682ad19a2065c666846d0b92253c3128cc5199206dc0f5832b117a32f21cbcccd001a334213fccd704fe17c4666427f80b203740dd80bf19a211b466c863908d6335422783f1198e09dc06a87550d42157c23e8773072e17dc33285ab04fe0fdc20b43f180b203740dd80bf08ca333c2358cd508da0a045eb8bef1bda19240a5813f0d761b546538cd3197611241f886a10976108a1ecc1bb07b1172623680dd00b2249466480bf05320b840de81b71976335419588870b921c6c71c8c011982253461bc381198d253614182bf1bd917262e4875587f2334a0c0c5b50b6233340c08cd882630354668400f8362014c195800b1d6e3b94778800f048d002e004800b026119461238e3f0ca11d4e03a85cd199a015c66b80c1016e02d43a98c9b01ba18946688cbf198e114c31f82d3055e09b471582f30eaa0d745c98be719a51d4e66b80c1006609cc03186ed0dea25343a98cc705a60abc1798ae18c7e33424a6ccd1129a114c22b8ccd0b9a33624a6c0e1197e334406080b51ce6394401985ab00ea2d345a58ae1199a1c4c20584b7002230dc05582dd05be332466c85c50b96253465d84c3025237ec66a494d929a04e261bc05109620dcc65d81a31b112b860708cbf19a200cc18e85ab03fe) (q (ReplayFast.packedGroup 6 0x6bc290871f0bfa0cb4376803b06950a7e0538cc30b7604fc66281eb089e015407b8cbd00e600e4072829f19b211bc2348cd5199e06bc0e58eb709961c9475985b90b7e2e0c381834d1fb10a7e0f5844f01ee32f401c8b890b7a1cfc5de8f7b035e0e3c66a839108ce333a09fc44f014e330c07b8cbd00720a7c0d781a319aa32fc237846b01ba33646668c9b0b7a04fa14fc44f016e029c661805501ee32f4039803903963cf475b87251c723acc14f8cd906e211942338ccd0b7a0e3c0098b8904a60ba4663802505560a9415f816708820c0a1c7c44f07b90dc607b8cbd00e600e422780a7198601540e58725053e336475b8eb301ca009466782ab068a2e0c66a846b199a16f41b8434b889e0eac1c8838f199a332c1fb8c9b19ae099c41a429f81ca0094237846919aa333c2d68b82835b03dc65e80e5004a0d8414f85f10e4a06b42378469069633520d6c29f0b7603dc65e8361014e330c07c8025169a2d2c31785ab0b86333466b863108ee06b401c8027177a1164328c429199d18c6006826104ce331c3128c9a8c5f18d414f434b999e2e0c1a584768c573a5466745f79a8a33322f8c29f0b7603dc65e81ad014e330c02a807301f200e45a68b4b0396171466a8cd108a611446668ccf09b2170c56745c588aa334214fc5bb053d11de5c88cc4848f19cc123429f99b203dc65e81ad06c2029c66180550072009c0128b91198a07ac1a585c5053e17f46678ddb08ed171603980391d8e350c7b944f588c2094c1858c9b1c1a1b9223bc6cb19a9029e07c8025169a2d2c12780a7199a0b762e385cf0ced029e5a58b4d01f20094127842d19b2092c07b8cbd00720f5c23b80a7193616ec27a81af19aa119c6678cd105ba1c322ddc02919a116b61a282aa89eb2d2c5a6842d014e326c66c846104a616ac03986e4814f0f5c06e80a71ac511de5a58b4d01f20094127842d19b2092c23b8c9b0616334223bc01f001a02fc0608b4b169a03e4012824f085a3364230824b04a616ac07b8cbd00e600e4372801f001a02fc0d781a319aa32fc45289230e190dee1f88c9a85bb3334127824b180a16ac12980a7198235bc64d403986f6039400f8025001a0b7466c82e505be0b646648cc5198e39945ef8357068a0afc65e8cc10496094c17a828119ae02fc64d803319a207a418e8ccd0dda11ac232803906d333545c18cce85bb0dec012824f06d211b46668469199e0e442378cd506f602bc0728b4d169616ac1ee875f1cae0b741a28b83085a03ec65e42dd804a00341558cc505ba0dfc664436986f6007c012800d017e0da41558cc505a6331c22387530d65111e31782fb04990da61bd8b4d16960da431a842d8b8a293a1b4c027068a0dec072800d01f203ec24a8cbb085232f466786350b561734666836907c7156c66a437b803e00940068cc305c60b5416d8cd9198e33141bd82a5072a18c21bdccc305c23324006837b05c633642348ccf08da33341c8846f19aa0b6c66282e1199202bc072834506ae32f45c187231d66364a0e1c457199e10b40e185fd071e0f8a093c5b105c6099c120873f06ba049a20cc5fd1989105e129800d19ae106481c80e1197e14046e144118e02384a008c1b11dda014c0148db5198a1bb4728800d001200441b982e105ae330c66384111936105c5298a4d04a6330466b841920720e0c0708cbe883311b40f48ccc882f16ac2e6840b199910461408ad2872f00a41b240038362014c0148001000e000c019812919821c747448a4d1ef616ac2058ccd0b9a33641c6c45705ca3ada1c2c25f03210d8e6668e0d199a0e3422983dd1d661dcc2e4847a854f119c0068625080106867bd8ccb00520684666845317ce0e3435486370c7a0f7425c8cd90b5619ac66a41a18aca068466a84550537355c66b41a18aca335c6ab8457034233620e1c029199e10b422884768343017c1c28cc91baa1ac20a5c46d0257003431240cb8052330c66681e517121cfc1ae80dd197e17245f340b981960d92053c2810ba9010e66b81e91981008616f829a802b01d41578e2a801f003416c8625198d0036668800d08aa052a006ccd10052005466181a10172003465f82a71936003c0538cc9038a07040e48cbb110e33542b1802119a612ec442812b05c61c741b18e1b09e900861538c9b0042010a053c00d10f5003e66880290042333400a8cc300e6029c65e81bf0382070c65d8cc919aa003c25d8754854f3344014801519860a9c0398001001232f40df81c11976332460386fa854f334401480b9002a330c0d08cd704ce3e1c1708cc9038a070465d8cbd03f320d43768e730c5500366688029002a330c0d0800d037206ec64d8cbb18de3322014c0cf01a600a205cc5ab002a330c05e8cd70b6218d466c402199a200546618453004232ec0e281b9199232fc17080d30172326c6c184b303b3099c66b413f84c612ca05cccd108a6008465d81bf197a01cc0d08015198601540dc8cbf01a6071466482e11d6e3acc0e38cd5017a1b7431b813f19a612e41d98a3b0b5618cc66c402199a2114c00a8cc30342008465f80d30172130c66a81c90386332465e888705c20cac039870a827f0fec66b85bb199502e66688021197e034c22980b91992070465e8a39027e33440108cbf017233240e48cd50ac6114c0698015198602f41718cd90766) (ReplayFast.packedGroup 6 0x2934660803301c232fc66880610182001411d80ef04a6105c662806319b2134437b85c919760d7423d84cd19a901a60308d0a80cf00cc06080b900c632fc13580e1198d014e002800d096e12f4256404384be04c401dceed106900e665d81b1064d007e25c8d8a801709ec66b4005800a33346a2806719b202842dd8053007632ec01c80e5001601a465f400b800a33340218cc3003e019c66c800b19aa2d04663808701ba326c6c18a9a810f019c66c80431986002c66a801f010e32fc06e8b411936097c663408780ce336405085bb00a600ec65d803901ca01a60d2888480cf002c66a85bb00a60014666803b197600e4072800d00ce331c6688069197e06943118c9b0c4a119c6678077110901a603482530016335400f8067198e014c0218cc30072001466685bd01ba248c0708c9b08ce26341818a3b04b2333c31b876519820d6415f84190c4d01a60028ccd0086330c2de85bb00a600ec65d803900d2069407b8cbe80cf00146668043198616f42dd8053007632ec01c82e900d2069465f80dd1936352466840538b760014666803b197612f466984b70086330c0058cd50072014c0d28cbf01ba02ec64d8cd904c62bc2029c03b1976010c6618325007632ec25b803901ca014c66c80a10e15014e0218cc3000a333401d8cbb00a600e42de80671d6e3acc778824680cf002c66a801f001a01dc6678467120e02fa021c067197a03ec0128b4d169602940438cd1001633542dd8005199a00ec65d80250136326c3118cbf008616ac1d98f7b0dee03e612582531069010e04d8c9b000a333400f8025049a094c3868a4d0086248a043ccd100ce32f407d8025169a2d2c0438c9b0136029666c842d049d026e0028ccd004a0c2c1254087800a333401d8cbb097a334c25b8cd1001633542dd8039004a026c04381a5197e15bc0528ccf004a093c0028ccd072216ec2d58dbd19ad02ee2378a42814b119c6e9409b80163354013800d00ee0004667836508ce108437b855308560d7481d408780a60cb40438f7b000e093c2d5840a8017019c65e80fb000a333401d8cbb004a2d345a584c30016330c127824b085a094c66c80a50262331c60282811982335c64d8033013502960338cbd014a00940058cc3049e2d2c5a680fb085a1c9c662807519b2092c01d8cbb036600146668039017502962dd8cc9000a3334072803b197603e40d984c300723b94050827e801704fc0028ccd014a33642de803b197606cc261803901ca16ec0058ee4814b00ec65d81b3000a3334261803901ca16ec44280a1804e01dc31540698e422b241f04067814201a4661803b197606ac01c800d0b7602943128067193502960b68cd9007632ec0d58073000a33340298039089e11a4237832d199e33547bd839109860f6a050c03b197601a46618325198e04c405080a482db16ec01d8cbb00d2330c1928005199a118401d8cbb035600e40398053065a3dec79e8e3900d2330c2de8246817713d4668406980d2009412740a1800a17da034ccd1014216ec2d5803b197606ac0398005199a014c01c8453065a3dec03480a7984e3352052c03b197601cc0d580e500721c2a050ccc9000a33346a2803b0b7632ec0d5807300a600e407281cb1bbe03e40944005800a028407c8cc8814300ec65d8053014a2d2c5a680a10176330c0d08cbd035600e403985bb1ee6395c2e785c701ca009c00c801f004a00341bb8345119205b40538a830ab60da20d0c0fb05b904fe01d8325197502ee01d8cbb064a0012052ccd108a234ea050c005007632ec012824f064a330a002c03b1976014c01c80e5000a113c235846508da33546678cd119b206cc03b8029065a3b941ae84bb19a60fd46658cd70c722afa002c0a11bbe1bcc0d08c9b000a330c0528cc702622b9466b40a5804a003405d813f207100160d08c9b0142377c379871b1c7200e40968005198e029405d41a181421c741ae80dd07ee0fe465f8cd119a6068466380bb02960b22002c03903b20014031412d84be0e14002c005047d028601d8cbb001a0a6405080ad036606940d580bb19aa32fc65e8cc701ba03ec64d81ad1986097c0968245114a078a096c03b1976039425b812c848b02ec6638039004e00345a68b4b018a16ac2e1824519b21cfc31e835d1c2906b605081ac853300ec65d80e5025102ee01d8cbb0072039400f800d017e189406080e1193632fc0d281290e16377c00080ba835b007c00680bf007632ec0728027004a2d345a581b3034a06ac66a8cbf197a03743888c9b05ba09340628253096e1ca441a413f9a8633642e6844681f300ec14c40a788d6119466a8521199d00ee01d80a71602333a07bc0dd15e2326a053c0f919b2117400f800d007602fc06081ad1992029c661805501ee32f4039803901ca04fc666829f150e0dfc66a8345035e39345c1429f81f2336422e801f001a00ec05f80c1035a33240538cc301ee32f401c80e5053e0f8a09fc0f919b2029c66185bd027d03e601d80f9004e2d345a586350b56170c6668651027f04fc00f800d007602fc06080a7198603dc65e803908b22b2c0d18cbf01ba12cc64d429f80aa01cc0d781cb0e4a0dfc1a28b82827f00ec0538cc30c62335a01dc0a7198634b40538cc30b7604fc662844f00aa03dc65e807300720a7c666846b08ca11b466a8ccf19b2))))) (q (q (q (ReplayFast.packedGroup 6 0x330c16a800f1936097c01c84b700ae1bb47288e591b06090400983de80af003c64d8cc701360056663803900160304059800f193600145a68b4b00ae333426784d509ba13646698e0b170a3354127888904a60fbc66c802b19ae118c016863b003e005202bccc7001603040078c9b00ae1bb456e8cc103e203e202bce51007212dc02b8cd5001e02842d58d0a8143117c72883b280af00e425b800b001e00145a68b4b09a6136c2668e0b114a093c2298ddc807300140068138802b22940ab400b801e326c0058057199a334400a803908d611b466a8cd9035206cc65f8cbb0282334c2af8d228137330c12f8131106900e602b8ccd001a078a00ac03900ae333402f800b002a330c16a800f193604c4028800d01363adc03b8ccf08ca02fa04dc00f1936002c00a80431985016e0d28cbe807333442e28cd50016005466182d50262003c64d825f00b600e46648057199a017c22b86b119b1016e02b8ccd000a003409c84d90b8a335202bccd10016005466182d5001e326c12f813108a6360c259401599a2017400582e7001e326c0068cd704f202fc02b80a5199a04bc00a824e80af335c02b83eb1999015e2d5800f1936002c098812f19b211a46678ea51ef61bdc572400b998e002c66b402995a63014167401f8abe1b7c18e401786521bd2005c00f1936002c2d580570136002c00685b10b6a33644498ccc8017002c007805b001a05340a9851903c2141c70280168017003c64d827b001633640068029003e330a014c029001a40e41f58ccd01721aca014c00f193600a404dccc30136293466080b9199a028466840b9801e326c0f48cd08053002c66c800d003f02fc171800f1936113c2dd84b3199a11ac2328cd119aa333c31c8b81024e06bc0da81eb197a3324662835705460794660400b801e326c0068cd1017e00a4227846d08d211bc6668ccf19aa3a9403b8eb30016015c38b80331982293400f8cc280af003c64d826704e6330c5268cc0801733440078c9b08d2333c2368ccd1d4a3dec37b8eb300ee11bc66a844f0052007c66185cb00ae002c0314057801e326c0028b4d169600d40198055999633040f8839c803f003451b837d1991003e0068059001e336400f8d6d07e2331c02a8629017d007e02b8ccd19ae037465f80b9198616d400f80b70182037c3188cc719a205b416a845301ca2ebc565401f80ae333466b80b9198616d40078cd901ba32fc02c800d0196007c663813f19a202fc667845308de0e4466a83dd1b8e11ea00fccc300ae335c02c800d04c202fc00f8cd08197335c31b805515c2331a02ac055060502e602a823a80af003c66c814b198e015c06e8dd5197d015e0078cd908da016400680be801f015466b8059000a003c2d585b10b5e330c6668a53198a334401484570c72015c660804103e200ac1c583990742332c3b88cce80af335c00785af199a16c466185ab00aa015c6be824c80af335c02a800f0b5616bc6668cd10b62330c5298cc501ba32fc00683f707f2332c66985650386119481c400f99a2003c66980cb199a335c0978cc70c7200a406e8cbf07f6332c05c83631d6633543b982a701d5003e095818d0196333466b86390052118402b80dd197e2f9c3b9835d1d660f741d98391096e12e425e8ccf19aa32ec07b8467001e0cb2095c0cb199a335c0978cc701be18e401484610c2a037465f800d0baa40e40958ccb07f6334c5f387731d660f741d98391097212fc667412b8196333430a85d519ae00340978cc701be40e431c802901ba32fc05c83631d6633543b9846701d72afc66740cb81960fac0658cd719a218e406e8cbf08d633542b180eb160e0fe42b940eb8c2a032c66b8cd10c7203ac0c080dd197e11ac66a856302560684306860912862bf410182bc8343185432486d506822c220c0c0dd197e11ac66a8cd10ac601541f588fb11d204ae2bb86d9185d03ae0658cd119ae18e430a805505ce193407583eb11f503ae1738cd119ae098466183eb0149032e09580ea80ab16ec1f88cc70502330c06f8cd701ba32fc02c8005001a1894227805501560b8c17082db19a233646648cc5029604fc2378181199a333c66a83910ac60f743b1831f1c0e152c290854680ab335c00683f1198e189422782811986094c06e8cbf00aa33640a5846f199a33542da81a91595015666b800d07e2331c312844f0502330c02a82831982094c06e8cbf0b622e3c77881a11d6e06a466a8b9308d633440658cd28343335c66185b10c2a01dc0c68d4b199d05b616a84530b6a355c3b98eb31de21a9209fc4690c4903de65f800d0352068c66a8cbd08ce17ec2a940e581ba32fc2b288c08173114c2db401f999a330c00f8cc1017233646a4837a803f0b54014844f05763364234846f199e335400f8d831595007e0d481b3197e32ec06e801f193629cc38140b985aa0b9c2348ccf08de335403b8029089e095464d803308b62a640d48cbe802b0b9c66c8469199e11bc66a839100ee015c014844f047207c40fb8cc1198a0b4c6fc80151e7a3adc31f87491d66218c1ed83dd0bfe13042e040a5998e18fc098846d08ca3364667824f03e207dc6608cc504da16a2050c06919aa11540148a4d198200cc04d846d08ca33646678cd704e618e403184e70dee332c1ae847d0abe383a034c46b00d2026e0069039010f) (ReplayFast.packedGroup 6 0x2dcc57742e985d20cdc19a88dc85d322a41a08a0a85c7045c0c242db87060e1c68b40af815e124c6e742d785ae28a41a088ae85af0cdc19a88f6859f0b3c19a834110a90b3e4168337106d0b263098dcc858f13bc27988d28577240c177888e8563115c31e847c855f0514701426f84de2f720dec57b037a15c2153c3251a3d0a8e4eb8378853f22b445b84f3114d0a6e36086b909490a6636c85310ca6112406d827e84531844114821516c10a06101859a84ff1124738844284e7144c016426d82c23c52114c1fd0ec208a40f7426782c20d42130ce531071097e1b386c684b3083410d802a84ab123439e42519042091e562893e848b0d9c795424186de3c9a11fc3371405045e0848117005502be34c80ae8353144c0d4405b8d32016a11cc5350ff908c65578ab4818700bc06141f98a322eca0fbc699155507ae27c87c4837f06fc71641e9934624f20f2cdf302ed036606c8bca83c7012c6fe41d98a6234120e5c6d9136d070e37f8c02835f340c5f0414198a606bc60b86d50281070601181b58c261d5a0d9c67b168906be355899a835b101c2e9840483571b5460b4141938a05044d8848b0dd226fa0d4c117079206120d2c3b702d5068e0898156834314640ab41978702190a0c0c21d161905b61f68699091a137a0a6c6951bd5052e29787448283146c62940a38422028a034c67d00d104fe08081888263313c097c32f067a28d2096c12d1636187c58e412d8c32186c58c412b80fe0af2093c3c3174d03e65dc865281ef14d40b540eb860e0c62072c1c106f902ae0888156814f02ac05340dd88521112065c31d08a62e8a05dc3af094102e62978119046e123c2488a3d02cd02ce0798176812f011404b40af8a0e0b1a056ca5713c902ae1328ca0814f328413182571949029601280190461028e3b081ec814311cc320409b8a0e2652043c60b0db236e2034c6d90e85015608d805480cf2a24674876116c230e2031c6bb0899016e2c583ef0ba1015e1f68b9480ab08940b3405383be15e2001c00319de33ac1578cec808712345a4403982161f8a016c3c115d90056336866f0ed9004e277885c8023084c64c400f8d5e0e92006c6131079002e44886cc8013184410e8bb4800b11540da83728007000c6bc82b31aa1000e15a82b11a9d00060098cbb0006108c01c8cc3002a004c65d800f1936000400580c1000a00340048c05198200cc2d98063198a1bb47398043110e1042004c00f0012038c0054003802632ec0078c9b0002002c0608005001a000c66382d305ae33146648cd715ca010c37685a51979000e01c8cc30002004c65d800b000633142d986b28007000c6648039198600540098cbb001e326c00580c1000a00340fb8043197a148c0168033198209f415f87e88007002c6688039198600540098cbb001e326c00080af01560304172800319b2018c37680111759010e1ab817c8073000400682e105b633246628055002632ec0058015001e326c06081f8802b003c1ec40098002002c0708cc705aa330c0cb80010016038466382d3198a0b6466c82d5198602bc0098cbb0012333400a86ed1bea12dc02984c319a602ec66a400980020b4c66282d919b20b541288cc28003000405680131976002c060800f193633446e88d45199a003c64d845508ae335466c85cd00d100060048cc3032e004c65d805700b6002c45281cd00ae005437b835d0dea0d243768741002632ec0d58cbd036600040048cc3008600e4663800d0e4e33140338cc10ff216ac66b863f1aae19942b4406783ce168a02bc0010012330c0218039198e002c060800f19360144736802d006a00cc02b8cca80ab336c65e40098002004c65d8043001206cc05340099a5a0024005404380ea01cc2a38cc48073004c65d800b01c232fc0d280098182003c64d80510e5d00060098cbb001603040078c9b199206c40008cc303b21762000c0131976003c64d800b0002331c0708cbf199203046028cc1006600e425880630012028a01cc00f1936301466080330016004c65d8cd103620304028825315a633146da8eed072d00060078c9b000209ac12f8055198207c46614001801603040078c9b00a2004c65d8cc90362000475b8ef106e61bb401c8cc3065604b201cc013197633240d8800f1936014400580c100020dcc37680391996010c016803300af33040f8800b0166003c64d8005049e16ac015897f0732333c66684b519ad010e0098cbb199206c40078c9b00a2002c06080011cd900e60078c9b006a010a000ccc9002632ec03a80010012331401c8cc103e60154051804280ab003c64d825304be092c6614043801603040078063193500e6664800f193600240098cbb0362002c0608323025238ec56e4013802600e4005800f1936010c66180870d32015a021c00b0026038401c800f00aa010c7288cd1007212dc2298d830765015e0218e510016004c01c84b7001e326c5a68b4b010e30142d58cc10066015c5c284d5199a15141d940578016003c64d8013010e16ac66880e1007212dc129871300ab055c2678ccc808700e4005800f1936004c0218cc3010e1a6437680c1016600145a68b4b00ce3eec02a40438dda003c64d8263002b1c1400540138072004c66684d919aa133c669800f1936331c00a8cc300861dcc66884550abe0a6a009ccc7002a)) (q (ReplayFast.packedGroup 6 0x73c4e98a1d12320d4c14a8182881b0e0c1b38b350fd62ab44e740e5820610340728de4881b1bf4081434d875e2da20cac69d059e00140ca81031c06012c5f281031bca03940ad4195832a1a0c34e82d70bda39842a24195800a0d34206819486670ccc4b9440d8d3a0b5c2f6897300a71e1c029434d9ece040c701804b17ca10f20cac2e703290cce2f684d6832b1a7416b85ed12e60cdc2f6819511590b4e45185ed13a90a6634184bc837b196c2ce40058532214c64e83ad1a9a07fc2d58637068e094c2c885f30efe1e0420a81bd02820cdc4ab88390f721ed4482807f0d0610ec67c812b12fa0354207840d08360b4c5d580050d9d06f60de82991a9a109c0ff869d0d42128c6734299867a31541a38299067a0cdc28986a10666351c1a6886d097e090c1f583dc8667073c40e895c837b1a74199826081631b641a6886d0a5e06f453e8b3101622fa43378675096912fe4368d2f0c990a6660e8299067a050419b895712c22414493895c8947040472d84c085330a643058535078225e42268eff1506100214cc69d19ce0cdc2518299075a0cf40a088bb12c10a661a385a51dfe101c20084eb07da0cf40a0896112b6160425f829912bd128e251833d1209128e2518839040e213a251c3470b2e0cf40a089610b020a6462884f3155a128a2d2c445150626ea2cbc59714cd015e34c80568b47246c2f6888286cb0f041b289788b1727d42f688a68aef28942f688b28adf1a1c3448a048acb0cdc4f4455f866e22c206dc60d05ee036c6e4455389220eca2a6c69d0261152e08b8a6c8a8f0584592454592e61b3a251c49d09461204080895a89eb0cf44ad44318c120b8a0cfc03f033d0ef61de8b048423011c025819e83db0f1c285878503da123c2488210844701bc27a415f88022b3c1d1843102be1112108c223042200aa232c3a507a50d9654183fc83df18441b241ed83da07bc33a84648a470f1c291821704560e942aa452383da059c27fc5870b12043a27ac513080d12c66d785ef058f0b1c25844e78a9a36ca268c4ff10110f4e08b8a7c82d300641e984d1077e19ec0fe86750ce219b40b4410d821a2c2a04fc4f9013e138a10ec2f7043a2d7a06dc21d01b60b4226fc3e1085207f226dc17104510b8e1e3851305c5027e0e4809e89b3141c60c40db9f46036c4d644d587ee1eec5ca40dd8c12111406e844d08d21aec59e44d3812a3b244d642e3877e07f433a858905c513460f7826907a610a2266c0dd18ea1112021c4fd0085130e05b80bd03c112b6624802a853312b430584c30531027604e803f080d0e76357839c89970d9c63144c98db21464121876f0ba611ac2368c3c898b12b430587c90531130e30a8b7e8983040424f44bf8d0604a225ece610d9d12e630683950ca512de289824280fb02d403e44b58c521742259c1cf106512260b08db68253150c3688569034e04a454e40538db2146402941298ef612045d08489098a131c0948de11a19014e0298629187912c646284f1118d014e28c8053193e02fa257c04f009a059a087c121021d08ce1658233059912b636c883e86e70dcc70144a78db2129630581cb01f211720f1c6c10d76192a0b4c1e302d1124e17b831e87af18a41f585d48347076c0d14125824a0f5c264417b81e605ea087c10f005511f624081fa8307060c15c447b920e15ca23bc161163d119e10f89d887b3380c1ec810288cb1b040b54463892610b2230c47316d10dbe1b78a7a8173143c05c445f8a5e117a12ac4f704a9117e27b857088bb1b64298857a88b7183417b82ca88b318641c741bf8a66076c0cc81bf02a108ce023823285eb0bd405f437f86fe06720e9c15702a6074c09c40f582ee02cc052816680b3016407a445180b2320a171c05905c502be02c80ae83c701640f1425980b2096208bc059022d08a602c822881f3016407c444980b238c205cc0590171111e02c8982885b01644c5442980b21d82211c0591191108602c8bf2883301643c8439f80b20e7a20bc0591551019e02c8066882301644e843f980b2245a1fac05912fd0fc602c893687df016444643e380b228f21f0c05916c10f7e02c892487bb0164491439580b20e521edc0591bb10f6602c84ae876701646df43ab80b2370205fc059017d00ae02c802a874b01646d643a180b236c21cec67f010d0e5e24084ef03f509fe1d78be10caa166200ec27f012a00746ed438f9526190a1c2c1ff1739077602c81dc81470164051437f93c2067a1bdc059196600ac6d68377877603da1b9c0590236243a1b2c22705a1017e30b86c480bb024c30982d080b3016419b833d0f6e0174702879480bb016419b833d0f6e017428981191a0d017602c83370fa22e7c02c83370a32141c3eb88650fa501665d4805d00b2200202ec507173d01665d4805f00ba0164346836510462cec2ea436981fe127a02ccba906d2207c3ee805d00b20cd419787ad152a1f2a1b4c57f17520da43d6833b0bc21f2c1b8c86b0fcd0da602f805d00b20a240ff87f70b390d961b587dc86c70c946af432386460c8468943598a5e15c2153c2a71ad10d36297878c86970f1c2888deb0d721aec42b41878a6e061a196c66d0cde14443b640f58cfa03d425381e286571af468843298c1e2ed2193c2eb05e2254a18fc60d18650c76285852f030d0c2e5818b17162a) (q (ReplayFast.packedGroup 6 0x15e3a580568113022434e81730bd20b5a044c195155a083c28c8005155a02242f4806f0d42049411f420f832a146403786a1000a083404481258ef62e8407f83ad02a60494201420d866e28220cac06d032a1d2c1068057841e015a106c00500da06543a584b1041a17bc10cc74b130a1d2c34e847d05d1083e125821702050836036819503ef1d2c0028d9e832b1a740b985e905ae2ab40b98005011217a403683371432280c29587a082e700140ca833702e50656002808900da2ab419b8005072e2822044c337011101b603681950bc6074a036c34703ee01b419e81ed0a2e2ab41d6833712b233844ad41f7832a178c0e981f7032a0cf43508c55066e257c4ab84730ad907ee1e1876e805307ec01489f283f713cc27889ee83ef214c03641a5944e177c5164195800a15320b9ca270bda22d2057ca1f09e2282204dc69907da026c48483b5078a00ac09980ae82d327d42778a0281c71a1c3448a0881af08541258056811b055c0788154811327ec2f489f480db001434e81310bd2299a009c4f90f550016002801300da040c1098225074a105c1db855480db0d1c03680130a260d92036c0130252001417b860d0ca61aec0098aa50436083402ec3a50a2608dc28981a5022d004e0368013000a1f941da805d068e040c109837280bb0034049853905ee0174622820d04b2022414c406d80da38140094089804e0064208850102e605c4151835f03760b0c0cd406d868e001410e800505ee0d4c5af402989de2802009c0050c1a004c05a80b709721aec014808d1fe61132014c013016e001405a82f90c9a18d41be860d005206543ae825f011201b434c83ed03ee175c1ea858d088e100406b82cd03f6380a036c013000a0be418f80b7016a193431a8029032a1d741be860d0d0601b4199816880db02240ad8103058601b40c080e3028e380a044c22501120b420cac3470053001450380288303101420383e707a900a600280db00260be4306802906a60a12014c013000a02d417c864d01b618541be815b051e0dd2009c00503020864009875d0329004e0028013030208643ae867f005202f41be8f5907ae021c569824b02b6163453c820e843306041a341fb81e62e42014c005030208b4002801303020654306862907ae19341258cf700510606002801305ee036c326806f0c5208640fd4013800a004c1a680db8012060406d42859cce0a121baca67125a311a1a9c1ff0d3a299c6738ac517fe311a1a6c005002601bc10c81fb00261a84037800505ee0864326869d19ce268c1458bc90b9a1fda169ce67050d0a6617b860d05a20b3410682aa80270014009822d8eba0d1a0b9c35b02e602fa009c683000a0d1c009831f05320ccc002860d167620ea009c013000a0d1c10782d30c2a08b434e8a9d05d10b4e3268299872a15ac5cb810282d305a4116425f95a6092c10982ca841f083c116c69d05ae17b419b88ac841f0ccc34181698d3a3c941744013868e00143ae8005068e004c0ca4137844a2762009c50707da04dc00980be826f0e84109810281fb125409b817301f904d609a80e91819057e685828a821b1a142b740538c1214dc40d83c702d219d40868428800b083c0298609000a211c1fc821709be009c1f8408f87c22e9a002c08f000a074c62389a3128a2b12047c20f00a6001433d8609161a0f0c04781270ce219b42c4815f1c0a08b20afc76f00de141c0af420f80a6381410740dd8a0e1df2029c00501ba1b6402988310c1220ec0e2cdb308da1464121898e80a70374107805301720464378816680a7037400284c5041e014c28c876f048601ac1cc83e313b20f52029c005066e0714029420f800a07ea06ec0dd08620014107825f01ba07840fd425f970e3902107c0dd041e206c1e386750aaa0d1a107c005032b1a740ca40dd81ba001407281d310b2311a0fdca670bbe074e19b833d12c507160728346832b0b5c2ef85ed0abd03763508195000a03740e283370c1233a4033802700320cf40e9896b0c3e105c0a041d386ce0e7c4aa41c5838a083c19b856d10a1037606e80050d06074c0fd820f8d060dd40e286d10d9e158c30a8cde83a71a0c0e985df09ae1b3c30f88750ada2bfa0e9c565066e288c48e89f7069a214206ec005032a074c3058067161a0f0c013804701b9074e34181d303f7177c26b86cf0c3e388a0e9c0050d060dd40e283d1066e28420e2c33714350656002833700a70d042af8973149622ca023c04709a50016002805318f2014c0028183868e04a603780ab9be6044c28983090922074a029c0050762014a02dc06f0155014e02d800500461a7c09480530206083c1b983e71b5618543678811153a2cd202dc00502520fb402986991212016c30a80230d3e210202dc05b06e504a60948053800a008c1a38053193a35341dc83f080a70ccc02941638392071427041298d3a1a8434f8ce7015a2ab419b812909e9014e19b85770b460b4c2c58a490cbe1a840fd40138d320fb40b14005800a004c6a68c9d07720f2c10b84168027004c0298683000a0cdc072884d04be0f4442540538306004e0ca8005066e039405c8aad0a32014c25384d710220d9c4e580131399060e00280e506a61a840ca818307020a621a9c005032a039417386a10305078603781190a26055c0a981b903c1060e19b840d0712) (ReplayFast.packedGroup 6 0x21fc5178af504da297a0c2cd7104ba361201ec03d1465032e01780ca83072274231802a821b05ac36081d081c3033c41a4017802e276a063c2c306bd01e603c825d04c632b203ccca904ea358202fc05f064a0c8468d405f8fe2359201ec88114c6099c57c4029857e378a00ec8c3081e2392002c03d000a0cdc00e805e800b007419b803d144a00141a088b300520dc4515405f86821d2c459403d803a311a00fc6190c3e28b200ec01d007a01e4002874b003e367a01ec01d000a1a74098801f8d0618640cb8738803b00f403c805f003a1824281801f0d3232746a684d51011007e619883b0db2071200ec1830d3a00f403c805f07621b6431b850301c20014063801d132e10d467382511346094c241840f1b3236ec037809d196a365c67a802f08aa007a063c0790d3a07ea02fc0c701c201e419b80050d3a04340c2818f0d460d0402f874b114d063e03c80c7035e00f20c2c0c703071d7403c40c781c20cdc002869d09ea031c67340e180f200f4070811918cd038634e8435007a07b403cc079066e1a7407082d70052288c2c1861f0c06292c147836102b6135a0b6c849139a27c40b089a081c3066403c405f89de0ba4014805e818f1a1c106407994ce00f434e8435000a2ddc021c3ad0a2d00f601e8337008601e406380e109e605b41a088ac81c3031c01e804300f20cdc00283410d46195c342849f01fe1f3c42988b0818f00f40218079066e038400282090682063c351407980860cdc002869d00f2060c5bb83ad0682031c275876f053d031e0218079030600140638043000a01e419b818316ee0eb41a0818f114e1a8c275876e818f2cb435181ff0cae0da40b340798086083c01e4043807a001434e804300f202b40fb8ce70d46031c34283ad03a61614582407980860cdc002869d14ce02b421a8ce716ee2f841d686850d0e074c59b84f480b70eb459b4043807a0cdc002869d00b6010c05684f50d0e13c4351405b807a0cdc34e80ad00f213c402d407994ce00f419b800516ee1a8c1d6868700f213d202dc6ad09e900f601e8337030a016c0fb82098d3a0d043a5829e831f0cdc45380291781061601e80051be20612086c6870d3a0ba4014810c830b1a7421a8b7109d60f1c3b7403d807a06140c78183866e001434e82d7030600a45bd8a22831f066401e41859be200f20c1ca5b13e900f60028211066e060c002869d007a098419e80ad086a2b1453381cf120a2ddc03f83ad031e144c03780ff02ae1eac0c2815303722b5a01ec3370306001434e82ad04c20cf41a080ad158a299c0e78b2d16ee00f41d685131346103c3968e371b4a0b7c0f3895b04121eac39880ff0e8238247ad4183800a060c108c69d015a2b14533827f19cd04a6094843481c30464070420f823209ca106c4ef0d450076305801c81ef13ac723407989fa123407b401d8a0614c422e81cb03be007403c41fb843a10d20fbc69d015a13cc67341d98c1e146442983c303b237345678eff07fd078608981a5022d06be0f0875d035d078601484c8835f182428c8c331ece26346f68625180505a62c085990e9a1982070c3cd02d203842a98bce834b0a840d1c35f0ad602ca0ccc00513d5035e00480d6815f038c05741958fca0fd400641818a5e31aa02fca09140a017c48a416d84422c3201cc039045105a63c184ff1785046e28781a281ab03541584105806609ba076c0b70841038e2c383bc81c3123c11c40c789e606ba05cc6af0845007e067801e8163074c4e140af87e2040a044c6d912d901a6306806880db0774037851907ce0ed4201405780de0602026c04d07a900a6503874b00ae00a403686d900de1464063824307ce119c25283d480db046428780b080b700145b8405781ca015c556806d0172038c00286a300b613bc106406d81c600143518337015d016e0b689fa80af00a402b80050a2e2ab41d686830d460cdc0b48ae713f100a602b8005155a1a0c35183370051015e63c800500de03b405c81190a2601bc0a9878b037219fc0f080e105162ab425b8ad705b9001600285e30bde0cdc02d805711621d2c0e9405780da046c02d869d0112015c21a806d00b6046c0448519020901b600285e300da06540e9406d832a0d1c08d833700b606540368aad005200240118005183a311c19e8009120a256c4aa8ba1052a0eb46ba8d9c832b046c00285e30bde016c19b874b116222cc5ba80890046220c45183850205046e02d8cff05c6046c036405b866e00142f785e30bd2288c45781990a32065404481db00b6299a0cac199066e00142f785e9115e28940ca80b9140601b4485830913ce283c23f8c9083330cdc00285e90bc6288c50c8199011238145334199834a001419b85e9144a178c51181991406295408c8273141e247c4f341a5866e00142f484f309e227d40ca8a028333123435684f91c5e279c29e8b52832b37cc6f8806c82e7186454e411b8a26046436087e0820b0654082829b00cd015e29981db02220664387811b0a32214c02b8b750132216c5514005800a1a740988e05000a0cdc0fb81a51be205ca0fbc0050d3a07dc09841dd882e00940ee40dd80de1dbc06e83d4834314640fd419580de076c0d0416d957a24bc5ac8a408237084408d8166824b13e40b6408980da022402b81250bde1a8410c4125800a01b4044874b1b3d)))) (q (q (ReplayFast.packedGroup 6 0x298404040c3834601e44b98057062201046b28d31002e33c406186f30636041402f8342820b25cc02b8cf10e0e29840c280811c020ab47b386a6802f3b245238d53055a005c082407b819a0b5409d86f91a3601ec692418980ae06220d1c0570082068c0a281c91aca09946c641c980820e0c69582651a7d068e02081a304ca098c65c41a3995209ec6b8418580ae0b3c3cf8a6080f3015c0ad81030052380c02b8041030a35fc6b0832105c201e43df836d028a04ec6568d191c7a033c6c0407980ae01047018079031305143df418580ae0d6c0ac8e0301fe01040c2825d0f7e0e1c09d89c900be06220c2c05700820e046b24057808214041bc81e70206093402b818504ee09946b0405783ce0de47028e0300ae068a0c4c1891059015e0f383791c0637c4081804b0a02317c05f83df03e6072420b8057047614242bc80a9800a02a211dc50106f2079c0818c5f017e380c02581f3082e015c0e48df10476001464f80a8847714041bc81e70206317c1ef824d0dd218cc11d8123824623fa126cb9702f9079e21a850903ce10d462f836100821ba4319824d04b6321c12bc89b065e22c2126c24d0676095c30d8435066a0a444b14257992a112a126cd7304ae093212dcc95113d09366ae8bf51ae609746c3423b9b0e0e1c6a041e786fa029e5e981bb02a9010602082910475010621a8e210205009e4f9832f066a261c01888c6803b010400e89c10b123534013824d014d010658680050d5600744808d4d0611007658680050d560104480890303ce07b400e8b6283cf1aac5868005008224044618903004e239455884d111dd010602080271515010601380410476096a020c2ff0d562c340028027042a2d442be858503da093405389011206007430b8600804f009c35581030869009e02083b9004e0ecc355843480831aac013850707fa0f941d98434804f1aac0208435004e009420b41238c36186447c402183ce0082064c3b30245020e0648479010509165c68b8b0d85042e1b38244818f05c44d380c702150bf6207861c855f195c1e841ed816207b401888fc83bf23d447388d502e623ca0e5c6d90ae21b0432982af03be00c436c835903962fec202840705fa0e64257875d07a90abe0ef82af0ae50c7e42a810113f9077e36c85710ae6077c64f86c1064e0c7c19143278926146c21a432385fa30ca18fc893048508de11b8c1e854f0c8c153431d869217d2102cae9063a23c41028910863b23dc478894a861b225419788a886170d9c45f40638d72018a0c3c4d516d5012629b8621030e1244024430991fa007469e42458c321874369852104890c0e5198309060627b2184ca33052a1864301892d0b0628a44298a2e86070a543bc840f142d01b630b806c85f3308c50b8161176d080e103820312d200c445b403786f200da171c2070d910b7e72282b6805b142c01642dd816a0c0a16dc03115a605f20fbc1f706150b4e5428aef128a2c52166c12d0d9d0b1e2998113079a29aa15dc2091ece26342ad42b196362bec546894516390a961c18c7c853f160c30142998bca0bb440b40a991de02a440388dc850f13b4403422d8bd61a2c30d822c850b05844d5427f82c23caa13aca45007909be29a8442846b081c128419f809608d208dc52f03b6044c0cf811a84cf02f431a425f82e20d7a128c49b0b35092e1e08516829714c41e0814b0a161e1418e857b074e3c4c222423f804e118a11cc06f0269065e30d8197190d08461088f50846f0cf419b895a845b15fc43387e68147006c0514225891e0dda110c32d0695027e246809e808b01141bd416781d21562085c10b02cd022e11085e90115088644585ef1291087e17b82d28423011410841b98a6e0fbc1d2802b095225d209cc15702a606e409c421b8986054210cc635072a1932108c2ab0079083e534807f1261075611581d4841b0c9c15d42098c1230ca06cc70901b2053a0fbca8515de103c58a40f580620d7c2b580f483db0cd451741dd8062387408141d5842e023a054c2c711de237427688ce811f10a4047404986fe012405441d383aa06b204cc40f12dd012602480988167356405981c5854a15aa0c7cde302fb056c2b5837c82db0bd41434135921a300a04cc09906fd039616d838706c5037668783251a51026604c80b502f901b62ee838e806338140188a0701c9015e1f281348063281c018403d98820b2a018c03d0a361d2c036803d06f2119c33f8057010e182c0ee8037000a107438c879f1dfe00c202bc467007a37c403680570a320374264406d807a063c0b6803d08ce01b20b6c74b007a146c02b816d09ae071452c8b170a0a2c4a0e2c3371446321c513418f8a360014096879f12d607b20b6c057007a37c428d810303fe05b40c78a81038a0ebc2ce857f10fa2974579826d1459071655c8ac082db167c2cd87e70caa19745f586a302da125c1d781c516ae15945f541c58d062fac34889ec80af07146f8846700ad071628c803d807a01bc374851d0d5614240e28c03098606b20d7c24f051100f608181ff0442087c03780050f3e074c01e81af1176141c1d6840307ca07720f6c005025a34e451741d394b228a458a830d03a505b619b816c83a72964524894a838b07140af41af912206ba0e2c0b50601002e370800a835f1bac368419997b602fa0c7c5dd0bd2) (q (ReplayFast.packedGroup 6 0x282200fc0d100c2007c37489e9045a179430d89e70d8a1d74489401f803e1474064401f8dd2034c00f81971445007e31b86e9045a299400f8a2a81930f0c582866d1bfd018606880c91be21ba406980d9032e288c1d7806081b3065c4fb40d38bd6179451140c981a2088428e81031b9637fc11586b90cda380c70281fd020e0ee406440d1867603444b486e90a3a258c28489670c361aac28d895b153a05ea068c253068d01de1138b0c80eb0ae4217860480e722445cd81ec80e301cc038833d06821ee401887a680e70cdc038c07700e21ecc038807700e61ec401883350f4901ce03b8071065e1eca038c07100ea1d3c08480730062034419c832f01a606ac3ed407381fa036403981cf02121ea2039c0fd00e601c40c540d980e201d417582b880ef03640848115004e01cc40180770a5a004c3fd41158ece200a084c0d30dae01cc03b8075022a1de460d8109031a03d40a6880f0a1a1cac3fa411580e601dc406872b0a5a14a43f987ff0a7a117a084c07300ee01d439b8c1b100a0634395869515d61fba07ec0d901a21e7406986d701a21e6c03980770e5614b43cb829d0f31036606887350ed61e6a069c07300ee01d4409896f1051034606887df01a20cbc3e6803101a61eba068c51b1bee03646fb876b01a103663ea832f0f7903463ec80a7865e05ea02ec013004d00de0188c4e80570a1c11b401b94ce2fc200cc28512e1004e0098223091a004c55386bb0aaa034421a40138032029c0098ac318861ab427c8019000a0f1c1d6848d003600ac59980370d2e07b40b184351bae01bc158860d043d00de27c848d00562ccc6f986ad0026006400281a9006e19f42718a450a7a00f435c860d053a07b46ca82b0805737cc27c86ad0026006424681a9006e19f40158a451c1600f435c86c114da04f414e8289086900ae34b84dd048610d200dc05d00361a64015401b966237cc3568019091a04ec01b867d00361ae408a405d966237cc27c80130d5a006400283c7075a00dc246867d166600ac26c84e509c6006c70583f70a9e1ae4306829d02da179c0e4402b800a1a0434b879f086a124c1664013876e12341e983b70a96006405383b7091a06a46f984f90d5a1b04255803d002604cc155821b026612340d48df30d5a13e41ad80fd01b20b440a882f5072a104a00cc0a7076e0f1c1d6848d035237cc27c86ad0cfa07fc015835b02b638440f982c5057e07840f28b3308ca017407e80190d761a5c00281ed029e30341f488d10211053e0f68f050c9e042636481f6805700dc1db848d035213e433e810903ea00ac08b81330412054a084cdf309f2083c099810914ee322c0bc8c0d036e0fdc0a7420f8d2e0edc24681a900560964109843482c728a45818aef06de2962053c0a709f2058c1be41e5817200aa053c4f907ee029c1fb83b7041e00940f282a2841f12340d484ac806f1ab435786b5154e126401b401380260f24015401b8422006c13a420987ee0fec55042039886008a0f3c57f0bc20a0205cc1f306aa379a00cc0250032163c05c41d180620ba20e5c5e903d907260f68bb105a5070e2a086d2830722d46cf8903030623b43558c5911b5034e19d80d2808309ac0204187830e2ed2051c0250145069e37381c281cb0e0c072409f84aa027a0c1c51b1b3e240a0a2c6af0b0a19ec3088215028a060a0d1c28f1b3906261b58a1a830b0afc329417f8b062caa0bdc17b136a1ba40bf89b3135e2efc4af417f82f606ac4da417b8d3a02b20bac175115a0cbc44b4175866a0cec4af414b82620c4401880d3120500d61e086ad0a16052c0318e251e2611ea017c02f006a33ca075c0eb13b9025604a892082cb17f40a04155841e01fc6044145933a09a207ac14501ea15e20a2c0f50c12051441d820908de18d46a6858504fa0a0c21c8519026905160a286090db205540ba81650c121b6405e8db316ea10d20bac1450c121b640aa817504ce33720bac6d91bdd05960a282ba82ab241c1ed41458c121b64273854f0c121b641ed865301be134208ac52f09ee15ea082c61f028103e618f896881eb146430486d901f2182436c81cb0c91039e2c381d081a70cd404040cd8daa10d2061c67b164102ce0b28434812b080c514408192d20204514875d012a25a470281031c06085c05940958eba24844ee8e030206045408382170606023c51a408192d219fc45b87df0102248404a89dd0d5e040c6f883d9026e07fc4fe8a330b022ffc2cd89ed0bc217ac0f68a35047e0e7450580791441025604a8a3505e217ac32186191465025606189ed012a0ebc030827117fe28ca061c34506f21e7c70288550cfe37c44fe80c314420be404340c388ee285a040c8b7010209dc0618e0510a9030e10182ad0b2205fc15b828f14660a5407a89dc8103020445b40959be227f2040cb99146501ee27d86e680f31a342a1848109da1fac47185670d9a1b440d380d308ae0b9407384c680c3167c2cc81ff169d015e22680951a2a09ba020c0cd10c600cc2d040178222015c0208079034625cc6b280171962051409e818900be346c416817b1a4a29842d382c11af5005e02b804100f2068c4b98d65002e35fc03d87be802f01e40d1897305ce20640308057008201e40d189731aca0c4469880170102030c34e82cf02aa1c1c530408199e20b7417f8175055a) (ReplayFast.packedGroup 6 0x9cc08c816b01fe11fc00c860f0c2600140228051009e015c18c830501d5015e04a82070b2a10dc49c404f84a208d402780950d2624e2028c17b108625c454b899e809f094411a809512a20c140b44045962a26f443c8a590a8e252a00cc005006609cc08c890b003214d41e0851302d609cc08c802d04de102423f80070d5a02b4292853f067d0066421897112d2006478a402d805a046412584348067242c1e080510a1600b40198785044a184c16481a50922013c0224051800a1ab444886eb000e0f0429a851302d611fc2748526809f048429a810f034a015a023c01f12e5010630c81408077044c0df40078076001c28d81e8807700ec0d580070082029c01d8007008e26a400386ab0dd2264c24589a4808f0cbc020c03b141a284c50a81730d5627fa01dc00703d100be080831903fe01bc6ad80a3035d002e1d781bd0175001e003800b029200c4017868f003e237c1b586d10d561e8a005c0070356007c018818311562efc47040078062002c00340358c122c3442983c301c6011c03184cc806700d4016402f803e22aa005c031003e277a003c01f11c9000e615800300162642001cc1300160a2c005867b0cf21af433f8003000e179c529802f17ee0b2c06d402f801619ec35e867f03e20142003c00b051a07c41278003809e2d0c0058c1500060ab4609808b009e32140178c970b9a31a420082530b5620d437686ef1ca23b4c56d840b18f60e2c003843f010a2db2017c25305b218f4179803b0ea1000e609824904a6022c02786bf0cf61adc33c867d0d7a19fc05980030b9a321464b82d908ae18f40198bf7156e30840cf802f18b62db42268245052610cc041854d02a900ce01986790cfe18f462782d90cf619f41498061040e1bdc58b8ab306ba1a0c5f080d48007002c0598c1518260924129808b009e16ac33d867f190a31a4333840108a6185455b871517ee00cc03086ed0dde39441878adb18f610fc5ef8c250006010471b820a8167013c5a140918a9a0242045c04f001630ea027c0b50016013c61a8639187e1734005804f165e30d420284eb08020eb46168453019e16ac00f8dbd106a0e2c003839107261bbc6188ed3087e2d6c042849d06610216005867b0cfa19fc124828d156e32dc156842b0109013e2d5800b0cf619f433f80b3182a030431d863f191217346308401009e09241468ab7055a050c37686ef1ca23b4c56d8c71073610fc65b83f316cd013e045804f19f5022e13c800b182a19ec33c86bd0cfe2fb4019871718e210fc5b382d1056a022c10240c1816616ac13c867f0286153418e86f481672ce431f80b4811b17740e5406184d60642028c233045d0086002812c8017304c059867900de0144030800b07d603ec23580c08017001406f84eb00de014412986b70cf21af400584690c92199c20080d9025a0eb421f80fd04622d1c6448c6d16de121424080ca8017037c27580b300de014405b867b0cf2002c076846f0602100433382ad075a07b4010823101fa120404640218cce094c5a18c85192e31ec63480e10b7a1bb4607874104fa03bc5fb80211849002e059806f00a20184227867908e2002c2d5889119022cfc6478c7718ca033c1c88dbc8017185433c80b3001503f624e823081bf02cc037805100c22f4405f82430cf20fac060c46d000a22440968c92817f11ac1214061817a02dc28c819903a62ff2028c0510a3210640fc806f0d7e1adc18082f503ae24342ba405180c2014205ac6790cfe04c2030c0b301bd014600280b500de19e412980b30ab22cfc02886eb06fa31343cf89d7017e216c64080c1174a03840d88eed00c21b3205ac0b5016619e407e81bb07ba11441ad80e90cf23134084c0050f3d03f605980df0cf219fc07e8237000a3c9c3cf816707062f6207ec6790cfe02b206fc6790cfe037c05640e9800a224206fc6790cfe150c11b40b398262ab405940d98cf218b40968c968167036406f86790cfe00140f680b30262186c3168c9681bf19e433f800503da02cc2ee813081b319ec33c867f003502ce33186b70cfe03f406c80b3089203b407d8bcc81b303f406c80df0cc619a4609844901d203b420f40fd99563d9c03780d881f711b419540e9899e2f8a06dc3470409036660982fb0a0e2f8c55d89e2819b18540f140c986ce150429283d1038619640b2834e818b1d740fd408d95c6177456c407d94b2081c4b8407380de023200ec01d00e60514074821908de33740fd407381ea0074308807d01d20f6c36a81fa803b0874039801d0c2203340be40738c2203641348b651c42036456a8073018a1b5434a8e4f029903165b2843480e70364308826900e608a40b8835f030a0b0c35d887680e7036456a83b91036049c10a80f501b6317c06280c900e5036e40d81270d5e19ec1ad8229019203ec34d40d98c2203640ad80fd01b60424066c0cd0309042607e80db18fe2c34064843481fb036426d835a81b3317c2c2866d0d5e085407a867b0746036436a80738c6a0014127807281b3161431a866d0c22192c17b80b281a7047422040d181a600c4068899881a7007c46b40d1865e2812064c6af108a03d429d4059877e045c2c481fd00b209a203cc03119cd01c6038807880c301c41c6401f866a0cec129801f0682020200fc01f01a237c4355851d0a36142450f89fb050e))) (q (ReplayFast.packedGroup 6 0x2ccc0998044804305ac0108062812f0bf4003407d819e1b4432c807d00c501e605880ef01f206bc6e2406780ce1b040078007012e042403c4087810e05ea04bce050a72091a03cc6d10cae0152033c533000e15040338031012d019e29980c7000d01566dd806280a700c40c8400f807e001c00780610066018c02980790296186451881b1051e097c02a816b0532019c05d40558b0a1a640fe83ad179213ac0c3880880a7014c070877702ad014e0c9805480670014019402180420a7a007c00f007e001402986db0236003c01f8053058e1b6a063c541015903166c78154807f00fc02840a3803e02ea043c1a5189d00fe0438e0500360014281803e810f3814003808700760322043cc63046d01e60028079006205e2032c6b9000a019203cc005003e032a030c079023901460028022802303ec07e817b040e30a2004c1490e8e04ea002c011000a05bc1be40058146056c00280070d5e0184004801b051e018c2c080510542184c04980871b99028e0ad828f0012006c357800500c2004400380a300c605646db85810c0e24b4204800d01ad028e03184831372028a02ec0d71a72052202bc2a9029101565188154802300140ed801080a3180c59380d680230014299819b001200141af82c3020600ec00e4005800e0014008803980520d6a008c0090036018c2c080390022001409a840f1c960d7a008c00500c61864004893b0035001600280550db60144096815900b9001602a80090036004400e80630b02001436d8056800b018c2a080050d1e0c143228661018a120c0ab80130145004602a80111016001202ac159018e0174096814906d62c7c631805480bb018c20787690bb6342402e81528073015c06386da80131d7401c8063003a001c51f8adf0262091c004816b0c2e05fa02ac13b00260532008c6130a72024c02a89a700220652063c0510a721b54014820301a6031c02a819480ef04d403b8c28837f186c0c1417382e60c6206ac0d514ea055a0dec1ff065202520d7c0e300fe0522005c00b0035050e058827f01d9035e30c813480fb006c2c0859d149201f204dc09b116228b42f58a228137026c2f285e1144d026e0c185dd115d010602080d70192026a06bc0d7039a15e204dc38905ce04847308d388083010404d40d7835e001a064c36b02410316346873a802f00c400b406d83560312016c031030500760368c4f003a049c031800706ce318c0a7802d02f60abc064402d813618540368c4f0c1a004c64684831eae00b40278c570912050a04dcd39024101b603180d7000e18dc00d86191c6e064c207814f0286184c036845902d6026c40a41bb90de053a0dcc68d033d035e06b800902e1035e06b81b780c621640b540d7824e035c07a8c4f06ce321c0b580090869035e093817b03f6313c6bb814f0a0a035a0dac1fb003506c617786030afa0b7a0d2c4730285035e06b816a803b018c357801d003616040d2828f000e2c9c0a1804f035f05ec2a081a98eb204820d2c02902b5067e58888250e71066662b8031059d065e19782608323007c06d418d865e05220bec1ab03f505e60b680ce82e70c1c18280ec82e3007c060414581ea00ea03bc143040e0512014c17d00ee00a40818ce500ed033600f80d8812f007c089407780c6063403b803900360d5c147817902060b0c0cd80cd125901de0c68063051e01dc0b88b750fc607bc4d6809680ef01dc0b98062831b018c00e817180361604147817100c5062e19780ba830b18a4324417983760df201cc039003905ce00d858102e3398430140d381a6003208ec01f014d03a600c801301d20214003811d00c5050619780ec823b121c6dd8a6f0259018e031811c816b00240b54063803e0cbc05a80310281001600280628077001401d416d800a262203ec00500f903e600280f8812b001404a40eb800a03aa0a5c00502950206002808082d700140f64169800a0c2a0b3c00512810596002820c82c700146054157800a2b8a0aac0051415054e0028ad0829f00144cf414d800a29a20a4c00513d905160028928828700144c0413b800a29c209ac005151904b60028a7e824f00144b84121800a25a208ec0051465045600289fc82270014477410f800a254a07ec005128d03ee0028b0e81df001451040ed800a2772071c005124103860028a3481bf001442f40db800a22fa06cc0051185035600288dc819f001448840cb800a223a060c005114102ee00288b6816b001448040b3800a21a2058c00510a9029e00288ce81470014560406580ca109400d408b88c20eb40174089800a254c30c89508083010462740878776021a01bc0370305018e51a8a33156227b201dc5190622028c56f803b0a66018c09881db0f8614f46ca80b101162ab4044408b8f86076c04540a38076006c28c8311007f028c0ed870f02ae019401f40a3800e044c67380ff090602ec032824680770c4456f83a90db21e7c09885190076339c0df80ff0146001c6438da700b602c2051c51915be076c0378135153d022e2a78238811301bc601401b85ae00c400d4087879e06e2042c1d1046d000e00188988107000c44e406380060222030c0031775015e00181c080a3000c0da404f8006021a022c003085900ce00189c6805b000c3c74019803214444b28b78803300b44858033000e0f0429a86ad0a26) (q (ReplayFast.packedGroup 6 0x66400080630c3234e407683670d9e19644d08161000d001603180050c3204240808311004610d2002c06301be042c003400180c6002c002805d001e00c4005802100c6005400d8001126a08da00ac00f0062000c030800b004200040ec80290049003e0058015000a003c066401580420004031801b006e16040dc80d4801f214c0db400580c2018c30c8005001e34e4076400f8016018c0108001001e1bac39c400f80c6002c30c80211a720d84007803102b60594147807501c5003e012800b0042000c0b682a5032d00160318367012d000e00a8003001e0194002800100c60cbc0a4815517f2001a00ac00b002a000c09780070216018a00ac141000700540018053024d000e7028c8d0006001a00ace05003a04846d4834502cd002e0058025001600ac1838345002a042401a817880570054017800b0282000467380298056209a00ac0130282002c01483071b220a3c21a817d08b6006c0ff8014805f002c6738029001600bc019812706ce007407a807d0a7a0102019c01d0002053c346808c805f00a40058145005e369c00340298016339c01983ad0072002c0b8800b00ce00a409383b10eea05ec0a7824100e100e6019800b0072158412383af036900e600580330072002c01d80f5015900ee019803b104d00e60bc855d00a20eb401c81ff040e21cc00d4039865e03ac18a810901da00d652480628067002c21a803300720eb40058035007a1dd402182870165010e08087a1046d00f662b8041039e14f42b4801f09d61dbc06040398086002c21a4035801602b2019c00b19cd00be080819680531abc019803f0d7206ca005c031003e029c01480d90206380c0ff80ff020e07540054029805200bc0578111105600c4378402f8062007c014831101020b3c01a80db00020e7405440298062007c053831101020dac009860d00da036c00d8029005e0b3c01ac26d000d00be29c8093022206740ac8350805300c409b80d9075e36a4147801503fe20ac01e40278282049a009c007006a056401780630042004c01c82db004e00a40ad828f00360264496861f0b2605ac3c9813a804f0084357804f0026006c01a815900c600a401c815b051e160430380270a4e058c16d802f10b21e4c0b540278cae121c241851f018a004408a880b004d00e601a81590026006c03180210d5e007401c8045009e209c2a08d3719cd01162c080450906339a022cdb700ad00e601086af00d203a201ac039004100be30a8063004200a4009892b00350086031814b00420044009801b0b021bac0cf40218296004c00d80630b02001430c8b11051e008400e87c116521f1c080818b00460d840ae8159070604fa011c96b0d9e05ac32b86eb00b61282010c031033e1a3c051401380261d7400e40138622018c21a88590169000e01f800f0c12018c307801300ba120c6db81590005004e01f800f0c12052a001c40f05fa21c43bc40018002003c01185030535000600080130006140c25340038002004c07a801b00060c44008818d065e03e408a8095075e0c6432e859c8027000c1888011002601e400880030622000400980f9086a00d408a80951bd203dc6714013865e000a000c001025e000a000c00302da00440018311002602b43e0832f01f204541778021005e06840d782bd0a060c4c000402f8042004408a801b012a30a4671805b02d50086043807680030c4418c82070036091c04e807f18fa00bc00081cd00e632ba009c7c10aba0084182831119ce10d40808012804318dc18880f905de073c625838902b20d8403c8dc5008a0c6415981bd0041011618981a302b9004e18c81ff040e006c0458b0d048d000e0db80250d5e000c1d580c28007009400180310036018c009803714ea28c405d4037819602245324013803e00da001c02502061abc01281b7000600c40528de5002607140bb4003800635342c2808307650096020853d0351005645d80628027009405c401180f6004c27c801100b2148c1e381eb103631fc21380ff002a15f42c481ff0096378c0b5808f013e056c0b98044811f03c40474059802213e42468059166604940e3809116621e2436086bb030a155a048c059091a13e4599813d1011016602c809103fe2b0a048c05900f6006c0b5857f091a16741d6855480b3016403d816b00f6024429e897b00c50246008807b00621a2c046886d104e024436086bb000e150418b409180f6004c00d8aa7075a0b8c0b6408d819211d4020404580c6033c093810516450046009807b002209540c083ad003602340b58045006202fa008c011011b2ab4022c0450232016603d8434802301ec009816b002201642f3868b003615fc2cd8095000e02340df861b03ce043a046c23d0d9a15040894059802201ec0b5804501fe13e40098019091a148c1e38c6b0d82016403b81ff021a039c2c48116810f038c10080ba80ef0c6400f8305017501660438c4f0182033c2f282ed0c8d004602284f9002231ac70b86c1002a0162008c03100f6004c00d816b008a03fc00c801100ee02446278cfd01c101de0b5801b011a01dc30d80a0808b01ec00984f903d61eac00d83ad008a00c4058816b017f15fc2ce8dd7012102c602284f9091a2cc45998125038e02fc2ab404589f201ec3d583ad03d6011400d816b0bce2ec2022c4f90f121ad43d583c9091a) (ReplayFast.packedGroup 5 0x38003001e00440008009000a007c006800b02ea122c0c1400b803e095a004c00900150006373800080231424000400f852e0002004c0010e6614540088008801b007c186400b800206ac35580010a3a1ba4548806f048619b420381ad159e0e6405b80bd02be069c1808b65001a01ac0268138801301bc05581ad016e02f40d3400580021aac00280078a3a0002002c00100121424005800100121ba40028df106f2007c01881030ad60a3c0c780070eba077c496801f11b223ac14388cc8013000428e800f0012380c09e86a7017a06b2007c6e90001002600080090dd20772004c0010012003c00b8001002a07340078031003e37c4004800509d6004c0a8811103561ba4016801b11d2186c0728ac71a41005600a8e02802f147468d40158032003c0048d0f0062007c6f880050222051c26180171ba6004c68e80010a8606ac374802d0c66005406840198002003c0048d0f0062007c00288ad1c06044426181ab0dd200b431988e9002b186c5ae400f802a0004018801f001200140e6800f064a00642758151022206ac374802d003623a430d80e5158e35aa00cc0190001006e0188f270965003e00f800e802b0014018801f0012003c00080150033147402f40159c0a00c400f8df10012001400980dd000200c4002801f1be2004c19280090986374c5aa84bb03561ba4016863301a2186c6b54013915222b427688a6801f22b479388a8801700041bc8e0313ae37dc0838176801300c402380010a3a00040818e0300960d840ad81f306b603cc00483e1085231cc6e5400980020d84081815b006214240ff8ad306b60014373885b00120a9c00f803111662cb40ef400980020d841ad86e710b60a440ad80310a122b4c002809b00be007c01681df0bba00c4068818909da37c446540078062048a002c51b0001000e14880018016001c00780010022000c00980f50aa2010400280010022003c07a816310de00246d14013800600040088013002a06ec0018013002a0004008832f10de055200ac61900c5004e000801102ae004c09a400980020044031875b0bf20022009c4870a920152007c007002a003c009803f0996009a007c00f002600fc0018001023e144c0244013800e004c1b08015090e15242938159003200c41ad801f02d10066009836b001e000c0bc8261048e0e0404a812a802b004c1b5800100220552009c007000200446318084801f005400c832f0026003c003401980023814094401580160072007c1090285002e6f88000800b0004008823680070064000c00b029601840018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39354 : (runProg 6 (evenMask 217) (s39354,get4 s39354 0) p39354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h87 h89 h91 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R Z5474 u91 91),Z875,Z875⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6416,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z268,(R Z5052 u117 117),Z268,Z268⟩,⟨Z1002,Z5738,Z1002,Z1002⟩,⟨(R u57 Z2086 57),(R Z6678 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018⟩,⟨⟨Z459,(R Z5188 u117 117),Z459,Z459⟩,⟨(R (R Z1232 u87 87) u96 96),Z5840,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2274,Z7079,Z2274,Z2274⟩,Z3378⟩,⟨⟨Z653,Z5371,Z653,Z653⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6136,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2512 57),(R Z7723 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4695 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z5492 u91 91),Z905,Z905⟩,⟨(R (R Z1919 u69 69) u109 109),Z6480,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2837⟩,⟨⟨(R u7 Z304 7),Z5086,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,(R Z5765 u109 109),Z1054,Z1054⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6793,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u28 Z3091 28)⟩,⟨⟨Z486,(R Z5220 u91 91),Z486,Z486⟩,⟨(R u28 Z1346 28),Z5960,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2310,Z7264,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z705,(R Z5390 u109 109),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2607 u116 116),Z4103⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4948 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,Z5548,Z940,Z940⟩,⟨Z1959,Z6532,Z1959,Z1959⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z334,Z5142,Z334,Z334⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨Z2206,Z6887,Z2206,Z2206⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z579 76),(R Z5290 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6020,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u63 Z2404 63),Z7485,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3517⟩,⟨⟨(R u71 Z745 71),Z5409,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),Z6280,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2635 u179 179),Z4287⟩⟩,⟨⟨⟨Z141,Z5005,Z141,Z141⟩,⟨Z977,(R Z5581 u117 117),Z977,Z977⟩,⟨(R u7 Z1996 7),(R Z6634 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z368 71),(R Z5167 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5812 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2237,(R Z6927 u104 104),Z2237,Z2237⟩,Z3319⟩,⟨⟨Z609,(R Z5321 u91 91),Z609,Z609⟩,⟨Z1553,Z6072,Z1553,Z1553⟩,⟨Z2461,Z7584,Z2461,Z2461⟩,Z3645⟩,⟨⟨(R Z808 u96 96),(R Z5455 u91 91),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1790 u36 36),Z6352,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2670,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4631 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R Z5478 u91 91),Z885,Z885⟩,⟨Z1871,(R Z6432 u104 104),Z1871,Z1871⟩,(R u126 Z2809 126)⟩,⟨⟨Z285,Z5066,Z285,Z285⟩,⟨(R (R Z1020 u92 92) u116 116),Z5745,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R Z6686 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z470 76),Z5199,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1244 57),Z5845,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2278 76),Z7092,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3385⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5376,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6160,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7730 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4715 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5497 u91 91),Z909,Z909⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6492,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2857⟩,⟨⟨(R u7 Z310 7),(R Z5093 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5770 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z514 u12 12),Z5266,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1353,Z5976,Z1353,Z1353⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7414,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R Z5394 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z6228 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2612 u116 116),Z4163⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4956 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z947,(R Z5559 u109 109),Z947,Z947⟩,⟨(R Z1974 u104 104),(R Z6584 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u7 Z338 7),Z5151,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R Z5793 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2213 u171 171),Z6892,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u76 Z587 76),Z5300,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1459,Z6028,Z1459,Z1459⟩,⟨(R u63 Z2413 63),Z7490,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u71 Z751 71),Z5415,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1753 100),Z6296,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2656,Z4303⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5027,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z981 28),Z5715,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),(R Z6646 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z392 1),Z5173,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1187 32),(R Z5821 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2241,Z6956,Z2241,Z2241⟩,Z3326⟩,⟨⟨Z621,(R Z5325 u91 91),Z621,Z621⟩,⟨(R u32 Z1558 32),(R Z6084 u104 104),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7603 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3663⟩,⟨⟨(R u1 Z819 1),(R Z5459 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1796 100),Z6376,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2677,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4642 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,(R (R Z5483 u91 91) u109 109),Z894,Z894⟩,⟨Z1885,(R Z6444 u116 116),Z1885,Z1885⟩,(R u126 Z2816 126)⟩,⟨⟨Z292,(R Z5073 u91 91),Z292,Z292⟩,⟨Z1025,Z5754,Z1025,Z1025⟩,⟨(R u121 Z2119 121),(R Z6704 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z478 76),Z5206,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,Z5854,Z1288,Z1288⟩,⟨(R u100 Z2282 100),Z7223,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3412⟩,⟨⟨Z679,Z5380,Z679,Z679⟩,⟨(R u1 Z1672 1),Z6172,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7812,Z2560,Z2560⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4910,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z913,(R (R Z5503 u91 91) u117 117),Z913,Z913⟩,⟨Z1931,Z6510,Z1931,Z1931⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z5097 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5775 u117 117),Z1079,Z1079⟩,⟨Z2186,Z6852,Z2186,Z2186⟩,(R u126 Z3195 126)⟩,⟨⟨Z519,Z5275,Z519,Z519⟩,⟨(R u28 Z1396 28),Z5988,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2388 126),Z7457,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3488⟩,⟨⟨(R u7 Z722 7),(R Z5399 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z6244,Z1732,Z1732⟩,Z2620,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4961 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5563 u109 109),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1981 7),(R Z6596 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u7 Z342 7),(R Z5157 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5800,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,(R Z6896 u104 104),Z2226,Z2226⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5308 u117 117),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6040,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7520 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3547⟩,⟨⟨(R Z780 u12 12),(R (R Z5423 u91 91) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,Z6316,Z1757,Z1757⟩,(R Z2660 u116 116),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5038 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z985 28),Z5723,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2024 u104 104),(R Z6654 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z415 65),Z5178,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1200 32),(R (R Z5828 u109 109) u117 117),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2248,Z7005,Z2248,Z2248⟩,Z3353⟩,⟨⟨Z631,Z5338,Z631,Z631⟩,⟨(R u63 Z1568 63),Z6100,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2501 u104 104),(R Z7628 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),(R (R Z5465 u91 91) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z6386,Z1808,Z1808⟩,(R Z2687 u36 36),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4659 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R Z5488 u91 91),Z901,Z901⟩,⟨Z1895,Z6464,Z1895,Z1895⟩,(R u63 Z2827 63)⟩,⟨⟨(R Z296 u69 69),Z5082,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,Z5759,Z1044,Z1044⟩,⟨Z2145,(R Z6712 u116 116),Z2145,Z2145⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z482 76),(R Z5215 u91 91),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5864 u117 117),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7244,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3427⟩,⟨⟨(R Z701 u94 94),Z5385,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1689 65),Z6188,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7838 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4087⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4937 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5537,Z917,Z917⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6524,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2884⟩,⟨⟨(R u71 Z327 71),Z5106,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2194,(R Z6879 u116 116),Z2194,Z2194⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z545 u91 91),Z5283,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u28 Z1403 28),(R Z6010 u104 104),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2394 126),Z7465,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u71 Z736 71),(R Z5404 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1741 100),Z6264,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2629,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4971 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5575,Z973,Z973⟩,⟨(R u7 Z1990 7),Z6620,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),(R Z5161 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5805,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,Z6900,Z2233,Z2233⟩,(R u126 Z3304 126)⟩,⟨⟨Z599,(R Z5317 u91 91),Z599,Z599⟩,⟨(R (R Z1495 u89 89) u94 94),Z6056,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2452 u127 127),Z7545,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩,⟨⟨(R u76 Z795 76),(R (R Z5427 u91 91) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,Z6338,Z1779,Z1779⟩,(R Z2664 u116 116),(R Z4343 u91 91)⟩⟩,⟨⟨⟨Z247,Z5045,Z247,Z247⟩,⟨Z989,(R Z5730 u109 109),Z989,Z989⟩,⟨(R Z2053 u36 36),Z6664,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5183 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5833 u109 109) u117 117),Z1224,Z1224⟩,⟨(R u100 Z2270 100),Z7069,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3372⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5366,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),Z6116,(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,⟨(R Z2505 u104 104),(R Z7641 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3732⟩,⟨⟨(R u65 Z853 65),(R (R Z5469 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1853 100),(R Z6396 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2731,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4623 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5475 u91 91),Z877,Z877⟩,⟨(R (R u100 Z1868 100) u116 116),Z6420,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z269,(R Z5058 u91 91),Z269,Z269⟩,⟨Z1008,Z5740,Z1008,Z1008⟩,⟨(R u57 Z2089 57),(R Z6680 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z461 u12 12),Z5190,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5841,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u76 Z2275 76),Z7087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3380⟩,⟨⟨Z654,Z5373,Z654,Z654⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6144,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2518 57),(R Z7724 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4702,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z5494 u91 91),Z906,Z906⟩,⟨(R (R Z1920 u69 69) u117 117),Z6484,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z305 7),(R Z5088 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5766 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6795,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z491,Z5224,Z491,Z491⟩,⟨(R u28 Z1347 28),Z5964,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2313,Z7287,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u7 Z707 7),(R Z5391 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z6216 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2608 u116 116),(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4950,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5551 u109 109),Z941,Z941⟩,⟨(R Z1971 u104 104),Z6572,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z335 7),Z5146,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z5790 u109 109),Z1108,Z1108⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u76 Z581 76),Z5293,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z6022 u116 116),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u63 Z2407 63),(R Z7486 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3519⟩,⟨⟨(R u71 Z746 71),Z5410,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1750 100),Z6284,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2651,Z4291⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5007,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z978 28),(R Z5582 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),(R Z6636 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z386 u104 104),(R (R Z5168 u109 109) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),Z5814,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z6928,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z615,(R Z5322 u91 91),Z615,Z615⟩,⟨(R u32 Z1554 32),Z6076,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2463,(R Z7586 u116 116),Z2463,Z2463⟩,Z3647⟩,⟨⟨Z811,(R (R Z5456 u91 91) u109 109),Z811,Z811⟩,⟨Z1791,Z6356,Z1791,Z1791⟩,Z2671,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4634 u109 109) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5479 u91 91),Z887,Z887⟩,⟨Z1876,Z6436,Z1876,Z1876⟩,(R u126 Z2812 126)⟩,⟨⟨Z288,Z5067,Z288,Z288⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5748 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2102 57),(R Z6688 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z472,(R Z5200 u109 109),Z472,Z472⟩,⟨(R u57 Z1245 57),(R Z5847 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z2279 100),(R Z7158 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3386⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5377,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z6162 u116 116),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z910,(R (R Z5499 u91 91) u117 117),Z910,Z910⟩,⟨Z1924,Z6500,Z1924,Z1924⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5094 u91 91) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5771,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2180,(R Z6816 u116 116),Z2180,Z2180⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R Z515 u12 12),Z5268,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7419,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R Z5395 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6232,Z1706,Z1706⟩,Z2613,Z4171⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4958 u91 91) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5560 u109 109),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z339 7),Z5152,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),(R Z5794 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z590 76),Z5301,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1461,Z6030,Z1461,Z1461⟩,⟨Z2423,(R Z7499 u116 116),Z2423,Z2423⟩,Z3525⟩,⟨⟨Z754,(R Z5420 u91 91),Z754,Z754⟩,⟨(R u100 Z1754 100),Z6300,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2657,Z4306⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5030 u109 109),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z982,(R Z5717 u109 109),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z6648 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z398 1),(R Z5174 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1193 32),(R (R Z5824 u109 109) u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2242,(R Z6957 u116 116),Z2242,Z2242⟩,Z3328⟩,⟨⟨Z623,(R Z5332 u109 109),Z623,Z623⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6092,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7604,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),(R (R Z5460 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),Z6380,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2679,(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4643 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R (R (R Z5484 u91 91) u109 109) u117 117),Z895,Z895⟩,⟨Z1888,Z6448,Z1888,Z1888⟩,(R u126 Z2818 126)⟩,⟨⟨Z293,Z5078,Z293,Z293⟩,⟨Z1027,Z5756,Z1027,Z1027⟩,⟨(R u121 Z2123 121),Z6706,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z479 76),(R Z5211 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1290 28),Z5855,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7225 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3413⟩,⟨⟨Z680,(R Z5382 u109 109),Z680,Z680⟩,⟨(R u1 Z1674 1),Z6176,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2563,(R Z7830 u116 116),Z2563,Z2563⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4912,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z914,(R (R Z5504 u91 91) u117 117),Z914,Z914⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z5098 u91 91) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5776,Z1082,Z1082⟩,⟨Z2187,Z6866,Z2187,Z2187⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z523 76),(R Z5277 u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1398 28),Z5996,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z7458,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3489⟩,⟨⟨(R u7 Z723 7),Z5400,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u36 36),Z6248,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2621,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4962 u91 91) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5564 u109 109),Z970,Z970⟩,⟨(R u7 Z1984 7),Z6600,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u7 Z343 7),Z5158,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5802,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z6897,Z2228,Z2228⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5310,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6044,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u109 109),Z7535,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3550⟩,⟨⟨(R u76 Z785 76),(R Z5424 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,Z6324,Z1758,Z1758⟩,(R Z2661 u116 116),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z5725 u109 109),Z986,Z986⟩,⟨Z2044,(R Z6656 u104 104),Z2044,Z2044⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z418 65),(R Z5179 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R Z5829 u109 109),Z1205,Z1205⟩,⟨Z2254,(R Z7014 u116 116),Z2254,Z2254⟩,Z3355⟩,⟨⟨Z637,Z5363,Z637,Z637⟩,⟨(R u63 Z1569 63),Z6104,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2502 u104 104),Z7629,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R Z5466 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z6390,Z1817,Z1817⟩,(R Z2689 u36 36),(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,(R Z5489 u91 91),Z902,Z902⟩,⟨Z1897,Z6468,Z1897,Z1897⟩,(R u63 Z2830 63)⟩,⟨⟨(R Z297 u69 69),Z5083,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1046,(R Z5761 u109 109),Z1046,Z1046⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z483,(R Z5216 u91 91),Z483,Z483⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5866,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u76 Z2287 76),Z7261,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3428⟩,⟨⟨(R Z702 u94 94),(R Z5386 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),Z6192,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7852 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4942,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z919,(R Z5538 u117 117),Z919,Z919⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6526 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2885⟩,⟨⟨(R u71 Z329 71),(R Z5107 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z573 76),(R Z5285 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6012 u104 104),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2396 u109 109),Z7471,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3503⟩,⟨⟨(R u71 Z739 71),Z5405,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z6268,Z1743,Z1743⟩,Z2631,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R Z5577 u117 117),Z974,Z974⟩,⟨(R u7 Z1992 7),(R Z6622 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z363 71),Z5162,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5807 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,Z6901,Z2234,Z2234⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z602,(R Z5318 u91 91),Z602,Z602⟩,⟨(R (R Z1496 u89 89) u94 94),Z6058,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7558 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3632⟩,⟨⟨(R u76 Z797 76),(R Z5428 u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1787 u36 36),Z6340,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2665,(R Z4359 u91 91)⟩⟩,⟨⟨⟨Z259,(R Z5047 u117 117),Z259,Z259⟩,⟨(R u28 Z990 28),(R Z5734 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2054,(R Z6666 u116 116),Z2054,Z2054⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z431 65),Z5184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1227,(R Z5835 u109 109),Z1227,Z1227⟩,⟨Z2271,Z7071,Z2271,Z2271⟩,Z3373⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5367,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6120,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R Z2506 u104 104),Z7656,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3754⟩,⟨⟨(R u65 Z856 65),(R Z5470 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),Z6400,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2732,Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4627 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z5476 u91 91),Z879,Z879⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6424,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z270,Z5064,Z270,Z270⟩,⟨(R (R Z1018 u92 92) u116 116),Z5741,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2091 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z467 76),(R Z5193 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),(R Z5843 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2276 100),Z7088,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3382⟩,⟨⟨Z657,(R Z5374 u109 109),Z657,Z657⟩,⟨(R u32 Z1614 32),Z6148,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2535 121),(R Z7728 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R (R Z5495 u91 91) u117 117),Z907,Z907⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6486 u116 116),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z306 7),(R Z5091 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5768,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2164,(R Z6804 u116 116),Z2164,Z2164⟩,(R Z3118 u116 116)⟩,⟨⟨Z493,(R Z5227 u109 109),Z493,Z493⟩,⟨(R u28 Z1349 28),Z5968,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7366,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3446⟩,⟨⟨(R u7 Z710 7),(R Z5392 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z6222,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2610 u116 116),Z4123⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4952 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,Z5552,Z942,Z942⟩,⟨(R Z1972 u104 104),Z6576,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z336 7),Z5148,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R Z5791 u109 109),Z1109,Z1109⟩,⟨(R Z2210 u171 171),Z6889,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u76 Z583 76),(R Z5294 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1447,(R Z6024 u116 116),Z1447,Z1447⟩,⟨Z2408,Z7487,Z2408,Z2408⟩,Z3521⟩,⟨⟨(R u71 Z748 71),(R Z5412 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1751 100),(R Z6288 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2652,Z4295⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5015,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z979 28),Z5710,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z6642,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2950 121)⟩,⟨⟨Z387,(R Z5170 u109 109),Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,Z6929,Z2239,Z2239⟩,Z3322⟩,⟨⟨Z618,(R (R Z5323 u91 91) u117 117),Z618,Z618⟩,⟨(R u32 Z1555 32),Z6080,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,Z7601,Z2472,Z2472⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R Z5457 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1793 100),Z6360,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2673,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4635 u109 109) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z891,(R (R Z5481 u91 91) u109 109),Z891,Z891⟩,⟨Z1877,Z6440,Z1877,Z1877⟩,(R u126 Z2813 126)⟩,⟨⟨Z289,Z5070,Z289,Z289⟩,⟨(R (R Z1022 u92 92) u116 116),Z5750,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),Z6692,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z473,Z5201,Z473,Z473⟩,⟨(R u57 Z1248 57),(R Z5848 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z7164 u104 104),Z2280,Z2280⟩,Z3388⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5378 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z6164 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7792 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4906 u91 91),Z35,Z35⟩,⟨Z911,(R Z5500 u91 91),Z911,Z911⟩,⟨Z1925,Z6506,Z1925,Z1925⟩,(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z315 7),(R Z5095 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5772,Z1076,Z1076⟩,⟨Z2183,Z6835,Z2183,Z2183⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R Z517 u12 12),(R Z5273 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1360,Z5984,Z1360,Z1360⟩,⟨(R (R Z2321 u61 61) u173 173),Z7440,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),Z5397,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,Z2616,Z4182⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4959 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u87 87),(R Z5561 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1976 u104 104),Z6590,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u7 Z340 7),(R Z5153 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z5798 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2222,Z6894,Z2222,Z2222⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5305,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1464,Z6032,Z1464,Z1464⟩,⟨Z2432,Z7504,Z2432,Z2432⟩,Z3545⟩,⟨⟨Z758,(R Z5421 u91 91),Z758,Z758⟩,⟨Z1755,Z6304,Z1755,Z1755⟩,Z2658,Z4307⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5031 u109 109),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z983,Z5719,Z983,Z983⟩,⟨(R u71 Z2022 71),Z6650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z404 1),Z5175,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1195,(R Z5825 u109 109),Z1195,Z1195⟩,⟨Z2243,(R Z6980 u116 116),Z2243,Z2243⟩,Z3351⟩,⟨⟨Z625,Z5334,Z625,Z625⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z6094 u116 116),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7615,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3670⟩,⟨⟨(R u1 Z828 1),(R Z5462 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1799 100),(R Z6382 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2681,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4655,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5485 u91 91) u109 109),Z897,Z897⟩,⟨Z1893,Z6452,Z1893,Z1893⟩,Z2825⟩,⟨⟨(R Z294 u69 69),Z5079,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,(R Z5757 u117 117),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z6708,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z480 76),(R Z5213 u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1291 28),(R Z5858 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2284 76),Z7226,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3422⟩,⟨⟨Z683,Z5383,Z683,Z683⟩,⟨(R u1 Z1677 1),Z6180,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2564,Z7831,Z2564,Z2564⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4914,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5506 u91 91),Z915,Z915⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6514 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5099 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5777,Z1088,Z1088⟩,⟨Z2188,(R Z6872 u116 116),Z2188,Z2188⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z526 76),Z5278,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6004,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2391 126),(R Z7463 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3495⟩,⟨⟨(R u7 Z725 7),Z5401,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1739 100),Z6252,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2623,(R Z4253 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4964 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5568 u117 117),Z971,Z971⟩,⟨(R u7 Z1986 7),Z6604,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),Z5159,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5803 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z6898,Z2230,Z2230⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5313 u91 91),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6048,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7539,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3551⟩,⟨⟨Z788,(R Z5425 u91 91),Z788,Z788⟩,⟨Z1763,Z6328,Z1763,Z1763⟩,(R Z2662 u116 116),(R (R Z4339 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),(R Z5727 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2046,Z6660,Z2046,Z2046⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),Z5180,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1220,(R Z5830 u109 109),Z1220,Z1220⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7025 u116 116),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3357⟩,⟨⟨(R Z646 u69 69),Z5364,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u63 Z1571 63),Z6108,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2503,(R Z7630 u116 116),Z2503,Z2503⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R Z5467 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1846 100),Z6392,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2691 u36 36),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,(R (R Z5490 u91 91) u117 117),Z903,Z903⟩,⟨Z1898,Z6472,Z1898,Z1898⟩,(R u63 Z2834 63)⟩,⟨⟨(R Z298 u69 69),(R Z5084 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1047,(R Z5763 u109 109),Z1047,Z1047⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6715,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3071⟩,⟨⟨Z484,(R Z5217 u91 91),Z484,Z484⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5869 u117 117),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7262,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3430⟩,⟨⟨(R Z703 u94 94),Z5387,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),Z6200,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4095⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4944 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z5545,Z926,Z926⟩,⟨Z1955,(R Z6528 u116 116),Z1955,Z1955⟩,Z2888⟩,⟨⟨(R u71 Z331 71),(R Z5111 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z574 76),(R Z5287 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6016,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2401,(R Z7480 u104 104),Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u71 Z740 71),Z5406,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6272,Z1744,Z1744⟩,Z2632,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4975 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z5578,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1993 7),Z6628,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),Z5163,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5809,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,Z6923,Z2235,Z2235⟩,Z3317⟩,⟨⟨Z605,(R (R Z5319 u91 91) u109 109),Z605,Z605⟩,⟨(R Z1497 u94 94),Z6060,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7563,Z2454,Z2454⟩,Z3642⟩,⟨⟨Z799,(R Z5429 u91 91),Z799,Z799⟩,⟨(R Z1788 u36 36),(R Z6344 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2667,(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z263,Z5048,Z263,Z263⟩,⟨Z997,Z5735,Z997,Z997⟩,⟨(R Z2055 u36 36),(R Z6668 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z436 u89 89),Z5185,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5838,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u76 Z2272 76),Z7075,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3375⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5369 u117 117),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z6124,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,⟨Z2507,(R Z7679 u104 104),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R Z859 u89 89),(R Z5471 u91 91),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6404,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2735,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4630 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z5477 u91 91) u117 117),Z882,Z882⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6428,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z271,(R Z5065 u109 109),Z271,Z271⟩,⟨(R Z1019 u116 116),Z5744,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2095 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z469 76),Z5198,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z5844,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7090 u104 104),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3384⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6152 u104 104),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2541 121),Z7729,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4713 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5496 u91 91),Z908,Z908⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6488 u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2848⟩,⟨⟨(R u7 Z309 7),(R Z5092 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5769,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z506,(R Z5260 u109 109),Z506,Z506⟩,⟨Z1352,Z5972,Z1352,Z1352⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7392,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3449⟩,⟨⟨(R u7 Z713 7),(R (R Z5393 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2611,(R Z4131 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4955 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5555 u117 117),Z943,Z943⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z337 7),Z5150,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R Z5792 u109 109) u117 117),Z1114,Z1114⟩,⟨(R Z2212 u171 171),Z6890,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u76 Z585 76),Z5296,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1458,Z6026,Z1458,Z1458⟩,⟨(R u63 Z2411 63),(R Z7488 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3522⟩,⟨⟨(R u71 Z749 71),(R Z5413 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1752 100),Z6292,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2655,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5017 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,Z5714,Z980,Z980⟩,⟨(R u71 Z2018 71),Z6644,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z389 1),Z5172,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5820 u109 109),Z1182,Z1182⟩,⟨Z2240,Z6931,Z2240,Z2240⟩,Z3323⟩,⟨⟨Z620,(R Z5324 u91 91),Z620,Z620⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z6082 u104 104),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7602,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R Z5458 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1794 100),Z6368,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2675,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4639 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R (R Z5482 u91 91) u109 109),Z892,Z892⟩,⟨Z1879,(R Z6442 u116 116),Z1879,Z1879⟩,(R u126 Z2815 126)⟩,⟨⟨Z291,Z5071,Z291,Z291⟩,⟨Z1023,(R Z5753 u109 109),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z6702 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z476,(R Z5204 u117 117),Z476,Z476⟩,⟨(R u57 Z1254 57),Z5850,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2281 76),Z7193,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3390⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5379,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z6168,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R Z7809 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4907,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z912,(R Z5501 u91 91),Z912,Z912⟩,⟨Z1928,Z6508,Z1928,Z1928⟩,(R (R Z2874 u87 87) u117 117)⟩,⟨⟨(R u7 Z316 7),(R Z5096 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5774,Z1077,Z1077⟩,⟨Z2185,(R Z6837 u116 116),Z2185,Z2185⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z518 u12 12),Z5274,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5986,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2386 126),Z7441,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),Z5398,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z6240,Z1729,Z1729⟩,Z2619,Z4183⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4960 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5562 u109 109) u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,(R Z2928 u104 104)⟩,⟨⟨(R u7 Z341 7),Z5155,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),Z5799,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z6895,Z2224,Z2224⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z594 76),(R Z5307 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6036,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2434,(R Z7510 u116 116),Z2434,Z2434⟩,Z3546⟩,⟨⟨(R u32 Z774 32),(R Z5422 u91 91),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1756,Z6308,Z1756,Z1756⟩,Z2659,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z5032 u109 109) u117 117),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u28 Z984 28),(R Z5721 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2023 71),Z6652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z405 1),Z5176,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1197 32),(R Z5826 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2245,(R Z6990 u116 116),Z2245,Z2245⟩,Z3352⟩,⟨⟨Z628,(R Z5336 u117 117),Z628,Z628⟩,⟨(R u63 Z1566 63),Z6098,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2487,Z7627,Z2487,Z2487⟩,Z3689⟩,⟨⟨(R u1 Z830 1),(R Z5464 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1805,(R Z6384 u104 104),Z1805,Z1805⟩,Z2684,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4658 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R (R Z5486 u91 91) u109 109),Z899,Z899⟩,⟨Z1894,Z6460,Z1894,Z1894⟩,Z2826⟩,⟨⟨(R Z295 u69 69),Z5081,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1038,Z5758,Z1038,Z1038⟩,⟨Z2138,(R Z6710 u116 116),Z2138,Z2138⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z5214 u91 91) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1302 28),Z5860,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2285 100),Z7239,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3425⟩,⟨⟨Z689,Z5384,Z689,Z689⟩,⟨(R u1 Z1678 1),Z6184,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2576,(R (R Z7835 u104 104) u116 116),Z2576,Z2576⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4919,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z916,(R Z5534 u109 109),Z916,Z916⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6516 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2878⟩,⟨⟨(R u71 Z322 71),(R Z5100 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5779 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2189,Z6878,Z2189,Z2189⟩,(R u126 Z3200 126)⟩,⟨⟨Z532,(R Z5281 u117 117),Z532,Z532⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6008,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2393 126),Z7464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩,⟨⟨(R u71 Z733 71),Z5403,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1740 100),Z6260,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2626,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),Z5574,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1987 7),(R Z6612 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),Z5160,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5804,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,(R Z6899 u116 116),Z2232,Z2232⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5316 u91 91),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,Z6052,Z1487,Z1487⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7541 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3585⟩,⟨⟨(R u76 Z791 76),(R Z5426 u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1765,(R Z6332 u104 104),Z1765,Z1765⟩,(R Z2663 u116 116),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5044,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z988 28),(R (R Z5728 u109 109) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2052 u36 36),Z6662,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u65 Z424 65),Z5181,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,(R (R Z5832 u109 109) u117 117),Z1221,Z1221⟩,⟨Z2269,Z7031,Z2269,Z2269⟩,Z3359⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5365 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z6112,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R Z2504 u104 104),Z7631,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3729⟩,⟨⟨(R u65 Z849 65),(R Z5468 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),(R Z6394 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2692 u36 36),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R Z5491 u91 91),Z904,Z904⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6476 u104 104),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z302 7),Z5085,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z5764 u109 109) u117 117),Z1049,Z1049⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6761,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u28 Z3080 28)⟩,⟨⟨Z485,(R (R Z5218 u91 91) u117 117),Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),Z5956,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2306,(R Z7263 u116 116),Z2306,Z2306⟩,Z3441⟩,⟨⟨(R Z704 u94 94),Z5388,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4099⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z5547 u117 117),Z938,Z938⟩,⟨Z1957,Z6530,Z1957,Z1957⟩,Z2897⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5113,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1103,(R Z5784 u117 117),Z1103,Z1103⟩,⟨Z2200,Z6886,Z2200,Z2200⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z577 76),(R (R Z5288 u109 109) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1409 28),Z6018,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,(R Z7484 u116 116),Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u71 Z742 71),(R Z5408 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z6276 u104 104),Z1746,Z1746⟩,Z2633,Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5579,Z976,Z976⟩,⟨(R u7 Z1995 7),Z6632,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R Z5165 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5811 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2236,Z6925,Z2236,Z2236⟩,Z3318⟩,⟨⟨Z606,(R Z5320 u91 91),Z606,Z606⟩,⟨(R (R Z1498 u89 89) u94 94),Z6068,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2459,Z7579,Z2459,Z2459⟩,Z3644⟩,⟨⟨(R u76 Z802 76),(R Z5454 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1789 u36 36),Z6348,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2668,(R Z4363 u91 91)⟩⟩,⟨⟨⟨Z267,Z5049,Z267,Z267⟩,⟨Z999,Z5736,Z999,Z999⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z440,(R Z5187 u117 117),Z440,Z440⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5839 u117 117),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u100 Z2273 100),(R Z7077 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3376⟩,⟨⟨Z652,Z5370,Z652,Z652⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6128,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2509 57),Z7701,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3793⟩,⟨⟨Z864,(R (R Z5473 u91 91) u109 109),Z864,Z864⟩,⟨(R (R u100 Z1866 100) u104 104),Z6408,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2738,(R Z4607 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39354 ok39354)
