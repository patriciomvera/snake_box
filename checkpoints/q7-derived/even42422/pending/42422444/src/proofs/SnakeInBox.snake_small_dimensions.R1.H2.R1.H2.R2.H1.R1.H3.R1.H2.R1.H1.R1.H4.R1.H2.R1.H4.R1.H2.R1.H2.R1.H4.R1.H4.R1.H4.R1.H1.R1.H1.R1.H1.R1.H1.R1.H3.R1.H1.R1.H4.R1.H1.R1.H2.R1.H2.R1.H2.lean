import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 139654620758136) (lf 14295916739) (lf 14295916739)) (node (lf 3080313) (lf 7453223277486374420500) (lf 3080313) (lf 3080313))) (node (node (lf 1663115) (lf 119856096297018) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 9371927868729675431980) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1103489670912180246) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 828759098526138390) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 126452897726550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 9371981917422762115126) (lf 1581121) (lf 1581121)) (node (lf 1859747) (lf 693635708220506120) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7453340379872779288612) (lf 3342661) (lf 3342661))) (node (node (lf 15100780689) (lf 1026930672914726936) (lf 15100780689) (lf 15100780689)) (node (lf 40136939708425) (lf 9371927879724791709760) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089199) (lf 999913472794427400) (lf 2089199) (lf 2089199)) (node (lf 3539321) (lf 936856486981271620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335431) (lf 900814492534374444) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 9372062967922403770396) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 1144034160575987798) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 7453277320681902964756) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 1144019867529101376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 1116992771199549494) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690001999) (lf 1103490771363348516) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359011) (lf 972888580253368342) (lf 3359011) (lf 3359011))) (node (node (lf 13745439023113) (lf 1144037459110920203) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1117002666804314170) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 101165136265224) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 891813892429758502) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 125351037157400) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 8412670170690432434248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973613744) (lf 972858892767887372) (lf 15973613744) (lf 15973613744)) (node (lf 9059893259) (lf 7674755366246876266558) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 4630618117) (lf 100064886734902) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1144008871808286764) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 9372063005305799114848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 972886381095862292) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 1106006) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 9371846809433940754486) (lf 136352328261814) (lf 136352328261814)) (node (lf 139653010940122) (lf 1103496269726875696) (lf 139653010940122) (lf 139653010940122)) (node (lf 3457325) (lf 882806692369694746) (lf 3457325) (lf 3457325))) (node (node (lf 981870491076804746) (lf 1116978477548142616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530236715075) (lf 125351037157434) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781927) (lf 909817289648668680) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 999917875672891430) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 819740897981153308) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 9150593976835685220424) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 972870987395973132) (lf 2023651) (lf 2023651)) (node (lf 196619) (lf 8781650089261079969866) (lf 196619) (lf 196619)))) (node (node (node (lf 1368199) (lf 1026920779659116598) (lf 1368199) (lf 1368199)) (node (lf 4362477585) (lf 11543429164) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357961242) (lf 134705073340424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 116557292945492) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 1026920777310191670) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305049) (lf 134704671522884) (lf 15101305049) (lf 15101305049)) (node (lf 3473723) (lf 972868789983297572) (lf 3473723) (lf 3473723))) (node (node (lf 121506572230797) (lf 105557411708952) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 9150485886046581620800) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878251) (lf 111063023042568) (lf 16040878251) (lf 16040878251)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 15435874390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 828744804740546580) (lf 8523800663) (lf 8523800663)) (lf 139647305891864)))) (node (node (node (node (lf 286731) (lf 981870486713761803) (lf 286731) (lf 286731)) (node (lf 59926403964941) (lf 9371900838335818137628) (lf 59926403964941) (lf 59926403964941)) (node (lf 981901281160872082) (lf 9150566961834990714964) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 6494001592850987663380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9887652990688889487364) (lf 136348502523962) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 169328146415636) (lf 8486529189186280128556) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321693) (lf 134704671146006) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 882806692101259286) (lf 3522841) (lf 3522841))) (node (node (lf 116558702747780) (lf 139646433148939) (lf 116558702747780) (lf 116558702747780)) (node (lf 21475369008) (lf 954868679756480570) (lf 21475369008) (lf 21475369008)) (node (lf 59930162274341) (lf 101165002031112) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 7674755351953225105444) (lf 3293511) (lf 3293511))) (node (node (lf 15033663632) (lf 15301640216) (lf 15033663632) (lf 15033663632)) (node (lf 119310502125765) (lf 8486529200181396406336) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718415) (lf 5534689831825006821388) (lf 17114718415) (lf 17114718415)) (node (lf 3391869) (lf 936857586492899398) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597579) (lf 954857684640038923) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 100067101294636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 1035953265466703958) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 909828289731313684) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695889) (lf 13422911560) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 1103478676869480486) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 8781650060673777647638) (lf 3309863) (lf 3309863))) (node (node (lf 153933305790472) (lf 1117018059967332363) (lf 153933305790472) (lf 153933305790472)) (node (lf 6644359235) (lf 14630469690) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 936831191234035720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 999900283486847014) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 1144034160575987736) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 1008916274136924232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899)) (node (lf 85763786211339) (lf 972891881472655422) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 82471626653704) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 8191264177221939052564) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 14630469643) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 123157516910646) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 999900282681540634) (lf 3391797) (lf 3391797))) (node (node (lf 51129237069845) (lf 954857684640038936) (lf 51129237069845) (lf 51129237069845)) (node (lf 125908377182403) (lf 1026940568519524410) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 891803990382395400) (lf 1892581) (lf 1892581)) (node (lf 3440993) (lf 118759605223466) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 8043600157037493141532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 9371981927318366765128) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763)) (lf 116557561364504))) (node (node (node (lf 40133852274697) (lf 1144014369970962486) (lf 40133852274697) (lf 40133852274697)) (node (lf 106114751766673) (lf 126455380754476) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350219) (lf 1103475376589717516) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 7674584207470803320854) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 981901273039798283) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 8265123229802647207990) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828759099465662500) (lf 3277119) (lf 3277119))) (node (node (lf 12684861581) (lf 119852807700504) (lf 12684861581) (lf 12684861581)) (node (lf 98530627489893313900199942) (lf 119859653066816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973761194) (lf 130854232637448) (lf 15973761194) (lf 15973761194)) (node (lf 3359091) (lf 972886382974910512) (lf 3359091) (lf 3359091))) (node (node (lf 3288637449) (lf 109961632350236) (lf 3288637449) (lf 3288637449)) (node (lf 14027399313) (lf 125358956118106) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 6051225691885624573972) (lf 7986667575) (lf 7986667575)) (lf 819740903416971292)))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 8265123215508996046876) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 9150611997831264501844) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 7674593213570546450452) (lf 1007725) (lf 1007725))) (node (node (lf 702640716170477700) (lf 900825487650652224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 909811795379175450) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 118759605059606) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 1117012562409111563) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389105) (lf 1035933474257109050) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568224772871192612) (lf 909808493555515400) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 116554004594712) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 116561655005256) (lf 14564270279) (lf 14564270279)) (node (lf 17114718415) (lf 6272559594774731063308) (lf 17114718415) (lf 17114718415)) (node (lf 3506557) (lf 999910180299456586) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 9150593986731289870426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204243271902) (lf 1071957876316946452) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 8486367065097252634678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 1103492970520854566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 1144050653854679160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 16643981370) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 101165404733448) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424599) (lf 972885282792177702) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 1035953265466703896) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1144024264971305032) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091)) (node (lf 100064618266648) (lf 8191291225207982391364) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13221666949) (lf 100064618528822) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 136354006204616) (lf 134701985955848) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211529) (lf 999917874464931860) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 15301959780) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 139650191573046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556802128) (lf 16443441336) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522869) (lf 972886381498515482) (lf 3522869) (lf 3522869))) (node (node (lf 10478164980977407000588) (lf 100059450884120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404162) (lf 1035953265466703930) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892553) (lf 909820588183601160) (lf 1892553) (lf 1892553)) (node (lf 3424613) (lf 972888581595545642) (lf 3424613) (lf 3424613))) (node (node (lf 6912532515) (lf 900805692213379100) (lf 6912532515) (lf 6912532515)) (node (lf 16040714439) (lf 123159530176596) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 972886380558991372) (lf 2007269) (lf 2007269)) (lf 119856096296984))) (node (node (node (lf 1138699) (lf 475147) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7453232285785140805654) (lf 3178773) (lf 3178773))) (node (node (lf 1946361877) (lf 1117009263874179083) (lf 1946361877) (lf 1946361877)) (node (lf 140200686117047) (lf 9371927874227233570870) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913024035) (lf 134706148081774) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 972874287541518372) (lf 3408193) (lf 3408193))) (node (node (lf 8117414155484147122316) (lf 900825483422728216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 136352327729216) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 999906875724562440) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 891817192172601406) (lf 3539315) (lf 3539315))) (node (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 125359358771296) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 7453178241490100633620) (lf 17114783975) (lf 17114783975)) (lf 900805696441352220)))) (node (node (node (node (lf 1204357) (lf 1144000075715018763) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 8412724189696705167388) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544200348022960848916) (lf 1008926169741606998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007261) (lf 7453250299084138692628) (lf 2007261) (lf 2007261))) (node (node (lf 253969) (lf 1008911876090232843) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 981884780365168694) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 134702523777060) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3391773) (lf 7674728322658879438870) (lf 3391773) (lf 3391773))) (node (node (lf 100065692762246) (lf 1035951068658057312) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559225) (lf 981894675969933370) (lf 12953559225) (lf 12953559225)) (node (lf 125909316706469) (lf 693636807732150280) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 7453277330577507614758) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 1117009263874179096) (lf 3422871587) (lf 3422871587)) (node (lf 14564335817) (lf 125357748158536) (lf 14564335817) (lf 14564335817)) (node (lf 1958097) (lf 7231790286609372577804) (lf 1958097) (lf 1958097)) (node (lf 3408255) (lf 122060287705182) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 1035922481355735084) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 981879282807029804) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 900819986804178998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 1103478677137915946) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 7453250302382673575962) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 85767678558232) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1026937269984591930) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 765702099425329160) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 972888581327110182) (lf 3440987) (lf 3440987))) (node (node (lf 303109) (lf 94568469331996) (lf 303109) (lf 303109)) (node (lf 7449731147) (lf 9150566955237920948296) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 7453232280287582666764) (lf 2023669) (lf 2023669)) (node (lf 9328607256) (lf 972891882009526342) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 188423) (lf 981884783653765174) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 8486403088396713525292) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189211) (lf 134703462531080) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 7231817313704694988822) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 9150539923744552026166) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 1103492972131467326) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 8781559990880253329434) (lf 3522871) (lf 3522871))) (node (node (lf 12684861595) (lf 981884780365135896) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276495052932) (lf 109964048269376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983305) (lf 118759067353096) (lf 16711983305) (lf 16711983305)) (node (lf 3457383) (lf 909828291610361904) (lf 3457383) (lf 3457383))) (node (node (lf 819750800901554310) (lf 1026906483658801180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750363153) (lf 139652204838996) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 6051207677487115059220) (lf 8121147495) (lf 8121147495)) (lf 126452897726488))) (node (node (node (lf 614411) (lf 9060401210) (lf 614411) (lf 614411)) (node (lf 417827) (lf 1035922479141011500) (lf 417827) (lf 417827)) (node (lf 999920078253801626) (lf 747680009770287126) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 6494019608349008805910) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 119856096297046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650863194294) (lf 9371954895824997842998) (lf 139650863194294) (lf 139650863194294)) (node (lf 15369789603) (lf 792710503452475400) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 909828290805055524) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1035933474257109016) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 1026926274868330560) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648386740299874350) (lf 118760812396552) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424633) (lf 999903583229689918) (lf 3424633) (lf 3424633))) (node (node (lf 10994520702000933650442) (lf 125354795368476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839151123) (lf 136354743648356) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929)) (lf 10470121500))))) (node (node (node (node (node (lf 155653) (lf 85767678558219) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 981901273039814740) (lf 14295916691) (lf 14295916691)) (node (lf 16712130777) (lf 7674584206371291693076) (lf 16712130777) (lf 16712130777))) (node (node (lf 1155085) (lf 123154362794042) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 8412724198492798189612) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 1103490770423824406) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 7453277321781414592534) (lf 3408153) (lf 3408153))) (node (node (lf 116558702747794) (lf 136348502523990) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926223028272) (lf 9372062982216054931510) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 738671705165299720) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 972885282657959972) (lf 3162439) (lf 3162439))) (node (node (lf 15101075613) (lf 14227767320) (lf 15101075613) (lf 15101075613)) (node (lf 44535120453641) (lf 8412724209487914467392) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958095) (lf 122060286967816) (lf 1958095) (lf 1958095)) (node (lf 3187075) (lf 118760410644548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 819749694074175532) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 1026943867054456918) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 972874286467776532) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 1144019866924613643) (lf 1187979) (lf 1187979)) (node (lf 135802102669463) (lf 1144014369366425654) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701911) (lf 1103496268921569316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 8781559988681230073878) (lf 3211559) (lf 3211559))) (node (node (lf 1261021641035644936) (lf 1144037459983581280) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4765294659) (lf 1144024264971190330) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 882787994900283400) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 909828290939273254) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 139646433148952) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 8486457146985404858440) (lf 13893198019) (lf 13893198019)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735)) (node (lf 9060401163) (lf 972888582937722942) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 2483200005) (lf 864791193073483830) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493385) (lf 9371981942711529554020) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 8191246162823429537812) (lf 3293443) (lf 3293443))) (node (node (lf 5436219409) (lf 704523) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 116560447045686) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621479630) (lf 134704671359024) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211569) (lf 909828290133966874) (lf 3211569) (lf 3211569))) (node (node (lf 119857170497674) (lf 1144000075715018776) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042054213) (lf 136347495612474) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 118758261948424) (lf 15503777959) (lf 15503777959)) (node (lf 3342687) (lf 7453277332776530870314) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565637) (lf 7084369465202851627036) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 9371954905720602493000) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 7453277316283856453644) (lf 2023635) (lf 2023635)) (node (lf 1138712) (lf 999917878491463760) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1630343) (lf 1026920779927552054) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 119858310889516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357895706) (lf 1103463281961631756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 116554004594699) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 1035927976699150390) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305041) (lf 1103512763743715396) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 8191102056431446442020) (lf 3506491) (lf 3506491))) (node (node (lf 10537312397) (lf 109955995090968) (lf 10537312397) (lf 10537312397)) (node (lf 56630151012419) (lf 9371846814931498893376) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040681643) (lf 114361557975048) (lf 16040681643) (lf 16040681643)) (node (lf 3309935) (lf 972881984928333872) (lf 3309935) (lf 3309935))) (node (node (lf 3288653861) (lf 8412580074508629049372) (lf 3288653861) (lf 3288653861)) (node (lf 14027448521) (lf 16643981398) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 7010438369321756573716) (lf 8523800631) (lf 8523800631)) (lf 774704906874748956)))) (node (node (node (node (lf 548875) (lf 981870490002604060) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 981870486714236956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 95118293082253) (lf 136347495383051) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669825044) (lf 9150611975841031946284) (lf 20669825044) (lf 20669825044)) (node (lf 6241820701) (lf 1103503964563554326) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 891813891356016662) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 1008926169741606923) (lf 1237015) (lf 1237015)) (node (lf 106115691421881) (lf 105558888153146) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603340847750594628) (lf 855765297221763080) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342663) (lf 8781559996377811468324) (lf 3342663) (lf 3342663))) (node (node (lf 15033958556) (lf 15435874328) (lf 15033958556) (lf 15033958556)) (node (lf 13490512069) (lf 9371972915721065496640) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 5682263784414951669772) (lf 17114718383) (lf 17114718383)) (node (lf 3416479) (lf 118760544862278) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 1335443) (lf 1335443)) (node (lf 846773498580123788) (lf 7822239236948668891180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834406084) (lf 1144039658134208598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388959) (lf 936849887495585812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433739) (lf 954873081225707592) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 864791189785149494) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 134702523793446) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375401) (lf 7453223280784909303834) (lf 3375401) (lf 3375401))) (node (node (lf 153933305774088) (lf 1144039658738401380) (lf 153933305774088) (lf 153933305774088)) (node (lf 13356277955) (lf 15033172026) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 118757322309640) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 1026943867054456856) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1026930672914841672) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 6493929530858903093260) (lf 1007715) (lf 1007715)) (node (lf 85771235328024) (lf 972886384317087812) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 11074117765) (lf 12214951990) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 9371810775139363586092) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 134700509380616) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 8781559987581718446100) (lf 3547567) (lf 3547567))) (node (node (lf 1450129) (lf 14630871130) (lf 1450129) (lf 1450129)) (node (lf 34638576115755) (lf 125356540198966) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348688) (lf 134703463465030) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424565) (lf 7453340374375221149722) (lf 3424565) (lf 3424565))) (node (node (lf 1279038238836817932) (lf 94563771711512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 1144034160575987770) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999717) (lf 909818389160312840) (lf 16711999717) (lf 16711999717)) (node (lf 3490145) (lf 7453340383171314171946) (lf 3490145) (lf 3490145))) (node (node (lf 125355399856260) (lf 8412535038512355262492) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 9372062992111659581512) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691)) (lf 9060401176))) (node (node (node (lf 4899086345) (lf 105557411708939) (lf 4899086345) (lf 4899086345)) (node (lf 12953460909) (lf 136350985551916) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 1103478675124649996) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 972867689532129302) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 981901276328181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 8412697182392592056374) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7305703376888051138596) (lf 3309887) (lf 3309887))) (node (node (lf 14832345229) (lf 125351036928024) (lf 14832345229) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973564586) (lf 909831583300042760) (lf 15973564586) (lf 15973564586)) (node (lf 3391859) (lf 972888581998198832) (lf 3391859) (lf 3391859))) (node (node (lf 162730942447652) (lf 8043681221830785957916) (lf 162730942447652) (lf 162730942447652)) (node (lf 15101206673) (lf 126458467762266) (lf 15101206673) (lf 15101206673)) (node (lf 17114800375) (lf 6125012668180596998164) (lf 17114800375) (lf 17114800375)) (lf 85765799510027)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685262712860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 8412697168098940895260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531274456545771588) (lf 9371972926716181774420) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007709) (lf 972868788909555732) (lf 1007709) (lf 1007709))) (node (node (lf 774698310208405636) (lf 12885426187) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578646) (lf 900819985864540214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1103473179177041956) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 1144034161180262490) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 1116998268757737530) (lf 12953575609) (lf 12953575609)) (node (lf 1603340847750348836) (lf 936830091722391560) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3293515) (lf 7453250308979743342630) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 981901273039798296) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 13422477384) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 6493920523659648335884) (lf 17114718383) (lf 17114718383)) (node (lf 3539325) (lf 1071967774337515594) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1089541) (lf 981879286095626284) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 864785690750566444) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 9150612001129799385178) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204243271870) (lf 7453340371076686266388) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695919) (lf 1026930675263766600) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424395685918) (lf 134704671277094) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 972868789312208922) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 17046683706) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 855768595756695560) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 972886382303821862) (lf 3490135) (lf 3490135))) (node (node (lf 303139) (lf 1144039658134208536) (lf 303139) (lf 303139)) (node (lf 7449747535) (lf 8265123239698251857992) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059)) (node (lf 100064886702104) (lf 999917877686157380) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 13221798021) (lf 100061329932299) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 8043681230626878980140) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007624) (lf 16443179016) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 6051225692985136201750) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 954863182332723254) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212121) (lf 14497022075) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 7674755346455666966554) (lf 3359031) (lf 3359031))) (node (node (lf 1279072873654419468) (lf 864791188308672536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 954873085387358340) (lf 1144039658134208570) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711999689) (lf 118758664650760) (lf 16711999689) (lf 16711999689)) (node (lf 3457381) (lf 855785096081817648) (lf 3457381) (lf 3457381))) (node (node (lf 6912598055) (lf 10469457948) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 125358553464916) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7674755338759085572108) (lf 2007253) (lf 2007253)) (lf 123151744958475))) (node (node (node (lf 106507) (lf 1138746) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 9150539918246993887276) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1103492969312894996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 7674593214670058078230) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 1144030862645379156) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117039) (lf 8412724203990356328502) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 666609712007053320) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 855785095276511268) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 139650862661696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 118760543928328) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 909831590682116158) (lf 3252619) (lf 3252619))) (node (node (lf 90067113590792198824411146) (lf 10469687324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 136354475212896) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 6125057704176870785044) (lf 17114783927) (lf 17114783927)) (lf 900805696709787676)))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531274456545656852) (lf 1026940568519524438) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2007229) (lf 972870987932844052) (lf 2007229) (lf 2007229))) (node (node (lf 647185) (lf 1026926277217255488) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 1008906378532044854) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 101166076616740) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7674737329858134196246) (lf 3440925) (lf 3440925))) (node (node (lf 10134634630) (lf 1117015861950873696) (lf 10134634630) (lf 10134634630)) (node (lf 12953559217) (lf 1008916274136809530) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 738672804676943880) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 972874287675736102) (lf 3244369) (lf 3244369))) (node (node (lf 6644097059) (lf 1144030862041055256) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819716) (lf 126457259802696) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958065) (lf 7305577262904345001996) (lf 1958065) (lf 1958065)) (node (lf 3441023) (lf 972885284402790462) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 1026915279751823404) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 9371972933313251541088) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 972885281584218132) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 1144024265575612488) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 8043681236124437119030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862863) (lf 134702523826218) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 8781415875692177211418) (lf 3326251) (lf 3326251))) (node (node (lf 85772310036618) (lf 981870486713761816) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235375299) (lf 1117009263874179130) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 792723697592205320) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 8191264187117543702566) (lf 3490139) (lf 3490139))) (node (node (lf 827429) (lf 7822194192156302082076) (lf 827429) (lf 827429)) (node (lf 6375989319) (lf 9371927884122838220872) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 972868788372684812) (lf 2007267) (lf 2007267)) (node (lf 105557411430411) (lf 8191291226307494019142) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 319495) (lf 1008906381149601846) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 134703730999304) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 15101321433) (lf 134704671473726) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035))) (node (node (lf 14832345243) (lf 1008906378532012056) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276696404100) (lf 900825484362317888) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040009) (lf 104465953177608) (lf 2040009) (lf 2040009)) (node (lf 3162479) (lf 936849889374634032) (lf 3162479) (lf 3162479))) (node (node (lf 1035923583015338118) (lf 1035913683047759900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 14630469718) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 6124994653782087483412) (lf 8121147479) (lf 8121147479)) (lf 126453166161944))) (node (node (node (lf 1155211) (lf 5771837451) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 1116987273641639980) (lf 417811) (lf 417811)) (node (lf 990912328639266970) (lf 1103478675795738646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 7453250300183650320406) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 123154362794070) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650863194286) (lf 8486529194683838267446) (lf 139650863194286) (lf 139650863194286)) (node (lf 1892579) (lf 909804095508938760) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 936849888569327652) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 1144019866924613656) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1035933474257289280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 999910174259494920) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 1071961177267748926) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 126454307012636) (lf 11745468587) (lf 11745468587)) (node (lf 6107586627) (lf 139653278580836) (lf 6107586627) (lf 6107586627)) (node (lf 25233924214) (lf 7010501419716539875348) (lf 25233924214) (lf 25233924214)) (lf 954848891969896476))))) (node (node (node (node (node (lf 548869) (lf 85771235803164) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1117009263874195540) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 972867689397911572) (lf 16712130745) (lf 16712130745))) (node (node (lf 80999653353768227677749252) (lf 125351036928011) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939748) (lf 8486511174787770613804) (lf 20669939748) (lf 20669939748)) (node (lf 6241869853) (lf 1103492969447112726) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 972874286601994262) (lf 3424537) (lf 3424537))) (node (node (lf 116558232961156) (lf 136347495612427) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369022) (lf 900825483422728250) (lf 21475369022) (lf 21475369022)) (node (lf 59930162520133) (lf 747678904554258440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 972886382169604132) (lf 3227975) (lf 3227975))) (node (node (lf 15101075601) (lf 14630469656) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958063) (lf 130856380121096) (lf 1958063) (lf 1958063)) (node (lf 3219847) (lf 999906881764573252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 7084369473998944649260) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237781) (lf 1117015860944044118) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529118) (lf 882806691967041556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187975) (lf 13422362631) (lf 1187975) (lf 1187975)) (node (lf 105015642841255) (lf 7379562420672666271798) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001951) (lf 134704671260708) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 972891878788300822) (lf 3227943) (lf 3227943))) (node (node (lf 153933305790484) (lf 1035953267681312868) (lf 153933305790484) (lf 153933305790484)) (node (lf 5033730115) (lf 14227767354) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 891795194289242120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 936849888703545382) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 9150539933640156676168) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 8781316788803793485836) (lf 974947) (lf 974947)) (node (lf 136348502523915) (lf 8191264200311683235902) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630683653) (lf 900819990092513334) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 105564659515436) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 134700106678280) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 1187981) (lf 1138774) (lf 1187981) (lf 1187981)) (node (lf 16644513974) (lf 12214517814) (lf 16644513974) (lf 16644513974)) (node (lf 139653010940110) (lf 1103503966308384816) (lf 139653010940110) (lf 139653010940110)) (node (lf 3309873) (lf 936849887898239002) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 900814488306286616) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 139646433148986) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 999889283538255880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 972874287944171562) (lf 3375457) (lf 3375457))) (node (node (lf 94569074278532) (lf 100066027552796) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 9150611991234194735176) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 972874285930905612) (lf 2023603) (lf 2023603)) (lf 116557292929048))) (node (node (node (lf 1677795333) (lf 1035927978913873974) (lf 1677795333) (lf 1677795333)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 104576584816600607743361050) (lf 666609718919331852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 116557561380948) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 1116992771199778870) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272273) (lf 1103496271203270726) (lf 15101272273) (lf 15101272273)) (node (lf 3522875) (lf 7453250307880231714852) (lf 3522875) (lf 3522875))) (node (node (lf 12684861589) (lf 475160) (lf 12684861589) (lf 12684861589)) (node (lf 56630687883331) (lf 116561118134336) (lf 56630687883331) (lf 56630687883331)) (node (lf 15235375275) (lf 14497021960) (lf 15235375275) (lf 15235375275)) (node (lf 3342703) (lf 972885283463266352) (lf 3342703) (lf 3342703))) (node (node (lf 2617548809) (lf 9150449837458353291292) (lf 2617548809) (lf 2617548809)) (node (lf 15101206735) (lf 17046683734) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 7453160227091591118868) (lf 7986798679) (lf 7986798679)) (lf 774704907143184412)))) (node (node (node (node (lf 286739) (lf 1008892084880637963) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 1026906483659030556) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995624981) (lf 9150593983432754987092) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707))) (node (node (lf 95118293049477) (lf 139647037456442) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 9371972904725949218860) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 909828289865531414) (lf 3195163) (lf 3195163))) (node (node (lf 47830433718291) (lf 1008926172627337306) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691421873) (lf 1008911876090232890) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603340847750594596) (lf 882786895388639240) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3162443) (lf 972891879727824932) (lf 3162443) (lf 3162443))) (node (node (lf 123158188490896) (lf 16643981336) (lf 123158188490896) (lf 123158188490896)) (node (lf 119311039013063) (lf 9371981922920320254016) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 999907981276201030) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 8412535047308448284716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1144050653250650198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310257855) (lf 118759605043220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695883) (lf 109960223178824) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 1103489671985922086) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 6272640667264605274138) (lf 3408169) (lf 3408169))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 15301640250) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 999881586956746760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 7453340380972290916390) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 1035951066443415576) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1035937872303800392) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 6272586616372495335436) (lf 1007699) (lf 1007699)) (node (lf 94560952975371) (lf 8191246189211708604484) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 109962706092076) (lf 16040468655) (lf 16040468655)) (node (lf 123159866671304) (lf 134701180551176) (lf 123159866671304) (lf 123159866671304)) (node (lf 3383707) (lf 972891878654083092) (lf 3383707) (lf 3383707))) (node (node (lf 1712273) (lf 15033491552) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 126456051843126) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818524) (lf 134703731900490) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473717) (lf 7453367395972985421850) (lf 3473717) (lf 3473717))) (node (node (lf 1279072873654468628) (lf 981879282806915096) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111478853765) (lf 1026943867054456890) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023753) (lf 118758396182536) (lf 15504023753) (lf 15504023753)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 9371765730346996776988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 14227783764) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 118759604977676) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 119855827861528))) (node (node (node (lf 4899151881) (lf 109960223064122) (lf 4899151881) (lf 4899151881)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 134702523580428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 8486484158687564480566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778806339) (lf 134704671621200) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 7453277329477995986980) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 126450682773528) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768226848774) (lf 125357211287616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15168258218) (lf 118760006991880) (lf 15168258218) (lf 15168258218)) (node (lf 3424627) (lf 972891880533131312) (lf 3424627) (lf 3424627))) (node (node (lf 162730942447624) (lf 8412616103305648078876) (lf 162730942447624) (lf 162730942447624)) (node (lf 1008921229322158224) (lf 136354072559706) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 6493947549655459119124) (lf 16712130791) (lf 16712130791)) (lf 85771235573788)))) (node (node (node (node (lf 1106053) (lf 1035913685531148316) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 8486484144393913319452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531274456545771540) (lf 9371981933915436531796) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 893021) (lf 8191102047635353419796) (lf 893021) (lf 893021))) (node (node (lf 774704907479523466) (lf 105558888153099) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512780695877238806) (lf 12214288438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 1103475378200330276) (lf 15101304989) (lf 15101304989)) (node (lf 3326235) (lf 972881983183503382) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 1144034160575987723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575601) (lf 13422362682) (lf 12953575601) (lf 12953575601)) (node (lf 15369789637) (lf 118757188075528) (lf 15369789637) (lf 15369789637)) (node (lf 3342667) (lf 828759099599880230) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 119860189937736) (lf 14027399365) (lf 14027399365)) (node (lf 140203773452495) (lf 828743704692031500) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359103) (lf 118761215950928) (lf 3359103) (lf 3359103)))) (node (node (node (lf 872488965) (lf 1008900880973791243) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 900814488306401324) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 9371972930014716657754) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243140798) (lf 972881983049285652) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 927837190414745734) (lf 1026930675532202056) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9076653869361651925142) (lf 9371810780636921724982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658223678075989245982) (lf 1103503965637296166) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 85765799510040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 116554004594746) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 909811792090447880) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 8191246172719034187814) (lf 3359067) (lf 3359067))) (node (node (lf 368677) (lf 1144040757645852696) (lf 368677) (lf 368677)) (node (lf 5302214727) (lf 8412697192288196706376) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 972867688861040652) (lf 679987) (lf 679987)) (node (lf 9060171800) (lf 1071975471724216388) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 1105927) (lf 100064886964278) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 134702925594632) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260681) (lf 6125012669280108625942) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 15435874315) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 8043735279319965663286) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212113) (lf 134705074077790) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 972888580521803802) (lf 3408183) (lf 3408183))) (node (node (lf 10537361557) (lf 12214255640) (lf 10537361557) (lf 10537361557)) (node (lf 1026930679425286276) (lf 1144040757645852730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040037) (lf 101166881308680) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 882806693846089776) (lf 3539301) (lf 3539301))) (node (node (lf 6912663591) (lf 981870486714007580) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8781559983183671934988) (lf 2023543) (lf 2023543)) (lf 125353386082328))) (node (node (node (lf 221195) (lf 116553870163979) (lf 221195) (lf 221195)) (node (lf 450611) (lf 981879282807259180) (lf 450611) (lf 450611)) (node (lf 999920078253867210) (lf 1103472078725873686) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 972868789043773462) (lf 3227925) (lf 3227925))) (node (node (lf 5704458261) (lf 1144030862041055243) (lf 5704458261) (lf 5704458261)) (node (lf 140200551833775) (lf 8486511180285328752694) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 738667307118723080) (lf 1876195) (lf 1876195)) (node (lf 3506497) (lf 882806693040783396) (lf 3506497) (lf 3506497))) (node (node (lf 4228112411) (lf 1008911876090232856) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291535) (lf 999907975236206600) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 936853188446388286) (lf 3375481) (lf 3375481))) (node (node (lf 10994466657705893576714) (lf 119857237147676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943)) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 94561892663307) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 8486529180390187106332) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530437) (lf 1035947767908483158) (lf 119311307530437) (lf 119311307530437)) (node (lf 1810621) (lf 828759098391920660) (lf 1810621) (lf 1810621))) (node (node (lf 385055) (lf 1035933476472012864) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 1026920777309962294) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 1103486373316771876) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 8191246163922941165590) (lf 3490077) (lf 3490077))) (node (node (lf 100065692762246) (lf 1117015860944044043) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526449) (lf 1026930672914726970) (lf 12953526449) (lf 12953526449)) (node (lf 1099004218327990436) (lf 747680004065902600) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521))) (node (node (lf 87650737709102135901454371) (lf 119852807929880) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 7453151215494289850380) (lf 16040730801) (lf 16040730801)) (node (lf 3506559) (lf 7453376422963449479230) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 1144008871808172043) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 1035922479140782124) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 9150621011627589025888) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 8412616117599299239990) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612367) (lf 1103490772168654896) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391789) (lf 7453277323980437848090) (lf 3391789) (lf 3391789))) (node (node (lf 981870491076804746) (lf 1026906483658555416) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 1144030862041055290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 101166075904008) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 8781559997477323096102) (lf 3539291) (lf 3539291))) (node (node (lf 6778363941) (lf 8412490002516081475612) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 8412724213885960978504) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 828755799320117260) (lf 2007251) (lf 2007251)) (node (lf 109960223064088) (lf 999917877820375110) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 581639) (lf 1008906378532012043) (lf 581639) (lf 581639)) (node (lf 3288719405) (lf 9371846803936382615596) (lf 3288719405) (lf 3288719405)) (node (lf 52232909840411) (lf 134704133701640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7674539171474529533974) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 105565801250972) (lf 981884780365398070) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101321425) (lf 1103490773510832196) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 103914386186389) (lf 1026920777309929496) (lf 103914386186389) (lf 103914386186389)) (node (lf 56629748359235) (lf 8043681241621995257920) (lf 56629748359235) (lf 56629748359235)) (node (lf 136354878750920) (lf 107764488110088) (lf 136354878750920) (lf 136354878750920)) (node (lf 3244399) (lf 118759605272624) (lf 3244399) (lf 3244399))) (node (node (lf 1035927981061849222) (lf 1116978477548388380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513254010252492816) (lf 15033172054) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447)) (lf 136348502523928))) (node (node (node (lf 1269899) (lf 9328836666) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1144008871808516140) (lf 3959873587) (lf 3959873587)) (node (lf 999919527894007962) (lf 134702523662358) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 972870988067061782) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 123151745466379) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287656622) (lf 9150611981338590085174) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007331) (lf 118756651139080) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 118759605174308) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 13422362648) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8412697187890150195264) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 1071967769371164680) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473785) (lf 891820490707484740) (lf 3473785) (lf 3473785))) (node (node (lf 11611234467) (lf 136349911810076) (lf 11611234467) (lf 11611234467)) (node (lf 6107586579) (lf 136354877866086) (lf 6107586579) (lf 6107586579)) (node (lf 25233924214) (lf 7231862348601457147924) (lf 25233924214) (lf 25233924214)) (lf 954848888546885643))))) (node (node (node (node (node (lf 155659) (lf 981870489734168604) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8412697198885266473044) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 8191093040436098662420) (lf 16711884985) (lf 16711884985))) (node (node (lf 9887580933094851559428) (lf 126452897726522) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 20669939732) (lf 9371954890327439704108) (lf 20669939732) (lf 20669939732)) (node (lf 6510321749) (lf 1103496267982045206) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 8191147084731138834454) (lf 3490073) (lf 3490073))) (node (node (lf 954848892909928580) (lf 139647037456470) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 12885426234) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 792714901499052040) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260743) (lf 8191246171619522560036) (lf 3260743) (lf 3260743))) (node (node (lf 12886179984) (lf 15033171992) (lf 12886179984) (lf 12886179984)) (node (lf 114912455614661) (lf 9371954901322555981888) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718439) (lf 1071978764487606280) (lf 17114718439) (lf 17114718439)) (node (lf 3375485) (lf 909835988728627270) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335435) (lf 954857688062918700) (lf 1335435) (lf 1335435)) (node (lf 846773498580123812) (lf 7379517379178834346028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311307415701) (lf 1144037459110920278) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 891813891221798932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701855) (lf 1103503965503078436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 999917874599149590) (lf 3260711) (lf 3260711))) (node (node (lf 1261021641035644936) (lf 1117018060974129252) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5033746499) (lf 704570) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 909809593067159560) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473749) (lf 118759605190694) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 1026940568519524376) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 981894675970048072) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 6051207673089068548108) (lf 974931) (lf 974931)) (node (lf 85770966892568) (lf 8781560010671462629438) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 4630814725) (lf 900819990360948790) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 8043645201829859950636) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026697) (lf 134700240912392) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 972888580119150612) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 14630838362) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 119858981978166) (lf 136352328261814) (lf 136352328261814)) (node (lf 139652943790286) (lf 134702926594110) (lf 139652943790286) (lf 139652943790286)) (node (lf 3375413) (lf 118759605092378) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 11543085080) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 1008926169741606970) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 101166210138120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 909828291207708714) (lf 3408225) (lf 3408225))) (node (node (lf 125355869642914) (lf 819740899860201500) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 9150620998433449492552) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795)) (lf 116553869885451))) (node (node (node (lf 1677860873) (lf 1116992772206690358) (lf 1677860873) (lf 1677860873)) (node (lf 12953460911) (lf 125355869110316) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825607806998102042) (lf 1103472078054785036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 7453223278585886048278) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 981901276059746388) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 1144014369366655030) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 134704671539270) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211583) (lf 972870989006585892) (lf 3211583) (lf 3211583))) (node (node (lf 14832345237) (lf 116553870163992) (lf 14832345237) (lf 14832345237)) (node (lf 56630687948871) (lf 12885606464) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973761226) (lf 122058139484168) (lf 15973761226) (lf 15973761226)) (node (lf 3482023) (lf 7453376415266868084784) (lf 3482023) (lf 3482023))) (node (node (lf 3288653833) (lf 9371810766343270563868) (lf 3288653833) (lf 3288653833)) (node (lf 15101206729) (lf 123159932829786) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 972859992816402452) (lf 7986798647) (lf 7986798647)) (lf 819740903148535836)))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 1116978477548617756) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 8486529211176512684116) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 7453232284685629177876) (lf 1007675) (lf 1007675))) (node (node (lf 6346382602072256233604) (lf 139646432919563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 9372062976718496792620) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 1103492969715548186) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 936849887629803542) (lf 3244315) (lf 3244315))) (node (node (lf 47830836387863) (lf 1035947770123173978) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575613) (lf 1026926274868150330) (lf 12953575613) (lf 12953575613)) (node (lf 1603336999258325028) (lf 891794094777597960) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 999917875538673700) (lf 3195211) (lf 3195211))) (node (node (lf 15033958544) (lf 17046683672) (lf 15033958544) (lf 15033958544)) (node (lf 14027399367) (lf 9372062987713613070400) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 936859785516154954) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597603) (lf 94567328825388) (lf 1597603) (lf 1597603)) (node (lf 846773498580074636) (lf 8486322023603420708908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9002984002601856041108) (lf 8412724223781565628506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773386943) (lf 999900282278887444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433735) (lf 981894678989979720) (lf 1433735) (lf 1433735)) (node (lf 135801968320663) (lf 8412580088802280210486) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 1103490771497566246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 15435874362) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 747682203089190920) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408215) (lf 972881984257245222) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 1144037459110920216) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1117002666804428872) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 828747003226963980) (lf 1007667) (lf 1007667)) (node (lf 94567328481304) (lf 972891881875308612) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 11074183301) (lf 954863185889493046) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 134701314785288) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 8191291198819703324692) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 15033524320) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 136351656640566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818512) (lf 134704134553680) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 7453376403172240179226) (lf 3506485) (lf 3506485))) (node (node (lf 1279072873654468620) (lf 1026915279751708696) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182341) (lf 1144037459110920250) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 792726996127137800) (lf 2040039) (lf 2040039)) (node (lf 3391845) (lf 7674755355251759988778) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642884) (lf 864776894657544220) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 119860995244116) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7453340366678639755276) (lf 2040053) (lf 2040053)) (lf 119852807421963))) (node (node (node (lf 79791760533807327459983364) (lf 109955995090955) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 1103472078591655956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 1946329107) (lf 1117009264881107028) (lf 1946329107) (lf 1946329107)) (node (lf 96114251522628260181950494) (lf 9150566945342316298294) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 134705074339934) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 7674638258362913259556) (lf 3375425) (lf 3375425))) (node (node (lf 121506572181645) (lf 139646432919576) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857051963562) (lf 118760409694216) (lf 130857051963562) (lf 130857051963562)) (node (lf 3506547) (lf 999917876343980080) (lf 3506547) (lf 3506547))) (node (node (lf 162730942431240) (lf 9150485866255372320796) (lf 162730942431240) (lf 162730942431240)) (node (lf 1728595) (lf 139652607492186) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 828747003763834900) (lf 16712130743) (lf 16712130743)) (lf 864776894657298443)))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 9372062998708729348180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 208915397443676) (lf 6494019607249497178132) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 774704907278172292) (lf 981890277923356683) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091763) (lf 954863182198292534) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 1103478676735262756) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 7305793441184017317910) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279781031942) (lf 1144034161448697946) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171377) (lf 109956934729786) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789605) (lf 999880487445102600) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7305703377987562766374) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 1035944469373550616) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 123158724870216) (lf 14564270277) (lf 14564270277)) (node (lf 140203773452463) (lf 7010429357724455305228) (lf 140203773452463) (lf 140203773452463)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 1026915282100977708) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 11543199788) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 9372063002007264231514) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203706269886) (lf 7305793440084505690132) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 1103512761730449446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 7305676349792728727578) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 10469212184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 981901273039798330) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 118757590777864) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 7674755353052736733222) (lf 3391835) (lf 3391835))) (node (node (lf 6778363941) (lf 7379472334386467536924) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 8486484168583169130568) (lf 6375989323) (lf 6375989323)) (node (lf 13651140118577370775602) (lf 828753600296828940) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3892510731) (lf 8781560015069509140550) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 73735) (lf 981884783385329718) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 134703328296968) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 828747003898052630) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 16643981319) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 8412670160794827784246) (lf 12953559213) (lf 12953559213)) (node (lf 15101321437) (lf 134706147819630) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 8191264180520473935898) (lf 3424567) (lf 3424567))) (node (node (lf 10537361549) (lf 100061329932312) (lf 10537361549) (lf 10537361549)) (node (lf 8412670170696942895236) (lf 1144050653250650170) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 909823886718533640) (lf 1876169) (lf 1876169)) (node (lf 3408231) (lf 891813893100847152) (lf 3408231) (lf 3408231))) (node (node (lf 88859811120685952352403462) (lf 1008892084880883740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412361) (lf 136353669906516) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 5682272796012252938260) (lf 8523817079) (lf 8523817079)) (lf 125351036649483))) (node (node (node (lf 352267) (lf 116557561364538) (lf 352267) (lf 352267)) (node (lf 483379) (lf 1026915279752052780) (lf 483379) (lf 483379)) (node (lf 999920078253867162) (lf 1103473178237517846) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8191102048734865047574) (lf 3162391) (lf 3162391))) (node (node (lf 5704491029) (lf 119855827861590) (lf 5704491029) (lf 5704491029)) (node (lf 105565935550638) (lf 9150593966940080570422) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789635) (lf 765688905285599240) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 981890277923536960) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648378493358686254) (lf 936859778536783880) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3408249) (lf 118760007991358) (lf 3408249) (lf 3408249))) (node (node (lf 10994520702001000833034) (lf 123155772080156) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5839151171) (lf 126459138850916) (lf 5839151171) (lf 5839151171)) (node (lf 1144050661371723958) (lf 6493992585651732906004) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 10469212171)))) (node (node (node (node (lf 1204359) (lf 864785690750451723) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 9371972895929856196636) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1117012562409111638) (lf 119311307530389) (lf 119311307530389)) (node (lf 16376365244) (lf 7305703368091958116372) (lf 16376365244) (lf 16376365244))) (node (node (lf 647199) (lf 1116998269764829248) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 7674755344256643710998) (lf 3522845) (lf 3522845))) (node (node (lf 12215050374) (lf 1144037459715145824) (lf 12215050374) (lf 12215050374)) (node (lf 869299194305118384) (lf 1035937872303685690) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 792716001010696200) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 882806693175001126) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 123151745466392) (lf 11208532131) (lf 11208532131)) (node (lf 1486230763019452426) (lf 139651399532616) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1712305) (lf 7674512144379207122956) (lf 1712305) (lf 1712305)) (node (lf 3539327) (lf 972886383914434622) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 100064618299446) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 1116987273641410604) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 9371981940512506298464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 14228217940) (lf 3288473609) (lf 3288473609)) (node (lf 12886417590) (lf 9150485880549023481910) (lf 12886417590) (lf 12886417590)) (node (lf 123160269373646) (lf 1103492971191943216) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 855785094605422618) (lf 3440941) (lf 3440941))) (node (node (lf 119857237680266) (lf 1035913683047514136) (lf 119857237680266) (lf 119857237680266)) (node (lf 1613893) (lf 119852807929914) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 882795691481792520) (lf 16577781959) (lf 16577781959)) (node (lf 3277151) (lf 972891879862042662) (lf 3277151) (lf 3277151))) (node (node (lf 6778298373) (lf 9150359765465805717532) (lf 6778298373) (lf 6778298373)) (node (lf 7449862223) (lf 8486511190180933402696) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219)) (node (lf 1105944) (lf 1071975471858434118) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1237127) (lf 1008906381418037302) (lf 1237127) (lf 1237127)) (node (lf 4362477613) (lf 116559775957036) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961290) (lf 16443441160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 6125057705276382412822) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1008906378532274230) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1103496271069052996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 7453232293481722200100) (lf 3440955) (lf 3440955))) (node (node (lf 103914386186381) (lf 1144014369366392856) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630151028807) (lf 8412616123096857378880) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040878283) (lf 108863999754248) (lf 16040878283) (lf 16040878283)) (node (lf 3260783) (lf 1071957878195994672) (lf 3260783) (lf 3260783))) (node (node (lf 1035927981531652230) (lf 1144000075715264540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513262256791076880) (lf 15301640278) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800679) (lf 6493929535256949604372) (lf 8523800679) (lf 8523800679)) (lf 139647037456408))) (node (node (node (lf 1400971) (lf 119852807700491) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 8486484153190006341676) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1103486372377247766) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 8191120063133374562326) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 125351037157387) (lf 85771907383428) (lf 85771907383428)) (node (lf 139650796011694) (lf 9371972910223507357750) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859779) (lf 675621309442588680) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 1071957877390688292) (lf 3227973) (lf 3227973))) (node (node (lf 12953297041) (lf 981894675969933336) (lf 12953297041) (lf 12953297041)) (node (lf 44535120453701) (lf 8486484164185122619456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958119) (lf 118761215098888) (lf 1958119) (lf 1958119)) (node (lf 3506553) (lf 909834889216999492) (lf 3506553) (lf 3506553))) (node (node (lf 783720904639398026) (lf 139648446742556) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 139653412798566) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 7305649324896429572116) (lf 25233924214) (lf 25233924214)) (lf 954848892238331932))))))
set_option maxRecDepth 524288 in
private def p31174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45660cf81caa2af02a426350b7a16e07e28aac3c50b41454e06183b1014119ae33580a0a20b016c8825151819e0f0c05a514f819e45361e280b4a29710e45ed5149a13602224e0c9c105ca273a8a3c38307b9451629e81daa28701dc85651418e06193a89fc145030d445e030838f222d44f60a28090a2770c9c1d051398e2e0f82387c7850e1d44de03f8247016944d606580b4a267032c895513184da02d2897c0cb031144b60298354a2570c740c350918142424408a512980c2092405a5127870a0f6a891c17500ea448a892c3d3098d448e06b828f2159448601a80888cdb0284336911f8e821d8c2bd511d8ca61ad2332c3ad00ae0c9c332511b80ae19961c1836a8c77028431d8664a233032411751178a860de288ac4e507d919be33780a0a227194c38d51118cca0282883d10701411dae3c5876b0b6d443e0888b44a21b0cac2138352a217013c07f5109859a0baa883c66b0dd31d84374510581ae05cc03b82cd051e04c48719103a1261a3a840c0130142420431e51018e821ae208ec05f023943e60ba807521f11bfe3b986fea1ff0684115507d81b241f287ec0d90237017c08d470b8dda1c2a87dc39708a143e6175813121ef1bac3a08692a1eb42f4879d05d20f5426e84d80a0a1e306840e250ef8cce0282841c2cd0142420c0984fe781420f847f38664a1db067c84550eb825e269a874c5f90589439602b80b921c9439e2fc82c8a1cb021403786530cb9438e06b811283e70b340f950e189020fd424e8460a1bf127461d507780c241da0f5d0bd03d61abc3be50dd84be0c2286dc2e306051b763c586dca1b31d8435b50d78a92072a82fc27720bd435613b82870da21be43c090bca1a7181c16450d18e3e1bb433150cf84960bea1b9c06307860cac1b950cd8d721d0433050cb818e088c13850c980f6031c111909ea18f1de437946438d72004c3a08642a18b09240ec50c38bfa430630b87770f161e22357c7670d5d046602f8118a0d30fcc24190688c9319243945077849241da85fd017099942f62eb85fc8e6f1e2c39b505ba0b613323bcc77b0ef142ee33680a08e471e2c391504b84ee0a1a36dc30320961b6a314c5e1094618a283dc27705094186062907a8f2b1e5c3ca9060a1730f1c05a507d80be41f2855c277215542de05090810d651ac63c186b0a16b065c29481d6a1671dcc35250b1853a047a329c7730ca5047e02f811ea15f13942d050ad80b202848488116a1570a1481f82d0a1531e5c36d50a7819a4296272818ea1470a14850d05d0bf9024e03d80928cb71e1432d4fdb8b6e185c7ed87688c9b1934314509f8096023a84ec7850d65426e33287830cb119a633480a08e0b1dcc3825099864e10e41b75097810242561e080b4a11f423c05050938ee619ea848c67b0ee619a2847c66b1ff6044a362c0a10cda098c322c6450d89130e26185a0a11b012c0e2507b80f6058c83d46778f0619da845c25500c20a6c0ec50898ec21a42843c07b012142160b981128d1b1e1434647038f061c0a841c68d21031e14333507f84961a9e18a82fa827f01f409f411981b2046233ec67d0ec21a9a339c7850ce51aa632286a8a0fb0a7408c41cf8d520284322866c838f071c00d81cea0f701240475079814e0bfa83bc19f03b141d621381049fa73f4c2fd507380c60cac1bb5071803a00bc0e2464d8f2a19343c3c7870c2d050e03e81429fab175c7ea506f879e139a836c25905f51b662c386328c97192c36c503fa07e1b6a0d4c1a903561732835c1d51ce941a620a87290bfe1926324877ea0cf122426650658bb217ea831c12f029941862eb9042a05f40bc36d505f850e41763bb86c98f161b2282dc7490c8f191c3bc85faa0b31de432386f30605415e3ba85fe8c7718ec38b83dca0ab17941b0843ca0a70f542d050518bde173c15e8608a09f1d2c32486f5060941367fa8030a097193437750498342012c0e450478bc618a2822c6ef0da71e5c36950438c1618a2365c6cb060a191c37950418f2a40fe3cb86c69fef0a1c30b8ff70d9540f60888292a0770754148476d8eda16da81cc69b0e4b1dec39247358e6a1e5c34b50378bd618ca81ac6cf02561a1e3248686a06701b469550318f2e1cd2817c7970ee940b60658270a057191c36b8292a0531c84396c7970e59409e34d90258ef61b2a811c26f04ce02d2810c5e9022210fa80fc2d90c3d407612881fe87fb0fcc1fe834500261bec3c18638a03717ec80cc4cb202f1de43bd8748a02b0fc42095013803200b41a9501180a20d6a807c1a1043a07fa806c0dd01fd402e16b8a369fcb0ccc7f2500981b203fa803c0ff0056072a802c0a9097d400e16b861ea00302a40c44fff80c60dca7fec7071ff71d8433e45358a6a14fc2e64ff98c2e1d447fbc77b0f193fd60d181a50b993fce03183c906e53fc62f584c09fdf181c22a4fed878a12fa7f5c0d902013fa62e785eb0c113f9e3c187169fcb02041e483a89fc7138c30f4fe18312135c30f4fdf81020cb47ef44c389ba0f142614fdf87820ea27eec61706061e243c586f09fb71e5c3c34fd9834e07fa7ebc5fd0a1a1ddc3a7c78b0e9d3f562fe86271fa71dd47e8c7970f293f3e2ed85fe827b03a409e4fcd8bba17fa7e5c401080600c27e4c60f04fa0b841674fc7834e093c0f04fc58902183424e83f508bd) (ReplayFast.packedGroup 6 0x3c6605d8f191aae3d0c0cb8f61047a3af40f28eed0096401c71080d51ecd3c6605d8f192301401e024816301213c6678c80ba9fab07e484e86e69e3345ec0cb823503c6079c6a08d35009602440b18f6701aa344215cc0d50d650ac615885c5057102ee050828d1d623cb47898f19059a08f40ba8fd51b72436410280bb03ee1ad435b910121264224374866105de445c1808d4b006a02140a2818b200e39c406c910b03d23b7a803c0d7022e04dc2558f3909b63cea7eacf2d1e263c64050828d1d6205d41668fd5200e058c70750079d620b340ba8fd5028a08f406a813121f21a4c12f910103ed3f56062823d030e423418086b70dd20baa35cc23d0d711936039914887fb182c32643fb87f60ff23cbc0c3228d1ace11e86b283e701dc0f947938182449a3c8c07922751e3e12091228f1b017485a478b876e42623c2c07321c91e0e02790068ef7018c8a84773875e446a3b8c07322411db630790aa8ecf013c0e247658c163f523b1c60b208d01be02b806e88cf183423344638c1a118a22fc60d08bd04c603a8130811301cc04441f580ee07d2099c075026504de03a813686d701741b5408580e602121cfc079073d0da602e836886df01741b7436d80ba0db209ac0750269075e02d81d6822f016408b411580b20452089c0590225021e039808683f301dc0fc43a180f20e82312c60b0c490b3e30782ce88cb183423244618c1a118216ac60f05a90b4e30782d285a3183c16846278c16189a0fbc07703ed1d863bd876c8e631dec39846d78ef61b5a342c77b0d091d463bd87508eb71e2c3b846bd8f161af234cc78b0d3118fe3b9863e8ceb1dcc33a474d8f06444231cc7830c711c363c1875a8df31e0c38646f78df21bda372c6f90dc91b4637c86d08d3f1be434f46898df21a223a5c74d0e951cee3a6873a8e671d3439947298e9a1ca234ec74d0d391d663b387588ea71d9c3a946418f2e19020cec79703391bb637687648e871bb43a1471f8dda1c7a380c6ed0e011d063a087628e7f1d8439f463d8f0a18f237ec7850df9185e3c986168f131e4430b47718f12185a3b7c78f0c2d1da63c686168b6f1dc42db46a18ede16da320c7690b6d0676350819c80271904009463f8c7e004a31ec63d002518e631c8012a22f0b340ba823d05d5421606b8059210944261e19116a18b018486250e18c1a4382314c60b0c51407603f901ca01b013c806500f80fe403a1d4c0810751025e03d809683b301840ec41e180c207820eec06103b9076e03081da83bf01840ef41ff80fe07fa7ecc07f1fb110b62e9842c86eb018c1ba408f80f6023a04ac07b012914762e8851c8867174c219442f8ba610ba215c5d3085510c62e984308c13173c304413d80fa04f209dc07d0275050603e814086ef018c1bb437980c60de27f9c3331fe53f1e0308fc6a20f096485c50f79a22051c67d50d980ee36e4707820501aa051c0fb90d90261438e27f80308d831d9c360509f85ae089a7b3c0c500f644f435940a1823e028235cc077059a07e435c87410cc21acc00180848d6701dc0ba82cd22e604c2348c17500b60a3c871467b89ba3fb2050c0a122f9024603d80c50121199e195851b06a90d8e272818a81430d8c7b38f191e26352c7588e7100ee0b340ba80d70d2204dc098814508ae02fc02b8077046e031484686b30f0a199c33d80a11e760eac8a984be8cf71acc3c286e70cce19ea846c07700f607e40fb81950402427c76f4691859a01dc11b86910ec21adc0fc81f703220654100908d1dbd12a625584a9220e0bba7b3d1691ecd379603a814502c604c406a8de49ecf45b4120807502ea3d9c166819703f21acc3c286e72212459c18082be9d0705d403a813722d6035c7414f67a3023d0a361c4db03110d8e8be90f706c645a478c8f131a963ac46dc823700ee0b3405f8175006a08140fb86b30d721e143a086670d861b9c3308085028a19ec79d8f670602062c8a9c4db1e713d9e11b82628cf702fc02b82370142454c2568f3705da0c040c584e51e710d8e8b7917d21ee01d40ba83631e323c4c6a58e711b7208dc1668057017e035c01a820503ee1ad435986b90ee61e143a0867b0dce198408b910905de02142558301028a3ce479d86a589b6062a1b1c17500ea016c12091851aae3d0c7418dc3059a065c06b80b9006a07e435a86b30ee61e1431f86a50cce004c0eb80a106420d8c28f83ab1ece0dee031837aa30b090402d817500ea115c8c082cd032e07e435987850cce1b9c88482ef03ce09843108d27014245fc1d59183898e35ea8c0c1e71aa145fe12084ad0956448a8becf2d1ec245ee0f38d6aa1ef43dc8b7ceb122db34d40f38ebca1ef45bc03a817522da05d403a824121ee3d0c74182cd032e035c09b9173a1b207e287bc24122e60c040f390f6a2f3181c229517789b613128bad001098943de0ba80751aa2349c166910901ae43dc09b5173a2d6079c6a882cd152145ae120817500ea079c12f8d511a4e0b3406b916aa2e3160431b516fa2de3ac41478e5aa2df01d40ba916922db3c647898e711b7208dc16680d7040a45ae09b81f721b343643485169851e3a0c0f38d268dd71d0437551679eb2079c6b051659e46458e1478e8c8e2b1bb438a468b8f061a2a8b0c02d06b1457e03e914ea2bb067c12b914580c245128adc02f06b1)) (q (ReplayFast.packedGroup 6 0xd406582710b3e080433381f5223a01ba6e4cccd049607947558ec30622432a666c24b0476065c785817702e607947338ecf199a3be47c88dc901960c54138820104423af430f814509ae0632767c3111e1605cc85891a29ccf399c7674f09a3263c22733c3110496432c7334f0b8476065c02d8f0b1f3a032c7d24f8787660ebc7c98f870a760e2c1ba4fa5849601dc7d290bb220207d41008fb7862a09c27d2c59f0b363e3c1d98f929f3b032c188824b00ee09c410081f5213a440487786610ee237562cf859b1ba60ecc6ea4f0b862a3b3612581e51d993b3e8c98ef89d9b031c11d819700ee016c86582710402167c2cd81f51e12466c78540038d72000c05081f71f3a3e92333ced306fa0e0c1c28ecf0cce3b327d3c02b01fd3e96761831d019607947558db10476065c89581451d7a08048644fa1862e187a7cec0c703ca46147554db9851a047a001c0a10196000a639c035070a36e2001c0a1000605d40bb8f731f4a0c740c784db1f450d7e32b871f07c1000e35c81f703ca08ec0cb805b014231cc0018f011ee6373c66c831d06be38cc1649009057d12b60b2861e86bf00d403b80d5028e3af410082710b36167c0598fa71f420ecc85d86690e82194c31f857700de0c841ae851f06fa0dd47ce400383ee016c11d8077032e0b340fc909d21de0eac35a90930d221adc37490892166194c05086b903ca31cc8d091652346017c08c8187051a051417781d7231e04d428f8575000612b43dc806f016a0df41af824d1f6e46047e051a39d1a0b243038ea0a34336cc84c919d863a44ac0c7849502e20884864c1c70aaa0b2284cd1a11b9136ce6d990991c0131ce8ce823b032e0b340fc86b7211243240a2816b02d2463c06a816318e6187a864d0c922563be28d0d0991c5146768c28f008d7307dc05086b9233a34d28cfc5910c61467606590f7a1ee349c8588d60a33742741d990eea00f401c877519984960c4414e82f6a32f16042b5519582ee3e4287bc315049608ec0cb82f7051a421433c900784e2427410081f48d73028406586b91a693b7e80386789afb0c7476146b983ee028476f823b032e01dc02d90f71ad60b340ba90990d7244140fc8d110402349c35a86b7213a046485986e921de0a340eb916505de15d46be918d849a09c287bc0830476065c0a28d6b21ee0b340fc86b70dd2466276fcedf03ee08ec0cb80a11ad633ec16686b303f2035435b8d110dd2058c8cc518b8d6603547144f1380be02d276fc1450142370e0c3831d1ac136e6823806e8ccf014c33341f781423c4c8c580a11e2646546dc81f71b86352c76f816702ca32c430f4dc39d62352c707918d01720c54065824b006a09c410080850cba424c17b8dc31e453b7e0658315031a463412580b9007e3b7c0658cb104e2088430f84e11e7146360a280cb23191ac611f866883ef352c8ca8db9017200d47898eb11e5a07dc3588659010d3cf605983ec83ef3ac47968f13059a08f46a591951b7202e40508145028e383c0658f3d233609c4100919703ed466e050831d1e453cf60658f2d00ae3cf48ccd165030d3cf67968175059a08f403a86e70dd21a3484e866b03f23cf40068457026d465e88086610ee14596180831d222e0a3408c91649e7b0eac1268f3d07660efc79b8f3b09ba12fa8caccb10662028479180c722551ac6166823d0d161ac48c7800d03f1464e0639185809646128c8c4e51fdd463e16681750261463618a8186a31708fc2cd8f3ca3130b6c11651878496453a8c2c22301253d6619183689c43160c05a40a1814238847ac5183879e0dea8c0c3cf06f145fe27a856c8ceb19d432e4f6b86560f3c7ff40a1814238847b5403f840e00fa7b5c31321a63daa75ec03501723af28bec277059d4436028910ca2f70f0c7ff5173850a1b243788302a2df14ec1bd516d8cfa075a009cffb002545ae1e183ec82db05b430f416f819205bc84351698aaa071a8b3c32b1ffd454e0178354a2a3173c30f51498872045a2bcc7410af1444688882f69c43388405081e722ce0c4c16486071af1451e01081c4a27b0a3417b513b8c5e0bfa893c04b210d448e7fa81cc9ccf42c4733512187a20cac1ba511b8c821b1a888c2590c614396191836aa1b30c4c15f50cd82c6421a85acccd0c3d023e0b4808ea15718bc2624f618c5e096417e4f43818a024a78cc51b06ad1cce1be83ec8d431ccc3504eed8192421a0cac0c9012500fe01f81951d7b021486681f49c43028479183130592181c79c4dc3851a0a7473881212109355e0668188866305a40b5861e865f0cc419785cc997f05dc3a6409180960242130c29101771b4c36340a1814202ec78c82611d7a3d0c6e18f61032e4264710823d059a0a340ba81f90d6e1ba41758301197e459c6ab81e51dda0b24804c5ef20120594806c1670c3d4026027900d20120aea84cc1470571098605d82612301423606683eca08f1944803c65b010d3a0e3b4902520f535061be917884c302ec78c80a1051a3a0c8238197046a401c35b86e903ce35ac0f381e3032e445c12f826119f6350435c814521ee03648854e8381763c64050828d1d06411e0f38d349d07065c11a90070d6e427484486e903ce35ac0f38077046a016c1668175222e0bbc130862121de0eac6938e8308ae45fc8c1500783f207d416682051b9d) (ReplayFast.packedGroup 6 0xd6e16d861e86a30d4400e835a9dcb013419683529dbf1ca43c44ed9893e3b5e24084cc9dab123c1ff842c9da712ac2334ecf87fe10c2169c2e305a53b360d882849d97128c2664ec3869610ca75ece9f1d631b7c812904a8c8f191c39c4ea38b6a0a1a750c4f50acd3a7e03a80771aed3a3624f84629cf701d403c8d4b07e61ce439284149ce3094417d4e5b8ef210542d385fe9ad712246b54e4b87fe11d2724c2652261391e6a885a09a97120c6a54e458b16162470c4e3d8b1602d2719d0c7060938660c080b49c1f0fd42334df181ee05426f2c2df0609375685486969ba7185c2d185fe9b9f09ac2d04d7d85be35ee2c086329aef09dc16a4d6b80ea01cc0a74d51878a0fac05a4d4b87e6119269ac07b018a02d2688c019038933ee19583891ffd33ae026908685df0b341774cd9809e072a648c0cd2299323e02c84390f163ff408b4c858ba2072a62dc4fb0acd1dee01d838106d6450403746b79ed21ad61c08f648d6705e414781128d43146c1aa8359072e123c216452781b6055409d44b3817a010404440a1827604fc0748474800702840018f471ea20c74869403f809a024a001c003007e019c2594523862a063a259c4b30b3e0282259c03f014235846bb80bd063a02dc0c3818f092a33ec0b48c5b0c3d0b2e28090e28573115c25f4119878a131201fc2b91a96000c050803f023237c46be8c8f019612b208cc0cb02423b0c72d8ed5063a063c26484e509b63b4c76b811921623b2a08cc3b1192208ec0cb805b00ee05f485d866b22021d0439f81f903ea0b2c1008119231a3b6208cc17d0c4615f429485230a4e12c425983f50d42110201fc0a10b3e02840018d4b057200fc0658119062a061c0b38165216a00fc0658315030e05940b3824b0476065c02d807720fa32140b99007062a092c0658187007e058c0a2823b032e336208cc77b0196061c0a2816302ce05946b580cb0476065c02d82cd02ea07dc35981f901ae1ad435b90b30dd204641268cd984e2080475e8dd4823308ec0cb8cd902320a340eb82ef0aea33ac30f4cd99d3e0ecc751477b8476065c18e8d7b1ee51a460658690807f032c01f877b1b9e33641258315031e0bec26e82f70b3a0ab43184cd98ef6336401f80cb0476065c02d8f73059a05d40fb81f907561adc8448d111aa2379484c4d11832e34d484c477b807e032c18e877b031e13948588e4702423a823bdc31d0196065c02d8d51030e063c3bd84e300f634423bdcd510196061c0c7877b028a139426e8dd31c66392471e8175077607da6a8c0cb049a061c0c7814509ca13746a88dd381aa1acc7d14d519c66392c7248175077e07da01fc0cb007e35441258315030e063c17d84951a22373c125807b1e2612ec8ca8ecc9b9f33647464d51807e065c7b99099007e3dcc69a81970196061c0a2918a9a6b065c11d82cd03f21adc374817506020bac14691631c52047406a80191ecd33660908e28807f032c18e803f0496061c0c784951a22032c18e803f031e092c0c384952162432c0b48e0f190b321430f403f819608ec0cb8cd91a6a38cc6e78147233a00fa69ac0cb225605148ce8d5099b30c740658cd9009634d40f28f009a6b08ec0cb82cd02ea07e435b81872112051409880d51ba5336618e80cb0476065c02d8d352196386466c83312255386611d819700b60b340ba81f703f20eac35b90891c1e379603d8187016a017c6f24e0f8242374e0f28e009a6b032c126818702d605a469a8d6b99b2187a69ac17503ee3d9c06a8e450766392a112c2250c3d349e24b861e8573352c11d81970142032c6938d6b0196065c69a8dd3028a0ae418a818f09ca35e26e9d1331ac136ce2f986309a4f02840658d4b0476065c6938d6b9a6a316c25683151ad635ee1668fd522c9349e0508d4b1ac234d418e8d77019608ec0cb805b00ee061c0c781450572092c8588d2702e635e426d8d7b0762401a01fcdcf007e3c026a8c6b31b66035401f8d9c866f0cdc19a85cc9a97352c0508d5101823cdc0658f231e720c748524d519e46352c05080031aa2383c18e80cb196212b60c78187092a12b26a8c0cb00ae3ac406a81211e4639c479c831d2256063c0a284e509b63cdc79d81770762199c8588f2c8ccf01dc11e908283ef01dc11e82cd216d000e050800303ee354406086668d23012486641f780061a4405c80c1014207dc2cf8dd283ef000c34880c103ee02840f2859f1e11370e18d861e999b0f0c1ba46919a6a000c0fb80a1199a1a42688c17105b609c2666c0b721ed1ae63b0873908bd1a4634880a1000602dc35c8d61016e0c7462d8cfb017a44ac6bb81651fc6063a35cc1631b851a460fb8197000602dc0508691057335ac15c8d108d2305146e1400383ee028400186b90d2233347a34dc98496032c7db4ccd84960c440f28ee52196167c6df8f4f006a333470c804f1cf631cc7a6851b038e072c100802f0f0a0df41ab84271ea1333666681e51dca0c4412590cb1b7e3ae40a38dc9210a0a34755c24b05ed39ee18881451ccf032c0c34ccda33239ea348c0031e8e000c75c8f4b03ee1ae405081e51dca464c6df8e67199a372434890fd1cf5399e0658ee5232646726e4c0351dbd33360a291328d73000c6a846678b3e3d3a001c1f70142065c11d86b90006092c6668dc903ca3aac76183111b62))) (q (q (ReplayFast.packedGroup 6 0x1b443f447c9917e1ebc3c3878910161fe4245827d0bba183c040807f00fa15b42e384e908f61f22405c7af0f0e233c246847f04fa1774307808100fe15b427487c98f7222fc7ed83f311951ece08281708f13060c46747878f5e1e1c3c487c90f651fa60de907a8f933774307808100fe1f2440584811f9a1ddc3ad857122fe20423e4c07b00fa0b6424b8d0a8f671e24040807d0f6611fc24384810f9223ac7e6847908f61dd4472849b07de1cb481047b38c1e3f343bb87b90eb51e2626487e905b21eca3c3c7af0c1e12243c4882b10c6213c3c38ddd2062216409790e110a920ae41587ae905f12fc31b482b8bba122430787b921851e263d781230f11206e2b986268f1312243c4872908160514307807b004a005c07b8107082a169c2ff8d9523161dda3c4c60f0efe1e247e688628f5f46bc40d87af10551f9624688408f5f206c09191af0f5e125c2498e5a8f5f3774419807d0f5e39543f2812f1cae04444174e5b8146062272ac07b00fa0b64685c17101da417c7e6482b8f5e09f4012801700fe01f4415810501ea0a1c36386d31a1620ba729c0f71bc742841434ddf890a232a6ebc07b002e01fc01381cb045934ce221842a9a5f1434468c7530d99217e16b807b00fe09ac115480f84ea03c414347db84ea0a1a3d9c60f10c6217c3d987db2096203c368884f0c2e3774240885890fb0ee433648778e8242ea3e8cdd71bba03c43e848478d9241ea091c12305892106040807d097211e2407c4870f121da43948e5a8f73020403f857111a1048e8d780ab004e076409182d90306203c16c8313063a173c693807b004a005c03f802700fa04140b8847f092208ac0e287b911d61f4441980f5036a37646f9828f1bf51ee613a88410f7221dc07a828723662052420c2751082412c142884701ea06d43d74847836a20aa420c8410f8603d445f48418f861b3c39486c70da601fc03e8d0b11ca20561f98414901f01ec012801700fa21043d9885f04ee1f6c14386cf0e521fb4082884f02e2121c248841507e621623f6c5cf1a4d1f6e03d807d01da03d40b88497109d048e055802703b246bc09187ed101e1f6c07887b28fb7377405180f10f721f4409787db102a11140c447db802e009c03e8e551a3207540f287db1ca6152c0e5481580fa2054759828f03ca1db240ac07d1a5e0a3c1898d32901f3774012801701fe02ac01381d90fd21eac43e88050222203c24990330fe63b0c2a98811039620540dd81d51cbd203e402880b015a203c25f849d1d4d1fb6012801701fe46bc03f807d108e1fa43f687ab04fa0a1c36386d3100a342e13e8d0a90fb377440580ad088e11143f98805097e203c0368111093a34b2423c1231bba009400b80ff0156009c0ec91af108e21f48de87b89bbb020403e848f236121f64238025002e03fc055802703b246bc6ee887d0222376c67f81e7063a377a6eec0a30312211c0918025002e03fc79691be908f048c012801701fe21043d98277050e1b3c343869d108e121424488591e5a217a423c14d025604bc0368859108e111c76a41239bae048c42087e9109e09dc14386cf0e52122c7a688549baf375c07880f70f91375e3d580f50ffd048e6eb812309161fe26ebc025002e03fc8d7807f00fa1f2443b827d050e1b1c36988e51a1717a40888dd70525048e055802703b246bc6ee87ed04fa0a1c36786870f56009400b80ff014601fc03e83130312048c03687f30892342c6f14ddd9bba09d414386cf0e5246e2685ce35051e384a091c1231a160a3c68251b99e9a21f26eec025002e03fc055802703b246bc8dc8ddca37f46bc055802703b237766ee91bc9bc7375c6f14ddd84fa01fc03e82870d8e46fc6eb8111051e23e40978dea9baf37741668dd6a37f09f436990a905a204bc47c903d8bd240f28dec27d00fa1f44143812f0d8e375c6f590a9051e0b428dcc08100fa46e423d83ef04fa46da8ddc6cf0e5210528dcc0a3091a06228dbc415236b0a1c8d9c6d10e5546c61ff847aa35f009408e45338a6617328d6c017004e072a468d17f11a146ae307875aa353020403f9196a34f17748d3502ba0561e6a8d3c293234b17fc325c64b0f01218e040807f0ae2218a8d1c2771fed218e8bf8862817702ec14951a18ec21e6a8cecedf0825466e2c085a0a33338b476381471b99465612781a703b5464e124914ca31b16942d8843ca3171b243ad8211051546160d681af0b99459639b87470999458e03b8233217545360cf81daa283032c18e8270a26714a41b64eef817e03047775131818e086c049512b8bbe189a88ecf83070a3e52881ce2b070a389287bc3d106f1438e1238217219706840ff50c984960c5417b50b781ae05cc02c90ef0cd242b431e90b306ca075a3cac7950ee942d68608fcca14b0ea42b75099857e1822848c0cd018a367a841c035010d41f60278104a01305cc06b8130a00f444c1ee4ffd8e961e227eac07f04a202d27e0c05921213ede0b98131220604527d2c0531f47146c0e54f9d80a600c27c9c5f50b993e46070811c9e170f247854f7384a20bda7b3d0250de53d967e886249ea3075478e4f4f89d614327a6c3f108293d2e249861e9e8f124c2154f3b81b604ea081c1090032040a79cc3ff08553cde129900e9e5b111476a4f0b86660dd2784c2891e0316cc2884ef98b9e) (ReplayFast.packedGroup 6 0x18cc2cd81e31ab10f5e1c183d707b202c402f85d323ee47ac6958f570c4212fc76a848f0c3e218c69b807502e616040308d4d00aa36148ea82430cd947b60308d4d00be34ac2f9862b0be218b48ea91ed1ad947f63bb91fb8d920a12469c8c106c2234a8fcc1bb20f5417e82f8600a3ef0df48facd0d08a519d6043867501f11e8e3d18fc0a3e347bc6af4d0d9a1a475a8f4c6cb20953b2639187471d2f121c2664d0d9d92181c3ce8ec900c600540108d0d088e153c2aa8fdb0faa072c0dd8ef69d1700ec03783470dfa194273fc3851d2d3436686879d1cfe156c0318023002a1ef41c183850aaa0d5c7be4d0d8f3a34342a980b100c2351c6b391af1cbe1312686c79d0f7a008c00a8d0d23d23572686ce7f00c60dfc6af490180c624041c183851c6d24060318d0f06fe34323ced1f100be3b24303806112020ac416f8e5f1cfe173c0588447098a3a2c45888ad117618a43ce874b20ce1fc48dec2d91a4d3a2e8de83831acd240676486071cfe47c448091f507060e14031805f1d163df409084271c4d47d676491f1088e181c2e780b100be211445681111d2612fc247901f23e702940c449019d92181c0308d471d9247c42238901108a47cc45649019d92181c031890123e6153c43283611abd47ce0888ec90c0e017c69051f18f123b228f7c383070a3df28f6c28f10c9478e0329080a39f0e0c7c64ec98aaa475c7648061002a00848e781cb23c607940f3831d1de1473607a841a9d9347b40528d83239a063c82880611a9a017c695801500423b240e58d4303c635641888d6d051e06ec43051ed9cfe018400a802123d647347ab91d723da35342aa81cb1a86078c6ac83110b3640da8f6d05100c601841c18f3300da153c8d751eb80c6360c1c18fbca2e709d48b951e98aaa0d5a3bdc3230ef53c5e0dd889a9a93018c0308d491dba07a478b511ba2360a12764c54b0ab23b228f3c1e303ca35628f2c8d1050947560318d850a5235ca7abc0b1098939fe8eb91d51eae018400a80211cfe35342aa81cb23c73b8418e81e91e35478603080150042072c3ea81bb1dc1477647681d51099472e05891ca9cff3d5c00a802123ba35fc2cf8d5903c639fc6a151dda3aa3d5c8ee81e7063a3db28eecf5723b9477e2cf81e71d09477672e8015004215640e5859f03ce079477851db9f863d040f3859f1edd476637e8344a35f46bc3d8490190a207542a78900a3af02940c751d59eae473a8e9c55b1159474648081d510a1473605891cca39f02c47cc91cd8c12472e2f584c4a393075c33e8116a38f007c00a8104a38b048474751c3814a47060c782d9031146fe6b38e93024238ba72dc4871cb53d9607a88e08e8b3d943a251bd80c63e328dcc2e50ec60c0c8dbc6f70f3d46c636482869eaf181c7ab51af83aa1f628b0c61f092e0d4a870c21704e11e9e3fd87a6a05312fc31a4837836a06ec41b50218922187a7fed1b320953d5e2ad80b1014a15541f680a51eae063a7edc7d90f7a0d843e54f579ac6018479280150042079c0f28f5b1df609ac0e44f3780c2351c78a81e91db53c260f381e51dd13b2642281d5116d3b0e1b083431ef93ad60f38f569d13005401081ca9cff15540e54e5f80c2017c17882b09cbb02c405283ec9cb70fc472c90292041396607a8f4c8cab1954383838306d200140374e57820a03fc72ac4970855377e00e8023005200bc7e5842e9a331bfc3884d0b87a20dd249ec4fb0add248e2a1914c922f02a40c7490d865a0ea2475c5f30c6511be237814291cb05cc06b811691bb01640bd90ba919f0cec2e646bb8476075a0fac1f50d761bb42bb487790ee15da462c34f009e1472454ce330c01218e0ae8f3a90b3216449e80f51405216607880f713291e9e3d380f70f891fee07880f50ff5215603081db004e02d2427c7770e9e142a425c4610e6b1cd40a748418b0e20462f886308e4f0d0c39384170b6216d428888d1050d1c9e393872b0ea61b4478445a78b4e16a48db48058be60bc431a452787fe137427284770a4e3b52207c5b1081e14423ffc4f522fe3cdc2b347f389ea07ec2b447ed8902127c22f47e1803245823e4c2e506091f0e02680968f57351c78f83811e41082642f800390e6212c3f082090246060c8d78003100a0204014801700fe45fc42788110c12111422487ff0f561fcc1ab811106863a22001c1230f9246bc4208457025e000c4278608800701f4222844909ca136c7648017010200a403f807d22fe000c1ab88c50f8604443f648418246213c3048841091a232a427c08100fe17042b648419196020403e84db08f120ae24580f31e99082610488dc8db317c436c47e1841223743f088c48fdb01f446588a908ba346472e83851cb11f860918e5b05b21f8424d88330fda20aa419c08100fa124423c47e19cb60b64091884b0fc21fb62f586090fda1e223d9c07b004a005c03e8ddd09221eca3f0c123235e02b405582ff098a01fc03e8ec91ef20ba416687e1022239fa415c82b121a128c48b482b893a12ac49147d182223a4a3e4c0ab004e07623d7cffd09991e262ad844c8413082442547878bb6430a104d1af02461ebc3c387890f921fe410487b91bba377c30786170da21f448254209815601ec03f802700fa1214097827d0c1e3ad46d78e570412185c37282d1051e0764757480b8c2e)) (q (ReplayFast.packedGroup 6 0x3bda183c307218e1802706c0631f16345e7088d1709bd34a60528023002a421c1a981451c192406011801512023f7a68bcd1706fa008c00a83550a3634a2708c4df0336384471b81210f7d38de031805f1cfe3a6a70fc1830f4d384691684e300c6387c9148e109c3f0df42e9919119cd384668b806300c2384435b81e71e65384627291d69a2f0c742cf90d306fa018c01180151a2e48147d583851f71383620580f89a930b8c3ca4d29a446018c6a481e51dd5348e00a91469a2711a430f4c458c420bf226fc06309be35ca480ced506a51ad605281868d13008c00a849306a5137e03184df1abe316427086070c3e0c6416444df80c6357c031837d22f235ca0cdc37d0162029426f83ed0d12066c03186b51abe35741bf8d628d6b1ad46a084df8d12066c35a84e509be311490f890089bf007c00a84df0926125408089009a1f017c691837f1a5124064808d12988b007c00a85d3020a3112399c4e522f11a2635a868909ca02c434480a50e651a2668783850d12066c35a80631c7e133c90d861f09c2387a687c68903361ad40318f7d1c6e33746a0921b09c2187a67fc4390f951a261c1838103361ad41be8689242633fc3038451084a484267fc38303361ad41be80b1014a018c88a920c8d13481c71c419b86fa008c00a83551a1e066c1be854900da3f6a0cdc6b51c1a181c1be801500460d4c2138d0f0336017c67f84390d11089605780a51f42089413846898f96240c09586890f021802687ce1100c6393c6874e119c221ad2915c6d10515489623c845d11ed3836706837d0d6a481e2728e5c9c9b342471383831c55383635a8e0d1c2238aa706ce0d0d6a0e0c7088d089c1b1ad40318e111c4d1ad635a837d0046007c00a8e0d092a124c1a981071c9938369168e0c9c9b018c720cd151c820e0471d4e0d8d6a39347068e1f814a059c0c44e0d803e005424a849302011ad6706837d0d6a48ac1c08e1f244a079c7114e1fa442018490f8e129c1b018c0308e1f1c1a32bc90f4e1f8d6a48ac1be8063245e387c90386b6a45f079c915522d86fa3972915cd152436484c30f52298632187a35ac6b50b3e39360318d151c820e0c72646b5a4361ad290ec063243335947c583831f291ad61be80630c3e471c62f859f099e0e0c1c08fae899f3394214c38519b9066e1be819b099e1ad490c921d07060e0491484291f6613547d7522983361ad490c921d244b486c9125227803e005416d80fe8a2715c40de828b11a2144a912c37d0702187c910d1c719c148760cd86b524324884031837d1f720e1490e8faaa443133c35a84dd2441488e12d81e71a9148860318fbca43f486c30f52198d6a066c03192191ae60df46bf837f243a35ba3cac795217948762149207a40e486e00f801502ca03fa90cc4cf0d6a13746c151c7804600542e985d106ad10a6011801508520d4a35ac4cf03361ad48e384d909be359c630868521a5471e35a819b238e48646c0837f1c2235c290cc4db099d484e00f80150ba604128fbc5fb0eee1b248258878902b120c40a51c78d6a018c26784db1ae91ad626780630d6a0e141c084e509b63eea35ac19b0d6a133a850d0a1209541d62728fb09c23109c8e348fb804600541a946b5803e005483a80630d6a0e0c26d8fac8d6b139426d8fb0899f47dc708819b099e0e0c90c86b4899f384426780b11b0623ec48c84c523da018c03084fb0b0e151a47dc36111f51ad61c0838300c23ebc798859f03ce1ad2708d1f700c635cc708837d016202940318fab070a484a708ce11033548660308021243d480e2d482869d131ddc36487da9c230df4011801506a6109c68b8063004235cc90e92029a2f018c0308f3283370df40318061004600540cd8e0d1a1e345c71f8e111201393e0308e0d06fa008c00a8e1186aa146c0f28dfe9a2f066c0318d0f00c238342cf81e71c3d066e0cd837d1a2e39741c083831c21345e0cd83831a2e137426d8e4c9a2f39442728e4e8337345c1be8e891a1a114c68a41998336066432051d58bf619043ba4e8989b63452267c4c9099d1a1600f80150c3e0b6407f44cf9d12475468684cf0e921de4342812b0c021f7218bc61f062e0b22908c01f002a187c07f82d905913a268fb91d524223a2290ac1b105153da638786a29d133da41c08e8923aa34340308021243224b490a921b243f485c90ec51b19b1486e7d785991f69486603080210a92336490bd21703ca07a479f859f1e35485e7708f0d03ce167c778521586fa02c405280610a520fb479f4f69a3aa018c0308fb91e66167c0f38f68a4270fb47dc520f8d920a2a744d1d506fa02c405280631d120fb471f4e89a3aa0df41c08e5d1c2338e49078e111d12380a708c06103ca3842908c6010efe1d2c267520f80c2384428d81e51c0548367c4920b87023e0278cc023002a3c6279bcf091e6d482628d8e88a40f008c00a920106a947568ea838507ae0df4686806308a63eac03180611e66008c00a920586aa146c901c1e51e0948062e8861ea3eb175c31251d580c60f5c8fb8d729eaf1074225486380c6018402f85c30b8e172c2a382bb10c90f5e1bf838306fa0f5c8fa8d6e87af0df468683d70896008c00a837d07ae0d5c28d8549070634348f58d431eae01846a691ed10c618bc8ea88ed125a18048ffc77f0e963a5a431c0611a9a) (q (ReplayFast.packedGroup 6 0x9a41175017a02e18028b0cd77207e41ea744ce891f99451e39586d10fb544fe7198fcca27b070c28e476d85c61db23f8c0010fe144ce20d9115a3660a2a860c001115507ae0ea81eaa16f17ac31a50759d461052831d0c10c013fbe25188fa9097121442546a180a61a82333c1750ccd07de0ba81f68cab030432a4c8f82f6323a177c23d05dd1e5e1d987968a47032c2914fdb890e3962293c4930a4d3f661de91329fa702f40434fb7849644d27d1c0d71f6d3b4e1fa8ed29d1b12047464c73817a31ca0f9c23d03e53d961da87908f1b08fc3c6478b80ba1e2a3c2c0350f0934ce2498d329a2f014c68b491b875a246a7aac0e102353cde17287629e33121c7a64e7b890639ea3b8c0b90ee11a2629b86889dd70944807416f809205ba752c24f1fb13a6e19684309d330f4c73fc253016939ce81382869cd306f410a4e5d8886139a727c19f03b138fe22286089c730bc44754e37836e15c47a74e118492077a6d9c02b0032072a047c0c5011d35e60cf81dc9a830c743d146bb832e1aea694c04f020d3476241848b13e9346e249842c88df03a42374d17842e146c0d081c89a1f0ffc23b464d817a0ecc3264cff890a418a47dc5d711f5246e19283a0920314ec68548d381d211cc0a1484f85f636cc17b47a38196061c0c782710d6712541ad46898b8216ec2e381a909bf09240ed43d780ea035c0b99080862f400c0c3419b8bb213ac42785fc8003066c00084df062e017c1c18ea500c2477c73a431780be34aa0cdc05f00020f5c26f837d062e1acc3448c47240e066c3d18fee8d130df405880a5004600541c0868907da234c0cd46b3862e470a344c05f238e320218bc4e500021acc02f84df03360c5c9048d1a862f017c00086b306fa0f5c26f819b238e1a2430383171a3e01840f18d1c8d67137c000819b0706017c9048e6900be01840f28e728337017c687838107063a62000c4df00021acc48d83810706066c26d8cff20e9066e00084df1236066c090837d120133fe0cd891b024233fc26f491b8d6600041eb84df12363502622c37f1b01246e27284db188a0dfc48d8d70988b136c6c0891b88722302480c90108a5246624183f30825240667f8d0c91f73f4c31248d386a61e8e211861e8d67137c1be8023002a0d542a488d28573136415c4673838a14721ecc5d30b9e112a112c57b062231120acc4090b9900061be815909be00041c18381044a3ebc344806124420f5c05783d91eda187c8a08221242d0f6603081e71e7d08960ac84df0002066c09084dd0f9610e426f838300c2476a0acc37d016202941f684df00020e0c1c08faf00c23cfc0cd80ed06fa02c40ac84391f8612fc76a8f1903ca3c320acc19b000204843e540018d660f5c26f819b06fa1e8c6bf837f075e35bc68b81590d120f6411288fb01a60154089908f0cf201cc00086731a5233f2112cc5f017a030c67e82251ab123ee0ac87a31afe007c0bd817311f647ac69b84b9028523ee1be84df0f4635fc1bf8d6f033603b4058817b23d623ec76a84c687b30a341eb819b01a61acc3d18d7f09be0ebc48080af00c235341478d6d05fa05641be837f1ade1a2427391ed1ec203b40318fdb0a8e23ec2e3842c82b30f5c26f87a30336034c3598d7f075e2404057891b1ada44f41eb84df0f4635fc0cd80d30d660ebc48083d9014a063448c81591a2e317c02a908f02e634dc0ad861e9a2f01846a68235048635642cd8d8492370294480818d123201846a6805504820a3c0bc908f07b30f64466491980e601d467e81571a6d24060308d4d00aa0c741898d591ada08d4061828f02f21e8484747a38d66137c1be80b1014a1e8c1f6485b8e961bd23d1c4dd19fe360a359c4df033603b41be80a50d6635bc1bf8d7f0f46063c27184dd0866360c21c8f648f4703b472e84e30866387a359cc5f06fa029401180150d6606248e191608f3b170c2e582ba8d670df41eb8c5f0d1248a41be868909be066c07683d70d6635fc052818702b2317c30f4159828a0ebc0308d4d01a602bc02a802102d2056416d8cfd1a6e07fc039803d017a05cc6a9823b032e199c85b913d1ad91ace62f80a5120235e472e868909ba3f8c6c192290872061c0ac92251a6d0f5e0cd83d70d661e740908d648f3b1acc02f8e908d67066c1eb84df06fa017c3598d210706481c8e246b383360f5c26f837d014a048446084391ace136c0c7879d08a50f5e68b837d0336017c69080d31c2248746b184df075e0dfc6ae83d702f610e43d18d550d6619e43398c53014a008c00a835306aa102c211851b1b8634f4021913f01f11e8e02f8d2100c2351c11a80c30f450f5e68b84df1c22358c90e80611a8e018c02f8d6709b60f5c686891b1c6e216c15882df0f2a247c317862d1ad20adc29485c90a8e246271bcd0d1236359c02f8d2100c2351c031828f1c6e356a359cd1709be38446b1921d0336017c69080d300c2351c03186b31ab638346b384db07ae343448d8e378f2a247c317862d1ad214a448c84fb0a8d384668b837d016202941f684e51ac9345e26f838300c6018468b920d1e4a07949048efa9a2f137c1c080611c22345c78f4e118b3e482479b4e0d82f610e408a4d178b3e079c7aa44df86fa02c4052806309be345c7068e1123de44547c44e1180c6345c26f80611e42005401081e51f46) (ReplayFast.packedGroup 6 0x35266a48d3d1e123b6a74ac1b51d294cfe0da907aa67b0adc99dc0e50b994ce605382faa66f1ddc36492a8a66b15b42c281fea62f09fc99a4d5580c202bc98b4a81809a0652448c89115012a1e8be902f0c012a06062803e94fb2a1c540849d14f935266a48d54a63b4c742b45335850200c2999c3c507d92c4e12b81da95672c4c1748ab2a6633c9c77e81e51ac94cbe1f685a0a65b121c5ec4891809a4cb416d85d109ea3a842b487f326223b940fe8497112202c422992449a9307a40f18d469123022c03d80b52476000491c88ad1162224443684a31a914cb616d85d120424c3a48fc91f12261274483530f8aaa4c740f882db0ba2166c30f849502d608bc0d88e950ae64c3c598888316e14c3e85e87770d9241ec47d930f093e2caa74acb33263230024cfc99f1d294cae17182ce92df0b844b7499f824235b235fc6bf134a12ac4cf49a9935212744d14d559e2a3c246aa4b0980a20412554cb0905d22aa23cdc2e505c62a8236bc6d70f354ca62f782b2a64f12548a8532581ba037c2e6532381ea3b22159c28105654c862488474910741ec171903e90f3220c2518878a63f1b2c83d531d85b617442cd861f02d608aa98dc5f70b9907de0cb81f6a63309dc9084c3d83aa30f298bc05f05f60ac298ac2c925812ffe2fe90bd17fd4c4e1718764a2e70b848b95311892a187a987cbe717de3fbc5ed426985b6022c134822aa61b0054011806306b20e6a4b8cb5b154a04444b8529d837a4a72985c00110414c262418ac6a60f0444748530587e60fc45bb530386862e72980c4bb0c6d4bfe1a18b949c8b39143184c0587e6301297ec48717a54bee85f8fcea5f31b443c08fcca1f3035487c52f785be469a7d8cfb10a1941062b881bd0ed21d44812828b050a03b42d9904108614bd60368d3c8d7b1af437852f3a1a20f6a978c0c307b94bbe0de8dd2a3ab17748ea52b58eee4ad2863c305218e3f3a88dc27522354b8685b92e1097d48c613a9230a5db09d42f48760a2cb12048b28fc4a42f1da47fb8725242d4bae0908e84a0830cfc28847458e8a133279bcf372082497a35fc49f0946267210ac1bd0d7e0852974c253206d4b9e7b38286a5cb0a2c971c6c90d054b8681b83d3216d4b7e6978284a5bb498452f52db8936379485b52d9948a498455352d78bd64262523c1b7148d46d607a91b4905f02cc129882ea5ab17c431952d389360b7c85b52d181ea46d440a52bba57611ea967c02b005e1022933c0f524cd4b363be87590a591bee07a88148c7318e437d8346a597126c31a52b1803600bc1a94f938ba213cc7c94dd39ba61b449588284914f000445352c984ea177414852c784be0c0a962c0010f794b0e2eb85dd0bb22c02960c11b05614afe1e583cd24c94af6229842aa5770f2c26252b987a612fa95bc0a3031d4ad62ff8aab8bba176c55552b382e203140c74dd38f02374a958c5af0b52430a957c481158d4ab605984bea55741041434ea39d461182919c3ef0b6a48ca954c1b505094a9e25591f4a46748cc21852078362428a35fd2070d7d4a960da925ea5471bc4184529ba536054a950c4a320cd4a7e105828aa53b42f48f2cfd70eee16cc8fd4fb18b5247926c0cfb11f760e046c0529b8d361a7c81286170b5e0a1a94cc8d11e9d4a5e0de8a7ea487127c921529589022fa2949c1bd14d94a462ab845289fb17d427e85cc984b12ac24f8c248ef31de48324e7380da04aa610c5d70bb630820a8c27501e239cc0a8528f891e0ffc2158ed5065a4a36028835497ff17645ff528b93fa12245f9528997e212244fc528781da3b52942c48f07fe4a0e029804f0861416682c85fca503096c8c84c0587ea301293fc3f1183d49f62418be8a4f707642a3527981ea1052379c7510de5475613a91d4a4ef12ac611527581ea169a939d1b5083514ae1b085ff0efa1d64295527184ea179c320526f837601b4681526d8dee4372935d1471e3146ee1f891bb0fb549a60de91fda3fa3f32933d1b51cb149962f58630a4c70f542b985a0a4c306f492fc2750509233e19c88cea4bb06f43059053a456185a19dc02f003a0cea339c25b20a50cee19d832d0ce5496e28e855706a5496607b85a6a4af0004422521ba43627c42448bd0a437121c24589f68b4f169c90d51918782464292ac1bb1e9d16b636786d10e52185c2d68418a4a73a8c20c4ec989463b2478c4edf9dbe106a3d7c4a30f5d49461f983f118353fe67fc850ca3fb09d48fe524f84b21682926cdd51d3d492e364904b050e09d454e524984321682923c7ed0bfd49160408fcb085610b419680fb00613a6e040803101fe3a6a921c4a31835490616b9150a47f036c07f523d85c244fa91dc001117548e600088b8a46f0004448523585ca44fa42dc85b061148ce0768286a46303d4143506981ea41a2917c2c9193148b672485a0a44b03dc86a503fa07e45f28d1c60f2345488e17190bd205e45f2910c5f10a8d487e8208626a43b03840a0521b8bfe1ddc83ac6c90e4641d290bc5b5082948468fe8600a4071d6c3b48777204a480c2fe520d9dbe1062904d1031a11481e812828aa40b1b1c14251ed83aa0a52819c1112065250e07b80f512851fb690787768c8f0fcc3f685d70c8d47ae2f5919ea3bf030c31d51db8612431c2fe51c7a23a35928e2c01d039546461e685a0a2f3))))) (q (q (q (ReplayFast.packedGroup 6 0x128421a8865121e09d47e791a70eee1dd436486d3052a0bb41f888b911d90bb6180886104821cb4000805f08821904194836b0e0e1ba4176907b267e07940f1883904d6347a430c05f189110d602a85d5086a17fc3ba86d310c209d48f648618baa17cc2ff87750e5a11041b087770d92211473788610baa3b72430c06100be31e432084eb0aae218276ec05f0a4a1904624cc4903ca0a12737c5f304ee20fa21ac8cd093a17cc2f8849b00c6018402f83f1086a39bc76e88b923b93b76031805f00c239bc2f981d510ad22e62dc85c31171379e29488fa91df017c1478e9280ab015476e8ee30be6219c48188ef00be007c00a87dd020a113c08880f51bcd3c1e46693b701621314477801f002a1f74082844f01ea3942771c8cd00aa3b7449893b70162131447784871206018c030805f1dc63d047538fbd1e0e1e643918e590fb93c1e2ea90430c4a0a3c29488670bea24b2771c055089e3b760528d0d0bd6247c754d1c30312397e2489150923f233448f84a3093e23da6a2c00103a5249e3ef84a30f950156466806100be000402a8d0d0bd617bc2f691cb2766074c223892709460d9c835892e924f16e42e18907093e23dc45cc48f0f4b4ed423b436780c601842518439125e075479941d3915a128c45d40558162018402f8903124e015473693af098a17cc43381110fb9015649387dd000222e402f8015004201546908ea903ca219c73281d503961534496405592061e9446680b100c60154088810d021e219c2fa8e5f125a13149db81d103a6359c1b38f8c924f000445c89030f4a2334058806300aa005401093b90aa2155c4968927039606ec76e81d503a2074c43385f30fba13149db810d021e3c1c1b38d449dbb02c403180611dba10e477184c50be60b121b3c36506ce019c8f153b9858a3aa646680b100c6018402f85f50be624b426293b71cee34b474e852903ce3aa42cd8e86a76f24c42518902a76b007c30f82d902754ece42884a310d14ec685f9064a75f018c0308f2108723ca2919c6c90c1e09dc320875b08fe48ca9d6cd470a52357a9d5c39708614ea62c08ea0a74f1c8c80a52a38a8a2c4a32ac3af0ca90bbe0ba82ee9e73123c79c487d80f221f2847c059211d403616c900c9f0f0eb47c3529f870a00ec037518ba53e083e308820f23164a8a94fc75b0ed21bc4812929f061146d672c827723694e96028901302014e8e2f5863104b242da9d0c45119a14e7e078904a8b2f17c42cb8632a73b0fac9c3539b81ee412a9ccc05106a542e606690b899ff33fc9cbd02720954e560c29386a72738cc2fe539184ee4e3e0788de29c7b162471e524f8496493a9c6c58b0c6d4e2e25d919ea713093489a538785e602d2973d2e726994e167168d6502423a428bcc08b22f14e062b48ea50a8d4df603e808108f50ede1db879188ba1e4298ec5c30b8a03aa465c48311954c3e346865092a30b8c4a84e959722121c5cb4b8f87820fb21d1c4972401056e74a82db0ba2187c0ad8e95092212545c784f5263a4e049be930f0746438c84685a0971f4dfc48b890d26f92c0e5818b8ea7073c740f28d5a89f313e49af5305a60a2d929c0c491263a4df48719360a6ff13d428e537da61e3a8290fc2e3243e41ea151c2a30b994dee2c28fef0b414de62c28568a6ef42f49b7c2e31c653a5674a84f502b64dbc5358b7116624dd61719347836a4d1a9b7d0bd0f021bdc9ba90dd26dd4dd65228a3724460b8c0f890f90ec93a0e3078e829d2b3a5453653738afe15a29b8c49f14c94dbe85e8777160e1b2499f536583e245f2996d339031d3ece5eb848717e53d167d98f9a9dcf4cb45fa4dc581024d926e0cdb51e8a37141038ef09b6b36d4101820b1b8136d66da82051dcd288e17282e314454db624384d0a6d70b246a4535b814e063a9acc48716c9441605180ab04e13ece7d986231f6941de37b8308916302cc4584fef848e09342b44fd380363d2612381fe9d8f0b1c7bb4c098b363a82458c0a904e1056e0c182d90ba2349c0ad489180823f4a0adc2d90ba2187c16c889102fe056c135822b04d6217c0fd936b07da02d46e79239000215cc45688bb1fde22c20add35b0922056c0b3d34b26d64d620add35b02b6059c0a2831d062a0c0468890e308aa41dc1468ec71e9238b46048f76a0ef41dc08e8d651d8e3c9c7a48e2d1eee3a440909104a6d7160c8c88ea0a6d3029c059932ea6cf13d42cd85689a2300ac688535b85b217449ad861ea6cb0cb40185363865a4d868c883a8a6b7124444882d926ae4d6c75084f5266a4d7e00d802f24b54d6e19d84f526b6496c1d4801b016607fa9aec0d302294d6e27a85690ada160c9acc33b07514d5e135822e912322440b59354a07709dc81d535585b248029a9c33907514d4608d82b6a57b125c95e4c31984a307c2518c308d971b2c142534f9aca3d740f38f26a1f315cc2b4445b8dba1dac22d82d0981308f46044f4384aa076a604c2cd21f12246604889109ea14740258f4296072d5c1708b02a69b0b8c1825347a68e4b1a9a5c4f51d4215b40d09334a4ff0e9c7504c0989ea4d2a602cc0524fe30229a5c8910a3a087c98e534985c64c7a9a3c8470de138d685e87770d9241ec583499f933e38d2559c5f5262e17323cdc79b15654d161718a92a68706d497a5341836a4582784d3351d41) (ReplayFast.packedGroup 6 0xed41938368835f07fc0d78566886f05ec8a443f989ea15a2194c5810ad10a4e2478d0e83a7075429840559182074c02a8293065234347f4849b07f10ca646683290a9a04443ee8293086e1ba23b5cf27051e3dda2a6c29306520a3402f82c51d210a4e19481d30a9a1dac08880551a1a126c31a82df119a12742f4800104ea0a4c36a86c90dba1c8c7ed87c5115622bc24783ff08ee04b421a886c8f8b0a3422388e70fb60154686849b0c6a1fec24880af05ee1ec616c91508ed70154686849b0c6a233424e828d00021ef43e684470ed61ec416c8e5e8f6b1e8482547b18f8a1e9c93547a1a3663c623b5c0af05ed1ba619488cd1f9e1dfc3a586e91dae1f32312c2df25951536227854d23ad15d669081e51cd915368f98521892e174c80f4329814a063c19480b1097e074c424805500c2017c17882bb0b7e02948e19021031110de3ee84370f690fe605283f88943176c850443d8ab648da21bc2770c1e176c7e790a10eee03b436487231daa41ec3e281b1090e0fc43c390150ed6142419f84e90a3a1f521fcc18f062618d2194c1d310920294402818e83a70fe429080550652074c4608625119a3f3c3bf874b0eea3f443bb86c90bb617e4031806100be113c22982c5086e128c31488fb05be15cc15d88630b92151c4439067214241ec40980ed0376125c492834b086110de446892f20f606ec2a6892a87f3148402a832903a6230431288cd0bf202c42628453058a237c7e787750e5a3f443bb86c90bb6018c030805f0c16128c31488fb05be15cc1228575057609cc21b852909423a7421e839902f20fe47dd80c10f42048414347a18f42423a290c1d311821ec4312443780c6018402f8f351cee148421b86408f63074c14690e88c4b23347e787751fa202c426287b10c4a237a3d8c8cd0162131446f8fcf0eea3f44000806300c2017c25186291f1a3ca416f8de7056221942a888448c4b018425187e70c51074e19488cd03a6240c68686251a8a007c00a8447020918960e987cb03a6240c6868329119a189407a87f511c118960e989031a1a247c48383290162131402a80610c4a000445687b11c16154c8e847b183a60ca430389028c4b343430380a500c2017c15882b703121ec416f85cb092221e423b812d1d620b420e9c7e30fb20ca4466805f0c4a044400087d11a1a128c0e9844711e603d43038de08fa31f64312811101621314466805f276e1f7c74946258fc61f6419480b1098a015446680a500c2017c40093b71e0e114c43391d70312125c31287d11a5a39dc749831d03ce3a1a3e8c06100be04846b383130576172c9d5462592621784031806100be390c70a87d10626189415d48019a1a247c0528ea88fc70ca4466801f002a04143f193b70feb111c6a247e3803e005408280ff092e484c07688cd1a1a24c4444904b0d8e3f4431482e30d0a227a312c06300c21724444904b0d8e3f4431285730a52151c49647df851a0b123e8c05f0fbe1f4443347df9262018402f82b1056e0b7c13992ab0c511f663ef88cc865302c426288cd0fc60ca43ec47df8fba249c68647d980be4e144938f9886531f8c05884c5119a018c030805f0652182c3ef85d7217a1dd47e887f5094618a46c18fbd1e823a9c72887d9048210dc6f380d302f20484089819922d91fd63ef83290bae1f8c05884c50fea247c76a88e10f9603d48fb47f58002018c030805f1f7a3d047538d831ca223ec3ca8de7077a0db4069817902421c1c7fd81148fbf0ca43f180b1098a1f7c481800123a51f7e466805f094634346c18ea71ca204843ee43298fc6241c46680a50fbe063c19489311f9e1ddc3bf87230e963f6c4798ed5123e3b5c4894329800222ec48388cd1a1a0af49d9855306511f8e00f80150fc604123f3c8ef1e511f8e3f1891f016213146c180a500c23e647a0818f063a079c7b747e3816213141ff848f08ee007c00a815501fd1ec613b887886cf46dc9a64329894624bc030805f06ce41aa176c0c3061101568eb83290f620bb446680550baa1f8c47b848120b51f8e7e7877f0e96419c2dc87e3237a201a3f1cfcf0efe1d2c76b47d980c2017c7a0828f1d4d1ec6194848f0f6216e49da432981620ca426282ed119a01543f187e70bea17e4031806100be007c00a8105089e3d047538d831f7a39440908de70fb11f9e2fc85f70fce154486047e78baa47fc2ff47e3920e23cc24392fa8f6301542fc82ed01620ca426285c308ee123c248801f002a041c3d3844f1ca10ca61768055119a02c419484bf0c561ec42ea85f30bfe1dfc3a587e309960f5442491fd1b9e00040da88210aae20da3f1c4890fe91ec62dc87a585b24082194c055119a0bb42dc85c306521ec424887a48f630ca42e180a5003e005409d84770c3a123c84385d50be61ec473787e71ca621323d8c27523fa378c0d881b526ae209c07b87e28943018c6ba85291b0d0ca61948481118d0ca62ea905a85db233402a82ed065217cc2ea84a1100220e43d887e71cde4e3a41cc1110f7d200642887cb100209d49c744a18be60b64250883910a2127442b483985b2128446086e9893a04443e644a18b72408221ac27705a10ca6460832911990bb646682ed11820ca625188de85db01542ea85f10be60bb4428827523a2469414a42ed8be617c4310849b119a01542ea84a5093a)) (q (ReplayFast.packedGroup 6 0x362415481e31b1d0aa6154811e8c77002c11c80c3075e017431d4b559b721e32299c5390a652c361c5890096074b1c7b392a8955b02d471e9155233d292e5258d6f07063eba525c37f070235fa520c57114d9243e4878b5505c22c02519caff17160b845a94a3194622abc1748b0e94630b941718a9c944b243c17282e3153d288e5118a2514660ba45254a23944628c41708a4092df25444b7897a92a325444af479b8f362c0a4ddcfcd15fd252655682e9161924ce4998207040636aa499cda7040a398a476c943133515162a280f101ea26ea2a2c94901ee24ca1f2c02f03564d7c1ac409d84d602746f3410787a2041a116c5d122b1041e9518545005e0dea04ec5cf04d60b24116821b00f60f9404e85cf0ba609ac0838f351976046c63e88ed195b113c66848ed8b3e048466780c111da3342641cc8319d923b602b84db19aa0ec4656864f11d932b666a817b01a601dc33b874d26ba383411e823b047e4ebc6658cc719ae0f447db410782c6041a646c5cf0ba6113a476c5d10ba623b494f837d06a23322116c61b07ca173c2e9826b05920794655822d0aa24e82348c3811dad0f961f2859b0d2132061928c76820f01240834c778fce1c643bdc70f073d1a462dd82170ad1199e02983588853014408343e584d6044e2e7922e813b173c13582c9013a3c1c00c826d022602e48668c6c8227007c0128e49013a3c1c2e88db3193200e4136826b040200b400c83ab0ba2174c0818691031e051463684c907ca021466786630e3e0f841be838506ae332204ec01f004a09b413280b5022610a4783826b0b9e0b242e88db31932167c66780c101a200b400c802b0ba609947b783570139044e070801f004a39241d5826b0b9e0b246468f0719a2167c66780c100ae034430c85b90c3609b41328113031d10a6783826b0b9e0b2479a8cd10b3e333c060805701a2007c01286190b72186c1368265024231f40708f13191a0eac48b8113830e136c0a28e4502e2086c65d82fb0cce331a04ec3ab0ba2173c12d859b0aba31dc04e864f11da079494f8383195a150c66e409d8b9e17442ae83ab0b7219dc37c870d03ca1dec04e83c9079e150c658919f196a32b448d8385172612ac5cf409d8a3e16ec2dc927b051a044c04e817b02f215ec3ca8c81070610a2640c5d10b9e06ec5e2477b8a3e338c65b877b0a8633a263bc51f1902150c0f28c769edf3c1c01c83ab06fa3d06803806e9e6b173c1648c709e0f09ac6f34ee387a20dea76ed0d107b908b68ca919304593b5e1a88cde9d6317442e98350940b0304476929f193d003e0078368927f138c846446b927e03d4502413f88d604fa4a8c95112a52a6e17182e515353aa6073813a96eb0b949a24b3d95b62cf41708b7490b7216c2664ea788d222ea74ec5dd223534ee7e6902f1f912206306860f110133e603d807f2311232e2218d1a917f232c45f4cf7840e08146fb493d810201fc49e40bb8bd2044405d4cf584ee4b9a230c3f508c102ae67b80ab19ea080c67c40ab840a081c69d40038156000c17b4d4f810201fc2b64d398052005c1aa4cf799ee34e41058d4e8fdb06ec3f690bc9d27160492483289d0f00bc01682829cef125c9aa4b478c2a34624ebc9d7168e12244ea49d7890a12044eb4e5380fe02048bf427b869e44f2077c27b01de0a1a344d1950d1215a2111c5d10445320e1c18ce69903394c6418c8101821dea737d1fb0b66143a72fc471097d330606080bf1981394e643859f18f52a0e0dd81b51505088e11181c69c8716cc1424e15a2b6072a6f3c5cf0592314a692c5711a4936b6060929e981b16ec9bc4a1b943603dc6064a0781ea281a3e6c2e50f9926be1a88c56935318642de80ad26fa12fa35fc6bf135226ba6c3c4fb0ad135160dd90f48117022c1174d278ba60b6c6934d2d856e4cf408d4d25837a201a152c5cd0a8e06a41524d1f8036454a152c255054a076268cc1bb100d343e1e993888c970ba42ee903b0c9642f2686c3d30796316a66cc05719b109e613c828699b3016402e8d2498f3175c2b8929c9893174c247861e962349948c390369563127c8fa4931891a12540a0492f8c3a08aa496c325073e34641a3492b837628ea493c0510855249627d937281bf036c06f8476923f125c21849138afe316a487cb8d16220ba4558490787860de2481c0cd09cd23be245875a91db00e403748e783ce39d208ac1df03b60a840d440d781ae045246fd32501fd23367fa8cd8918f46140ff48c18bb64cdc2fd48bb879624320d3c1a7228922e632d9082915f115c0a048aba30a40721c3c355005a03fa1b9c38706e5223601a806e9113430c443c5dd0bb62ae2433c01910cd21e613e82d08a3301dc03a8dac839b14640e64867805a0d52380c7010cc5219616d932690c7069c12781d886670f24199837a90c31a248c9851c90af0efc1d984ca90930efc2be47df80b2016c14a4013852a1f7c02c80129073123425c8476904f095c0ef481381ea46c2403c8070b4a3ec2403d1e50bf9200607b848b0b4d1fee24e8ed68c9319247e747f5a0f628da3f3c3ad07b9073602981cc8fc7124c1f38e5c8fbf0a4414a817902291f768d090428fb30f2c1d444af895e19aa3ead1910b06159a3e8c0531b891f362f1902b0ec51f2e03e80cd21291f160d481dc8dd304cc987806e8a9b) (ReplayFast.packedGroup 6 0xac3c88d91026207fc100857d06e2366c1de80671b1205cc03a8059046a0b8c362413186e2366c0338d8900ea05cc0688235215a368421c8da300b242ec37590ef0d1a0bac35281308f230dc46cd80671b1201d40b980d1046a42b46d084391b46016485d86eb21de1a348c791170d4b051418086a4801b05cc127800d1b22367c76b82ee8cfb0dc46cd8da5077a019c6c4817300ea016411a80d1005a00ac146837b1b2641ac0ec886321de02cc6c8868d059a04dc22b90a486e3019c6c483710cfa363c6ca828f1b2e33cc146873f0d42364c3afc31105ed1cfe125869383ce364a33ec5430cf9033e0338d89003e00948c380cf1b2e44a41478d8e8cfb00b48a4437180ce362402c8235005a19f41d583cf07920f0c6d18d9d1b3e05ec03c911b0cde1c7c1b8837706fa1f9a1b8c67d079e368c0338d89075605ec1e18d9f223608d41e48d9d00f2368402c90bb0d52147c1b88cf31b2a150c3038d8f08a6114435d81e509c2100c6c881e71b1a10c468b8d928cfb00b47c98ffe8cd719f435d437b849200ac7d741f9851a077204dc6930dd644040cb828f03e6097c88b40678136019c6d282571b1e09343b940678e7e026c0708d8b00ea0394071823518c619ac6c9824903f2019c1bd85351b350dee6c7805b077a43bc88d8fba80cf07e404d866b1b2609246c7805b01c2362c1258d97048e3644166873f00ea08d46d590ef06f6366c2948cf300ce25b21bdc09b016600b41bd41f981c2362c04d866b1b26092c6cb82471b220b341248d8f032e08d484e81f88cd71a846c7866b1b291cfe04d80b301c2362c00f802502ea365c7db825519e6364c0f38d8e894b446c6cf90cd19e5026e04d8d97216236520fbc3ab07a20f4c1e68d9b1b461e446ce409b894a363c02d80e11b1601d411a8175013612c40fb83ab07a20f4c1e6866f1b36368c6ce87150f2107de04d80e501c6318c2998025003e02d404d84b101c2362c2528d8f005a1cfc0fb88491b3907de016809b0ebe3b8c6cd84b101c2362c03a823502ea12946c7805b01c60394012801f016a1cfc3378715064e016c63183a108ae3d842e6856103ed3d8631584c68ebf026c25880e11b1601d411a8175094a363c02d802d004a007c05a873f0cde1c546d18f611b3a11741d083270ebd3d866c5884980b6158c0fbc1f71b211cfe39f8da307761d7e7718d9a8e7f3b8c6cd83af1b3e0fac2c084c48d4f424405a44b1803e009405b911b016a0f1c6cf409b81c2362c0ba84a51b1e08d4068801f004a369435380b7223602d46cf83c3078a366c6d185290c46026c3af88488137446c6cf83c51b460f046ce845d0136422439f81330962051426490008d4f369435380e11b1601d411a8175094a363c02d8dab0cde1c5485d8741005a45146d1915b0a52366c19983771ec236741c58d9f08ba246c6cc515b8c4608d442451459b5600b48c18d9b023e12946c7852900b603846c58075046a05d485d86a9051a1aec0eb8d9103261a846c690e31b2536ae1de83b91b551a9e35385f5023d1a9e07280e318c613ec2e644a5894a1a9a81dc02b03b51a9e01581d8846b08d4118802b03b208d43538da5048a40ea353c235046200ac8a242359b1e08d46c980250d4e09046cb801f1f6d1a9e6c782351b2609046cb82310d4e090c2c88da4a2b318c42e08566a2ab05f408f829d1b2d454e017914986ee3e4e1c88da09ec30e3c8bd457b85fa18842bd4e63848610e42948e629977365c0bc8d8902ea32ea5aac3d501960e6c26d870d031d0a8e14080e505451dce3508d928cd70a7c08f436d86da05f46cb87730496318c3d1436d8706446c1de805d047e01dc335866f1ff61c2c7c9836d0a52363c708828d1ec2362421c800f086d0db603b823f077a3e4c02e911b21761aa4337870b07060db46c48f6116aa363a7c9c05d223619bc38583830a3e0db46c4811b023e0a040728cd51f2636cc6c6513d8d521aea88dc0c119e543a61bf8f58a19b02fc8035095871a241a835c0bf19e540ee6588d96a057150c0ed50078b3e364a7fac38d1fe50db621c836c9f77167c6cf4fb1801636441b7851f23293ebe14681d89f3b11b48524f6f8196364a7b0c2492326077c66a8d8c9e6b032c789439f875a0c941cf4f078a3e00346cf824f1b2209246c982571b4a016411891630e8215ec76bc0b30c42188c6d184dd098900361278d9100ee09246c982571b4a016411880c3076621da004c17900b20a3c0038669215a42cc00681d6800f001c00491c89cc7075c33e88e49b73038c99d4dab9b3a0ccc6cd4da786223d82676c3831b3e13646d04ce980ee08f43344ce3a1220ebc1d683b31b3636746d2853b066533560f28d95053e363a665c32f1f39331e2cd8da499773d546c541a7846208cc11a82391b22363c0d38da4996f07a46794773862236523aec71b07b91c3618e8d948c770e0c67942a98d42363c0cf80c30e1a1c5c3ae87050e820ef402e838307c20aa428f9195229a364412a91631b2e05e46c481dd094b0a7c6ca42a987060ef43b9866506da18ec6ce84a50552368a0fac23f03e922ee1238271042e22ec6c78d8d03ca33ca658c29b1b2922ee8ca854f05923652350c1e719e50aa61d786a10eba1c141b5832106460aa46cc46a184720ebc2bb42a9917611c42368d8b0d4205d40b98d8d1b2e))) (q (q (ReplayFast.packedGroup 6 0x1c6d183711b36019c6c480d10132446c8358d9f1b26033c1268247022e36946c8867f0a5244f2008c00b01d2363c0338d89046a034412c82531b2e36440bc828f2285002e0748d8f000e368c1b88d9b1b42004488d906b0016367c6c980b309b2033c1268247097e36946c885290d763da40cc401180ce36246d080e91b1e001c6d1800d1b16007c012801102f2365c26d8cf300ca079c6c99135062a245a032c4db014e02cc8bb84bf05e604e40c6401181d2363c0328d970022026e12587728023004404d824f1b4900460338d8901d2363c0088d95051a01946cb80071b46016411a866f0dda07543508d931b4e0c442bd8da4802301946cb8da1000e368c00881f91b4901961b88d9b00ce36240748d8f00b208d4068828f0022369404d90ef211e064c1b280e91b1e019c6c4805901a2074431e806519e5064e0338d89046a034484780590cd242cc38280e91b1e0dc40c98d9a8023073c0748d8f000e368c0068d8b06e2366c0338d8900b208d400f8529049e19a438290b30d42075c6c9801122be0dac31d8d9e849f0dc46cd80e91b1e14a42b980071b4600346c5801f004a01dc03c88d51b2236741e58471016a455c2b29220839f073c6c9822581d207de3508d8e839f03a46c783711b36019c6c48059046a09341238da51b2214a403b81cf0d7506660068d8b06e2366c22b84711eca3672074c0e9049e364403b82350492364c83580671b12016412a8d9702f219bc38a80b3000e368c0068d8b06e2366c6d084db026212fc6ce84571ec903a60068d8b01d200b400c801f004a00ac63181d903b614dc55941318796397a075c4710751002e00f8025016e446c05a83c51b3d001e01580071b1e03ac12a8faf000e363c075825500ce36240bd83711b3610e40068d8b01d2039c11a80d10056318c21b86810e1604c4856807700f2002c6c88d9d06de147c0f0856505561732098c02b026103ae0038d8f0056365c075819920d6364c12481318262147c0ed41999b2e06641b88d9b01a2019c6c480eb086e1a043859093000e363c0bd8439001a362c0738059046a00ac8568ce9001636441b7824f0a3e026c0f08da5056a17cc311890883330dc46cd80d100ce362407584370d021c2c84980071b1e05ec21c8059046a06648568ce91f6106660068d8b01d2318c8358d930492045428f813081d7001c6c7837b1b2641ac14680671b1205ec01581dd1e0e0762003c0671b12001c14781f71b2d001e3508d9306e2366c0758da50a5206640338d8902f610e411a80d10262001c85641f78d42364c1b88d9b01d63694294819909360a346ca831105fa4994163419986e2366c0338d8901a2091c1258d911b2e0a3c335843681d71a846c980671b1205ec1b88d9b087208d4068824d0962026c856828d0449026e03b80791b22158c6ce400d801a03ac6d2801f004a0934258913501d636940338d8902e601d41b88d9b00b208d41d583cd07a60f1c3378d9d1b46367c385809a801b03ac6d280671b1205cc03a83711b36016411a8d9320d607dc337870b001a0f341e983c71b3a368c6cf809b864e10e431d8368801b364c83580671b1205cc11a807500b207dc3378743001a363c0cc828f1b2e0a3404d80eb1b4a44ec6d182ff06e2366c0338d89087205cc0168621096a115c22e83a91b3907de0338d89001a363c0cc828f1b2e0a346c9809b01d636941b88d9b077644ec6d141999b26026c1b88d9b003e00940cc8d9303ee365c83580eb1b4a019c6c4817300ea0dc46cd823501a242b421c8da31b4207e61e9862f22ed07de04d906b01d636940068d8f00ce36240b9807506e2366c02c823503f243bc3c787910e1e10e46c88da31b4207dc2b18d9d064e0e8422b84db097d07e61b88d9b003e00940ccc3ab075e1a9a04dd06b01d636940068d8f00ce36240b983711b360344059825904a6365c6c8828f059a026c3c881370776115c6d18593098d03ae0068d8f00ce362407581f91b2641ac0cc8cf3051e1cfc6cb41f981d602cc1b88d9b001a363c0338d8902e60344123824b1b22365c0cb82cd051e398c3c681991b463684351911b0d1a367c15c813681d70dc46cd800d1b1e14a40338d8901d607e483581311b2608961478d970ebe36520fcc00d1b1e1dcc0338d89001a363c0cc8d95051e365c1b88d9b077a05cc11a807500b242ec3a080eb0a5208920ccc3711b360ef40338d8902e608d403a80590cde1c2c85d86a9001a363c29480d1211e064e0eb801106d601b467940eb86e2366c1de800d1b1e14a4033812d1b1205cc03a8059046a0344632828d050203ac1f78131217619bc84790ad0d521c2c21d86a103ae00440c9819906d61aac03681ee82630dc46cd80671b12034400f8025016e446c05a8d9f078a0f046d18c8f1b390036015800d026241ac26f8d9282630034098802b05d6093c12a8d911b2e07e43c842eb801a40ea098c3711b36007c01283bd075e36946cf825721710036015800d04aa32c40ec400d894a147c6cb85370a7a19f41b88d9b1b4a0ef4033812d263a36240b9807500b208d4068802d0032007c012802b18c642ec85686eb0872368c6d0800d0262364c8a790c51b3e0a0455982b51f96181c228839716a904c60338d890a3e365c29e8da50a6e19f402c83711b360ef40b9823500ea42ec375800d0e82) (ReplayFast.packedGroup 6 0x8562b882148e830bcc417473f892e4912342d2130d091cce16b935689fb09fc27e471586560cd4218470d878616da384cba71776128c5d946f38ace15b41e88e7e8ddb071c0e581a1125d1bae0628cea866f013c82642af81fe040c0288f3881af05cc06b42a7805a047415382af066d1b1616d8f488cdb01341968354861b0c3430f417d82fa188c3364115949604547d546bba3e23e22355c493088a139a354c5c10b920aaa12ac25503bd18e680b906689e313ac27886388d4f0e4448046a58b0e38e2235c26b08d64d5a0f6c1d503d91a8e71b86f321b91a860ad855c83a717a41b081d28d2b11142164693888a046c06c80e51a350436087810d210119fe2e98f4a822b04547dc467da50a448a335c4b924c904e616b81388a1b1d3c391850d0c2a3d32208c411033511e605a84bd0b224562050c0a108f1199625e919e8cbf17cc9a8463d889e0f9c228463b884e40422dbc4e52119020e04189331b5116ae065818e8b533a1c19b42b982220ae22d2c277051115f61d991de856f0ad415b825500cd15ee12a81e087af0f5c31a45778936216a2b2d045052114de0dd852f8ede185c3a986d10969137e2b881bd0e9e1b2425ace430a1912c627485a5103615a2094c05900ae04a2252c6f7269911ce171862888d7071c87f81ca887713ac2f285b6886f14f4413441b8bb2428a1ebc31f1a1e18ca1dcc5e5231a14ba041c083126639841058e7887430cdc7ff437b88d603dc0788996812b031404a43718b0238e21b7d1110c690db612a82f686d30b841748b6286cb0f041d4431185ae3122175c0491dd90ae6078812525c61f6a155c33706ed0aa62a784528543127c3a2424f879a243211dcc311881075e0dd81d7051508d60dd822584ee428a0fcc5851c4107de2d58fd683eb176c60c81cf83ea124c2e98c21039e176c2ee8add0baa18cc1788b7705ea0b7c31888f90bb2307447b85a9160629d430f84fb1aa23a4a0fac5db180630840e785db0bba2b742ea863305ea18c425d88f911ee07dc07b81f483ef30840e785db0bba2b742ea863305e22ddc17a82df0c6223e447b85a9050e1b24378830304b6391a0face191415075e468850e839f30842ed85d90b0e30720d4c02d003a03fa0d3c0f501e228020ccc081079602d20cbc49d22c9064e2e185cb056906365898568827309ac18f41179b0636143118d6c822b292c1c28d7281d7122c07b8ffd083503a61d8817d0e99033e12c80b4813f25444b782e505d22582002c3b1017a1174099869521121c5432f83a1000a021a032c45d229500360268dc4800f001c00680cb034e364a003c00d19c6027c6c780071b2a0a6c86c4007801a3dbc0038cf303d2079c0328d8d033e363a032c00d014e33cc0f381d91b1d001e6cb809f000e363a004c4db0261001e00380751b1601e46ce80771b2200340548c63232a365429b85f5053217342399352800f00246c48179001a02dc0538cf300ae19a438280e9019e001c6c98d9903d23634491914d1b36147c03240e9a1220032003c00d014a028c0038c63019e364c6ca8299054203a465b8d8c81d3067c66540cf8196003204fc00d19e6032c349409b86fa3fca014c53b21ed003604d81f70136003412b802904b61682014c02907323682014cd950e663682006c061013641ac679805718c600346cf90971b3a01e40148d9b076a0c9c0f485991b1a36546d2914d21da393c14f8299054208e428f85371b2e36242e681790cd21c141b5878b06fa0e046d18da11b3233b43038f56805300346cf8061078602d40148543071e3332006c09b19e600346cd83af013e147c29e8da5047207a46c682a90aed027e04d8cf3229a07a46c6409b9b26033c04d8d8f049200362a1800c8137401c6cf8d93019e018c08a809b07660eb46d28d9d049a020405a409b9b26331c6c9809b01d2364411d90071b3e446c679805701d603a46c881971b2a364c04d809f1976092c188859b04e2369410081f4822b03a46c8823b19e636548038d9f2236364c067809b00ae0eac1e783d11b463694075915502f63622075c07710ed03a66798d9503ca36346c9831d01d1033e2cf8d9b013633cc6cf911b07060ebc0678d9d0cca1c143ae40cf819e02048948d8f1b3633cc0f28d8d01d609ac691902281d733cc2cd8da51b3e07946c68c6301d203ac30f822107f2071a075ccf303ca36340748d9106da368c6d084d3031d03a612390e0819f366c04d8cf3019e166c2cf8da51b3e03a46ce83cb1b460db445d8d9081d333cc1c1911b0cca1c1438d87e6819f09ac38688b081373eec88d859b1b4a026c6c785291b36147c7c98f0b1b3a33cc06790731b31033e1dc83851901026e7dd851f232a36442cd8da5047e092442a809b1b3633cc1d5911b06da368c1e58d9d064e33cc8c98d8d007209240ed81911c22015c6318cd51b1236541eb811508de362a04dc2490019019e0d481da80cb0ebc1bf90e4801b454c815400b86562c32004c11b000f00b41b88d9b001a362c00383ab07760ed46d180eb1b39001e0048da501d2363c0038da3003e00946878772801300240038da3003e00346c582251b26457c6cf800b01d2363c11a83711b3614a431d8fd90e1200463a085768013002c0748d8f06e2366c0338d89046a01940088da50a52002404d8d9680cb02cc00580e91b1e)) (q (ReplayFast.packedGroup 6 0x7c42183e709261dac2698495091a24c400a80230042072400f810101620ea4031805f0f4e20dc6ec8dff1c0237a40328e0680c3018447088f31a0a078c68348f383ca07a4704484391e6210c00a801f01fe00840e2808f0aae20dc64287a718de3e846fc4c85811e174c6e14843802a007c47980ff004207141f3808f014a210c2ab883711c21e9c2e98da316130c647f048f38306023a473c08f05ae00540108c850c3d23860308df31a06079c6fb48d99c12341c0f28df681e703cc6ed40e1811e005402f9385003e0382428c44920a1024e35980928aeb430400088ad011e0294031805f003e00540828055270a03d40c186c30ae903860c180fe811f0384869808e907f123430f40af891e3b3a047c08f015d1ad69758e22815f038405786b51bce350c41f8d411ab11ad635a80e1015e079c0f288d90226350235ac0af00c232cc77087a3107e3c6a047c021011e00540e580e10ab20b22047c055015e023c35a809d0f451ad64288de7011e1acc35a4851811e2144070801f11c2048447388d91c46442c43282c891cf023c030801f107e079c7708cb31c26489c988910a91c3018402f88e71d0923660308ef103ca3c6a047c0a5030e4c2c0578271002a008469188d9011e07fc6e048d9892a03848a882c8913f156c9624851a58a156c428486988ae0ea2428c2c901c121362e88fe2908b09d4933483f80c207a40f18d4c8f7f13ac0eb4099813201ba3b5c55726191926324848b202910f621c8d5e81c31efc422805f003e005421e840b020a4e148eb90a701c115d66f08e27087238ba070c05f002a007c2058105270a136c03080f501c2382a21ec43d00c2017c434876b11c23f3c3c086f7060a0b7c158884d23fa04442ba476b90d21dac422843d00be227c9c280ed1d12017c9c280ed00c2007c428904b050e20fc139865e90a3018402f86d10d921e043788fcf060a214416f82b0913f110c02a4869913e23623b5c89f11b210f44798845015e0294030805f031e110c434828d05fa1dac7484869814a017c422818f08864e14076843d1aaa21a467a883e91e7018402f88f30bae17fc91a8781109a1bdc6f282b0908b227c91c8001087a2c244228fcd0f021bdc8fe83090362096c4214da788a23e0a584c05f00c20ac416f8001218e22b245bc4271611227e0308001113e018c00a80210a9e155445b81cb1166210c0dd859b1a5122864508ef6913f227c6aa8fe90892475a44fc43d015e156c44f82fd1b4e153c6d482e5247536a600080611ea222da6d3c55b24ad36962f68608913f01542f58fe909b60dba44ec44900a9226e1728f50908701846a4443da46e10f42a8889c887b10f403180611086226c44f8d299dee3b6c450c5291dfd227e91b85571e2d226e00a80211a5248da421c89f00be10f403088a105be0ac442185730bb248dc2ab889b03aa419427592cc914315cc2c088a09b47124c72e4da18926139a450c89f0eca228244fd2370ab6227a6cfc58d244113c627784f09b3b07a46a6443d887a0b226cdd38707ad36662b3856d04a6231a6cbcee90c0e3bc22d6c5ad050e16bc2da920c9b2b18548994d9380fa02d2204c48d092610226c8c61909cd363e31882fe9b1b01cc03c8db09b1717346c4c46d07964d4a694c557039521562ed88549a2f0eb41ed90d101111b9e24984328d1b3f2c21842ef82ea0bbc16686e70d1a04d2202c407080a00c267bc633098d33ce1d983e0905f18d441784e6885334a4214851c99db012c0e54ce9909e18da5abc60b0c1e2d5a671c453251d32fe28081fd0ad10ede03f8e9881c338bc1db80e093bf01d465f43b7872238b2070ce2b1c4e342471680e103ce3872070c0c107620df41ee805b0e361c6438b87050e1e277c21c8de1023600940708def00ea05dc3a6823104863cd471883cd076e38a24efc37d1eb20e5c712495197362f541a18bf691ef254447b89de99ab13ac663c1bb0a1d32ee93b8c3a9763127c24e8bb0996f2f5c24589fc99634ccc2d04c8f99ee001a632c6331a1e18d2631c077046619a261bc1bd083504fe2378f3b027e10b2610cbf90ae229aa60cc1bb17774a648fc4bb385b627f25d3cd0d097d2d8e492891304324d825aac0a9030d2c362f984b90c6929d61d08546949716043184a338bbe127c82145658aca0c12518c6c90c492826078904b140f4b8c73949e796ea2c8a4e6c6350e96126c83349c38b1a316a312c7470de20c1431284cc92c727440788962938345fc1fc8999879a0ea24b7d24f05f50f0e30e83c320dd250e0ed9195049208a2476c94311da03c4504496d804a03fa4b0c1f1124925464e088f791ee279c17489c29283069c07b8992926712140a6869b0d2e40948188ea2925f121409780f1272e0532491cffd102923e647c80f1140d23e64cc80f7128123de17182e1139922ee7e8912a856f172415b40eb868603aa446c80113a509064ff880117b108f6120823d1e210a268d9828890ef28c4519485b827611ea42ac5dd0bae2b9a424cc31186d20be066910690370ecc978479185b245e23c7c48b1be11c361c6870c8d2b124c34a46a98b761aa23c6c3af21d11e2e10f9048839b06940e64773817222323b7c26b213d1d7e2478e4a8a3301cc28c475d819233aa22dc60f08b50a06140933c8a57176c295474587563e1a3a1c5711cd1) (q (ReplayFast.packedGroup 6 0x1fa222ccb1b162e06f424085db248e4a1c58c42d594aa294451a848109424a1c52940bb8aee02ec4f78b4713d902ee3c3828d173201842e986b305aa296c6908baf24c209d405d42d58f0e17741468b9900c2174c3598fcd1b621ddc3ba86dd0e5a09f414680610ba6160423c8e190b8215a40f88fc905aa2d6c4b8845916b91e1e5cc80610ba61acc3c385f31c31202e16f917c8f0f289c5498ab9037a43ca2bbc787031601846938577101622b42b88a4314b648f451a48ad96be2f1491e8b1c901715dc0308d270046202c30b875b0da21ddc7e6926114b5202e01190b5178915de0308d27101615dc2b88a43144e296c2c088eb11130b7c454457796be2f1455e8bbd14ae2c742f986250d9241ec5d2820d0aed202e030880b1a4e008c3ad8777111217cc4568b611bb22f02456cfcf1159202e0118b5f157a2ef42f98dc48f0f27a403085d30d662e645d58b9900c2174c3598dff0f0e22b45d747878046202c011878714b538662c084791c1335ec31886558caa017a444c02311122afa6ffc02316421e1c58b4df1938617c44104def916608a26f4c06113da12242428bbd01c22ed255ccabf1f9e2ae2417c82f0c61037e06f82ae88b30fd422c843e93a327442448b1a9bcb27a42448b969bc34ab417b4d2196422d841708abe98cb0c5463241719d0239940f48d2080070bc40018d508287050c0b84ddb8c6a4ae43194dd9804637163ad86249b7317ac41792649b632a4c9348a349b573d549594da99d0e0e8253ac5c70b9629d26cdc26f1b35368e36c855c9b371d2469193009b27061405a48d191a23352346c4bf015222c4556400180021a321dbc001076d35560008d92880b0004202482f800220ba19bc001066d31960008c648de7000437943d780020f5a0ccc001033107e600081f8801b00040064ccb8002332a3e8c0010fa1033e00080ce955b00045564ab380022aca588c0011621354600093869a8300049ca4d35800242e23e5c0010f95348e0008e3c9a1f00046874d0d80023712683c001262d1cfe000873e9923000474d4ba3800244da5d0c00122692c0e0008fd491c3000472448b3800234d2436c0011c311d860008d508ea3000464847498002408a05ac001016900c600080308d7300047e5466ba22a396221dc49d25f501865c880610a9e2e4c35c8061087619ac3a8874917351d4622690508e931d241f88023113e2ada335c5810cd51d263a889ed091622ca21dcb9117322c543a886b900c211e4479854f093610ec5c9802307e227a45cd906709d617943a482770ec11d4635c8061162a1d445d084911df2293c2a7886d17451d4658a875103063a5447048b391662c523a8c6b9162a01846838491160634342438ef90046153c5d58a4d0ed21d4471b8b9a9a1b153c21dcba907e210ea581cb5f0bd6173c30f8d7b05b60b7c13b8b0314ad341e00085eb09721f947224c6f8e523d32456d2ef14a1103e1288d7a80c32e446378931081e1ae48d4837100c222b45cc8d071756229c5ce4d078b0242346e74c859fe6151a456c001235212e42469171273a22b2637c6b9081e313e00082d9092246a430f85b90cca35ec0bf9386881f103c5ce880113d1018600080b3015201825d5c571149923ce2c091710c6217044794ba58b0245c431882df0be644fc55e4931891627a2207c6b909220d4458a84791d2a112c5cc893119c2187c16d8a4d0ae2008c3b4919d1dbe1d440de840e92633a5401184d1172609dc421878688f3160425c808f08f245c4479c5f31ee60ca2473c0f123d123865c991b512f922ce4c091b5175522b625c845109cd229e0118888913f06ec44ec4eb04ea49c4902443b84ee008c5df8ba923f21b4421d486da3f2234471b48438a12484241bc4fb270120867f993808d731e9c5c88b99172a120c1f9822d173613ac2f5858124ca35ec24d82df045a2e6c58a8b9500462e4c2f282770d711fc681291f88f7b00049c58d512459195612881af0caa22aa02fd19700be0ca23d3c55d045b000442086d90b0e17c427d8913124a34347f2865507523f549109381054a0074136822d0c3644642d046b98ec21ae436f839d059e07c48cb476b89f6244c6868fe5075200bc93d4685800205fc6cd46558b864d4c6c4919e8aeb008c86144d1974a4c0c5e24479891a12e42e385c108ea157c0474345860a419c16f849b22e10b2e27a832881c317ac247844501c1041600082ca81c3000425c87e5105e023e25c863080c30e9423c405f89fe1f6202acb9101ee27a2011c60f1629008682784d0803f0c543d140159b72046a000c08f0046000415e8015258a154c8d780e10ab2478200ac0230b9e023c02a8015092648a40004015802a023c00f810501c20154010805f00c103860008607004500060008023113e038402a4001800201540118445113a0d12010c023004200540e58559114d0d162ba87bc83930c8c1a240b18926114202fc08f00be0c749c24023804648e405880010046023c0e488ad1f9e1ddc364805510da124c83d933f0376208445982d72401134e07a90a083934304000808f115a3f3c3bb872310561fc40c180548163008c96240a589360f5480d406583c6313a031cffb0ca9008e02a808f00460b5c135867f00c6239c34280619c3e0182031c08f0aae0b5c0528015092a421c23540238aae) (ReplayFast.packedGroup 6 0x3a1e6b683811f3d30d6306860f169130c686f8c3490934aec23b423b986208ec424849d18593a061a18a5e9cff0d0c5e84e798a36157273ac95503aa262a734c02f1e91398e21393a49cc329640ea8a269cbf3c2c6858ea09a0b340c0f18d049cbb125c1a848378afe20da725cff321ee3a8221bc863086e0fe26b8cd711a8d3926800908c9c8f124c8014e438982390a722d37f1a1a45fa6bac92507f215726b8cf2107063c9229dcff30a763a82622cd71188a35d2721c4a11f3138f62b4856b010204126cecd9d23ce350c0f38ef09b3b3c6c6ce8ee09c63350c78683831e091ad671881e70d6938c670981211ce9355e7f18d569c47388c6a64e299dee0e0c77d4e239e620e1479f4bc397863532710cd4d1e660e0c79f453f8a7e0e8235bc6b703ce2f0e79883811e651c260538188894312843848bb11785387601b8035000d1aee35d8e1d2416358a70fd18121ee49926f8cdf11f05049e03681269c3b47bc1bf8d5c9c3302cc17f4dffa39e3e5a6f8cd6507023e2a6f4cefb1ac6079479246ad8d5a07ba6f2c49124013766594848513a5023e2f9808e96f717642ed8b7a9b8b4c24561425784ae18ca67cd2af159110662d88418811733e4470808b016936e61fa92709b6317742fd87771b471b246c7c1bb24bd3636078828b03d204aa690ce11104e1682679ce1103be209c9b44ced83ce3d4a65dc48920c532c61a18416990b122c49b4c6f823e4c1a19ac33508551f760618cf283ef168c0fb43e5833e0f9219cc3cb067115f603a8d8c821b0164086450b8c161f72150c481054113b611c857c83ef18440fb43e580360f9219cc3391f3900160bb800486830d04276850a94eb170c53a4c5b86862b0c4c18111179930fe94a8bf0986f0d0c4c14c2f81ee3d32605caf30912272a5e2c3c5078e363a5e0c5db0bba2b825dfc9b312ba0b944bb434d869a013c21949d1a48627425dec5dd0bb22bea5dad07b24be2a72512cb49093a2d024f6c2d713da1dba487ca25121d2ebe93e8bd296b72d6c5e94b1b8bb22c6a5d6d2fd17e12ea6564848715852e9e162831e974b27142448ac896eb27fc2458bd896bf2d9424589e096b7122c4fc417d877e05f258ecac30916271258dc5db0bba2b8a58bc9ed044d2af624580f724e52ae6062822a936f26dc76a4ab38206001a552d39b01ee31bc3674a93836a47f252dc5dd04ea03d46f14a5785924662528c2db240129361fc917f0b220ea2521c2f50b1623aa279c34909e524ce24a901e86170c2c30f44f389e60d3c499418da32a0632518c0a7210d27b6893822a93d7127461f49e7985230e478c8c0e914f229c60541938326019a4e8ccbb185d06be0d7856a936f0ffc247885b90b6036c23d446b85ae11aa4c0c2f5126125c62e983ff0b9924ce2e986b9156524c61f183e90169249e1138ced045522d6493842c915b175c240849f203519f61ff867c914f26ac2698b4c910f20141e98e388877120421d48798916120c50942af8ba6110c76a82af09f64c92410d07b1ece436a33ec5d30cf90a261f880f7051210523f4c4a325f51e9e4988b908e6b09d4903465f8cbe2e72346d0790311197e1b48b151a8a2e62250c709093e12ac5d4436980022e7a096c2e91fa242a43b1849b10f204b414940e183e212c205dc0bb154a02ec1b48b048177279c1708b75158101866428c5a800300041b880e1017600040e384a100c1195618c9150894317ac2e985811af6208493282f303be19542478c49061a0c2c6a440e18176018400082d70cfe0c442c092651fda373a000c06101761cd407084a10bd60ffc2e9848f1bba35ec410861f05ea22ac16e8329232e1724280928f03b6181c32f801901f6219c00040e181761cd407084a10bd616048d48d7b24ca0bd4346473581c202ec2f5836f0b0235ec17b80a7049632c2070c4a100c202ec0708735017617ac03085d30cab160432a8d7a8943018405d85eb1a4e12843d387e90bd62d6413b81bb1afa1b2a3f4cb0513a22c6c4b181bb14620a2a3d3c0e10ae91e1e27581bb25bd1cd693285990d5515d62f5858124ca16048d48d7b00be09443de44a180c2349c05d85eb16be37a458e89ed0aea2ef44c080f1094115d60308d2713da2c7445a80bb092611140708db9176a126c097898101e224ca05dcb9d017601845cc85750e6a2eac1888b948e6b115c3d345758fd2221c39a8b99017601844538145115a25c43c384890aea008c55d8a2707fe123c820478784ee20843c3497180462a4c4e890b4915b01842e980230622400c55d847f2169229e05d8887173201844538ab724d22932453c3111a4e27aa443c8870fd31fa405d48878e6a229c2408b968aeb17742ba478794aa30dc5df4735973202ec39a87870fd2018444388ac904316042f884fb1042244a443c887037a0892456c8870ba6124c80189b7272225123c3c0610ba602ec2499003173228d40de8787163212e44208805163e2a4c13a841a8f0f018458b85d30176124c8018b9907ea1e1a3f4c2f11b451e1e51a81bd004616041b88a9304ea3a7420d84e91be22c7a39ac183017515de5d38840817702ec4be44a19462412a05dcb9d01762c5422cc0f120bd0b5639a8464817715dc05d8de5017615dc0308b99173a349c22982d508b2128437887771f9e41945d686d905be0c145ad44a18d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f3478b88f680d7004c2fc806b05b24dfc27a8e891e923f3423c936280d71744988405b8a420b649bf85d11f9a155c81085811f5e373c1084013802606cc561801309f206e42a4805b04d607742fc806a8373004c0d98a9314bd06ce00981b3163a169c07b89c48367177413a85fd0eee1b246f180f70a92004c27c81dd00b617e495289b904d601aa009c5570026016c052c5f90ede09ac431806b858a3522009c531145217742fd87770a62016c1b685dd0bf61ddc3648531014a095c02d85491c220ee400989e9101e2512009c5490bba17ec3bb86c924be06cc0dc86150c2209d43ba86d30fbe1dfc3a5877d0d5e096c4118a69137207540f6880f01de4b2414a806b002609140bc885721023f041fb84ef23a90ee62a485d114aa2a140ea84f526fe3a442cf83b88a632a4c30087770d9214e21dcce211ae2108c7d041d38bfa1ddc36492a525522e942d790c2814b016c05281d30c021ddc1b6c36d137212248d58cbb201618346248a6286db095c53241d3814a095c300905d0a65004e0ea87750da61df43ac853103a60d7400940a58c021ddc36485410eea1b4c30a854904ae0db452a8a271cc229642ee92c905be28d43258a5d23361604052863686db18043bb86c90a821dd4396877d0eb2152412b8a691452075453081d306c215cc1dc85a109360db22a0d2a50a734cfc54a4533836a4a945d28dd286db13d49bf87d51f5e16641f6829307f2029c09d802b03fd095e12b805b0ba20b0e2498dc284af15242fc82c504ae0a0e77e8d6503d23d7212bc05b0bf20b142e88f691a921f142fb81df104e0bcc2d084d90c6d090e2d080e7830a07e202dc5f906da095c9bf82f9067e215402d85fb0eee1c8c7638e95104a405474c405b84ae016c2fc836d26fe13d416085491d2217dc4b88243084e039c6fa424385f23ddc7c581499d3202ec1b0890e81cf19fc2fc843705824dfc1a484f5029209ec02d8e53048632fc1fc80310432039c5c385a08487166c6a4405b84ae4dfc0a485f906da0be4100833f09ea174416192b120260a0c0a08f071f96150429c82c11d4219241968fdf0fb23b946868f791b8e3c747ba8ebf1ef600cc0bb805b04861932161d37f069227049bf834909ea052413d85f904ae0be40fe82c30a6613041608f771f323a644a4849d09462e045788b4a8a67394c01886b909ea17442fc8d1b264a03742fb85331d422d541d442c38bf20db422981490bf20b0c33f84370a7708646a442578bf2095c1b6d37f072e0b0421b933084af13d412b853b06da367a12bc7c304ae17e423c82c119a5095e0a4937f04ae07ec526c5811b9a0cb475047c38f8605249bf8349149a07ec6e6c5811d3a3a820a4c549029123de2c08fb6829317e416081490aae23dc669c44b1f6123de47b85d105ba20fa5a7c59b1f6d23de27a814909f24dfc7db8583121a3a223e1c479031505262c881488b2717dc4b84149a6fe0d2427a8e530ba205242e585c51b320ea405980a9118e3b5a0a4c5f90b264b0c2fd87770dba1b249bf82c109ea17447ea81488b274dfc2c08fb70b230b746244211a6fe13d495890131f26164c2c881ff1c89052617c937f0f86334c77e8dcd1eee288c47b8b4f040e08448318ad116661f6c0a48d769fab107498d4fcd8aae056a7e5c5f702b13eee27a92b1031a3d247dcc4511b393ede7508faf0b4222c44864fb19aca3bf40f281e91e4e3d742cd86889f5f16647ef8ea09d8f11447634fab8ae228a231cc49f0c713e7624684769e933d249b34f9ba7063bca7c9c3f91d4207fc059890c9e0f13d47834f878b320452234c58108d2465a7b7c5a107ce157227fc4ff0b023a748cb4f698b8e147420e90fa9ecf0f1c1e286369ec316042f8855100c313ec0304f578b02168435ec9310ab9084e35e82129ea3121c52f4f4d8b0e1544997459785e6165a7a5c9fd090a2fb279dc5c90b8a3bfc0fd83289e670bcc798c9311b9d06ae0ee886303560ca278dc581232e159c2e0840e9e2f160427a83f91d423c5c1d280a726f6155c1f64f17a19613e40ff4a398c1a183c51c40f383aa04440794d8b8b1a361c96a81fb05ed270e2f884fb1082362c4e1482ba07220aa783c1590a39103e2078efe89a32a5c2684eff85ee35ea776c3cd0c610cf619e80309dd317cc08d82b484af2934196917e83c307842bd82569beb02bc76a839708a5164600e801b0b2616440ff83a90ad915ae2b4856b09fe0ea2197cc8f1be9056619781589dbf18ac3ec85669daf07e42b4433d880a0cf2767ca4117f511a623486309d3b1f646744e099bba3a72296c4eb0a592be6345813686db16342f8836d0c652a6e2c08e0884fb09f417091a692932be454d89489d4715c453249b7a51e26da74ec10512e1192647b88251d3219243cd4e9596ea3a545af4e919e1644842b340ab81660782041c083024202aa578c2e115e12cf67858e91005e2cf2743c75f0d7d0f0e1e1837897573a1c7cd4b8789b20a4a5a7cb4f05d20b945834b4f952a0b8c5534af9969e2e1c1708af8967b13fc7444aa997a615c452f43a797562e6219ec3a706792a5e74e8ea31821209659e8aa905c60b9454b47b98f722092751c34317f13a761a18bd69d3715c44c44e9997ca2b141728b669d2b0b9458e4e939f5235b41c18f9e9d230dd46858f0b016606ba744d3350acd) (ReplayFast.packedGroup 6 0x19ce1168d7b165e0b7c7199064886b2c1c5b4822d1af604bc5b782df086a40bc83246398ce62fd2208c615011e174c26980a50c721f7c20885f3148646a42c0861f09fe18c410c90051559104626985f3014a023c2088ddd0be6290c2c08d7b0cca0b7c47080b50b42032411481f1150d104659585811af623cc16f849b08222c9a339cbef08762f9231ccb6b16e617cc2c0863109364bec5b34613814a27844fb89ff0be616046bd863105be126c4f984118c2a176c82c86732035103616e8a410be62512144c08f01c2346426985710ff2029414484110bfa1ddc364840c8823176c3de8be4881b1ef4599939f131d0a2616e867e8483349452240e181c242f43c086f7014a0904144934d12c90a2685e877f0d0e1ddc36485d71b1a476a120cb0721aa03c44b940e1814a25a2047c0e1011e486c2698289048217cc2c08631093649645e892fb17990a2632689d281c3029485e87810dee25a44c1934d10022c92047c4d3014a0a245af80e116ea023c242848b179e2224586408f8c2a274c4f88d1d011e16344fd841120bd038685e87810dee0384245934d1649038685e87751fa2175c30989d313e209dc86a80e1081a1902144c4d3002623dc1448639104603dc592860f2186176c5e6463993a6183c83142898ae21fe414486390f7b17cc2c091a90f790a2651b8aa9051229823fcc7f913fe26e42f989488a1303dc145850924a523de85e87770d9223da4c1cb65244a2c1a4b4d0bd0f021bdc4f0934d13a5038691182e301c125262c087bd94861ef431849458ba6312454d44d3928a36c405285f9058206ec68c8c9909a63cec54a89c304ee106c5664945928a36c45684945a17a1ddc3648d8f1a8a2a524a0c1f1265513fe27f8328926f271407b8ac2926732144c148a7986e25f242bcb031bdd208e90185a30b5e378a1c3c42d116a0e1c215466b81ea19aa19cc5c706711dae2bf876a8d0b0b5c34242d5890a0b520bec24502f9083e30a820e8f2309ac4f6428989162a92125c48b0511007e125801e8c9305144a040df891e037c76a45419d02066a1b6c38119c1074e2e19320814b0db41b8801306da02942fc81d304d6217c3c885f705e6348c5568f330be215720e9c36d03a60294104817f1a45074e009836d014a17e48d48c4f03a60bcc116854083a7313c2fb863322e2170476f8e6900bd02960e9836d0e6602944438a431165029605281d386da0dc40e984d31a3115068648f5689a7150497c8faa83a70db41b884d300262f0400986492512430c0e988228c932cb42fe82770eee1b2495486490a65208e3078a3a89a70db400985f906e2160442b84d30cfe0c6c7b744d380262d6c269882290af3d84752892489a7004c5ad84d313962b5c5528ae089a7004c5498a6686db0db426987df966619360dd93188c732dd44ff8b3317b22a945f244d386da004c5fd436d86da1934693864d06da18e413590bd0eea3f4426987df0efa351459447df8ede07ec3c8885f04d61e942dd87d50169134e1b681830c72175c4998b2b09a6261a31cc64d06da1f7c326836d030609ac85e87751fa2004c2fc86390efa215c2eb8b49134e134c60348578f4a113c42acc5f198607a465246398bae229a1b6c8570c9a004c3b781f10c7235141b687ec8c7342f43bf874b10aa0c4431c8a191db2284a31cd0bd0eee1b743648639209635dc07890ea8c732d3431c8b4890af42f43bb86c90c9a215c3e188f78bae23dc49980f50376491a499cd45164923de49b89652736260a42bc64d00261f0c42acb5b10b24354411c9d924b22ce23efc4970ba6400a3e1c5d31c8d1df6558926311591936009864d0efa3b3c68c477d8c9a31e46a28a368c9b004c3268bfa8eb33fcc41b464d8026299c85e87770d92004c99f8b2c8c9734f41c08ef68c9326f44078a2c8bef0b645d34591968e2eb22a0cd8f1f5514ee73f8bf08a7321640de85448a673a6c4a3453197d215c4531434b9d462fc202dc2db1bc9004e2a4855700260d2c02d937f09ea17cc2e88a43059616042b386311d4e362452888c686970d2c02d43f7817a345a1ebc4531e71016e02d818b07ee14c49bf83d70bf2016c16485330cfd0f5e37583d68a67465429d453180b60fdc9bf90e70b222d3c1278ea51a91093e27a856d049e0fe2277d37716490fde02d85f90aae0b242288fb087af0fe42cd8228877302cc17d42b78b8e0ada1a5c5f902b5050e24b801901fa050a108c253116506e615992c080b71524108937f069606e42fc84530372004c9bf821106960dc427a805b1d220ee418e8faf09823e647c58f951aca0e0c25043b9a6fe13d402d93630ada4654108937f069606e42fc84531b39016e2fc937f04220d247298013069e341c1ff848f00b613d44b885f3037237d407f80db109108462ab85f90772016c10843b98a924dfc2fc81b908aa4ac427a818d1e9236720dcc1b926fe174424984f51ca60ee47d7937b1b861f546c943b98926187c18d852704850db64e9825781e225920dcc5d1126606e4108d37f0dd61cca0f6c2f10be60f5a0dcc5f926fe155c2a48fba83672a9c54a922315a101ae59b80f512d1004e00985f900d639dc69382c1086e13d46a48fef205901ae00985f900d60b6c2a484f903ba4dfc27a805b1f9a0b046a48de51fde2932035c4f9002617e4035937f00b6)) (q (ReplayFast.packedGroup 6 0x3644273854f1b4212342c28d9d1a4217bc4a4425d9b4213e42a48b130b363672108c1b514d5001e27384950cce160c30e80070b3608bc10889c2800f139c2468da1092a199c47b839b1fca166c04a85570206023c264855b11f229240038df91bee380c7038d031c0237f403988d714d60b2418980bf077609746fd80e90e2d23de27384950dd636840818667011e18742cd8557045e156c47c8a491c09199e6d085570c7215443338ee307350cbe04188f7065d2c3600d8fa68d6301dc3584abf88ae1302545c4551c5929260dd81b515151d8e6ea878e8daf40fc82545e38bc60a4436b876291df121c07a8625050f1b24391828686cf0d9c23945098e461b24477848b0a1127460d880a4850f0a1c2da9278908f1ddc0d88846913715542ab889b1307004c5ce489b8362155c39f855502b6152444d8b1f164241943bb86c912c60a2a44dc1b10e7e15542ab854920f61b443c087911739213683d8b228f2317f485e87908edb2d845dc8bcb13de2c84097876c8f2317645e4427185921aea0f5c33b075202ec1b281eb079a02cc42641eb815213d40408ed7016607fc01592c081771cfc2aa85570a9209c40d8851b0f2202ec838836507520b1478586bb25022adc5cd81eb173d02ee2aa82c504e2146c39f85570a923c2c09c879b113602ec35d8df1078216da3cdc59b042e0fe23c8c73f0aaa1e4405483a9067609b416281390f36226e78e87d199da356a3c8c2710a3615542ab85491e161e448388365075202cc1e687d1109b45042d047d18d762e723c8c2710aae146c39f85491e1615543c882c10fa21aec55f8bcb16c2226c5e347d18aae16641e083ed07f21fcc807884c8f231cfc2aa855702b61e4413582d70ac646442d0884d211909c639f85550aae056c009937f121a02a467582710e660b043cd8f9a84e34dfc2aa8557121a02a412780b31fbe004c2a48f0b0ba2260c27c82c504e2108c3e842719a92370c13847d1a4322e72037ce1d00dd1cfe165873f0aae45c41e590e3233645c426e908c8e7f13d42ab82cb22e20f2c28e890d09721cfc0658ba28e7f42348cd46c585ae270a336c1bb036a2922218cf631e5e079c6b641438286154469385f50eb1050e27d857f1226249428185f90aa2218c39f8143084e15fc492886313a24af40b2867e828715fc2a8892510c6274420685031226125c21888671a3e19b41968d0d0d8a2434059892502862d8c0ff46c5922615fc492886313a2125c21888671a3e1f442fc82c110c6338c33f86c51a9127462e180608e7f125c9478fe50a8e170c45a842b1a3e1cfa4c1c9831f2527066b08d6708ba34c24a0cb0d13a230aa3ecc1c70aae1a860d0901d22d21f642c0857f0d411f663ec91690342270424881c702b6480431b86c52336250499949c1a2d2071c0ad8ea1138218da3ecc49522d206840e3815b2402145c77582d920e23c244c1863708f21f624a0c0a7219512c62d989410961234646891f8968f36a47ff4b379a3e3e9258ec4fb0ad2085c0e34b11814e0bda381c55500010eee1d68792801f19dc38184390776003c7064b0d93a230c2578c4db02763e72566ce1b1aa6048473e43a1874204522cec59d16212ae648b908c956340149994aa796aa0de2552c8631c2208a2543c0a71e79299608a86050555209e12a8827206d03ce55b89e917222e6c0798b9294bf1c541bb43bd877e0ef47c64a5da30243dc3184a599bfe359a325c64b1de929562f982f1037121262488848820b170c0824a51a75610b2526cf2107763ca2520ce71219e08aa516c2df027127ce223905093db3d0c589903693c327846c0441b893e106a4f0cc4507060e147d649c58352377a4e1cab9162d21862458c2e87cb21841f281da93830cec3ec49bf8bde38fa4dec1b5049512fe2e885f30b0235ec16586311d4222ac1e5846d88da12fa4dcd0cb1dad260e2b085631e110f261e486f292d3067c0c6494983b64b3c033479f8f3e18a24a2d02702a504ce24484810265246653980f7137d0f8e6e783e30ab907b62b8925c83a30b5c0f6419d83a206720c9c5ef0b9e064c15848f7800e323c1058e168e2b06a438a48f3805609fc7744889910e12fc4024823a6524b02082c5c70b9634b207dc0af01fa03ec082833c90230d5421748079ea229923fcc5f315351d663ac8912811b02340a147df83f23cc22c7cd870ada163c9a9478b86862d92207c5c30b8e103a39ac1991dd9165625e859510210db61b68ce68c7300bc8e2440d836617e4281840d014a11648d6826b0bee0bcc31c46739e66157231ccc4f045a3d5a309c2f31aa22ab42e087d4881b140c0d984d304d617e405285f705be060c206817f0aba184c2b987650fbd184e16c826b1b9e32fc1f18b03124d134e2818459838e0292207c40f065110d616281388367140c0d9441b8946282a208c343123106ce0d980e185120382206c925122615fc0e382172322373c2a8908c8513177439a808e81c3023c4e280e1124a244c2bf81c70f16373c400846b15860074942836481c306c40708acc8367023c0d891fd011e06c44038fab05122b344928d8b03e206ca144c08f0362038620d82771529023e009808f13f22cb422c8988811f346407080a50512023c269840d0c26104424786390be610d433985f3148635ec27f82df03e245f436e86f10609) (ReplayFast.packedGroup 6 0x19141318301214d0376100820504163c443508eda812f0804102820b1e221f6476d401f803e025a06dc00507323c9204bc0051e4a002c0c4802589ca3c9a002c005004a002c0c484e11e4d001601280051a8e036c83080971c16006409082ee81b732ac0058317004b001400fc16902d632ac30f40059e4e0014736800b1956351c0908e0b095a007c78f80051cda351c0908e0b084e01440128183021100960028e6d1956002c6a381211c1640340c4400581b6007c78f8db7017a0f540058cab21fa047c08d8f551c160a34015802501a23abc01e81c5028e0724790805d1ae209145c98f27059a114c26d8f29000a05dc791810f05660ab478e80dd048e04d2159c2b30c6241fa166c11b005a006408f860310460a0429185150d260d5a122c01f1e3e0e5c79341c9a1fa382c6db8f551d5e051c08d80d1003e3c7c0e483891e4d07267b58ff31e520014791410f849a0f3478940db9e4e007c78f83d51956043c73680db06fa35c419580e306ee041608f81050a69036e6a4801f1e3e036c791832d094d036e06d81451b6e351c01a83ad010d043e00f8f1f1a8e04847058427072e0d4428d8d4881b73c9c005801f1e3e32ac6a4851b0312061c2709003038d021e05e8edd010d007e5a58db71956036c0e4801f021d07260e280bd0392051476e8890839332ac00f8f1d038a351c02b80bd1cce0f7438b912f0636071405e807307aa32ac3a481c91e5609143a680e902f205d47948e6d1d5e12dc90e41c99a1e187c2708006821f3c7403e807f1d5e3c44166887281b7351c6db8f15021e1bfc6a38f151b6e036c087c65d0e221c6c3b8881b040a3cac7888563073e3c8a06dcf151a8e015c02080730e0a35240f483211c16013c06d81c91e4243f402b8e6d1e4e0e4408784ed1041043e0878b928393382c19183af06d607243c683470bca102c275810121fa14340aa8e6d0eae3abc0b984ed0a59036e7058057005a034406c80db1cda3c9c757817309da3cac3538f2106460ebc1b581c90f1a0d1c2f284f10a5a14343ab4321995604847938e6d06423c841c880e3023600b4072853506ed0c8619183470a0636cc08d42ef823639b211ec683025507161d983b11e56343c79440dd9e2208f406e413580e607fc2b182011e560214122909a81bb0b3403a84a9059a01d409a82ef211212ba005c00b0152029c45980cb1b6e3c541ed80dd0cba029c05488b31b6e1dc46a340dd81ba382c05380a9116636dc6a3800b1646194c3b9812101c639b206ec0a7015222cc6db8d47006a002c2e285cb1646033479280a3195603742bc865b03460cdc19081cb038a140c28d82011e3e12cc38083468cb7032c6a445798196013c6a440e381c6046a29fd2f311210f6e100820b040a3b6c78881a303fd002e79380c51b6e002c79080a9014e028c6a38ba11a92033479283af164602dc76e80a30152029c5d08f150ee208041028b4e8017002c0548cab072214fc8c0400b815232ac0058f2707b63c841c8802906f229d429a43db87b63ca2253c51b07ef0e5c89643db87b63c8c05380a9019a3c944598db700e6351c02b80cb1e2a0ec459183f7040a3c442b18f2b047213b43cb84a70af21c721fbc0a70152033479288b31b6e351c1d88b23016e3b743b843db819a3c941d88327019a3c9459180b718ed002e794800b1e4203146db80cb07b60fdc79143db9a8e032c78a87dd019a3c941d88b23016e0f6c38c865b0ee208144a24807a1fa39b23eecf2b16c201cc02e80cd1e4a0ec459180b704721f7438b874d13be05ec403400b9e522d340058f2316c208e411989451e55002e0668f2507622d7c38c870f00162d860658f14801708e479580cd1e4a002c1cf8f1e96bf2c8c0668f25016e0f6a5a6cb4d018a36da5a6c0cd1e4a3ca41d88b23016e01cc5a68e6d00b205ec7f34b4d819a3c9479483b1016e351c02b8b4d13be3d5475743f79a8e00d478a80cd1e4a2c8c05383f7040208146a48b4fa1963c425a6cb23019a3c9405b913896473c9c59180a9169a33ec78f4b4d819a3c945a5c3851a8d2c8e0668d70928b158c788482180523caa389d11f0e25201e7578f551cd91b6e0de8bba8b23164436d8fb28b2316440da8591100e2c8c12f8b4b175217bc4a28821268e35f47734b4b8b22201c591825f22e6251236dc5910bf2349436d8bad0eee004c36481b120f62512403c8070b22486c23f93551a4a2eb2403c47f24360b648a88fb28b23251440386db0b221dda36dc6011f6516463648fb320f606c40098590859f096c36d82ce96474d645b549459656121c5924807900e486c47bc47f1df10ede58183b719ed12ee25d8ce891af12240788945101d106639484188e4f22cc399466781ea365439345859e7e3db40f38d7e800f139c24a847f1b42001c2c28667172249644f44815859238b2333c4e7000e12542c2808f1b422c7c00388d68b0b001c27384951b42161440a8055000e16146d088150cce2e4240acb1f11ad199e27380070b0a199c24684951b42205447b8b1f8a360d4247bc8d70aaa2e6246bc0291f0d205640a834325fe27a467f8b14902b140c1a881031c75199e6d084e7092a23e46d08bd709ce12345f685850cce1cac40a4667836248aa2c2c25d0b0a2fe46d0800704ba1614268835109ce12546d0810311f206ec6fe45858b36))) (q (q (ReplayFast.packedGroup 6 0x138c26b80070b41025e00684f50faa394c2e8861f0136240c273859907f202646aa809724fe11dc14984050342496a04bc5991d42025c1fc40998a92026c273859907f2465475085570fe607ac3f983f924fe149c1a980988137155400685570a9213d43ea83791ca6137412182c92431026627a90f10a39025e27a8faf0752147410e833a801b155c006826b0b36025c7e983f8812f3024135833b09ea174404b82c324b5003660484f51fde00342cd83f9012e147419683530cfe086481640978b360fe43cd90f0801b006c60484f51fde174404c859b1e920fe410c800d107e12ec04b409989ea14743cd8f48801b15242aa80190036302427a8fef0ba200341a783e50b363d241fc8219107e290498a80ba812f13d41d4890d06761e6c28e4093803200b4688925a810b4a4c0da8a8c801306ec004406f8c161eba024c8f9156500fe176936c807b22a430082df139a1dfa01ac1d5000900962558b7c803f2eac08b8f4507023ef43118fbe802335a40f38f5e801f4eb46b4400b871641ca004c1b5129d0016793801106fa351c00580091e4600141c683891e4a003c78f401180223c94005870d1e4d00460048f2300223c7c192801f1c16351c01b800501820e146d680251d16193c32884c90a061be401f800112362ec4794401180160cac7ff890120e632ac01e801101c60412008c00b079e3ca46a383731e4a030479583ab0a3e015c0048f2300f20014736817b002200d478a823902fa21f48478f1d0c420a3470c40119a8e030479580091e4601e4788823f0022237201acf2b00160f3c7948d470182147c02b80091e4601e401a817d1e3900d618a8dc90432086c4208a4080173c9c01a804900123c8c00f8e0b000a002c08d8f5501ca1b0c0c48eaf1e5211f4272845d1ae225fc49d84430c9100d602480091e46007c7058005028a351c01b8f27023600f47aa80e5023e3abc01a84db09ca3ca47928d7102ee117406086e8806b002c0c78a55109200d2024ce6d1e420024791801f1c1600146a3803700920214037854c810b007c7058e6d01a600247918f21064e0ed4002837d1ae202147948e0d0ef619e2042c00b00c501266a38e6d00123c8c79083b508723ca479384db010a35c41b0867b0232115c310859900923d943898f2a810b007c705803700123c8c79083b5000a021479280c11e81003e6d680c1001d0216005839900c501be383870b1ff6195c04c935c80c7137499940498b3e1664084403f8dfa1c3c48d834708ae140c00084c0801f195c38f87e680133c9c0318f271e4a00fc002800f1e3e351c6d686530182015c0048db71e4e002c0248e6d02363d5408f80191d5e01d4037817702ea3ca478e83cb03320bd48bb406f875e02040058669046202d41e68f2b0d6208e478891311e2901261d78f27007a00140078f1f1a8e36b432786770ca6030402b800b1c1a3ca426d813103323abc118807502e619a201ec01f1c16034406982ee8013003c04280731e4e007c70580051eaa39b406980091e5205ec01e87cb046201247908a4d087204047e040499fea3c9a01ecf271eaa39b40048f29003e382c069800f1e3e0014792803d007f0124790403d86fe0ebc70684390d021c2c7ac400f9e4e007c7058005007e36dc04d8f2101263c9401e80bd028e3abc6a38d7100de193c7aa8e6d001e002479440939e4e0f041c985b6807f3c9c1cb804d0016421c01f832d1a4e0d4a01ec03d1e4d021e1d7837f010d00f600f8e0b007a00146a38093012d026e1c48ff281273c940028d4718e63c7c05e837d1ae2026c19587452106198c38f83df09920aa48394085803e382c75781471a8e001478f8c731e4a3c9c031c3c1073216da024c3911fe500966d691130775007e793802500c6007c8868f1e803f007c06d8063004a351c02483ad010900966a38f2101263c946b883af00923c7c0608025003e1324002800b19d636dc1af87728127139400f4063803e009422181028093007c264800500c50096655801f004a36dc00580490125009606e8f1f028a007c0aa81831d5e201c0128d470172015c0398f25026a043c1d783ad1e423c8c1c58ff2826b351c05c86592105043e0b980050cee1a2c3a69085201208c4173828d05ee3c72084cf2b04723c52080c0b91a8d0376793801f028a00146a38c7301b7139479240978ee602e4823401f8212051400f80db06fa001406e8db70b3e351c78a80970f090376084801f02de32ac0b6401f803e3c9a031cdad0cae1c7c3c9401f9e4a036c1be801f000a002c06e8f1f00a20e246a38f21021e1b0c0808feb1e520344736843900c63832087cf251a8e0304002814502c636dc3b988b90ca103766a3801f020600140a2816301b9042600f810281bb31cc6db40db9e4e113400fc01f1e4d02167f98f22803f109c78f801f1e4a102c002808506fa0e4479083231a8e00ec06d8dac810b109c78f801f1e4a102c00280851e423fcc6a38f23070a00ec6d6832501b502162138f1f003e3c941bf808481b747643284085800a25f200fc00b003e036c042916b07da4ccc1e38f290ebe3c9c3d584a124ca114a06dc00b07820fb4042c3991e4d00d600284c10d7e3ca200fc4271e4d001679380051e4a002c272818901b6051400f8db71a8e00d405c80051e4a16642cf8f2b1e2a08e406e80850cc2) (ReplayFast.packedGroup 6 0x241c7114317863606ec2aa855b06760c5c30485c31b4a3fa419281831e8e0c9c08181c71c090c960dd83251c8638b477e8f391b6641f2192cdf1120e471a18dc5550ab62e6419d8325062e18242e18da50636060c7a3832702060d1c4839208863715542ad8b99064a36947f4905106362b8457f8af306c2128c7c591811f310c6e18d83248677155419d855b1732369483990511fd20c941a383270272490472e868c868f071c1a389a1268629da1a3c3611f1507b60f68a2686770c94275833f062e075a195cfbf1f6a0e046c240ab86ee0de401780aa864b155430485c3064a0cac1a383171b4a3fa4828833b0402071c1a98b011886021413a857119363fda1a9c1ed17ed0d1e23f842b0b210cee19283171b4a3fa4828833b15c62c0457d8af5145e06ec54f85a50d8e3f44516862886770cec0dd8efd1b660c5c716804f065618242e18e5686770cac19283170c1236947f48c391852310c2518f991fe23ce48a389e6865736941958555038e0cec54481bb1df90cee1958555038e06d477e432b8aaa0cac19bc55b06a10cae1928fe920a2490424b868d02710c9630485c3064a124c0c1855b0aaa0e1a193c5cf200609ac04c43258306040c6d29051023e0c9218bc327062e36945ea80f513150c9e18b860901da170c6d29051085e156c2aa8867023a0c969c2898a86430954708831e862f0c5c18dcda520a207540028d791c220a0a18bc5550ab603b430485c320a20c5c2178867023a4e144aa4317a0a22b0c2aa855b06a215542ad9051156e2b2c1a18f8282d741442a7826b02d63672187cd7906ee09ac35b82f59a56360c21c8d7285df30ac5a082e316f10bb638a8ffe8453167c11442e7836a29da166ce8502423562161c8d91a0a07a40f38df2856f37ac68081e71bd9099605393a304ca162c2d084d50ab64cca0f1c2751e6e0b948dc81e30bc50ace3038d48855b0d0c33342a981ea16b213dd07b1655098613a82610fb509c62758d8f037634ba131c1bb1341091e12389468133138404c42478b9e091c35984930a0611142a7897d136e0e1c52f85c30b8e172c2008609037609742cc83650acd09762e78e31166e2992123c5cf0d66091a127c63906ed091e4be850306a230dc08182471c4a181c71d42478a9e25f461b837b11a2259c49a8343091603dc122c1bb0516075c20c86ce84873f74741861704b606c43729365044d08fe3a781bb1cdd08c645380f113e1014602881a901fe4a3428a9324844b46d4595421b9af22a92046c2db011907ae2e081ea8433353c76b420d814215d2031c0cd00c500762ec801c83d716ec15b408b85b6022a043c0b317890106020808683a31224105820d253507260788489029907162cc8ab10c6106662f083f105c611cc1fe850b0f3214149d3418d85c612c20bacc3d15ed05be28d8ceb0e6505b61128b2a82d735e47e3876e82d30af40e84167825e2caa0b1ce291a7904d627a934b06760ea405980a91371043e2c082cb1d4207c4405873e821306c404741058376097c26f86ac82030b7c21a40e597a2164433540bd817a14fa050c0a108f1037647c81b310b102863f284b9014235040c2938d016902862ca80a90166037425c8805091a060c05083c1079a1cd427386370b862bc41898315005615ec6888d4881bb12e424680dd0306038c23a83a5091a12e43f282d70c3e16e46a0863481c7101c09d40dd891a20e42de900281b712f41e6875e81a306ec61940cf9fd20c4c85b40c1894a185a05dc5551f9902e62cd8636813741ec592409781ee16b2049c54922ba13e45894083a24a130a00fca430ec100762ef85e51859003627b851c800f024c0038083250a174441f84f500a6155400e8fcd009e00342ab85490faa0de404b859909ca13741fc8ea11dd6226c00f88ed1c81025e049800701064a1427a8555001a15244b485571ca61684073845105924d3a041c093001a020c0b3401d8126001c00e84f5001a1f542e882cb0b023a841d4873f1dd620fa049c0070aaa006c00685570a9213d428e818d069e3ee2041c00d0126020c26e919a8127003400381c309ea1474026822903f6004c2aa822f17661ccc13d801d0aae4e6404985991d4213943e58a568127001c0e1800d09ea09ec2aa85570b42114412e4083801a001c0e184f50a3a01340098555045e2ecc399801d0aae09ec9cc85d10d6600643ea813b22ee295a003c097010615542ab84f5000e226c2b690f11305001e04b8555001a026c8cd8fcd0b42020c27a87d50aae394c05c8093085202ec22880068177466c8bb80e700aa205205cc67f001a466c27a937b061e0bea04dc08309ea00343ea809a812f020c00684f50faa025c04dc3eb0b320fe47508b031135025e0068e530b42039c04d8097036200342d08573233617443598557172615542a480b18eda1e443bb87750d923f4442692a716ba4c4c58c409b812e00348cd84f526f61744246883f20061ffc17d889a812f155c2aa8982810715542ab80970162025c26d80970aaa00342ab854909ea1f541bc8e53013616042cc8fcd01ce114405c80130a3a1bac731841d01763e7423a8f550ac60b241148a591c9a2634041806d02e210f453d40bb89ea14742a4824f232a4daa05cc51b04e1026e00690af012f13d400687d51ca6026404d809712062c0c06783f88133)) (q (ReplayFast.packedGroup 6 0x1b8c076873b1e5a346c41885c31c1e3b4c24d882f1079065e129854f10de21ec03a807311aa0f0c1b08dd102be3b420a8c44501c602560a880f51d7a2074003809482a301cc03b87ad0f6e3a7c37086c10e86001c3eb40e380ea01dc414934110e90256039807701ea085475e888480a3014404a80e305b24c9a071c0e300ea01cc3fb87c1118620ac3c740e380a2025402084450f8e1ff40788ebd10e9025604a883b00a201cc03b888b1d3e1b84360874302a1025602887c311e2038c371809481c7038c40b807500e61a743c74151800e24a2071c18300a1025674f888a80a3014404a80e3122201e40cb890481c723243e0821f008209f4071844702a1038e240807900ea09f4231849b1f8a3a340208073089a2424290880501c6200a13ec0750e721cf4398869f0dca072474f827d11aa0a3c43d83f5093a4154437428f8082111c43a427d8aa6010422685210fd5087e03c80751a961ce439286fb0f81054603a80791a963f14471409580a2247448588fd00e201d403c8077012a2cac74f91610dc606d439d88351da605a449040958fa6242c0a882d9012a121440641519216454447e83f500ea01e423f84650e7a1b9474f8b2a80a3014446d40e391ae214a04ac07500e621740a8880c80a3156c10f85cf0082181c30187a500ea01cc04a827d00a2038c6d74051918e099c543805084fb01cc03b8dbc843f15542e787a500820b5c13586070a9e05048ca8d4900ea01cc6d9821f027636ba137c4890fed094e74f82770dbe4094954421b89223be20f9c8971146028444c41ed8ae229a20eccd25081a07645148a45247a28da0ecc1b31a4e0692018c40307fe100406f808d0061072e088827c834b36c430087770e4616445618ac5152a40548d582771085005e00b896c82d7037c0e5414184d6270a08bcbfd006a2b3a06fc02f0a02037a079c1cb034a037e0fe80aa819f09ac36240c7a506072a055c569133215b2051c0a30c0223ec3bb86c91099028e5dc897d164224bc4f74019803200ac86b40918c2e3fdc3688277051606d451f4063814e028c13789312335014612985a0808731c430f40418a9e155405583370156024402190510082047c2ad8a8703be01440638db3038e46b483e826b019e0c9435a80631a6a10c481b81171a563534187828f1581033e0e39051008625f4031830e818f414404880410ab62a1c0ef859f1b39014618b863903e50106828811f0ab602ac82885cf018e35e46d981c70c72014483e83470b0a04544be82c30d6a05141988cfd1ae601046b740c7862e18140218091015641442e7816b018e04542d48376818f16444be8b99037639ac6a1811106d204840f640ab8a42031c05580530a3618e42ad835481570c5c30285550122031c0a0855b0156037c2e78783085e172c06780f30942394407889e88283156c18b80c70122173c4be85550f0610bc30285cb01e7400484683a0818f0c5c18e8d9d0a9e414404883568157173c18b80ab0122123c8028b0881570c5c2e78fa1012202ac1ff92ad098241440638e4f03b203cc5868432818f02ac2018d9d2482031a079d0511b3a209c2a585530b2e347c0ec40c7838e442c28d843281570c5c82888b5085a03fc58692411a2202ac0638387086e3672063c55303ba3672055c5cf1f41024618b809109261952048c18320a2047c2a7855b0086414404880ab20e6241c063897d1cea388a063c10301e60d7c819893681230c5c04885cf06323f8a048c3170206156c828821b018e045402a831d0122050404a40c7a56233ac0ee80c7163e367210dc55b20a2086c95881dd062e2c7c0f9421b862e040c2ad804320a20b3418d811503e60c743d3886304360cbc174431b862e040c8288d79022a0c7416142e9949e211451342cd8ab604544be42c392fa015435a8d1484c318346dc40438a9e010a0f9c31d1b39010e2ad8042828f1b5c4b24141858607740ef821b003628c209ec6ed045d047628d805308d6071a028c26b038d010e8288b9317c2010c4ab85e703aa0474130813d00a241cc18d4051a0a2010c4ab8be10bce075408e8261027a2e4c0288bc2827b255c413813c80a3010c19d905112ae04743ed86cd0ea62f840ea833f19aa268421b8051062d04f60a089a280a3173c0288e12823b2f84828804312ae075419d8939172603b407b8991059a07cc09e875d05d236ec0a3811d1d650ba67e38d791c22086c6e0894a859b0ddc8398dde83e741444ab8b931c42209c12a89a31d2605061748964827b2f0c3738a8703bd047676a8141027a006401685551021010e5c98be106764144036836b06e607540768b93062e41441898d4d1f8e07746bc8e11015600ac0c8813b023a267c66c8d731a560b345668d431a6e0d7406980770406010c32181f286e703c44e3436b97260cec18b905106be2c340ee8e730d060c7436492151b390146302805086bf01b468a43578e12077a19dc33b0a9e2f82173c1bb05cd0cee2ad833a868f24046668dce8677147c19d83470676414428f802f03ba2e4c83989071c460754562434797260b642e7861f20a200bc0ee8497068e0d4e2aa8350868f04542aa859f0c72367219dc7b10922155418b851f17260ddc3d88497092a41442e78e5d022a18142cf8a87023e25245e186b703aa35bc6958c5b15c10c9618983168637) (q (ReplayFast.packedGroup 6 0x44142ce81010452058c2ce86071c6108a6310810106fa387a10fc62102020df42a7801f0376087c1148e1f0a06071c0018d9704a609347824253803e140c31081c70376365c080837d0a9e087c1148e1f0006181c77b824d86c2097c5bb4229803e08a44a686070c42007c0dd8503038e4bd408042298c42007c0dd8503038e04044a6806d1a85087e2a78003003e140c5bf8a7f037a071c12f8d968007010400f821f030a136c001421f8bd6153c00f8503038e2224413821f041231946a4401f841a0934970801f04a60afc14b854f0c4204041be85031c3e06ec303825c803f007c1268252803f18840808503043e0afc1be801f00f71664932401f9562007c03f807b235a08a2132c3ed266647aa129c2530c4204041be850306a2153c70f8bdb179e3b0c5f542539fd21114693818a849b17ac2e7826b20060b5c42f8265155a02a410f86851aae466a10fc6070081085602090988427181c6b94175857a0bc40ba420b888a0102103c04125ad07ce14586150d9a1d4c92a410197de04040f98001040b156c5f64003a3d6000c85b41f38aae15545dc41018bf207cc10282070a922edc2ec820b20ca1dd43698371157609d40ea81010521082e1028549176e176452985fd0eee06d4364907b1631081e0f98557040b2fa41b8840c83e72e540e7c1cf03e6155c5a441f3839e4c640d8801317d1073e5b48b2904ee073c0ec85f3148646a46bd84ff05be26040f882cf2335073e0e78234839317f43bb86c920f62ca20dccbdb158e26144228bce82eb17ac47989ed0371058607a828682bf057c103820b1971057e64a8205192d05466898ea0817317cc2f582c500e901de25e874880eb17cc10485c3063e032c03a807704ce1cfc05c863708fa16246aa40778be217cc19080050bd601dc09c80db838e02940ea8bfc817312f45d0407780ea16e43d2807680f32ff457e8c19154101de03a80a10be217cc1908005063e17ac03b817515fa2b940dd8c4902a101de05080cb0be617c4206807715c2272c60592fb1002126c56b86370526036c1268d5480eb17cc18f82091b3601d203bcc3903aa2bca03ac075063e126c05c40758be217cc2f58321000a04e403a807703aa01e20a8cad9029e03d44c6414f8f420a2a03cc5eb00f202562f98ace80f317c42f98321027217ac03a8077000a075403c8cf925f501e62f885f3064204e42f5807500ee00140ea8ac880ef17ac2f985f117fa01dc57a843b15d901de2f885eb17fa09d403b88c1150901de21d8a9314fd01d6190807500ee2ff453c8a9315c501de002807703aa2b7c24093b080ef00d45724075983a00d456e405180f2014404a87770bfa176c03a807710f6054447f407980f2053c0284151837645820a7c54920ca235204ac6dd02a101e643881610eed01ce08185d311bd01c60dd828a80a302543fb8071039201444858d6b0d2e42a410f405180a201c403a807300f2226444a849d07ea212a03cc15f00e2236c03a807900e6053c0f988fc829f121403a80791ad61a5c34e90310dea4b6c2314071839202540a780710426202424187fc8427121424588e880e301c446d815f0bd6053c23f8445105e126c0e4809504261fac242887e8427236c04a807500f23a7c75e86e301da1cec34a83ef08ce0854404414f91b6057c2f581c9012a01c403a80790426124c222882f0936053c39e8463101221fc75e821581e21f3a0a7c0950d3e1b9474f807500e6053c3f5421380ea01e410a8697206242a410981c9043f3a7c43f42158392025403a8073042a20243c788e8842b025403a8073029e1ff43d480f51cf5084e6a5846507ea238a0afc15f012a20640e4891500ea01e4039890903e70fd416a41c982be07cc0e4888e83e707240508b2b11b617ac0f981c900a212244358d6b0d3218920f9c1c9012a1faa0e4c09502be07240f988191d3e1b74050880d11b617ac137862483e7057c46d81f3042608544908f2d01da3af210acebd014203c43e9421383e601d403982150142084c5e8421582be01d4039821311e907ce9268d6a8393115c04a805100ea07cc0e487ee84271d8c74f415f82be084c03a8077042a35ac34b90a905a621c210ac0950fed072674f86e30d3a07243dd421380a2224c438807500ee0b8c16986df204a02543fb88e70426001c3e94213a3f21f5a0afc0511125025646d8051012a057a0cbc0f517a1057e10a815f032e01d403b8213043e0b4c36e86f12699087e03a8077268220f2109c197103a01cc03b825f036a084c86e4215832e207c129886a82c31b7474f415f82be4afc0b0821524ca4e8c2b188b30a3108562f58d7b02be065c0b082150c5e01dc03a8ebb0ad201d403b84fb0a0223541998eb70a523d0c7564215a57e17ac2e78563206e11b4455416182be17ac0cb85cf02c2158c932903708de22aa0b0c15f02c204c42f585cf00e601dc85b926527460bdc4698dbd052e157c2e6415f832e173c10a815f0436065c03a807900ee3ae41288581035d086e2f58d7a82c3173c0afc15f02c2187a10ac5eb0b9e01e403980771b7e15f410a90b7206e11bc2b08d98842b17ac039807900ee36fc2be85cf115609442378581109d065e10d8d27117a087c46441519d3e21c2071c6e50f3d0256432855b02a24c9c04a849501c6065c038807500f220b440e8e9f1d7a) (ReplayFast.packedGroup 6 0x1c16d8dd710d904769c580a100ea16046bd86310ad62c441db41178142045c45f88810f721d6a08bca43010e4e2c43680b9811e06c4049c6010eee1b2408b4087812a021c05c85f30baa16e404986b303660472049c095010e17cc049812323fa2b2a091c5f301720284043809323fa3eac0914093812a021c04980b9014217cc2f885d5027249d40508159186a14cc86141598bfe1dd40de8a3921863eac28381ed14c20984531413983762eba091cdd323fa371206dc72d0da609d41308111052a149422040938172001c05c80a10bd617cc2f880db17fa301456c80931821036e5e985f30baa17fc3bb80b90be216e40d980db092a0d6c0008aa909be150453840db817217cc0d984950b720d6c55480a10baa18841be81010bfa18343bb90c30d924b746e240b9810e01d405c85f316ca069404a8ad70b820ca40f88d3b167102e62f98087034a02e404a807507e217cc9288ae116f2048c8fe40b98b22021c2f981a50172175406d85ff0eee1b2404a8be9176a048e0d8808f0be6170419481f10b72408416d8123036a28ea091cd3b1595036e2f98075256a17cc03a85b90d921c8c20a80f7012a2df44f1849106b619b45da40b9812a0fcc03a85d50bfe1ddc3918737082a2fc45b683f30baa41a407b85f30b8216042b3839d08ca117c7e2849b15c248f47d1917104ea4bda043c087012b016c0d04087810e17ac5fc4087810e17ac2f88bfd012602541f88bd6812b17ac5f14093913e184413840878bd6025203cc53d1c7101de03b85f10b1a24f463288410b2e021a03bc0b9012601dc03a855d06e2018c0d581230272308400280db00f1048e8d483712192184a05cc313063202e46bd40938b0238e481b926504120bcc86480878ea2466a03bc0a3034101d603a80a3034201d622c807502b20dc4049807702460704179808702fe43246a891ad10ad07067b3902882db4064300412386e205642ea807507aa103403b89d10bf61ddc364816d252a406c83d8a2480eb056403b81c31bb6070c049837102fe0b6403a831f0246070203ac31d00e9070e1b8809302fe070c1048d508387024c0bf80ad0383348c6e7415b9b6602920acc1830127024c1b8840d177a0476084811c82a32a0c13d411d8bf61ddc364815881271a9442085970be21dac03bc093023a05440ad831100ee18ac33e808e80ef056c0498e39081a2f0418880a100ee2a0c0b64077812638e4206815101424a2408e80931c7210345e085fb0efe1d2c0ad8ddd00ee126c0b7c4cb07aa466a0adc151023a126c04980a10b22023c0d88371081a2f0482d816c82b341ec8fe8a9c82a305fc0a882d90f66047425e85f91aa202d452185f682a30b643d98077023b04740bf815110663544691863682a30e940e98664823b292c2e08093011e17e46a788410b0245c419482f30ce6432a049c0930341045e83d8286821f00a42d040b193ee106c4ff405b8162016c2ab80a3000e174408782cb2752160439f821703f646448cd83ed109e0544802410f8aaa028c02d81b10aae15240878bfd16622dc460085df243e220c2b981f11ae9043e05d810f0a92016c0d88bff0efe1d2c3bb86c920f6274c59392a11665043e2aa80a300b6145c0d88549000e2cac13d86c70da242a43c0810f17fe09dc5fe8b8518824cac2ef921f03e243e2058c54900b61554051851b0a2e155c00387ff043a392c16585690b3202c41eb906d0896045444d40b180b6145c10e85690b3215cc16585490aae392c11087d50ffe0b6c30e81c10aaa028c28d81c30362001c1d49353016200b4648844b0229033e47085a080b7155c2aa8549000e004c067811705b60e8c0ad805b09f2112c2f98a4314ba07140ed8d9d0b3623ac5ce85d1022a486428a9013052e056208bc0070146062a067c55501460b0400385490aae33cc00985550a92045a058c0b11725028e00385d105ae09ac16680930aaa15242ab80bb059e1684067861f093205bc22989c526fe0d1c05140cf84d60b3c2d08557059a02ec2aa8093000e00a4067937f014706c42b984531f0e128405140cf814e033c28d8726819f09ac16785830b41024e2ab80cf0126166402d83110aaa001c22a81030499024e1898092819f0b5c2e88dcf00b6355a049c5570ba2016c0678139062209ac42f800705a60af42258103200242342d08549012643dc27a81fd03120314399811d03863e1c19e82a305850b4e2aa8434859f155c2e8900304d60b3a166c5570ba2400c13582cd059f13d43ea893e859b09ac8cd403d8be600f2148cd270341007e0de801e851f17a408886d30e5a40f4969843e835b290c2f980b5155a221c458400d869200320d0c00709ea0b2c0d0828f035a147487890cb250a1d020d6c28f034214849d482cb069e1cfc80e802b035a04ec18a9363052618b4704428f800e12fc16593a91ee61cfa0d0d3a9059613d4147851d0342407439f428f800e15542ab82cb0a9239e4147919b09f23d22147ca87256207fa143c88d164905f60e3808e80a301440be410d80a20432074c05101d109f6028866e84df01443a6426780a218fa12ec05107f5094e1e990aa849b2a2c6b288f900aa023c58f911c8453213487a8a34843f1ddc3004163800e1572012c0251715038e071917c803f15c429740038a06007c0e3854f0376087c3108003003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1641c28381152e339426c859102da14ea02cc0230ba2174c1a8836d00a2173c05e805589b2112a028c5d10ba60164028802300ba01541a8836c80ab022c02e805900aa019688480648117017401d8cc280a301542e785d30c7a01542cc8cef01d2339c0458cdb0076330c02c80bf00ae33c42a880510a5232cc8ca80530139022e2dc80e900aa0f9c1be80dd00b2015c01d810b0b3218c46778cc319ce33c41df80bf047202e4644843902f6022c7ac40b98c3216f414e8f9108ee02e2085c055072a3382074c38f00a9037602a85cf0ba618f4668405d80aa173c2e9863c80b301542e785d30c7a317a02ac03b00ba01642e780551986334464482c5053e01960f38cb280ab00ec02e8cc100ae01541be80590b9e174c22784c900ca31f463d8c8719160b241d8831307c231fc38b823701d1019601d85510b42174408d802b1b662c4c030405d807601541be80590b9e174c6288c5d18c2311c62f806507620e4462c805d089e3d5462984c9189642c41f0817718aa1c5c11b826e80ab00ec2d085cf0ba600a402a80230b9e174c2288c82817b337466f838318ad016601d85a100b206c48ae80bd01ba173c5f140dd8ba2174c00080dd185643d45a040dd821615cc2e9800101ba1d945f240dd8ba600042dc85bf05be0aec2068e98817b00ec2d085d100b218e4061915d017a318466281e7196902f621c80bc81870f448b740bd807632f462c81e7195d016601d85a10ae6174430d85cf0ba60164030853d232a041c11380bd1492000404288fb087232f40f48c58817b329c21c8ca080b300ec2d080590a7a018202cc03b0b9e17442ae80590b42186c0309195020e089c04e8397017a31346518ca7192e32546508c9f198205ec1d88c630e0a1e3205ec5d105cd027601d885480cb00ec66080c318a101860308065189a079c649406583d20192030c03b18a2325c0f28ca880a700ec2e8861b033e014a023c03b02be31ac633820318d100e601c8c57008e3132029c927038d010e02985d10ba6385201dc59b008617442e7855d008616e401d806080ab114462f403b8b3e150c2e8803b0086008c2e98c5d18b20dfc4d7403b808600ec7f985d10b9e244c2ae403b8086008c2e885d30b3e00ec1a884ce8077167c02180230ba2174c1c18690807300ec01c8c9e808718642e885b90b7e186c2e785d3013a040c733831d062a015402182b511f2056c08d409d81ba051406585cf0592379c0c7859b19ae02f46368223022607940028249013a40b205ec5cf05923344264837d07220e641cb84db077a333c05e8cc881bb173c2e9831d01b903ce2e782c500a903760c18cac817317442e7823b03b22502045c70b04f9015630c85d10c36173c2e9810301ba010a011c0b90a9e2e6c0a883690172048c09c83270116008c5cb8b950172048c0d885cf06221e945c88055029e2e4a011c457017215545cc808b027218e4091826b05ae06c427585df00462c5445280df01e609dc83d892700661b3436381f10ea6190466a819d04b904e6045816f16b1022e04581230a3e2d6405c804104d61dbc8ca82b28117022c05c85551732048c09c85cf03760694359897d13d203c40ac41a5834a02e42e782db204212842608f0e811702e42aa8b99024606ec04581b71a4e11320dbc08b034b0c040c5408b8172173c359844502060154045416f962a0b8c0d8931e82b333d458a4123817215540918b9900460e9c29b41518aaa02e209cc7030171048e0918615017215545cc813902a249540dd87550da20a2c4b188f70171054605c8555173209dc30a8786827302e42aa8b990c2a306451a4123817215545cc8e370eaa1b440db847f267e0a2c3518b0522a20b644b1411d8c0e3bd208bcff30de613ec35440b98cbe2e7430087770d9202e499f8b14817302545ce86010eee1b2402d8013036208a204bc48b012d022e3038df8810f1e240204001800201d404380950172022c5b28c0f0bb235f49c9408b8172025404540b98c021ddc36491f9164a011430087770d92000440080b923f2276a05cc045036617e404a8001010e46a452186bd0bb218043c086f700ea35ec8cd82df04b60c0c11a89ce8003152405c8551000201142c886010eee1d3c391811702460d0c08e8412824702e430087810dee1dfc3a5804500ea2f445b2834513e104762d881090a1d045e30087810dee1dfc3a5808b00ea02e40228bd116ca0d14501408b817216442d380f70115033e084907a811727e4022c04500ea021c2c08d7b0c623bfc128805f00ea02e402281a5012a021c2c08d7b1dfe09444928bbd0bfa1dfc3a587770d9218c4755919b07aa303424d859109220d6c2658150808b021c05c811701161604318849b1af60b7c30087810dee1dfc3a5859100ea01145e88b650606096c0b7408ba35216045218665016a03340674045822e021c2c086310936290c300877f0e961ddc36480b90b2201141ea83c50996022c0d8827a808b08b403a80870b0218c424d80951af60b7c8d486010eee1cdc39180b90b2217e48cd80cf04b60eac183855d260a2dec1be81cf0826105422f8045125a08d45834117810e1604318849b0c021ddc05c8591022e1d6c30785a320b62caa08bc0b9010e160431886010efe1d2c2c88095093613341a540b98172021c08e86010eee045c52180872716) (ReplayFast.packedGroup 6 0x15e022800100ba015c4ae8bbf227e25da02bc00100ae1e0437b805916ca1f2456b40598002015c3bb86c900b101760008aff1366296c6094059a4622b2a02bd0bd137501563fd8166808b1164070840d00aa015c2fc82c51a4e42f43ba8fd10bf2008c1a884551f06011429d40578306038202ac07517f5011601c82d904d61df4810800280871aec0114003808615545948be90006011402a8023037641ec36687531e9e335429883431a4e2f3a02ac0430a9e2faa023c37700160cd2022c55b008700e40018bed008e2fbc02282911a4e010c02a87f915d501560238bed00062fbc0228d271a4a298a021c0550086000c0238bef17da01146938143252e47f2021c0390006011c5f78bed008a010c14685811a4e04041be851f167a015454d85c1058e0ca40f88fc70fb2001445080570dbe01647e48b2880b3000c0238bef17da01146938043148d015e3bc8bec80ab000c0238bef17da011402185dd05222df45a482e12725011e5948bed26ee2da4021c04717da010c30087770a0601d45f78003014a05ac0d8808d241e43d4035404797da134c021cbed00ea010c7e6800280872fb40218458802f0d0c0114003930a27d400186010eee1b2407881090515000e00182050045000e00b8bed00aa000c26481f500ae011c8ed85ff0eee1dfc36486871b19011e0018047000e2df202bc003099207d402a80f10c0242843bb877f0e9e1a6436484df241e1a1c0778279037e04a4095812500d2015c13383410c2a054c0a6808902e62be432c40578cba1a3c3b8814b02e604da02ac00300aa132400b8a1703ea17fc3bb86c90a92284c8fc89d480ab005c1be81630005005e02a80171416011c1be854f154e28541b08f8b00da084a00bc05700ba17bc02a8003002e2c3402c8bef14864e2c003854f016a1e0c0ed80cb1b39016602a800300b2124c87e804706fa18842aa878300da350c5aa81bb05da131c17a8c1a80bb015402382bf00da359202cc10300af03c41af8055808e000c2228103034e181c5aa83631a120df488191671c99000e4fa898500ae01640018bef00aa017401180f103764b94739405d8ab6015a02ac0f119ea0152001c0570aaa188400181011426269c504805480af015c02cc04716d1015e5f38bed00ae18043c086f70efe1d2c4ea89d7167e0d147658bee80af09dc02c81b120f61b24378931900ad0166047805920f61b24378827700af4d343658bef05be0b8402b8d7a80b3023c02c80d080430b84010405980b202545f7405986ce307a02bc5f315dd011e0238bed00ea2fbc2eb8109039101562aa8b4880a305843a34047808e0144043404780a2011c15e804113e615542a78053130a0154260802301e2015c4a0806d037634243c18d3c80af008c7178425084e297c7c28d6707023e3202ac4c1004602c449d806d1acd014e15e8a5500f205d2028c04710a2008c0208445057a155402889a712ca264c075893a80a3040c03681a71a11011e028804717d9014604781b123fa2b1a023c04100a21114023802300a62b745058c0304ea155455e83431835014e028804700a6015449d895904ea155412589a7037a091a02ac053008e008c02a855515d606ec15640558aaa0152029c04100a21114023802314022b544c9864900a5015607a83f12462211436788790e5232c2028c05500a22fbc00180570aaa269a02bcbef0006015c2aa8aea80af2fbc00182b90aaa284a02ac04700462b74505899d101e03c4503405180aa01444c280f113e901464c280470046015c4e4811100a21f6a02bc2b925421d1c364904b15310156023802314222ba44d280f100a7203c08880518d9e1a1c09340478082111c22485910371010e02d8be880770eb464040398b7200e401d80430b3218ca021c057007100ee028805500720fa41e285bb1606086201cc6190b7a010c01c847b008d00e601d80390b9e174c02380530142113c62f8cb303ce330a029c08100761684028805304a6039c4b7405380a6014401d85a107a61312029c03b0b42015402c8039010201441e985d10b9e174c02980a709b621b40c2839b01e61f8498a40538076168404081f8808f014401d85a1224a00ec8cd404380a2010c2388055007604c404183e72335010e02c80550086011c1cd805109b63232023c055008e01442dc83c507d20f9c2cc8b030c660462021c04300720182023c5bb0ad900e62e9805500720f9c1f48051078a00ec2dc861b0b9e014c02e80011e9a07847e3801b033e089c0ca804714d5017601c805780aa0f9c08c805080a7015401c83e707d2014401d861b0aa246540298227135206b408c403980b201541be8051093600ec2e8861b0ba616842a8915d0ae62c4c6909195044e006c017819100ba31346518c9719423bbc64a8c9900ae0ebc119829f053631d464e817918c61c1432983590072327c502878d0646043202ec5d10b9e174c524800100b9016602a838f00b1017647d808480b300ec2d085d10186041c31c806080ab016462f80510ba6173c0328c5900463ac462b837f00aa317202cc05100b201740328f6b19c10196028803b07b21364087405d80b2014401d85cf0ba6019402e80551985017602c805d00cb00ec087405d8ba617442e78023152e0004028805900ca0f3c26c84c480b3008c028849b0ba2173c2e9835106da)) (q (ReplayFast.packedGroup 6 0x6c483d827b06222d043fd8002812718043bb86c9006201642fc809313b2046483d40938c021ddc39186c90062024c0678b38812700c4430939b1681016630087770d9200c402c8093019e2c3a049c6010eee1b24018809326de023c0d8828b01e225aa049c03126ee276202cc031019e2d4a02ac17d00aa06d47298019011e04d402c8557250a008c878860107f21ddc2b986c920f60a142d981290a562c9a02cc055036a024a02ac007011e06c400c809517fe1ddc364828b0a8a06c400c809517fe1ddc364828b01da41c42fc85571cbe01549488ed480ab155c011809520e213d40558127098243c41a7805913c1006600c85490062154401240198bea015400c8549124a15fc48980c3013603240474019803209fc27d80a5124a07fc2a88a8726f5032631c821706ca1682052c5490032249405289130afe17d402e80d1053203241368b1d011e12442a88fe500462e3c72e86ba8193006430087770d9209cc49280a5122615fc2d091910aa20fb40648ecd045d0346489857f09f6151c2a88ff2803300642fa80558aa21d6200cc05509f617d403080d10b1e0294061891300ba023c07080190811034604d8924814b087416d808e8137030c06c821d011d01562a4809b01a201544b080a480ab1524018805509462f7a02ac0010a920152068c5490c02026c2c8892503e242fc052c031000218043bb86dd0d9217e461d8b2b04f609dc99581191705026e27d85f500c20fbc30087770e6e00c44b88003187e244c2bb839d1282117a02ac03117f501165fd8b2d26ee2db201fc6010eee1b240188b2d267e299a01ec095017500ee0578002806300ec0228d270c021ddc3bf874b0e6e00ec022803d0062026c1888003007e274c5998b271bb212ac3e1805508c1026e04781b11c6a2dca01ec0310076011403a8d27007e2c1a018c03d006200ec0228d270f7a06ca01ec0310c9a00ec02281d91656349c01e89d2806319340188b32807f023c423860080634ddc85e8777008a00c4061808f13a606c412b920e80632cac01d8b27217a1dfc3a584a320ce274c0a18b2f00620cfc0cd86150fd100c6595803b008a2c9c85e877f0e96128c83389d310e600c448f80ed0fd900ee01f809b0076011406186010eee06c40fb86c90a1241ec4e9409b807600fc2c886010eee06c4095403f807606c430087770d92026a01dc0a50c021ddc391803b00460344001841116ca00042778bd88077011404780c301a200041be86010eee1b24001803b23f22cca01dc601014a1e0437b877f0e961ddc6a28b2516562c1c323823f007e00ea068c045011e0b6c06840a5814a18043bb86c90362026c0d8804505ae017423f86010eee04ae364907b24ea2592094d07b165d0116269804481f70a4c0014045825203ec8d4804481f7349451b8d25048204ac3004045808a087c3a780010b0217cc52180ef02860ffc0d7808d06660ca4274850101f60cfc663412ba6de29b2022c21f0d92140c02281d90aa204ac26f8a2317fe1e0437b830525b104ae00080a11e36103c3f183cb121a34ca094c08f036218043bb86c90e9e12d42b887f4824f000c9b88a7c807700ec45641238892010208cc1b1014a06ec5fc41138226462c94d4115828a01ea089c615041e054c34d869d204a1bd414581d10611043e16c805c80f72ecc06840299f0a3dfc22e8ec0804f00a426d80268053009c224844506a6009c932807b0892008c30380290d7501ee03d8026821b14540304027840e15540869037216e135c013855b021e0604020820d05ba0172087cd391a4504367f4829b021a08346e48d9c804f156c011810d1fd201042f582bf1486153c9c58e1f02163e1c2cf83eb206e02d4013908b1b3904361069168821704541cd802280f7136403d4109816a2c0c974410785223f3201cc0390b51040601c835a81e700e45a340678072019a077c0390ff103ae01c87a481d300e454d40e18072233a06ec0390555036e01c853481b300e441f40d180724082065c0390615005601c8014818700e435940bf80720a9a05ec039061902e601c8cca816300e4152409d80722332046c039118d022e01c87c4810f00e4140408380724c9203cc03909f901ae01c87a280d300e46e140658072400a030c0390b99017601c861e80af38f42b480d9059207aa009c04500ae004c58f80450a92004c02b805b20e2397c2fc80070046112c1628df080af01142fc802300ae06842a484f5002641c472f805d118a1d9c87881a30b2602aa02ec51b20e202bc02c82c50d7501662cc83651d41015e02d8045804a008c02285f900ba0d4402b834300b1015e01c802500ba07640d980570d66018202bc065246a015a032c05d000218043bb8bd90d922b44918898e80c3000456d8c791455017601c802500ae07640d986b300ba15c47d58533146e072c530405d807200940ec81b30d6618040a187770eea2c6c02e84eb03360cfc26f9233146d01766928a6880b30b1c6d34057804a011402c8aab00ad016601c802503661acc0ec40578bf61ddc36492d8804b011402c8b79008a0164557802512ee17e4163845318dd00960228059155e09d402b80250142000c5bc8977022201745c492f70db101761fa85dd01b6415a012caaf10ee2c3c5bc8b8b1f9e1e543ba812d00490166565923d1526015c1448d271475) (ReplayFast.packedGroup 6 0x40209ac05901b209dc9688150826309dc0cc411381ee044a052c0a51d0504863da80c8820f34f473281211bf100a60838029015e2702097cbe1095627aa011c0231aba02f47be4023804602bc6af4109821201d2096d28d085504a645d86c6824b00fc07b805481d7049424a809502a6017c05a80590176024c07591f911060b8c36381f11fa22494519814a81030204001412580be3f32083c1071f1d02b605480ad0791048e03191a2823b229c4c4410981ee00c2024c1830212048c02481830212001c08c80410a72071c42c811906a2047400b82308247048c08c40a5836a0292084c1830211045677b8d3d017a3bea084c20b02a203c410580aa820f3e5c22e8ec481df018c82940eb8376054a074c4a304ea04443e640e78032022421640e1878221a2068c0eb011a127404740cb819e024c00fc60b003d008e1bf8022818f0e0401140bd8706008a057c385004501b6036802281430d84011409988ae131a001c47b0005025624880028113123c001407b8aaa041a037c48700dd01e6305806580be024a031c0ab00ca016403180bb00ef0b8c473815080c704dc09483ff00c601dc03c80ab1bba038423f807b015e232c0a884f3004603c40a980c724dd01ee03180770bea04a409b83ff01c211fc42d82af1fe61f0c41b407781560194094813701a2016409686c7101e0542031c0630295019607081370142024a031c0e10c2a001c04c815280bf017c0328a4300ee0c0403d902d2335017e02f855b012a349c2aa835100c6012c03d8e1f089a042a03dc05f0ab601dc180804b1571017e02f81a102a6018c0a5812700b21b6c067405f812a051403d805b02a601942f980591af6292c02f82df03e245f43f886de80ef022403b80ba811302542aa808905b6375c05e816900c902f604a80891a4e156c01180c50f162d9477c847f017a40545b340bd8e561b448fc8b068113156c01185eb0aaa018c02581c700ca290c029866d0196086c16f85812352292c0d78b3d035a039c587907b0d8e1b3c854872922fa07c419c8067017a34a419f8607200a4a3c04440e78bd615542ad806500a6032c525849b0cda008c52284df1c6e1cbc3aa86d1255241ec2da90551615032e0318b6e818b02ec2aa8b6c817b192c303832b178614a478240b18082062a053c5f300c9025604a80648147052c04ccc1900b102561b8804b031502262c88bd3202a47344d0406580ee019404a85eb0096376c6f0836e80cb02542f58d7b23521994032810900ee2c42032c0950bd635ec2ad804b08d202648cd808904ca01945884099817a3aaa044c0950aaa071c2f584690ab635ec044804b2336099458880cb1a910256031814b01a2022401a82c1003a033c95286cd0ea638dc04a8152811306ac031c5870be21b644208551122613ec6c48ff30161012e013800702a6012c00e87bd1b16052c27580c30142000c30680c9017602ac06883f500b209d4976812f05c21b7c168404b8142000c013800702a6032407780cf07ea03440de80e90142000c30680270be222740a5401d803a0126135809900c90076019801d0046054422a80490232040c1af404985ae00cc00e845500ba054401180a31cba04d40368d6e80670c4400e80330f860dc4260813100460544229806d1b0500ce16b867f003a09ac05184350066168412c855d0b0e0bfa019c01d086a00cc70c907907d900ce188801d01462ac4420855c803b007401981fb10be1f7a019c01d05ae09ac051822b044e012c58b811502d5007600e82d704d2050200ec0a700c6007417f8434803b028c062873302fe1e0c051826b07d2154403185a1232a039c062817f0e6636cc09d846b006605440d8828d025615cc05b81530402007418881190092022405a80d9015619740a78509056e424c34188e5024900760a58003003a02d4150809281cf09ac2d0885f01cd00060008a1a82a700045fc41158002045203dc00100f50546000898c812300040484049800201220a6c0011231052e0008bfc8287000452441398002084209bc0011e9504d600084d08263000411d412b80022d5a094c001196d049e0008c208233000447c40fd80022eca075c00118490386000928a81bf00045a140d980022f5a068c001159d033e0008a6a819300045f140bb80022dc205ac00117e502ae00089fc814b0004539409b80022a3a049c0011801023e0008c2c811b000462040758002305a02cc0011661015e0008a3e80ab000459d40458002279201fc00113b900c60008a20804b000453d401b8002283a00cc3ff0005000601f802500360b6c00c85f90002217c13580eb01be249c0fd817f016a07e41f1400180620004022403f8bf200940008fcc8037000401280bb007d004e5fd8b2d14ce4dd45b64001804a00642fc807500020154009801b0be6125c04a85811486292c2ae81af1b12294404680568037004c2f98055004a000424b80190bf2006c07e80950b02290c525855d14a207fc19c81ae802700040098075004a125c018803d081e2944076860124961dda02ac0251a4e0002012c02500b60152012c6010f021bdc3bf874b0eee1b2402c802500ea00c404781b104f641ec587834513b1009602c800100aa00c4050849301260094221808f069a05aa049c0550f7a016602c8055006218043bb877f0d921d2c04987c3011e))) (q (q (ReplayFast.packedGroup 6 0x2f47de40c1893a12ac5fa40b7816e005c06040c5804201ec786402980520312009c02900250386014814880030a3c00040df8ab2000206ec0291571036e109800081b300a41dc40d780524d6a06ac02905dd034e014932c81a326fc00040cf83260002066c0290b55032e355800081931a4c00040c1805221da05dc029121d027e014809e817300a433640b78052209205acfe9000102c60148916815700a4853406b805201aa052c4490001028e3018000813b17bc000409b8bda000204bc4470001024e0148b64812300a417d408f80520bf2046c0290315022e0148972810f00a44ba4083805225ea040c02912f101f6014895280f7181c00040798c12000203bc029156901d60148b8a80e700a45c64071888a0002037c029152101a60008555140629bc04a8ef880cb007c501406380522d9a022c0290089016e01482f8809300c400c812d01cd0086000855b004100de00080290056076c17d932880433e540008555006e3e040108049023900de0008353004300fc0328043000200a401f80651f121114205805b1c56012421186031ac600dc48b818b26b6051403780a1135a25e40318ec501aa03e433886770d1601a47478173210a4024099802080d300a40c592b726b6245c034406f8052062c95b814526b6245c7158037081601240318ec501aa03e4338867701ae3a3c034cf351b5600547ad82db039a07a477d4063828a102c0248f5502ae35547478dcb016e034c33a405b8002012402d8f8100c6155408e40638002018c301841f00ca152c2a1809d1bd101960008ff3088a01248c08e1f1d0e3e5a031c04300b722dc31d80010c06145404140498082358a023c28b0d9a1abc0f78041807a01b201dc031008d00b60148b550131009e01482be803f00040208bd10aaa2f4c01480010ab600ec00f806d16ca0414078802c803f00042aa8027132a266c00f8246805b00040dd802d048d010601484c9031500ee4998001004a03c45ad855b037600b60369035051500a600080410c0e00040148041005a01243c4402d800200a401d8103007e010401e805b1a1238ac016800b212a38940578e2a80c3005c122405b8002010427280cd0076062202cd10f1545014e1ba80428077000401e80290082060c226402d9a1202f4713402980020104303802d000201040148423248100b600080290082108c02e8001005a082c06691c0805b00b400080290082153c2aa81c708461074301808b00d23522016c0010082111c014854f001600b42aa81c700120452016c0010a9e00a402080530bde111c213841d0a42082c2aa870900ce00b42e4886726a100b60009175038e17bc03080871d52046c02c80fa8053000402d803b0a9e01043038521088e082c02f8abf00c6010c7f98377005a22bc01440638002082c02084470a42392202dc0010a42082c0209001088e153c0d483770c0e42340214059820e46fc042849f1505015e1bb804280ab03d40b0823c809f152c000404d9ab63bcc0f48f52808b05540c5403f8a9e0002019c42b085e3954019803f004a0bac30e859f027900fe000803d085e395401f85ed021606a41bb403f807a042c01f80db01b900fe21780331caa1724039403d8ab60002019c8b50063000424b8493016100962aa8000803b0004058801b80360004249820b004e11142a78555070e347c43385c30b961ae405c8215009a046c4a1879d2672061a00dc001088a3d1c4e2810b0b8e0064006c0e10b32159a003c07d0101000600680071a4e0002003c05900ca033c00393750175003600380bb0156016402f80770125001e02f80010a42018c0008033000e032c0a940078a92007400d8001004a001c688804f00f603fa003c01b0002155c0068377000e052c06480a10272114c78240258002006c0038557004a114c0734025804a017c00d8007157e03442ab815100da360a012c01b000e4a4200dc14b000200cc0a1815309d6000401981270a42018c02f812b1ff2054a000c001008a007400d8591004a029402a4025804a03d40a8402580be006c09585910002007402280908037006c0008495021d006e0038001003a050c024805f025601140774001808a000400d859101b20aa40a8401b81b202ec000804500361b3436386d10ea63f448548059000e054c307861700c6030c03280cf037a0634288401b800e054c8fc80bb000e054c0008045003603ac0808057037a49b414287551e01006e0008045012e00fa000c0bb01b20004022803d02a6005c2a880a28003017c022806300b6036403a8001004a006c01881b520a500c630585af00e226f4018401b80be0114084860b0035009602f809b029a3b24012401b80c6044c00d806f006101d602d80070286018c08c804500f2414a038c60b011d000602f808d0c16018c0228001242d016e031805f008a04ac02d80750182015202dc05f0256018c022805b0ed21c9403881251e32037a038c04500c6468c02f812b00c60114038405b80be04ac031804500b6048c038c10901ee0b8c07e824280b7017c0958063008a04945958769000e40940388152808b0114093803d008a049c00380b501b204640908058808b0164022814500be016c049811919e9016e00e80ba808b007409a805b026e011202dc05f0c2a016c0a980d9012602ac06180b50192128c0984137812a) (ReplayFast.packedGroup 6 0x40098bd1054201a2009c0030b2205843a38bf11db204da008c003001e002c012805f000a001c50c8065143e4c8c506400f8006009402f80050012001c0618859143e00044ec82e30252412a005c02500150016001800f00be00940a2801f000e00144d9400f8006051400f80f7091641d400085df0f32189c17189650006051400f800580820012006c06d0009002600180070012017c0128a8d13662f4c03a808501ea097c0234009804a0022005c0071311002600386210025001e00180070126002400085df0376487c5924009800e000c02f8bd8800f001c02f80f5131e00042ef800701ea06ec4b2921f0115001e003803d00c1001e0dd81f2800b122c02a400380be00f40138031000610ac00a842c8007001400184010b8e0032001c00f01120064013800b01ce001c0018009027d001e0448019004e22d42158007013a0cb4683810d0091002e0448019004e22d407380fb247e00260ae805c800b0024013800501cd0026004800f0042125c01f8027000a00ec21680230b8e100c08d809901b20f4c1e5800a8013003c01f800900e2368400280c90132346c06c83d30796171c005c79d232a15ba004cbdd099200fc05880d3098a0de40138011001203bc075810b0046127c097833f168a234401280d48013132406e4005807e00ec00a800a8003003c01e8005004e147c00080250012071c6a1801b167a3c1200dc0270a3e15cc29480a1017a031c77080c51e0646543448a811de236d44a54001800a009c01281c7000201b46a181b5125500060028025038e009c28f8b3d00020b8c05c802d1e09000628f8b3d004e01b40008d6d0a5200ac6a640058ae6006c00e80050bbe018c171806319ea018c012934d0de21bbc36e8fd1031a410c031827701e24d240dd8a0d0202116c04a401d800a00f4013851f0039006e2b98005007a009c28f801b003b00740368034803b0de435480ac8037006c0128b40803715cc002803d004e147c00d85671a9e3c2c0178b351a4e007200dc5730b8e001401e802700360cfc00b80331799006e013801b166a00c421680ed0f7d006e07a87be800b259401e8025004e00142b485c71312234419f8033114d001600281f1004a018c1318882800b01fc01e80250a3e0014045807f03e20b8c441814701c606ec4d580c30036216201ac0a11ae500be275801701ea075a016c0a100c5000606d800080570a6c000402780f6000200ac0250029008e06580c101d50086046802d019500562108031070e059402e401181ce011407d400f804e0002005c00100f6042a000c05f001e002c052802500020344008835100410046007800b014a00fc1bc83770d52004405f80148043002c00780a509ca010a008c00f0016029401f801106f10056000809d01b20052007c03f001d005600a82b08023000405980d9019d003e01e800f0156002a007c0010016113404e80d7001e00ac017827f06ee4d44021841d00cd003e0ed800f000200dc08d400f8122000608f8000800b0de40548116800300fc008800b001e025c2c88023004200140318093006a09d472d808100020754310809f0bc500d603e91b500dd0016008800f0042002c04b8035007200144cb8be101d2013a01cc00b012e2b0a01ac011001e008c010800b012e164401a8be1000a255c0288e96800b00440078021000a00e201ac011001e008c010803503c600e201ac011001e008400580970b22012c4aa40218016025c2c88bd100a600d4026895b032e03940dd8025004101364228986806b2f8456f80050069008e008800b001e025c2c8802317a20134029805717c2001456f40578b222f440298057044a256a02bc005108a26b2029c063044a021a026c03500a601344ad4035984e2f8401a8ade80a7002c04b819717a2164407281bb01be0082011c02300730044005800f012e164401c80630126000402f8076800300040418081006b06ac01a400184ea17a41f881111cb2204c39086d500020a540ea807280730044005800f012e164401c804d009f0044005800f012e164402780a701be23bc3128da317a5013e008800b001e025c2c8804f17c2211460a404f84ea179c0ea80350aca38446bc82e100b205c2026c05f136a00d412a8e111af2027c02640398072017c4af40398016025c027804b0071013e02f8ada80973f6c33580550e5607a483b403995ce2b4c4ab80a711dd008e251806317c22b14002c1d505ca008c002400f8022009401c800b009618e41fb804f001e010c68585a0801f017c0088a87199a1664047800e809f002c01283f70b3e015a025c011004a00e40668d488073077c0ee80b3150e00bc68f8052804709547088d790099008657991bb1845004600584e50042004401f804b00b6002c05290730046357c0708d5a8047012c02d800b014a01b405e809f1ee1004600580a50042008c025805b00e2028c01c80f306ee02cc027854300d600143e880b7013e01b46ae400f800a1f4400780ba8017002c03c809b015d002e005809b00f1002e05a800b00f2027402d80bb1eed002e0058079013a35e4141400b802200f400540119a92003c012803d049d003e0028011001e14a475a400b8b32002a057c03d0b3e002e01080af01f2002c7c540af9f0602bc6b240f9817a3592048c091056103be7d48d6d017a3e7a075cfc31b06)) (q (ReplayFast.packedGroup 2 0x3d403681c7151206d468180091a7e000c4a8400980064042003c00317a900160018005000e007c24580f700c1001e000803f13f500160008005007e2872002c001000a00fc4d84005800600340324001800e00a400180050012001c02f80250016003c2c8801100022f4c61d804b1855000600182010bbe) (q (ReplayFast.packedGroup 1 0x412c93986cd0d9e18543a98729082e16c40dd8510801700042898a3c801303d4001848300c1000e0028001136203d4001813712462d42001c0011362) (ReplayFast.packedGroup 0 0x1e8025007e000400380011316000c00b800501ea002409b800b04ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31174 : (runProg 6 (evenMask 217) (s31174,get4 s31174 0) p31174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R (R Z5752 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7089,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5291,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6202,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R Z7238 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z488 u76 76),(R Z4602 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6732 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7533,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z799 80),(R Z4843 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1822,Z5631,Z1822,Z1822⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6875 u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3864,(R Z7743 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z5056,Z1113,Z1113⟩,⟨Z2171,(R Z5795 u107 107),Z2171,Z2171⟩,⟨Z3211,Z7122,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),Z4466,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,(R Z5429 u93 93),Z1376,Z1376⟩,⟨Z2406,Z6374,Z2406,Z2406⟩,⟨Z3477,(R Z7279 u44 44),Z3477,Z3477⟩⟩,⟨⟨Z548,Z4671,Z548,Z548⟩,⟨Z1659,(R Z5530 u93 93),Z1659,Z1659⟩,⟨Z2625,(R (R Z6754 u28 28) u68 68),Z2625,Z2625⟩,⟨Z3707,(R Z7590 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4870 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u53 53),Z5666,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6897 u44 44),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨(R Z3895 u76 76),Z7782,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4316 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z5234 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),Z5852,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3323,(R Z7154 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5453,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6514,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3531,(R Z7354 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z650 u93 93),(R Z4749 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1715,(R (R Z5553 u93 93) u107 107),Z1715,Z1715⟩,⟨(R u116 Z2648 116),(R Z6800 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3756,(R Z7627 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z897,(R Z4952 u93 93),Z897,Z897⟩,⟨(R u71 Z2007 71),Z5691,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z6978 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4007 u38 38) u76 76) u102 102),Z7841,(R (R (R Z4007 u38 38) u76 76) u102 102),(R (R (R Z4007 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4346,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2318,(R Z6018 u68 68),Z2318,Z2318⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R Z4554 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z5475 u107 107),Z1554,Z1554⟩,⟨(R u80 Z2493 80),(R Z6614 u44 44),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3594,(R Z7497 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z687,(R (R Z4813 u76 76) u93 93),Z687,Z687⟩,⟨Z1773,Z5596,Z1773,Z1773⟩,⟨(R u117 Z2758 117),(R (R Z6842 u28 28) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩,⟨⟨Z969,(R (R Z4980 u38 38) u102 102),Z969,Z969⟩,⟨(R Z2055 u56 56),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3030 57),(R Z7043 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4048 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4091,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1086,Z5020,Z1086,Z1086⟩,⟨(R Z2131 u107 107),Z5766,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),Z7096,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4414 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5298,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2364 62),(R Z6218 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3439,(R Z7249 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4619 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2579,(R (R Z6738 u28 28) u68 68),Z2579,Z2579⟩,⟨Z3649,Z7552,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1846,Z5638,Z1846,Z1846⟩,⟨(R u120 Z2859 120),Z6884,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3874,(R Z7749 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u118 118),(R (R Z5211 u38 38) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2180,(R Z5802 u107 107),Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R Z7131 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4472 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z5433,Z1384,Z1384⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨Z3505,Z7291,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4687,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1675 1),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z6759 u68 68),Z2632,Z2632⟩,⟨Z3713,(R Z7594 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R Z4882 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u102 102),(R Z5673 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3975 u76 76),(R Z7787 u44 44),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4326 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,(R Z5963 u68 68),Z2285,Z2285⟩,⟨Z3337,Z7160,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4523 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5457 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3564,(R Z7359 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z659,(R Z4774 u76 76),Z659,Z659⟩,⟨Z1746,(R Z5560 u93 93),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6811 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3760,(R (R Z7648 u28 28) u44 44),Z3760,Z3760⟩⟩,⟨⟨(R Z913 u84 84),Z4958,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z5701,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z159,Z4366,Z159,Z159⟩,⟨Z1222,(R (R Z5263 u38 38) u102 102),Z1222,Z1222⟩,⟨Z2323,Z6054,Z2323,Z2323⟩,⟨Z3385,Z7210,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),Z4559,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z5481,Z1566,Z1566⟩,⟨Z2507,Z6650,Z2507,Z2507⟩,⟨Z3610,(R Z7512 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4818 u76 76) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1787,(R (R Z5600 u38 38) u102 102),Z1787,Z1787⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6847 u28 28) u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3833,(R Z7714 u44 44),Z3833,Z3833⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4991 u38 38) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 Z2075 120),(R (R Z5726 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3034 57),Z7054,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z5029,Z1095,Z1095⟩,⟨Z2154,Z5777,Z2154,Z2154⟩,⟨(R u62 Z3181 62),Z7102,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4422,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),Z6271,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R (R Z7253 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨Z503,Z4643,Z503,Z503⟩,⟨Z1637,(R Z5516 u93 93),Z1637,Z1637⟩,⟨(R Z2585 u58 58),(R Z6742 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R Z4859 u76 76) u107 107),Z811,Z811⟩,⟨(R u116 Z1852 116),(R (R Z5653 u38 38) u102 102),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u117 Z2865 117),Z6889,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3878,(R Z7756 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5221,Z1129,Z1129⟩,⟨Z2187,Z5821,Z2187,Z2187⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7136 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨Z2425,Z6426,Z2425,Z2425⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩,⟨⟨Z620,Z4730,Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R (R Z6769 u28 28) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3719,(R Z7608 u44 44),Z3719,Z3719⟩⟩,⟨⟨Z864,(R Z4889 u76 76),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z5679 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3990 u76 76),Z7809,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5986 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3352,(R Z7167 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z387,(R (R Z4532 u38 38) u102 102),Z387,Z387⟩,⟨(R Z1470 u30 30),(R (R Z5463 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z6554 u28 28) u44 44),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3570,(R Z7379 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4799 u76 76) u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1759 u102 102),(R Z5572 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6823 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3778,(R Z7674 u44 44),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z921 20),(R Z4967 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2022 71),(R (R Z5710 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7018 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4379 u38 38) u93 93) u102 102),Z194,Z194⟩,⟨(R Z1229 u84 84),Z5272,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨Z3412,Z7221,Z3412,Z3412⟩⟩,⟨⟨(R u26 Z452 26),Z4583,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1586,Z5487,Z1586,Z1586⟩,⟨(R u57 Z2522 57),(R Z6698 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,(R Z7518 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z703,(R Z4826 u76 76),Z703,Z703⟩,⟨Z1797,(R (R Z5606 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R Z6860 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,(R Z7734 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z1023,(R (R Z5002 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R (R Z5732 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),Z7062,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z5036,Z1104,Z1104⟩,⟨(R Z2161 u58 58),(R Z5789 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3205 126),Z7112,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,(R Z5423 u93 93),Z1369,Z1369⟩,⟨(R Z2396 u102 102),(R Z6362 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3452,Z7267,Z3452,Z3452⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4654,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u80 Z1644 80),(R Z5524 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2596,(R Z6748 u68 68),Z2596,Z2596⟩,⟨Z3690,Z7582,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),(R Z4866 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1861 116),(R (R Z5657 u38 38) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6893,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3882,(R (R Z7763 u28 28) u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4234,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R Z5227 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z5445 u107 107),Z1392,Z1392⟩,⟨Z2430,Z6450,Z2430,Z2430⟩,⟨Z3524,Z7337,Z3524,Z3524⟩⟩,⟨⟨Z632,(R (R Z4742 u76 76) u107 107),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5545 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),(R Z6794 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,(R Z7619 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z4926 u38 38) u102 102),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u7 Z1993 7),Z5685,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6965,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7823 u44 44),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4340,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z5253,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2299,(R Z6002 u68 68),Z2299,Z2299⟩,⟨Z3372,Z7180,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4546 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),Z5471,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2485,Z6578,Z2485,Z2485⟩,⟨Z3579,Z7387,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z681 80),(R Z4805 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1763 u102 102),(R (R Z5587 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2706 116),(R (R Z6835 u44 44) u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3789,(R Z7691 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z964 u84 84),(R Z4973 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2048,(R (R Z5716 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z7039,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4386 u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5280 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2345 u125 125),Z6183,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,Z7227,Z3424,Z3424⟩⟩,⟨⟨Z462,(R Z4592 u107 107),Z462,Z462⟩,⟨(R (R Z1602 u79 79) u93 93),Z5493,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u121 Z2542 121),(R Z6720 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7525 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R Z4833 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),(R Z5619 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6870 u44 44) u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3860,(R Z7738 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z1049 u53 53),(R (R Z5006 u38 38) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2099 57),(R (R Z5741 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩,(R (R Z4080 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4087 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5753 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3105 116),Z7090,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z247,(R Z4394 u93 93),Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),Z5292,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6206,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,Z7242,Z3433,Z3433⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4614 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5508,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6734 u68 68),Z2560,Z2560⟩,⟨Z3642,(R Z7542 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z6878 u44 44) u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3866,(R (R Z7744 u28 28) u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4211 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5208 u93 93),Z1114,Z1114⟩,⟨Z2173,(R Z5796 u107 107),Z2173,Z2173⟩,⟨Z3231,(R Z7124 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),Z4467,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1377,(R Z5430 u93 93),Z1377,Z1377⟩,⟨Z2407,Z6382,Z2407,Z2407⟩,⟨Z3500,Z7282,Z3500,Z3500⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4672,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u1 Z1663 1),(R Z5531 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,(R Z6756 u68 68),Z2626,Z2626⟩,⟨Z3708,(R Z7591 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4875 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z5667,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3939 u107 107),(R Z7783 u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2279,Z5856,Z2279,Z2279⟩,⟨Z3325,Z7155,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5454 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2451 u79 79),(R Z6518 u44 44),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3546,(R Z7356 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4750 u76 76),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1726,(R (R Z5557 u93 93) u107 107),Z1726,Z1726⟩,⟨(R u116 Z2649 116),(R (R Z6802 u44 44) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3757,Z7637,Z3757,Z3757⟩⟩,⟨⟨Z909,Z4953,Z909,Z909⟩,⟨(R u71 Z2010 71),Z5692,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6986,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4008 u38 38) u76 76) u102 102),(R Z7843 u44 44),(R (R (R Z4008 u38 38) u76 76) u102 102),(R (R (R Z4008 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4348,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5260 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R Z4555 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R Z5476 u107 107),Z1557,Z1557⟩,⟨(R u80 Z2495 80),Z6626,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4814 u76 76) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1777,Z5597,Z1777,Z1777⟩,⟨(R u117 Z2761 117),(R (R Z6843 u28 28) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3824,(R Z7701 u44 44),Z3824,Z3824⟩⟩,⟨⟨(R u20 Z971 20),Z4985,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 Z2062 120),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),Z7044,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4092,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R Z5021 u107 107),Z1088,Z1088⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z287,(R Z4415 u93 93),Z287,Z287⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6222,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z7250 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z493,Z4623,Z493,Z493⟩,⟨Z1633,(R (R Z5512 u93 93) u107 107),Z1633,Z1633⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6739 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3651,Z7556,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u116 Z1847 116),Z5642,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2860 120),Z6885,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3875,(R (R Z7750 u28 28) u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u118 118),Z5212,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2183,(R Z5806 u107 107),Z2183,Z2183⟩,⟨Z3254,(R Z7132 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R Z5434 u107 107),Z1385,Z1385⟩,⟨Z2413,(R Z6410 u28 28),Z2413,Z2413⟩,⟨Z3508,Z7314,Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4690,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R (R Z6760 u44 44) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z4883 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z5674 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z6906,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3976 u76 76),(R Z7799 u44 44),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4328 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z5246,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u107 107),(R Z5966 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3339,Z7162,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4524 u38 38) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1458,(R (R Z5458 u38 38) u102 102),Z1458,Z1458⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6542 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3566,Z7364,Z3566,Z3566⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4775 u76 76) u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1752,(R Z5565 u93 93),Z1752,Z1752⟩,⟨(R u116 Z2694 116),(R Z6812 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3762,Z7654,Z3762,Z3762⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4960,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z5707,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4371 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u120 Z1223 120),(R (R Z5266 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2325,Z6058,Z2325,Z2325⟩,⟨Z3386,(R Z7211 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z436,Z4560,Z436,Z436⟩,⟨Z1574,Z5482,Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7515,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4820 u76 76) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1788,(R (R Z5601 u38 38) u102 102),Z1788,Z1788⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6850 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3835,(R Z7719 u44 44),Z3835,Z3835⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4994,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u120 Z2076 120),(R (R Z5727 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3045 121),Z7055,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),Z5030,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5778,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 Z3182 62),(R Z7103 u44 44),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4427 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1364 u28 28),(R Z5419 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z6350,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z514,Z4646,Z514,Z514⟩,⟨(R u80 Z1638 80),(R Z5519 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6743 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3668,Z7572,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R Z4860 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1855,Z1855⟩,⟨(R u117 Z2866 117),Z6890,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3879,(R Z7758 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z35,Z4224,Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z5222 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z5826,Z2188,Z2188⟩,⟨(R (R Z3259 u125 125) u128 128),Z7139,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4490,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2426,(R Z6434 u44 44),Z2426,Z2426⟩,⟨Z3519,(R Z7328 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨(R u65 Z1698 65),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),(R Z6770 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3722,(R Z7614 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4893 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u7 Z1987 7),Z5680,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3992 u76 76),(R Z7812 u44 44),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4335 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),Z5250,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5990 u28 28) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3353,Z7174,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4534 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R Z5464 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2481,(R (R Z6555 u28 28) u44 44),Z2481,Z2481⟩,⟨Z3572,Z7383,Z3572,Z3572⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4800 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1760 u102 102),(R Z5576 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2700 116),(R (R Z6825 u44 44) u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3780,(R Z7688 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2023 71),(R (R Z5711 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7022,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨Z2339,Z6146,Z2339,Z2339⟩,⟨Z3413,Z7222,Z3413,Z3413⟩⟩,⟨⟨Z453,Z4586,Z453,Z453⟩,⟨Z1588,Z5488,Z1588,Z1588⟩,⟨(R u121 Z2535 121),(R Z6713 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7522 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R (R Z5607 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R (R Z6865 u44 44) u68 68),Z2825,Z2825⟩,⟨Z3854,(R Z7735 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z1044,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R Z5736 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),Z7082,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5790 u107 107),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 Z3206 126),(R Z7114 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4446,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,(R Z5424 u93 93),Z1372,Z1372⟩,⟨Z2401,(R Z6363 u28 28),Z2401,Z2401⟩,⟨Z3454,Z7273,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4666,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u80 Z1646 80),(R Z5525 u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2602 116),(R Z6750 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R Z7584 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z827 1),(R Z4867 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u68 68),(R (R Z5658 u38 38) u102 102),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6894,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3883,(R Z7772 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z5229 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,Z5842,Z2209,Z2209⟩,⟨Z3318,(R Z7148 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),Z4510,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5446,Z1393,Z1393⟩,⟨Z2435,(R Z6454 u28 28),Z2435,Z2435⟩,⟨Z3525,Z7342,Z3525,Z3525⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4743 u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5549 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),(R Z6795 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3739,Z7620,Z3739,Z3739⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z4927,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1995 7),Z5686,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z6967 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3999 u76 76),Z7824,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4342,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨Z2308,(R Z6006 u68 68),Z2308,Z2308⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4547 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),Z5472,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2487 80),(R Z6586 u44 44),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z682 80),(R Z4806 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1764 u102 102),(R Z5589 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6839 u28 28) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3818,(R Z7692 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R Z966 u84 84),(R Z4974 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u38 38),(R (R (R Z5717 u38 38) u102 102) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3021 57),Z7040,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4387 u93 93) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5283 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2346 u125 125),Z6190,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,Z7232,Z3425,Z3425⟩⟩,⟨⟨Z473,(R Z4594 u107 107),Z473,Z473⟩,⟨(R (R Z1603 u79 79) u93 93),Z5494,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6725 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,(R Z7526 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R Z4837 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),(R Z5620 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u56 56),(R Z6871 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R Z7740 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5007 u38 38) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2100 57),(R (R Z5742 u38 38) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7086,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4088 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5759 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3106 116),(R Z7091 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z268,(R Z4399 u93 93),Z268,Z268⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5293,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),Z6210,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,(R Z7244 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4615 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5509 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2566,(R Z6735 u68 68),Z2566,Z2566⟩,⟨Z3645,(R Z7548 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6880 u44 44) u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3868,(R Z7745 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4212 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5209,Z1116,Z1116⟩,⟨Z2175,(R Z5800 u107 107),Z2175,Z2175⟩,⟨(R Z3232 u64 64),(R Z7129 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4469 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1378,Z5431,Z1378,Z1378⟩,⟨Z2408,(R Z6386 u44 44),Z2408,Z2408⟩,⟨Z3501,(R Z7283 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4674,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z6757 u68 68),Z2629,Z2629⟩,⟨Z3710,(R Z7592 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),Z5670,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2939 57),Z6900,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3967,Z7784,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R Z5958 u68 68),Z2280,Z2280⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6522,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3550,(R Z7357 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z652,(R Z4772 u76 76),Z652,Z652⟩,⟨(R Z1734 u38 38),(R (R Z5558 u93 93) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,(R Z6803 u68 68),Z2658,Z2658⟩,⟨Z3758,(R Z7639 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4955 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z5696,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z6988 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4350,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u120 Z1212 120),(R (R Z5261 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2320,Z6031,Z2320,Z2320⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z5479 u107 107),Z1560,Z1560⟩,⟨(R u80 Z2498 80),Z6634,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3596,Z7506,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1779,(R (R Z5598 u38 38) u102 102),Z1779,Z1779⟩,⟨(R u117 Z2764 117),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3825,(R Z7708 u44 44),Z3825,Z3825⟩⟩,⟨⟨(R u20 Z973 20),Z4989,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 Z2064 120),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),Z7047,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1089,(R Z5023 u107 107),Z1089,Z1089⟩,⟨Z2143,Z5772,Z2143,Z2143⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z290,(R Z4418 u93 93),Z290,Z290⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,(R Z7251 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z497,Z4624,Z497,Z497⟩,⟨Z1634,(R Z5514 u93 93),Z1634,Z1634⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6740 u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3661,(R Z7557 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1849,Z5646,Z1849,Z1849⟩,⟨(R u117 Z2862 117),Z6887,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3876,(R Z7751 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),Z5216,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2185,(R Z5816 u107 107),Z2185,Z2185⟩,⟨Z3256,(R (R Z7133 u28 28) u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z326 71),(R Z4478 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2415,Z6418,Z2415,Z2415⟩,⟨Z3509,Z7320,Z3509,Z3509⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z6761 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,Z7599,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z4884 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5675 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z6920,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3983 u76 76),Z7800,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5974 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3341,(R Z7163 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4526 u38 38) u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1461,(R (R Z5459 u38 38) u102 102),Z1461,Z1461⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6546 u28 28),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3568,Z7371,Z3568,Z3568⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4776 u76 76),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1753,(R Z5566 u93 93),Z1753,Z1753⟩,⟨(R u116 Z2695 116),(R (R Z6814 u44 44) u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3763,Z7661,Z3763,Z3763⟩⟩,⟨⟨(R Z915 u90 90),Z4965,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6997 u28 28) u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4374 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u120 Z1224 120),(R (R Z5267 u38 38) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2332,(R Z6062 u28 28),Z2332,Z2332⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z440,Z4570,Z440,Z440⟩,⟨Z1577,Z5483,Z1577,Z1577⟩,⟨(R u57 Z2515 57),(R Z6674 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7516,Z3613,Z3613⟩⟩,⟨⟨Z695,(R (R Z4821 u76 76) u93 93),Z695,Z695⟩,⟨Z1790,(R (R Z5602 u38 38) u102 102),Z1790,Z1790⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6852 u44 44) u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3837,(R Z7723 u44 44),Z3837,Z3837⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4996,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z2078 u102 102),(R (R Z5730 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),Z7057,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1101 u30 30),Z5031,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5782,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 Z3191 62),Z7104,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4435 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1365 u28 28),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),Z6354,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3449,(R Z7261 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z515,Z4647,Z515,Z515⟩,⟨(R u80 Z1640 80),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2589 116),(R (R Z6744 u44 44) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3670,(R Z7578 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1856 116),(R (R Z5655 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2868,(R Z6891 u28 28),Z2868,Z2868⟩,⟨Z3880,(R (R Z7759 u28 28) u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z5223 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z5827,Z2200,Z2200⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7141 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4492,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1390,Z5442,Z1390,Z1390⟩,⟨Z2427,Z6438,Z2427,Z2427⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z623,(R (R Z4737 u76 76) u93 93),Z623,Z623⟩,⟨(R u65 Z1700 65),(R (R Z5542 u93 93) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),(R Z6773 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7615,Z3733,Z3733⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4897 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1990 7),Z5681,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z6955 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7814 u44 44),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R Z4336 u107 107),Z88,Z88⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2294 u76 76),(R Z5994 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3355,Z7175,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4535 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),Z5465,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2482,(R Z6558 u28 28),Z2482,Z2482⟩,⟨Z3574,(R Z7384 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1761 u102 102),(R Z5580 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6829 u28 28) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3783,(R Z7689 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u20 Z926 20),(R Z4971 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2030,(R (R Z5712 u38 38) u102 102),Z2030,Z2030⟩,⟨Z3018,Z7026,Z3018,Z3018⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5277 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2342 u125 125),Z6178,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,(R Z7223 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u26 Z456 26),Z4587,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1597,Z5489,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6717 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3618,(R Z7523 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z719 7),(R Z4831 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨Z2842,(R Z6866 u68 68),Z2842,Z2842⟩,⟨Z3858,(R Z7736 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z1046 u53 53),(R (R Z5004 u38 38) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7083,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4078 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4199 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,Z5042,Z1107,Z1107⟩,⟨Z2164,(R Z5791 u107 107),Z2164,Z2164⟩,⟨(R u126 Z3209 126),(R Z7118 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4450,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,(R Z5425 u93 93),Z1373,Z1373⟩,⟨Z2402,Z6366,Z2402,Z2402⟩,⟨Z3456,Z7275,Z3456,Z3456⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4667,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u80 Z1649 80),(R Z5526 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2611 u118 118),(R Z6751 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z833,(R (R Z4868 u76 76) u107 107),Z833,Z833⟩,⟨Z1871,(R (R Z5661 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z6895,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3885,Z7776,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4251,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z5230 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),Z5845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4515 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5448,Z1427,Z1427⟩,⟨Z2441,Z6506,Z2441,Z2441⟩,⟨Z3528,Z7347,Z3528,Z3528⟩⟩,⟨⟨(R Z647 u79 79),(R Z4745 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1706,(R Z5550 u93 93),Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R (R Z6796 u28 28) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3741,Z7622,Z3741,Z3741⟩⟩,⟨⟨(R u26 Z882 26),Z4931,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1996 7),Z5687,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R Z6972 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4002 u76 76),(R Z7827 u44 44),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4343,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1183 20),Z5257,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2310,(R Z6010 u68 68),Z2310,Z2310⟩,⟨Z3375,Z7183,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4548 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5473 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u80 Z2489 80),Z6602,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨Z684,(R Z4807 u76 76),Z684,Z684⟩,⟨Z1768,Z5590,Z1768,Z1768⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6840 u28 28) u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3821,(R (R Z7693 u28 28) u44 44),Z3821,Z3821⟩⟩,⟨⟨(R Z967 u84 84),(R Z4977 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R (R Z5718 u38 38) u102 102) u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4388 u93 93) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5284 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u125 125),(R Z6194 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R Z7234 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z484,(R Z4595 u107 107),Z484,Z484⟩,⟨(R Z1604 u79 79),Z5497,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u121 Z2548 121),(R (R Z6727 u44 44) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z7527 u28 28) u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5626,Z1818,Z1818⟩,⟨(R Z2851 u53 53),(R Z6873 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3862,(R Z7741 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5010 u38 38) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2102 57),(R (R Z5745 u38 38) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7087,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4090,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5762,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),Z7092,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4402 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5297,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),Z6214,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z7245,Z3437,Z3437⟩⟩,⟨⟨(R Z491 u90 90),(R Z4618 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2567,(R Z6737 u68 68),Z2567,Z2567⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1845,Z5637,Z1845,Z1845⟩,⟨(R u120 Z2856 120),(R Z6882 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3873,(R Z7748 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u118 118),Z5210,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2177,(R Z5801 u107 107),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R Z7130 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4470 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1381,(R (R Z5432 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2411,Z6390,Z2411,Z2411⟩,⟨Z3503,(R Z7287 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4686,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,(R Z6758 u68 68),Z2631,Z2631⟩,⟨Z3712,(R (R Z7593 u28 28) u44 44),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R Z4877 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5672 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2940 57),Z6903,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3974 u76 76),Z7786,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z5239,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2282,(R Z5962 u68 68),Z2282,Z2282⟩,⟨Z3333,(R Z7159 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4522 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5456 u38 38) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6534 u28 28),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3563,(R (R Z7358 u28 28) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R (R Z4773 u38 38) u76 76) u102 102),Z657,Z657⟩,⟨(R Z1735 u38 38),(R Z5559 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R (R Z6808 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3759,(R Z7646 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4957 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z5700,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4362,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u120 Z1217 120),(R (R Z5262 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2321,Z6046,Z2321,Z2321⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),Z4558,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z5480 u107 107),Z1564,Z1564⟩,⟨(R Z2501 u128 128),(R Z6638 u44 44),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3608,(R Z7508 u44 44),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4816 u76 76) u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1782,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1782,Z1782⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6845 u28 28) u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3830,Z7712,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z976 20),Z4990,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 Z2073 120),(R (R Z5725 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3033 57),(R Z7049 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1092,(R Z5027 u107 107),Z1092,Z1092⟩,⟨Z2145,Z5774,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7101,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z294,(R Z4419 u93 93),Z294,Z294⟩,⟨Z1358,Z5312,Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6270,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z7252 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z500,Z4630,Z500,Z500⟩,⟨(R u80 Z1635 80),(R Z5515 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6741 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,(R Z7561 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u116 Z1850 116),Z5652,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2863 117),Z6888,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3877,(R Z7754 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4220 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u118 118),Z5217,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2186,Z5817,Z2186,Z2186⟩,⟨Z3257,(R Z7134 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z328 71),Z4482,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1387,Z5437,Z1387,Z1387⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z609,Z4706,Z609,Z609⟩,⟨(R u65 Z1694 65),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z6766 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3718,(R Z7601 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),(R Z4888 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z5678 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),(R Z6922 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3984 u76 76),(R Z7808 u44 44),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5978 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,Z7164,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4528 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R (R Z5462 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6550 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3569,Z7377,Z3569,Z3569⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4778 u76 76),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1758,(R Z5571 u93 93),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6818 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3776,Z7673,Z3776,Z3776⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4966 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z5709 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7003,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4375 u93 93),Z163,Z163⟩,⟨(R u120 Z1228 120),Z5271,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2334,Z6114,Z2334,Z2334⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z446 26),Z4582,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1579,Z5486,Z1579,Z1579⟩,⟨(R u57 Z2521 57),(R Z6690 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,Z7517,Z3614,Z3614⟩⟩,⟨⟨Z696,(R (R Z4825 u76 76) u93 93),Z696,Z696⟩,⟨Z1791,(R (R Z5603 u38 38) u102 102),Z1791,Z1791⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6859 u44 44) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3840,(R Z7727 u44 44),Z3840,Z3840⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5000,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2083,(R (R Z5731 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z7058 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R (R Z2160 u44 44) u58 58),Z5788,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7107,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4439,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1368,(R Z5421 u93 93),Z1368,Z1368⟩,⟨(R u126 Z2393 126),Z6358,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩,⟨⟨Z519,Z4648,Z519,Z519⟩,⟨Z1643,(R (R Z5523 u93 93) u107 107),Z1643,Z1643⟩,⟨(R u116 Z2590 116),(R Z6745 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7581,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R Z4863 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1858 116),(R (R Z5656 u38 38) u102 102),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2869,Z6892,Z2869,Z2869⟩,⟨Z3881,(R Z7760 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4230,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,Z5837,Z2204,Z2204⟩,⟨(R (R Z3261 u125 125) u128 128),Z7145,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨Z1391,(R (R Z5443 u38 38) u102 102),Z1391,Z1391⟩,⟨Z2429,Z6446,Z2429,Z2429⟩,⟨Z3522,Z7336,Z3522,Z3522⟩⟩,⟨⟨Z625,(R (R (R Z4740 u38 38) u76 76) u102 102),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5543 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R (R Z6775 u44 44) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7618,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z877 20),Z4925,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1992 7),Z5682,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6961 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R Z3995 u76 76) u93 93),Z7822,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨Z3359,(R Z7178 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4545 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z5467,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2484 80),(R Z6566 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3575,Z7385,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4804 u76 76) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1762,(R Z5586 u93 93),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6833 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3786,(R Z7690 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z943,(R Z4972 u93 93),Z943,Z943⟩,⟨Z2035,(R (R Z5715 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z7037,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5279 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2344 u125 125),Z6182,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7224,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z459 26),(R Z4590 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5492,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2541 121),(R Z6719 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z5617 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6869 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3859,(R (R Z7737 u28 28) u44 44),Z3859,Z3859⟩⟩,⟨⟨(R Z1047 u53 53),(R (R Z5005 u38 38) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2097 57),(R (R Z5738 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u107 107),Z7084,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4203,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨Z2166,(R Z5794 u107 107),Z2166,Z2166⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7121,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3458,Z7278,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4670,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1654 u128 128),(R Z5527 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R Z6753 u68 68),Z2613,Z2613⟩,⟨Z3696,(R Z7589 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4869 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5662 u38 38) u102 102),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6896,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3886,(R Z7778 u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4314 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z5233 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),Z5846,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4516 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5452,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2449 u79 79) u107 107),Z6510,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3530,(R Z7353 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4746 u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1712,(R (R Z5551 u93 93) u107 107),Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R Z6798 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3754,(R Z7623 u44 44),Z3754,Z3754⟩⟩,⟨⟨(R u26 Z884 26),Z4935,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1997 7),Z5688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z7829 u44 44),(R (R (R Z4006 u38 38) u76 76) u102 102),(R (R (R Z4006 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4344,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5258 u38 38) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2316,(R (R Z6014 u44 44) u68 68),Z2316,Z2316⟩,⟨Z3376,Z7202,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4550 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5474 u107 107),Z1553,Z1553⟩,⟨Z2491,Z6610,Z2491,Z2491⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩,⟨⟨Z686,(R Z4812 u76 76),Z686,Z686⟩,⟨Z1771,Z5592,Z1771,Z1771⟩,⟨(R u117 Z2757 117),(R (R Z6841 u28 28) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3822,(R Z7696 u28 28),Z3822,Z3822⟩⟩,⟨⟨(R Z968 u84 84),(R Z4978 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5719 u38 38) u102 102) u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z7042,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4391 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z5287,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z6198,Z2348,Z2348⟩,⟨Z3428,Z7235,Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4599 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5498,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6731 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7530 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z798 80),(R Z4841 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1819,Z5627,Z1819,Z1819⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6874 u44 44) u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3863,(R Z7742 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z1070 u93 93),(R (R Z5011 u38 38) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),(R (R Z5746 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7088,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31174 ok31174)
