import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37619 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 7969786166841337839658) (lf 155653)) (node (lf 125355869642884) (lf 1026926274868150324) (lf 125355869642884) (lf 125355869642884)) (node (lf 1605772) (lf 1130500272888872972) (lf 1605772) (lf 1605772)) (node (lf 2007253) (lf 8559964864919107715080) (lf 2007253) (lf 2007253))) (node (node (lf 147337511141389) (lf 1008922875233206300) (lf 972881979022901310) (lf 147337511141389)) (node (lf 105564995944592) (lf 1035951071812173878) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549287205854937160) (lf 1130493676758532122) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 10671546515) (lf 16643981370) (lf 10671546515) (lf 10671546515)) (node (lf 105565935550622) (lf 1026926274868330560) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772442819) (lf 1103492970520854566) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 7305703368091958116372) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 864785690750566444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1468229559387742274) (lf 1117021358502264918) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1117020816129425608) (lf 1130525565012131902) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 8043555121041219354652) (lf 891813893100847152) (lf 1335435)) (node (lf 94569476931722) (lf 15033090100) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1130488178797658132) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 828753600028393480) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1053965468576858140) (lf 8560262136579375169606) (lf 1302663)) (node (lf 11437512784544503578662) (lf 109956934729786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 1130531060154433562) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244321) (lf 7010456379322219577356) (lf 3244321) (lf 3244321))) (node (node (lf 14563942549) (lf 128656283091016) (lf 14563942549) (lf 14563942549)) (node (lf 869299194305118384) (lf 9150639008433912496192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474179749) (lf 1130512369530224682) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277145) (lf 1071938082557263892) (lf 3277145) (lf 3277145))) (node (node (lf 1318945) (lf 9150449846254446313516) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 666607519493423112) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742821) (lf 1103509465343000646) (lf 7315742821) (lf 7315742821)) (node (lf 1106006) (lf 891800692518862880) (lf 1106006) (lf 1106006)))) (node (node (node (lf 4630814725) (lf 7084369465202851627036) (lf 1044939579503476798) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 981884780365168694) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995510293) (lf 134700107169812) (lf 51132995510293) (lf 51132995510293)) (node (lf 208914994790492) (lf 891813890416492552) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10134659219) (lf 136350985551916) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 128649974693946) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130525562998865952) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 792710505600253964) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 125358956118106) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 1053965471529648200) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1103492971191943216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 7969849206241004863510) (lf 3457383) (lf 3457383))) (node (node (lf 123708011454621) (lf 8486484153190006341676) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 1130500272620437512) (lf 128106595147973) (lf 128106595147973)) (node (lf 1949872) (lf 5460866824533992112136) (lf 1949872) (lf 1949872)) (node (lf 136348770959412) (lf 8191210142822503530532) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 17716813828) (lf 7822284264148849655836) (lf 1044946176573243466) (lf 17716813828)) (node (lf 401447) (lf 1008916279908171830) (lf 401447) (lf 401447)) (node (lf 48934106587159) (lf 1130507970141470742) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326211) (lf 8781532959386884407304) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046450943836164) (lf 116560447045686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 900825484362317888) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 134701180911652) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408193) (lf 7305604288900155785236) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236565) (lf 954857684640104492) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369576645) (lf 8486529211176512684116) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755045) (lf 16443179088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 828753601236353050) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 123157516566580) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1130525561388253192) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635)) (node (lf 1035944471588290644) (lf 909828290939273254) (lf 1035944471588290644) (lf 1035944471588290644))))) (node (node (node (node (lf 548899) (lf 15033663516) (lf 972878685991010346) (lf 548899)) (node (lf 1324114369164140578) (lf 954873077803057204) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14966972615) (lf 1103489670241091596) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 6125039683181291503624) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611021453) (lf 123155771998236) (lf 891820483728162884) (lf 11611021453)) (node (lf 3959873587) (lf 8634103147273783115830) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 1130496975293464602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 10805764245) (lf 119859653066816) (lf 10805764245) (lf 10805764245)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 1103500667102363686) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260753) (lf 972878684514615316) (lf 3260753) (lf 3260753))) (node (node (lf 846764701413179532) (lf 123156845510700) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127007486173379) (lf 1117015867520909402) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076801067) (lf 1103490773510832196) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539327) (lf 7453250305681208459296) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597603) (lf 9150359765465805717532) (lf 7969849220534656024624) (lf 1597603)) (node (lf 1417261) (lf 123159932780596) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7453232278088559411208) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 11543150636) (lf 1071975465952673872) (lf 9731940489)) (node (lf 105015777091751) (lf 1053952271081603130) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 1103475377931894816) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195173) (lf 6125039685380314759180) (lf 3195173) (lf 3195173))) (node (node (lf 12416458889) (lf 15034122324) (lf 12416458889) (lf 12416458889)) (node (lf 869298094524989600) (lf 8634031099575349706824) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099004218327990436) (lf 138000118448170) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 7453232285785140805654) (lf 3490139) (lf 3490139))) (node (node (lf 19327877153) (lf 8486403088396713525292) (lf 19327877153) (lf 19327877153)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960551) (lf 134704670638160) (lf 7449960551) (lf 7449960551)) (node (lf 15301959780) (lf 828753601907441700) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 13221568645) (lf 1008906382558543900) (lf 972885284000301124) (lf 13221568645)) (node (lf 95119232770189) (lf 1053942375476838454) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 1130531059751780372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449862207) (lf 999900281473581064) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403111059) (lf 13422362676) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 1053962166686400570) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 1130494776941264932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 101164465651724) (lf 3359031) (lf 3359031))) (node (node (lf 1270064576834273307) (lf 15436873830) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1613893) (lf 9150639012831959007304) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1103500667773452336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 8560181045397803286550) (lf 3441003) (lf 3441003))) (node (node (lf 123708011454609) (lf 1035951071141085228) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147913) (lf 1130507969201946632) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 6124949611188743929864) (lf 974931) (lf 974931)) (node (lf 128652189450298) (lf 972867685371740196) (lf 128652189450298) (lf 128652189450298)))) (node (node (node (lf 9731907717) (lf 8412580074508629049372) (lf 130854232637520) (lf 9731907717)) (node (lf 516139) (lf 8043735279319965663286) (lf 516139) (lf 516139)) (node (lf 52232641470487) (lf 134700241387542) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 8560181037701221892104) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 126456051843126) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592315) (lf 8486403099391829803072) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 1103509463061299236) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7010483405318030360596) (lf 3178821) (lf 3178821))) (node (node (lf 18143888187405) (lf 1026915279751774252) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 9150639019429028773972) (lf 15369674949) (lf 15369674949)) (node (lf 13282196222757368004680) (lf 138003608961118) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506553) (lf 7305676349792728727578) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 109955995090996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 1130534357481406472) (lf 14698537163) (lf 14698537163)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371)) (node (lf 126452897726550) (lf 1044936279760633894) (lf 126452897726550) (lf 126452897726550))))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 7453340383171314171946) (lf 1204357)) (node (lf 1035927981061849222) (lf 1117002666804314164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 22549241928) (lf 1103500665357533196) (lf 22549241928) (lf 22549241928)) (node (lf 974903) (lf 7305631303900850290696) (lf 974903) (lf 974903))) (node (node (lf 11611119757) (lf 1116978477548617756) (lf 972885277557784644) (lf 11611119757)) (node (lf 1387172460461703204) (lf 105558888153146) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885013) (lf 1103486372645683226) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 666609716033650700) (lf 3293463) (lf 3293463))) (node (node (lf 10805764233) (lf 128655746220096) (lf 10805764233) (lf 10805764233)) (node (lf 106115691421873) (lf 1026943873228505152) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 1130534359494672422) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424597) (lf 891794095449096212) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 7379562415175108132908) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 1035953273654001764) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355929156955920744490) (lf 1130525565414785092) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 123155772399644) (lf 891813892027105312) (lf 123155772399644) (lf 123155772399644)))) (node (node (node (lf 1409359877) (lf 900805692213329948) (lf 972874282441506864) (lf 1409359877)) (node (lf 24741897609229) (lf 125359358771252) (lf 24741897609229) (lf 24741897609229)) (node (lf 981901281160872082) (lf 1103478675661520916) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521933528) (lf 828755799051681800) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 123159530078266) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 138001058627616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 720652911562194956) (lf 3260711) (lf 3260711))) (node (node (lf 828750302433935496) (lf 136353669906516) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033746499) (lf 1053952271081717832) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 1103509463463952426) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 792716003158392854) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 8412670155297269645356) (lf 12953329823) (lf 12953329823)) (node (lf 57730333745221) (lf 1130491476527284232) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943847) (lf 138004279394384) (lf 16040943847) (lf 16040943847)) (node (lf 16644104312) (lf 792723699739787300) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 11074183301) (lf 864776894657544220) (lf 909835988728627270) (lf 11074183301)) (node (lf 103915728511117) (lf 864791189785149494) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 1103473178237517846) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014103650366) (lf 855758701360300040) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7748434236364146507923) (lf 1835060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 128657893703738) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373598) (lf 1130500274499485732) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359035) (lf 7969885229540465754124) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 128658162139236) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953940559313576148996) (lf 1035944469373567060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 1130534360165761072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 8560262110191096102934) (lf 3359091) (lf 3359091))) (node (node (lf 2885984291) (lf 8634112148975479734316) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906121) (lf 1130512367248523272) (lf 128107668906121) (lf 128107668906121)) (node (lf 679987) (lf 7969624018563054534664) (lf 679987) (lf 679987)) (node (lf 1035933476740448320) (lf 7453250308979743342630) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1155211) (lf 900805693153017884) (lf 1044957171689521246) (lf 1155211)) (node (lf 909375) (lf 8634031089679745056822) (lf 909375) (lf 909375)) (node (lf 103367511432038939215151174) (lf 1130525562327777302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 1071931485487497224) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 13422362682) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 8043735284817523802176) (lf 4228341815) (lf 4228341815)) (node (lf 6913024035) (lf 1130496976098770982) (lf 6913024035) (lf 6913024035)) (node (lf 3342661) (lf 6493992585651732906004) (lf 3342661) (lf 3342661))) (node (node (lf 88521223397517) (lf 819749694074175532) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 125359358771286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 138004682702958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375485) (lf 972878684917268506) (lf 3375485) (lf 3375485))) (node (node (lf 10773132750418740527108) (lf 15032860724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772377291) (lf 1103466580496564236) (lf 15772377291) (lf 15772377291)) (node (lf 9224480056518695862450) (lf 5903633718300100444168) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1053962168901124186) (lf 891803991053746214) (lf 1053962168901124186) (lf 1053962168901124186))))) (node (node (node (node (lf 1204359) (lf 7084324429206577840156) (lf 8781559999676346351658) (lf 1204359)) (node (lf 7181017131) (lf 1026937269984591924) (lf 7181017131) (lf 7181017131)) (node (lf 22549241928) (lf 1103512759985618956) (lf 22549241928) (lf 22549241928)) (node (lf 16712130791) (lf 7305649318299359805448) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 8634058096983858167836) (lf 972886377069412422) (lf 1302673)) (node (lf 1499191) (lf 1035933474257109050) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1130514567479771162) (lf 16711885001) (lf 16711885001)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 14563860617) (lf 119860189937736) (lf 14563860617) (lf 14563860617)) (node (lf 106115557171377) (lf 8634103152771341254720) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359063) (lf 8781541973183208931348) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 1008911881190506540) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1117021365481701482) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763978) (lf 134703462613062) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 12886007872) (lf 7969849211738563002400) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 2483134469) (lf 123155771719708) (lf 891817192172601406) (lf 2483134469)) (node (lf 59926672416805) (lf 1117021358502264884) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995624981) (lf 1103486372243030036) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056427) (lf 792708306576998408) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 15033794604) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 1117009263874179130) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020317460381850) (lf 1103490771094913056) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457325) (lf 7453232280287582666764) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320429704) (lf 15435874390) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161584323) (lf 8634058121173113978952) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 134702523875376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381))) (node (node (lf 12953329821) (lf 123156845740076) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852041) (lf 1130494775062216712) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407344877774) (lf 1103512765085892696) (lf 131407344877774) (lf 131407344877774)) (node (lf 981879286095626284) (lf 101166076264484) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1237127) (lf 1026906483658801180) (lf 1044943977549987910) (lf 1237127)) (node (lf 846773498580123788) (lf 8486367065097252634678) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9002984002601856041108) (lf 1130500273559961622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 882780299124572168) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 16643981364) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814563866) (lf 1053968763756265530) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 1130507971080994852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 8781623033578455236620) (lf 3506491) (lf 3506491))) (node (node (lf 981871590655615114) (lf 136355146301546) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14295802051) (lf 8412697198885266473044) (lf 14295802051) (lf 14295802051)) (node (lf 9076843046387410583718) (lf 134703463465030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506547) (lf 7010483408616565243930) (lf 3506547) (lf 3506547))) (node (node (lf 11476967587) (lf 900819985864507444) (lf 11476967587) (lf 11476967587)) (node (lf 8560262138234951729288) (lf 137997836746760) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007251) (lf 5682263782215928414216) (lf 2007251) (lf 2007251)) (node (lf 981894678989979720) (lf 792724799251415078) (lf 981894678989979720) (lf 981894678989979720)))) (node (node (node (lf 1155085) (lf 8486403079600620503068) (lf 891817185193279550) (lf 1155085)) (node (lf 106114751766673) (lf 1008926175512969270) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 1130534358420930582) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 152837887811602) (lf 1835066) (lf 152837887811602) (lf 152837887811602)) (node (lf 106115691372703) (lf 8634031095177303195712) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1130507971215212582) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7305658332095684329492) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186381) (lf 1008906383632285740) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 1035953265466703958) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16712016101) (lf 1130514569895690302) (lf 16712016101) (lf 16712016101)) (node (lf 3473789) (lf 7969849208440028119066) (lf 3473789) (lf 3473789))) (node (node (lf 94569074278532) (lf 954868679756480564) (lf 94569074278532) (lf 94569074278532)) (node (lf 1654980) (lf 1103472078054785036) (lf 1654980) (lf 1654980)) (node (lf 958549) (lf 7231799291609604079624) (lf 958549) (lf 958549)) (node (lf 10469408796) (lf 8781559997477323096102) (lf 10469408796) (lf 10469408796)))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 855785095679164458) (lf 286725)) (node (lf 1368103) (lf 1035933474257109044) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 134702523580428) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 5903651732698609958920) (lf 2023543) (lf 2023543))) (node (node (lf 9731940485) (lf 8412670146501176623132) (lf 1044939574134571070) (lf 9731940485)) (node (lf 1466419) (lf 1053965470321688630) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510664) (lf 1103473178505953306) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 109964048269376) (lf 12282159251) (lf 12282159251)) (node (lf 12819284126) (lf 1053947873035206720) (lf 12819284126) (lf 12819284126)) (node (lf 15772442787) (lf 1130514568285077542) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 792714903646765076) (lf 3178833) (lf 3178833))) (node (node (lf 846764701413228692) (lf 900814488306401324) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 113812943986883) (lf 1026943874973335642) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 1103509464806129726) (lf 1925227) (lf 1925227)) (node (lf 3408255) (lf 7305658338692754096160) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 1008900885000323100) (lf 101166881570864) (lf 1597579)) (node (lf 128654404575370) (lf 125351037157428) (lf 128654404575370) (lf 128654404575370)) (node (lf 5839151171) (lf 1130491477332590612) (lf 5839151171) (lf 5839151171)) (node (lf 66528440295513) (lf 7010510420318724866056) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695879) (lf 1117015863360159772) (lf 8781623065464292442182) (lf 1695879)) (node (lf 11437512784544503578646) (lf 981894675969933370) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 1130534358689366042) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 7305604284502109274124) (lf 3277089) (lf 3277089))) (node (node (lf 12416360585) (lf 136352864600136) (lf 12416360585) (lf 12416360585)) (node (lf 869299194305118368) (lf 8043735289215570313288) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867797004484) (lf 909820591069544490) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359067) (lf 720658409120333846) (lf 3359067) (lf 3359067))) (node (node (lf 158333969637404) (lf 7822320301741961707564) (lf 158333969637404) (lf 158333969637404)) (node (lf 44535120453641) (lf 1103463281693196296) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 134703731048522) (lf 7315742765) (lf 7315742765)) (node (lf 1138774) (lf 7969885240535582031904) (lf 1138774) (lf 1138774)))) (node (node (node (lf 9463472261) (lf 7822239228152575868956) (lf 1071961177267748926) (lf 9463472261)) (node (lf 97318390292645) (lf 123157516599350) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1103500665894404116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056381) (lf 909828288926007304) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 12214255668) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 136347495612474) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1103509462792863776) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 7969786150348663422988) (lf 3473717) (lf 3473717))) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 1117015866312949832) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1130514568956166192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3228009) (lf 8191210135125922136086) (lf 3228009) (lf 3228009))) (node (node (lf 12953329809) (lf 8634058105779951190060) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 134702523547656) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973810352) (lf 5534653800828964536328) (lf 15973810352) (lf 15973810352)) (node (lf 900819990092513334) (lf 882795692287361060) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 145140366778372) (lf 864776896133988380) (lf 118759604551760) (lf 145140366778372)) (node (lf 516145) (lf 8486403093894271664182) (lf 516145) (lf 516145)) (node (lf 52232775721031) (lf 1103489670912180246) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 891787498379329544) (lf 3449251) (lf 3449251))) (node (node (lf 10182981059645083369476) (lf 119858981978166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565801250972) (lf 8043681241621995257920) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101264032) (lf 137999715794980) (lf 15101264032) (lf 15101264032)) (node (lf 3440961) (lf 693635711844433940) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236557) (lf 94563771777068) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495621) (lf 8634103163766457532500) (lf 13490495621) (lf 13490495621)) (node (lf 57731273498697) (lf 16845832272) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424633) (lf 7305658335394219212826) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 1026920777309929524) (lf 15235080355) (lf 15235080355)) (node (lf 181425458995266) (lf 1103509461182251016) (lf 181425458995266) (lf 181425458995266)) (node (lf 2023603) (lf 7231790284410349322248) (lf 2023603) (lf 2023603)) (node (lf 1117009265149542484) (lf 101166210482214) (lf 1117009265149542484) (lf 1117009265149542484))))) (node (node (node (node (lf 1161964990027153412) (lf 125354795368476) (lf 999900283755282474) (lf 1161964990027153412)) (node (lf 127005875298467) (lf 109956934729780) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 6493974564656153624584) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 1026906483659030556) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 12282388643) (lf 9150620988537844842550) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1130500273828397082) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 10134659209) (lf 15033958464) (lf 10134659209) (lf 10134659209)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930430971973) (lf 1103503965637296166) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342673) (lf 1044936278552674324) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 1035922479140782124) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 8634103167064992415834) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 134703328395332) (lf 61030076604459) (lf 61030076604459)) (node (lf 10470088732) (lf 7305703374689027883040) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 7158066364012550996100) (lf 819740897712701468) (lf 882802289357127728) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1026940568519524404) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 747672310303211528) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715085) (lf 100067101294636) (lf 1044957166320730192) (lf 10805715085)) (node (lf 105015777091735) (lf 1117002666804314170) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 1130496975696117792) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227941) (lf 828750301761896460) (lf 3227941) (lf 3227941))) (node (node (lf 14563942537) (lf 125358553464916) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 1099005867796758692) (lf 1103500667370799146) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162463) (lf 747680006884605974) (lf 3162463) (lf 3162463))) (node (node (lf 10805829789) (lf 9150485875051465343020) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 1103466580228128776) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 134705073340496) (lf 7449960551) (lf 7449960551)) (node (lf 15436144742) (lf 7453232293481722200100) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 10000375941) (lf 8412535038512355262492) (lf 999906881764573252) (lf 10000375941)) (node (lf 103915460059277) (lf 1116992771199549494) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400518164) (lf 1103512760522489876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 210014640652382) (lf 1044936277747367944) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013723795) (lf 14227767348) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 1117012562409111610) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195679) (lf 1103475378200330276) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1044936278015803404) (lf 3408183) (lf 3408183))) (node (node (lf 1270064576834265106) (lf 15705309290) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 46734143692867) (lf 981901273039814740) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 1130522265537675312) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 909809593470238742) (lf 3457387) (lf 3457387))) (node (node (lf 8265006124671624773776) (lf 1053965469650599980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906181) (lf 1103489669972656136) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899)) (node (lf 136348770959418) (lf 8560262117887677497380) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 13490004101) (lf 8486367050803601473564) (lf 999917876880851032) (lf 13490004101)) (node (lf 909355) (lf 1008922876978036790) (lf 909355) (lf 909355)) (node (lf 47834326425623) (lf 137998776270870) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 972852292208951304) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 128655075131446) (lf 10537312389) (lf 10537312389)) (node (lf 4362592315) (lf 8633977051981774651456) (lf 4362592315) (lf 4362592315)) (node (lf 6778806339) (lf 1103512761596231716) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 7305631310497920057364) (lf 3195205) (lf 3195205))) (node (node (lf 51129505521685) (lf 1035922479140732972) (lf 51129505521685) (lf 51129505521685)) (node (lf 14295801989) (lf 123159932780630) (lf 14295801989) (lf 14295801989)) (node (lf 1621353597059760200) (lf 134705745166440) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539321) (lf 7453250302382673575962) (lf 3539321) (lf 3539321))) (node (node (lf 1351717) (lf 116553870164020) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 1103463281961631756) (lf 15772278987) (lf 15772278987)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795)) (node (lf 136348502523990) (lf 1071957877524906022) (lf 136348502523990) (lf 136348502523990))))) (node (node (node (node (lf 1335429) (lf 774704901304713244) (lf 7969849217236121141290) (lf 1335429)) (node (lf 126456052375686) (lf 116554004594740) (lf 126456052375686) (lf 126456052375686)) (node (lf 22549241928) (lf 1103503963892465676) (lf 22549241928) (lf 22549241928)) (node (lf 7986798679) (lf 720650712538939400) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 1008926173768138780) (lf 999906875724660804) (lf 6346382602072256233604)) (node (lf 1387172460461703188) (lf 981890277923356730) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 1130507970409906202) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 12416458903) (lf 136352327729216) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389105) (lf 1035951072483262528) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 1130500274902138922) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473749) (lf 7969885233938512265236) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 7822284272944942678060) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1053967672163516516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164155175485482) (lf 1103509465208782916) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1035913685262712860) (lf 101165807829024) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 2483101701) (lf 954848888547082268) (lf 1044931877553176624) (lf 2483101701)) (node (lf 59926403964965) (lf 126458870415412) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 1130500273425743892) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 7453250292487068925960) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 116559775957036) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 1026937269984591930) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868874) (lf 1103486373048336416) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 7969714092754625363980) (lf 3309863) (lf 3309863))) (node (node (lf 972865490509791368) (lf 14630469718) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5570617411) (lf 1117002666804428872) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1130531061228175402) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 891813891356016662) (lf 3375461) (lf 3375461))) (node (node (lf 15100813471) (lf 8486457131592242069548) (lf 15100813471) (lf 15100813471)) (node (lf 48933166948361) (lf 1103472077786349576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 134706147213392) (lf 16040943823) (lf 16040943823)) (node (lf 16644137080) (lf 7969786163542802956324) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 13221666949) (lf 900805692213379100) (lf 108863999836230) (lf 13221666949)) (node (lf 103915460010125) (lf 8043645207327418089526) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 1130494776001740822) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720439936224313406) (lf 7969849198544423469064) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1220629) (lf 15301640244) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 136354475212858) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 134702523777060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 972854491232206860) (lf 3391803) (lf 3391803))) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953940565910847266820) (lf 1053958868151484500) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9076870068535266394310) (lf 134702926594110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391859) (lf 8781623039076013375510) (lf 3391859) (lf 3391859))) (node (node (lf 2886000675) (lf 9150638997438796218412) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874296258756) (lf 1103492968507588616) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13651122103079349665842) (lf 8559919828922833928200) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1116998270033264704) (lf 7969759143044550311974) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 1269899) (lf 8043681221830785957916) (lf 1071978769453793374) (lf 1269899)) (node (lf 1450033) (lf 123157516828726) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1103509462121775126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 8560262102494514708488) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 14227767354) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341815) (lf 1008922877649125440) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 7305649324896429572116) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638235) (lf 7379517379178834346028) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630279) (lf 126458870415446) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1130511271360757822) (lf 16712016103) (lf 16712016103)) (node (lf 3391869) (lf 999900282681540634) (lf 3391869) (lf 3391869))) (node (node (lf 10773348923200854310916) (lf 125351036928052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1130488178260787212) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007157) (lf 6124994647185017716744) (lf 2007157) (lf 2007157)) (node (lf 136354475368568) (lf 7969885243834116915238) (lf 136354475368568) (lf 136354475368568))))) (node (node (node (node (lf 1335431) (lf 7379472334386467536924) (lf 1044928579018293290) (lf 1335431)) (node (lf 58827831877675) (lf 1035944469373550644) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 738665111048454152) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 9150566931048665137180) (lf 999907975236288582) (lf 1695889)) (node (lf 30239992635415) (lf 1053947873035026490) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 137999044706330) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440925) (lf 675616915288408076) (lf 3440925) (lf 3440925))) (node (node (lf 14564139159) (lf 15034024008) (lf 14564139159) (lf 14564139159)) (node (lf 106115557171361) (lf 9150611986836148224064) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304034852) (lf 1103489672254357546) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424599) (lf 972858889278717972) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 8412580083304722071596) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 9150639028225121796196) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498763946) (lf 1103500669249847366) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 12886040640) (lf 8191210140623480274976) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 4630618117) (lf 1035913683047710748) (lf 104465953325118) (lf 4630618117)) (node (lf 59926403915789) (lf 900819985864540214) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 7969786148149640167432) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 119852807929914) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1130514567882424352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 747674509326467084) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320413320) (lf 15704342614) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235326147) (lf 9150566955237920948296) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 1130507971886301232) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506533) (lf 1044936278686892054) (lf 3506533) (lf 3506533))) (node (node (lf 15100813469) (lf 1116987273641639980) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 1103475376321282056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927409) (lf 1103509466953613406) (lf 16040927409) (lf 16040927409)) (node (lf 1116987274916986924) (lf 972878685588357156) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1368199) (lf 1035913683047759900) (lf 1071965575314260038) (lf 1368199)) (node (lf 846771849111306380) (lf 8633941017687197483062) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 134702523662358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 7969876220142187741192) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509573) (lf 12214288438) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414162721943142426) (lf 1117019159478976570) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101313240) (lf 1103489671851704356) (lf 15101313240) (lf 15101313240)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875))) (node (node (lf 981870491076804746) (lf 819749693805723692) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369543875) (lf 1026943874570682452) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266164902) (lf 138001998348358) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539315) (lf 7305631313796454940698) (lf 3539315) (lf 3539315))) (node (node (lf 12013838499) (lf 954863182198259764) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258696) (lf 1103500665089097736) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007219) (lf 5903624711100845686792) (lf 2007219) (lf 2007219)) (node (lf 123158725189704) (lf 855785095410728998) (lf 123158725189704) (lf 123158725189704)))) (node (node (node (lf 1206988891270258692) (lf 8633977032190565351452) (lf 7969885257028256448574) (lf 1206988891270258692)) (node (lf 12953460909) (lf 8412697182392592056374) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1103469879971020826) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 5682263784414951669772) (lf 3244301) (lf 3244301))) (node (node (lf 1252047979033059346) (lf 15301640250) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105565935550622) (lf 9150539929242110165056) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772475619) (lf 1130511269750145062) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 8412535047308448284716) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229558448218178) (lf 1053967664244621398) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15638241481) (lf 134702925742142) (lf 15638241481) (lf 15638241481)) (node (lf 3506557) (lf 8191210137324945391642) (lf 3506557) (lf 3506557))) (node (node (lf 125355869642914) (lf 105558888153140) (lf 125355869642914) (lf 125355869642914)) (node (lf 13557596300) (lf 1103473177566429196) (lf 13557596300) (lf 13557596300)) (node (lf 958517) (lf 7305586267904576503816) (lf 958517) (lf 958517)) (node (lf 100066027552796) (lf 972868784883367974) (lf 100066027552796) (lf 100066027552796)))))) (node (node (node (node (node (lf 548869) (lf 10469687324) (lf 909828291207708714) (lf 548869)) (node (lf 3691307043) (lf 1053947873035026484) (lf 3691307043) (lf 3691307043)) (node (lf 14966972619) (lf 1103486371706159116) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 828747002958528520) (lf 991351) (lf 991351))) (node (node (lf 95118293082253) (lf 9150539909450900865052) (lf 8191327250706466537534) (lf 95118293082253)) (node (lf 3691421747) (lf 1117015865104990262) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486494280) (lf 1130494776270176282) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3277077) (lf 6493920523659648335884) (lf 3277077) (lf 3277077))) (node (node (lf 12282224791) (lf 116561118134336) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 134701315129382) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 891813891221798932) (lf 3211601) (lf 3211601))) (node (node (lf 846764701413228684) (lf 954857684640153644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007083520195) (lf 1035951074228093018) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030211084363) (lf 1130531062570352702) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441023) (lf 7453232291282698944544) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 8412490002516081475612) (lf 972878686393663536) (lf 1335443)) (node (lf 1053936882281627786) (lf 126450683002932) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839151123) (lf 1103472078591655956) (lf 5839151123) (lf 5839151123)) (node (lf 13872496543863466164312) (lf 7231871349203642138632) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695903) (lf 8634103132980131954716) (lf 8560289158177139441734) (lf 1695903)) (node (lf 105015777091763) (lf 123158724673594) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 693631313797922828) (lf 3326241) (lf 3326241))) (node (node (lf 14563844233) (lf 14227783764) (lf 14563844233) (lf 14563844233)) (node (lf 869299194305052832) (lf 1008922878185996360) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099005867797004452) (lf 1130514568553513002) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391835) (lf 738672807629848598) (lf 3391835) (lf 3391835))) (node (node (lf 19327623196) (lf 8043681230626878980140) (lf 19327623196) (lf 19327623196)) (node (lf 57730333745223) (lf 1130484879457419272) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 1130525565817438282) (lf 7315693613) (lf 7315693613)) (node (lf 1835143) (lf 972865486348484640) (lf 1835143) (lf 1835143)))) (node (node (node (lf 10000343173) (lf 819740899860201500) (lf 891820490707484740) (lf 10000343173)) (node (lf 103915728511147) (lf 1026920777309962294) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 1103503964429336596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 101164197216264) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 475188) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 123159932780602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 1130534359092019232) (lf 6376087639) (lf 6376087639)) (node (lf 3506485) (lf 855785093665898508) (lf 3506485) (lf 3506485))) (node (node (lf 1270046982634954770) (lf 136354072559706) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 134701986218032) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309929) (lf 882787995705966614) (lf 3309929) (lf 3309929))) (node (node (lf 15100813457) (lf 9150566939844758159404) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906183) (lf 138001058430984) (lf 128107668906183) (lf 128107668906183)) (node (lf 1900720) (lf 5682227753418909384712) (lf 1900720) (lf 1900720)) (node (lf 119856096297018) (lf 891802891542118436) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 145140366778372) (lf 8043645193033766928412) (lf 122058139484240) (lf 145140366778372)) (node (lf 909361) (lf 9150485880549023481910) (lf 909361) (lf 909361)) (node (lf 52232775720983) (lf 1103490770423824406) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7969885227341442498568) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 15033876534) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 1008916280579260480) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 6125039689778361270292) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 981879282806980652) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 9150611997831264501844) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 134704671424600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 1035927976698888244) (lf 12013887651) (lf 12013887651)) (node (lf 181426532737090) (lf 1130531058946473992) (lf 181426532737090) (lf 181426532737090)) (node (lf 2056419) (lf 7305577260705321746440) (lf 2056419) (lf 2056419)) (node (lf 119855827861590) (lf 972878685722574886) (lf 119855827861590) (lf 119855827861590))))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1044936280029069354) (lf 1106053)) (node (lf 100066766635142) (lf 981894675969933364) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040845519) (lf 1130514566540247052) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 828750301493461000) (lf 974951) (lf 974951))) (node (node (lf 10537246853) (lf 1035913683047989276) (lf 8191246189211708604484) (lf 10537246853)) (node (lf 12282388627) (lf 900825483422728250) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 134702523695130) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 12416376981) (lf 125357211287616) (lf 12416376981) (lf 12416376981)) (node (lf 175926222913568) (lf 8634058116775067467840) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971941) (lf 1130525563401519142) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375445) (lf 7305793440084505690132) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 1053936877918699564) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 9150612001129799385178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535475786) (lf 138001863278660) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 85770967367708) (lf 792721500716531744) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1089541) (lf 85765799706652) (lf 891809488611885104) (lf 1089541)) (node (lf 26941055131661) (lf 1035947767908483124) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1103475377126588436) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 7969741112153366380552) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 11543199788) (lf 8560289168072744091736) (lf 11879456909)) (node (lf 135802505339063) (lf 116554004594746) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 1130500274231050272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 7010483400919983849484) (lf 3309861) (lf 3309861))) (node (node (lf 14564139169) (lf 126458065109076) (lf 14564139169) (lf 14564139169)) (node (lf 4765294659) (lf 123158724788296) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130522265135022122) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 7453250300183650320406) (lf 3277151) (lf 3277151))) (node (node (lf 106113677910173) (lf 8043735273822407524396) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874309) (lf 1130488177992351752) (lf 57729796874309) (lf 57729796874309)) (node (lf 909419) (lf 138003608223824) (lf 909419) (lf 909419)) (node (lf 15436177510) (lf 7453250307880231714852) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 11074117765) (lf 8486322014807327686684) (lf 1044942878038360132) (lf 11074117765)) (node (lf 103915728511141) (lf 7379562420672666271798) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 1130488178931875862) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640652350) (lf 1071957875511640072) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161207443) (lf 704564) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 125359358771258) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373646) (lf 1130496975964553252) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424567) (lf 1071957875780075532) (lf 3424567) (lf 3424567))) (node (node (lf 87421711769747) (lf 16644833400) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 123159530094676) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 1103503966308384816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3285391) (lf 972859988790345750) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 1117015864433901612) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1130511267736879112) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 828739306377019400) (lf 811091) (lf 811091)) (node (lf 900825487650652224) (lf 8781623046772594769956) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 13490069641) (lf 8633941003393546321948) (lf 1044953873154637912) (lf 13490069641)) (node (lf 516135) (lf 8412670160794827784246) (lf 516135) (lf 516135)) (node (lf 52232641372183) (lf 1103500666028621846) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 999873890375827464) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 9150485886046581620800) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 1130534359360454692) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 720657309608706068) (lf 3227973) (lf 3227973))) (node (node (lf 10477894764999764770828) (lf 1053936877918650412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543813) (lf 1026940568519524438) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 138004280049768) (lf 15638257893) (lf 15638257893)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 5771837492) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 1130484879725854732) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 8559955857719852957704) (lf 1859763) (lf 1859763)) (node (lf 136348770959446) (lf 7453340380972290916390) (lf 136348770959446) (lf 136348770959446))))) (node (node (node (node (lf 1597573) (lf 6715389547731715719196) (lf 7969903260431649685546) (lf 1597573)) (node (lf 1035927981061849222) (lf 981901273039798324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2752593) (lf 1130525561656688652) (lf 2752593) (lf 2752593)) (node (lf 7986798647) (lf 7969714090555602108424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 8412697168098940895260) (lf 1044942872669454404) (lf 1187979)) (node (lf 11363716796102272647188) (lf 123158187737146) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 1103489671180615706) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 14563942551) (lf 116561655005256) (lf 14563942551) (lf 14563942551)) (node (lf 106115691389089) (lf 1053965470992777280) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280612) (lf 134702523826218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 8191246162823429537812) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 864785692227010604) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1117018066946818148) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 1103492972668338246) (lf 131407411962027) (lf 131407411962027)) (node (lf 1116978478823964700) (lf 972878685319921696) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630585349) (lf 85767678754844) (lf 8560262124484747264048) (lf 4630585349)) (node (lf 59926403964941) (lf 136354475212852) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 134702523645972) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521802424) (lf 828759097586614280) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 792721505079361672) (lf 11543429164) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642742935) (lf 1035944469373550650) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 1130507970812559392) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391789) (lf 7969732107153134878732) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320429716) (lf 1835094) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13356277955) (lf 1008926176720928840) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1103512761998884906) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 101165136740374) (lf 3391845) (lf 3391845))) (node (node (lf 123708011454623) (lf 8634031084182186917932) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 1103503968992739416) (lf 16040911055) (lf 16040911055)) (node (lf 94567328596012) (lf 855785095276511268) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 13221798021) (lf 981870486714007580) (lf 972886383511928902) (lf 13221798021)) (node (lf 846773498580123812) (lf 1008911881861595190) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1098997070630109380) (lf 1103475377260806166) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162371) (lf 8560145008904202862600) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 15435874356) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629418) (lf 1053967664244621370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269275294) (lf 138001058660388) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 1044912086343876620) (lf 3440955) (lf 3440955))) (node (node (lf 711654513434574986) (lf 128658296356966) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13490495683) (lf 1117009263874195540) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394278) (lf 138001461477438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424627) (lf 6125039693076896153626) (lf 3424627) (lf 3424627))) (node (node (lf 3422871587) (lf 100059450884148) (lf 3422871587) (lf 3422871587)) (node (lf 972888033719779464) (lf 1130514566271811592) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 8781280757807751200776) (lf 2023669) (lf 2023669)) (node (lf 954873081225707592) (lf 828759099599880230) (lf 954873081225707592) (lf 954873081225707592)))) (node (node (node (lf 1400971) (lf 1008916278163341340) (lf 1071984267011932264) (lf 1400971)) (node (lf 4362477613) (lf 1026920777310191670) (lf 4362477613) (lf 4362477613)) (node (lf 103367511405016791359471638) (lf 1130531059885998102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 8781623031379431981064) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 704570) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 8412670166292385923136) (lf 516155) (lf 516155)) (node (lf 15772459235) (lf 134702523793446) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 738671708118220820) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 128657893703766) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638257865) (lf 1103490773108179006) (lf 15638257865) (lf 15638257865)) (node (lf 3416479) (lf 1044936278955327514) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 136347495383092) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 1103469879031496716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991349) (lf 6493929528659879837704) (lf 991349) (lf 991349)) (node (lf 1117019160485757030) (lf 7969903258232626429990) (lf 1117019160485757030) (lf 1117019160485757030))))) (node (node (node (node (lf 1597575) (lf 7822194192156302082076) (lf 8560262121186212380714) (lf 1597575)) (node (lf 7181131819) (lf 1117009263874179124) (lf 7181131819) (lf 7181131819)) (node (lf 5839167571) (lf 1103464382010146836) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7969732104954111623176) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 1026943870812586012) (lf 1044943972181082182) (lf 1302667)) (node (lf 34638307581975) (lf 1116998268757737530) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1103500666297057306) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 6125012663782550487052) (lf 3178785) (lf 3178785))) (node (node (lf 10805747849) (lf 125357748158536) (lf 10805747849) (lf 10805747849)) (node (lf 106115557105825) (lf 8634112159970596012096) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 1130511270018580522) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490135) (lf 999880487445594132) (lf 3490135) (lf 3490135))) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1103458883646619656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498567338) (lf 1103503967784779846) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 13422878792) (lf 7305793446681575456800) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 2483200005) (lf 1116978477548339228) (lf 972881985465417790) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 954863182198292534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 1103489670777962516) (lf 51133264076869) (lf 51133264076869)) (node (lf 958557) (lf 855785093397463048) (lf 958557) (lf 958557))) (node (node (lf 5570207763) (lf 126455380754476) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 15033090106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 134700912476192) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 7453250294686092181516) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 16643981398) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1026943873765376072) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 1103490772168654896) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539301) (lf 1071957876451164182) (lf 3539301) (lf 3539301))) (node (node (lf 106113677893777) (lf 1008926174841880620) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745161) (lf 1130496974085505032) (lf 57730333745161) (lf 57730333745161)) (node (lf 1949928) (lf 1130531064717836382) (lf 1949928) (lf 1949928)) (node (lf 9060401204) (lf 1044936279626416164) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 1630343) (lf 1053928081825677340) (lf 111063023091786) (lf 1630343)) (node (lf 846773498580074636) (lf 7822320307239519846454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098997070629994644) (lf 138001058545686) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1117021358502264890) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062240) (lf 1103490771363348516) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 94561892728876) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1035951073825439828) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 134703731900490) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 720660608143589402) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 100061329932340) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874296242312) (lf 1130522262853320712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439)) (node (lf 1117002667811340360) (lf 882806693175001126) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 147336437276676) (lf 9150485866255372320796) (lf 8191246185913173721150) (lf 147336437276676)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1130491477735243802) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 5903624713299868942348) (lf 3260685) (lf 3260685))) (node (node (lf 152837888065559) (lf 15435874362) (lf 152837888065559) (lf 152837888065559)) (node (lf 12886466742) (lf 981890277923536960) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 1103490771497566246) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 747678907372978196) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638221) (lf 8633895976193365557292) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504451858498) (lf 1117018059967332438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835899593) (lf 138001460625470) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539325) (lf 972862187813601306) (lf 3539325) (lf 3539325))) (node (node (lf 1026915284114751620) (lf 981890277923356724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1654924) (lf 1130494775330652172) (lf 1654924) (lf 1654924)) (node (lf 2040053) (lf 675614716265152520) (lf 2040053) (lf 2040053)) (node (lf 10469457948) (lf 1044926379995037734) (lf 10469457948) (lf 10469457948)))))) (node (node (node (node (node (lf 548883) (lf 119857237147676) (lf 101166478917674) (lf 548883)) (node (lf 6912663591) (lf 1116998268757737524) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7305604282303086018568) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537279629) (lf 981870486714236956) (lf 8560262132181328658494) (lf 10537279629)) (node (lf 3959857203) (lf 8486529194683838267446) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 1103475377529241626) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326229) (lf 828743704692031500) (lf 3326229) (lf 3326229))) (node (node (lf 819742003734659206) (lf 12885606464) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 1008926176184057920) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264549) (lf 137999850012710) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244369) (lf 101165002522644) (lf 3244369) (lf 3244369))) (node (node (lf 846763051944411276) (lf 981879282807029804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486189767) (lf 1053965472737607770) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930565173323) (lf 1130534361105285182) (lf 59930565173323) (lf 59930565173323)) (node (lf 3473791) (lf 747685504442744864) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 8633850931400998748188) (lf 1044936280431722544) (lf 1597587)) (node (lf 128654337392778) (lf 136347495612468) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698586323) (lf 1130493676355878932) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 7305658325498614562824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 927828394321723526) (lf 9150611967044938924060) (lf 1044953867785797712) (lf 927828394321723526)) (node (lf 101717107957927) (lf 1026930672914726970) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 1130494776672829472) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178789) (lf 7969687071156861091852) (lf 3178789) (lf 3178789))) (node (node (lf 14564139157) (lf 119860995244116) (lf 14564139157) (lf 14564139157)) (node (lf 869299194036617376) (lf 8412670170690432434248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003056068993060733092) (lf 134701583564842) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440987) (lf 828753600967917590) (lf 3440987) (lf 3440987))) (node (node (lf 158333969637404) (lf 1008916279237083180) (lf 158333969637404) (lf 158333969637404)) (node (lf 48933166964745) (lf 1103464381204840456) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130534361910591562) (lf 1957999) (lf 1957999)) (node (lf 15301927012) (lf 1044923081460154400) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 11074084997) (lf 8043600157037493141532) (lf 107764488208452) (lf 11074084997)) (node (lf 97318390292621) (lf 1035927976698921014) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974708232082422267924) (lf 1103509461987557396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16779215036) (lf 972878683709308936) (lf 16779215036) (lf 16779215036))) (node (node (lf 14161191059) (lf 12885426228) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1026940568519524410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 192420910940246) (lf 1103473179177041956) (lf 192420910940246) (lf 192420910940246)) (node (lf 3522869) (lf 891813890684928012) (lf 3522869) (lf 3522869))) (node (node (lf 1270064574820999186) (lf 15302656100) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8338874188302428700867) (lf 9150620998433449492552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 138000521101360) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 8191246163922941165590) (lf 3391851) (lf 3391851))) (node (node (lf 15101075617) (lf 1026943871886327852) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125705) (lf 1103486371437723656) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 5903588682303826657288) (lf 974947) (lf 974947)) (node (lf 15033524282) (lf 7969885242734605287460) (lf 15033524282) (lf 15033524282)))) (node (node (node (lf 17717329929) (lf 1008911880116764700) (lf 127555697705040) (lf 17717329929)) (node (lf 352295) (lf 954863182332723254) (lf 352295) (lf 352295)) (node (lf 48934106488855) (lf 1130514567211335702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 8191246156226359771144) (lf 3547567) (lf 3547567))) (node (node (lf 14295408787) (lf 125356540198966) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 8412616123096857378880) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1103503965503078436) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069845) (lf 123156845461548) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111478853765) (lf 8634112170965712289876) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 134705074077790) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473785) (lf 747682205907861530) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 105557411708980) (lf 15235113123) (lf 15235113123)) (node (lf 1486246157188948034) (lf 1103512759717183496) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2056403) (lf 666607517010395144) (lf 2056403) (lf 2056403)) (node (lf 15033491542) (lf 999900283486847014) (lf 15033491542) (lf 15033491542))))) (node (node (node (node (lf 1138821) (lf 128653330300956) (lf 1071957877793341482) (lf 1138821)) (node (lf 126455045701766) (lf 123158724673588) (lf 126455045701766) (lf 126455045701766)) (node (lf 1071978770998051014) (lf 134699570298892) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974935) (lf 7231844327605877866504) (lf 974935) (lf 974935))) (node (node (lf 11610988677) (lf 1053928081825906716) (lf 8560181070686570725444) (lf 11610988677)) (node (lf 29140480991253) (lf 954868679756480570) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 138001058578458) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 14563860629) (lf 126456722931776) (lf 14563860629) (lf 14563860629)) (node (lf 106115691421881) (lf 9150566950839874437184) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 1103512761730449446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 882786896194338836) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 1116987273641410604) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 9150639022727563657306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475754) (lf 1103500669115629636) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 85771235803164) (lf 855785095008075808) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 872488965) (lf 864776894657495068) (lf 7969885249331675054128) (lf 872488965)) (node (lf 59926672416811) (lf 1117012562409111604) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 6494019600652427411464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715081) (lf 105564659515436) (lf 8781695132953935151192) (lf 10805715081)) (node (lf 101717107859607) (lf 981901273039798330) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 134702523744288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 7305631306099873546252) (lf 3162407) (lf 3162407))) (node (node (lf 14564139145) (lf 128657088397396) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 1026930672914841672) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1130525563669954602) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 765694405394120726) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 1008922876306948140) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 1103469878763061256) (lf 44535120437257) (lf 44535120437257)) (node (lf 909415) (lf 134705744511056) (lf 909415) (lf 909415)) (node (lf 15704612970) (lf 7969759141945038684196) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 13221601413) (lf 8633895967397272535068) (lf 1071964475802632260) (lf 13221601413)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1103472078725873686) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640521278) (lf 7305766411889671651336) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161240211) (lf 14630469684) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 126458870415418) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 1103478676735262756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 882782498147827724) (lf 3522871) (lf 3522871))) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953868501719538221060) (lf 1026937269984608340) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 1130525564072607792) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 1044917583902015510) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 1103490769484300296) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 630578719991365640) (lf 811059) (lf 811059)) (node (lf 1026926277485690944) (lf 828755801064947750) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 900799099506311300) (lf 7822320292945868685340) (lf 1071975470918910040) (lf 900799099506311300)) (node (lf 909351) (lf 8486457137089800208438) (lf 909351) (lf 909351)) (node (lf 65426780905495) (lf 1103503964563554326) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 12885426234) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 954868679890862144) (lf 4362592311) (lf 4362592311)) (node (lf 6913024067) (lf 1103475378334548006) (lf 6913024067) (lf 6913024067)) (node (lf 3260741) (lf 6125057704176870785044) (lf 3260741) (lf 3260741))) (node (node (lf 88521223397525) (lf 1116987273641361452) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 1053962166686400598) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 134706147819630) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 101165405175834) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 119852807700532) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772246211) (lf 1103464381473275916) (lf 15772246211) (lf 15772246211)) (node (lf 1728691) (lf 8781316786604770230280) (lf 1728691) (lf 1728691)) (node (lf 123159933182042) (lf 882796791798988838) (lf 123159933182042) (lf 123159933182042))))) (node (node (node (node (lf 1138823) (lf 774704901707366428) (lf 8191264189316566958122) (lf 1138823)) (node (lf 1400875) (lf 123159530078260) (lf 1400875) (lf 1400875)) (node (lf 22549241928) (lf 1103509461450686476) (lf 22549241928) (lf 22549241928)) (node (lf 7986667575) (lf 8560009900915381501960) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 8486484144393913319452) (lf 8560262135479863541828) (lf 1187975)) (node (lf 1387172460461588500) (lf 1026926274868150330) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 1130512368456482842) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))) (node (node (lf 12416376969) (lf 13422477384) (lf 12416376969) (lf 12416376969)) (node (lf 106115691323553) (lf 1117015865776078912) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678058756990325784612) (lf 138001058709546) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3539285) (lf 8560181044298291658772) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 8043645201829859950636) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1117019166458445926) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 1130514570432561222) (lf 131407411765419) (lf 131407411765419)) (node (lf 1105972) (lf 1044936279357980704) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1409392645) (lf 981870486713958428) (lf 882809992917844030) (lf 1409392645)) (node (lf 26941055082509) (lf 1117018059967332404) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 138001058529300) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121530463204868280) (lf 7231916385199915925512) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1053958868151468090) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331803290) (lf 1103489671583268896) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3440941) (lf 828753600296828940) (lf 3440941) (lf 3440941))) (node (node (lf 972878684649324680) (lf 15301640278) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624713411) (lf 8412697192288196706376) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1130534359763107882) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 972878684648833046) (lf 3424613) (lf 3424613))) (node (node (lf 10805813393) (lf 9150539918246993887276) (lf 10805813393) (lf 10805813393)) (node (lf 57730333810761) (lf 1103473177297993736) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411994831) (lf 1103509466550960216) (lf 131407411994831) (lf 131407411994831)) (node (lf 900814492534374444) (lf 891813892295540772) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1122439) (lf 123155771768860) (lf 999907981276201030) (lf 1122439)) (node (lf 792728653582860428) (lf 8412580088802280210486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109332) (lf 1130496975025029142) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509587) (lf 15704342580) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629402) (lf 1117018059967332410) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177917086) (lf 1103486373316771876) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473723) (lf 8560262104693537964044) (lf 3473723) (lf 3473723))) (node (node (lf 8043492070650799079562) (lf 136354877866086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853827) (lf 1008926177526235220) (lf 117111478853827) (lf 117111478853827)) (node (lf 8781695141208057757862) (lf 134703329247300) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473779) (lf 828750302701420570) (lf 3473779) (lf 3473779))) (node (node (lf 11208532131) (lf 864791188308672564) (lf 11208532131) (lf 11208532131)) (node (lf 1044945627757707400) (lf 134699301863432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007267) (lf 5534689829625983565832) (lf 2007267) (lf 2007267)) (node (lf 109960223178824) (lf 7453277330577507614758) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 1663115) (lf 8412616103305648078876) (lf 8191237178713918963774) (lf 1663115)) (node (lf 167130062790700) (lf 1116992771199778870) (lf 167130062790700) (lf 167130062790700)) (node (lf 1777753) (lf 1103512760656707606) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 8560289124092278980616) (lf 3178765) (lf 3178765))) (node (node (lf 152835740327954) (lf 14630469690) (lf 152835740327954) (lf 152835740327954)) (node (lf 516151) (lf 8486457142587358347328) (lf 516151) (lf 516151)) (node (lf 15369789635) (lf 138001058676774) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975))) (node (node (lf 103914386186389) (lf 819749695953223724) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 136354475212886) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 1130512370872401982) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441021) (lf 1071957876719599642) (lf 3441021) (lf 3441021))) (node (node (lf 125905692565637) (lf 900825483422728244) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713357) (lf 1130491476795719692) (lf 13624713357) (lf 13624713357)) (node (lf 958565) (lf 828744803935240200) (lf 958565) (lf 958565)) (node (lf 94568469331996) (lf 8191264187117543702566) (lf 94568469331996) (lf 94568469331996))))) (node (node (node (node (lf 1204363) (lf 774704903586414620) (lf 855785096081817648) (lf 1204363)) (node (lf 129204227498147) (lf 119852807929908) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 1103466581033435156) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 6494001586253917896712) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695883) (lf 1035951070067343388) (lf 8191327255104513048646) (lf 1695883)) (node (lf 65424633159703) (lf 954873077803057210) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189259) (lf 1130525562596212762) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211553) (lf 828747003226963980) (lf 3211553) (lf 3211553))) (node (node (lf 12416458901) (lf 126457259802696) (lf 12416458901) (lf 12416458901)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 1103490771766001706) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178841) (lf 1044916484390387732) (lf 3178841) (lf 3178841))) (node (node (lf 8191210140627843104918) (lf 8633941012189639344172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852103) (lf 1130480481410842632) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126029114627145898) (lf 1130525565549002822) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 14228185172) (lf 882793493264105504) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 4630683653) (lf 819740897981153308) (lf 999903583229689918) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 100061329965110) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 882806691161735176) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 128654404042796) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 125351037157434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1103500666699710496) (lf 6241869853) (lf 6241869853)) (node (lf 3391797) (lf 7969759128750899150860) (lf 3391797) (lf 3391797))) (node (node (lf 50029725442067) (lf 15034171482) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 1035951073020133448) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 1130512369932877872) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359079) (lf 7305766419586253045782) (lf 3359079) (lf 3359079))) (node (node (lf 123705863938193) (lf 8412697176895033917484) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 1103478674856214536) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973810352) (lf 1130534363252768862) (lf 15973810352) (lf 15973810352)) (node (lf 126452897726516) (lf 7969849213937586257956) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1122313) (lf 7379562406379015110684) (lf 999910180299456586) (lf 1122313)) (node (lf 401451) (lf 900819986804178998) (lf 401451) (lf 401451)) (node (lf 48934106587207) (lf 1103486372377247766) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 8560172030501967134728) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122309) (lf 109963377180726) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559197) (lf 7822320312737077985344) (lf 12953559197) (lf 12953559197)) (node (lf 15101313184) (lf 1130512369127571492) (lf 15101313184) (lf 15101313184)) (node (lf 3375425) (lf 7010456383720266088468) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 864785690750517292) (lf 1286173) (lf 1286173)) (node (lf 14295834821) (lf 1117015867118256212) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 138002266783818) (lf 1908841) (lf 1908841)) (node (lf 3375481) (lf 7969714100451206758426) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 981884780365135924) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1103503963624030216) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651)) (node (lf 116557292945492) (lf 891813892429758502) (lf 116557292945492) (lf 116557292945492)))) (node (node (node (lf 147337511018500) (lf 954848888681562140) (lf 8560181067388035842110) (lf 147337511018500)) (node (lf 12953460881) (lf 1026943872557416502) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1103472078994309146) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 1252047979033059346) (lf 15704342586) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12886466718) (lf 123158187917376) (lf 12886466718) (lf 12886466718)) (node (lf 15504007331) (lf 1130512369261789222) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7453250299084138692628) (lf 3195211) (lf 3195211))) (node (node (lf 103914386137229) (lf 9150404810258172526636) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387750471) (lf 1117019159478976598) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16712016073) (lf 1103500668712976446) (lf 16712016073) (lf 16712016073)) (node (lf 3359103) (lf 8781623041275036631066) (lf 3359103) (lf 3359103))) (node (node (lf 125355399856260) (lf 123158187737140) (lf 125355399856260) (lf 125355399856260)) (node (lf 13557596300) (lf 1103475376589717516) (lf 13557596300) (lf 13557596300)) (node (lf 2007269) (lf 7969669054559328321544) (lf 2007269) (lf 2007269)) (node (lf 105563585773596) (lf 7453277332776530870314) (lf 105563585773596) (lf 105563585773596)))))))
set_option maxRecDepth 524288 in
private def p37619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc32191e905ca0bac179891111d60b2419151ff98ba45f464751e98c7223fc31d89431276183c262864f0f061dd436991e88e1f1dd438751fb8eea1b4c8fd51fd8bf60a1c14951fb8c7247a447f51f987ea35e28fbc2271a3144ce1898c8e8da30c2489986d0a3eb0a1c148420180e608028f9c195060547c62b090caa2fb064c8be51ed80e618ec8f651ef80e618ec0178031180e30ec8f6c0c302ea056a8f5c28905e60b5a8c3c0ab230d47a616b828711ad1dfe3c0877f228d479e2fa828705ae1b443c0875f0c4d4796644858b193145ae04c80af22d513462688bac97ef2fdc8c2825f1a2d478e13985c4a3c3097c8d8c26119e145ee20684d2a2ef34bc69091b101fd31f60cc82ab0605308e05491be982b030c8c74bf7a32a190c8ef8195033a2fdc0c1812709ba22e25fbc7f7014a026404e8bf718423054611816322ee3302611d177193d30568bb8c149843026404e917a97ef18ec31c8bf30126005402783f507f12fce5fb8c2117da05845f94c2182d2058c6104bf7984631f40b28bf6a3a717ec8e951df86060b2417f51dd84e617028e9c28723a5476e31d86391a4a441469051d98d42475e3ae866ea3ab18ec31c8bd5220a2f428e9c291224a0b5a8e8c7810da1473e0528302a39b17ec14891450c4d472e0188060a39317a42ee818f232a0b0c18151c78ede19e2867c5d30c82433c3a846698cd2193a8e2c5152313174c8c48732a387013404951c183820ca28dfc0710086024a8dec10b030546ee3218043008a061a8dcc75d0ded46de198846d070146d631d84d6a3670094113517d80e645f28d8c0b7017e463c64451af80c2000407b51938eba1a328c3c07102f645ea8b4c76d0d1103fe23680fe9aa3016c154820c9837190c04c80ab22d1195e32186392326195c0388c1b18f2354412a8d7183be089a6a8cc791ae2331618982a905f931e66888657232631e46a8824704ce34da63cc2611a21306e32b91930492093c69b825f1aa11abe3b686ae8caf195c04e91868caf306c8c991ad2342331432b8d37235e461c0508199032a31e46518163017e099c688820d053203dc8c8d1910d11461e8c991ad230e0bfa8d7d1930cae34dc321825b03ae099c6884da78ede1a5a32bcc1b232646b48d08cc5045218ec31c8243044e33b401280290072463c651816300f619dc32b8695235e0bfc052819d03320fd46df8c791b4e02fc2528146a35f464c8c391ad8c8646ae31c91a984b209748d3c07503b2089a8d2c40509ad468e3b686f2a343063c18b82fea327464c6b8516b8c8645aa8cfc63b233b01cc0ac519b8bd2177402c805b058645e28c9d1931aa20c4c8ccc2ff232f02641405195831e0c5417f5193a30a097c69b51918cae1a740d2518f832a45728c6c6890eda19aa8c5c69f0d031dbc34051898f021d428c3c3131ae1461631c918380ea088a876c07721d946063c187478eea1d1a8bec63b22f9080631c822283f707ec0098200a2ff01cc8bec0c902b945ee0258092a2f3028418151778c7622dc26288b4a2eb0264181517380b645c60eb820ca2db015c8b6516f8986137a8b6c64300de04bc095809922d702c48b4c32905fd459e302864d22cb42fc312516380ba0cd41c75161802a00a40fc515f8c9a19a63bf86690ee31dc4320515d8c76456e039815ca2b3102426b50c38c0a430a8abc55f0b79455631c85b922a7029417f46cf8c020d7c22a46678cce1b3a892d1250da145460f081e30be1453e2fe82cf0c6919963328768a29b0b7c8a5c6010c8d45260438400a28f18143275121a2421b428a2c7610d7f1dd435f46638ec6198c3718308a28709cc18451418cae44fe3818412a27b184c1bb8470a27717f41668634a273067417f51378c3617f41658634a23f17f488f513583ba00aa899c6690dbd44c6308864ea25f1b7c364c7810d9144b624c911aa25715fc2de512981da060a360c6c10616198c37151278efe44963c086bca2470a4c878c64121e21b02314c5f50c511d563aa85d28e231d9438847238f021c8a890c7810ebd447e2b98630a23b02cc140511b8bfa15fc31851198382138a88bc4710e1a1c663c087188d371a6c88ac7650d81444e13f80a6a22317942eb90d2a21f0da41fc510d869e002c374876d0ca9442e1f883f88a4717fc29151098c220bbc15051078bf211e420e8442a20b01dc201833d07e9440e8818e6b07423992881d0fd1cde0e9473151018812066c26750ff85ba191a87ec3b7073e39a287dc05d071543e60028001073e119c1bc80f921ef1be42a2c74d0d1d14f629e85450be143d604f80a3005543ce320873721e31d943bb41dd83b607742f850ef80ba100c1c550ed880a0fd2875c05d0c6218641c950e98b7a439e20680a6a1cb031c21850e38322133a395c76d0e5518de2fe8636a1c3015c058806ea1bf015c1e7806ea1bb104486dc6f30eda1c0a268cbd5094a2f82266c4d1014a133286cc64106121dcc3ba86e0a1af0b8432350d58bce1764869c2df0c8d434625386410e46433e3c08770a19b077c11050cb8bea189c28a90c98ec21cd63ba8734a18f179c2ec8646a18b154410a50c38c4e430632690bf8ebe42f63c0877ea17717d43058628a17310a4215802aa16f0a2417382d4842b077c10a50b58842129a859caff08fa2b92858ca7308fa2982312c5f50c49) (ReplayFast.packedGroup 6 0x11b41138cf105a633561778a3e8d670bbc92d469185d2329c0c88d0d01ea472467c85e90bba0b1c33c8c85014a027431d86390d2233c4113822300520fd468184a50d6209ec93846b18c76294c1798a928d2303d41748ca7239249aa174c2e90d621a443598cd50532481467b4cd585d21ac43488679190a48b4600c6890eda1a740d446b38d6206741748691014a18e42e085b90b8a34340d085410aea341c26f8cff08da0e8c59646918d22300413091ae8d231a4414c92050d663354600d25d0cde1d7435081a88d6748dc1338d168d630ba433c86b1180209848fb8c931a7602fc916921b0d12057c0b1876d0d66301c3358063238600cc66c51f784da30026b9c27b06491ac63588c0199f230045fe927319f709a46784c018cf23214174809d0c72058c0d186970d460b4c3a68cf10cfa088c114802f00f51a5e05f869702891ac60d086790c860a74358818518020c949228c8184ce3462358c29d190203d43598cfa85d303d418282e905320bf4358829d18021acc6408cfb871600bc0198c0719b2470c1309250871719e464980bf034203d40cf80a50142027431d863900c619ac3b6865500160cac1fa84cd1af2138c19783311ae635dc1df838a9903027431c81cd03a647da600c29905fa0a740af81a50d421d7433780670d6735f41ca80a501420e8c1d78d77242a35ca34bc6970ede1a7c0d246b1860a0ba414c82fd05de33e2174c67905d21a44642922d0d121db433586b124ba3322358c099013a0184016802f17fa470c0498cf304924782348c67904c21ac46458691190248dc1338c888d2319e40528639039e1a44137872f19461acc91f46b184c233ec91686890eda19ac3588c0119db00bc03046b1a45a1a3c3a686b10d121db433580a50c72099c030826f000600cc676923f841214b42dc4ced9a6e48dc67651af84ce3342174c2e90c86068433c818519f733ec91686890eda19ac347874d0d62029431c806104c2099c13780030066334410492450a5a16e469b4cfb8cf209841338c8b248a3222346c74d0d460692174c643034219e40c2815f0c7618e464280bf245a1a24346876d0eba19ac34c8145028e0ba4681910507ee33fc6838cfb074630ae01a806285d31294686819d05d233e233cc09d0c7618e40ca818b235e495c33c927719f2329c934926d19e208041138229004a056c0af8c2b060e33cc92c92450e9a2ff433e807a985749a40d1921b0d4648fc3a68c2b0cfa47b403d8bfca4ef49dc91e92570316065c0ca927b1a3248f4052863904e234dc2dc855109be348423682f5157949f6134825f1a7549ee93b9257027a1ebc0c58197032a029431c826904d608746c385b90aa2137c6bb927988da2af293bd23d032e065493ad26f1b0119e68d78197032a19e46868d81247a49be1348d2e999b15442dc4679a35e062c0ca809d0c7618e46668cf9194e49a49368cf10402089c114802502b6057c937876f0cf201ec5fe9273a48a49c61318cf2a4df1a7c17681a2a4db46bc0ca926b84d233e2934c02f00622ff48f68c2aa4cf00d41da8062a4bb00cc0304ccd999a00cc92e86f30eda49963358060a4c309c469b4ccd853206549308ccd04d23362666d23d24c2333292ed25d247a0a640ca80a50142027431d8639041a00a41fa8d7924c709a4692525da47a04f43d7819524ba162c1388d18a4c302848b8525da47a495c0ca80a50c7249742dc923d0a5a46dc2a8925f9aee09a4690525d9b0e09a469b5257a2fa065463091af18a648f41348c56a4a7029431c85430b7146be0ca917d24aa09b492946918ce61a448d75253a4a606540c5809d0c7647bc65a80610cd619bc3b6875d0d121a8492b525b8c760bac52052598d461a3c04e863b24af03dc05b815b02be0692929d253032a45f492ac26d18c1494e0ca809d0c7618e414e91ef00c219b43b7867904c2099c69d8d19040249141138229180e009403d815f02b5494669d829d18b1493e05f82d3053a0514916924da3261a62668c63919a2469c689524b8556481291bc1d9246d1bb63ae86eca49307ec0ff924783b2096237dc6dd0df549160388639048e088a921c04d049249060ec81f8a47f02ec05c8c8522fa314a91ec0751ae148ee907830ca47302b414052378c7201d41218224a46b47640d1523384f609626a8c1d71aa148c603d8063245f475c33d522d817e03da914c0b3245148ae0ca82fea453062c8ae8019004a45f403985e90bba4684163820f244a029a913c09104b5480e2fa9202a44b16d42de415980e6190c31d8281013202b40ac9223a2ba030c0c4522185d60c226b8c6391ae1487e8be85e90bba04c460a82c0a43b1e0c369c7750da5486e0d180f72433464c35052178e161b7433f5215866a0e2a909c0ad049e0a028e1c071015a093c8e15211838e138a907c7630dc54836313920b8c821d843ba8772a4130044021818902b519963328714a40f06ec271520586260bf2901c6050c4d47fe3c187258eea1c928fdc5a70b7d47a62628d808f5f18e48f488ff0f5e244417581a1061647ec37047afa3d247fc3d78c93062a323a3d7d1e90c7618e43d7818b037205628ffd1ff01ea18e447f85e90bba0b9417988eb05920b023b1c7650ec54806649917d18c147fe8f491ff022618e48f487af0c7631340c581590c7206ec4a551e98c72)) (q (ReplayFast.packedGroup 6 0x5c6d682e9181a34bc31c85b90a5a005c6d2813f04d23604181869718e2367c66682671a1931c61988c6787460dea606c639002e04fc03a8d710446089c686801b014e09f433cc2611a9d0ba600b8da5013e0ba46c086791a5e04fc17f801704be353c3e3c3131ad11a5e14c86f90e9a1a3c1338d0d056a48b463346799ae249cc68642e9802e027c935926e802f0ba400b813f0c7618e433c8c0d0b721f1c03b910507ea00a400e8015066e029c20080ab011202b426f85c50ada15d40fe8697154a0e8c1ce8d8c8f8f303400b82e90cf2129409f8d7905fe31c48d08c1b09be1f1a638c25f1a85306e88983132335303600b82e90cf2129420584071b2e35e49348c6708da2af412f84df2342350a33cc4a5027e18ec31c86790b72303403b925907ea346400e82ff22261714689854323c1303609f86391af2349417f80751ae2088c681827b04c2350a33cc13d0c86027c2038d791a4a35c468182611a8649148d08c0d197606140b187fc85d309a4252863b0c720ba433c8077080e00741fa40178282050c60d801718e204fc9388d8106060bfc14c8305243633048ca8d68802f18e463a80770c76101c1fa83370802005400e802924b2441400b84a51836050c09f85b9014e14b404480ad010e17142b6857503fa31f434b926d19c635f46d88d468d2f1a5c66f8d3f1b6308ac5fb4c7da3b634a462b83a324a131d600b84a51836050c0a0813f18ce35e418182ff05320c1490d8cbb232a357a00bc4a50c7618e41698db10036005c00e80a3044e31d260dcc1b24e2360463e8d68a4e749cc1338d2ea4e70f7c13091f71a9d49c61698d2f00ea49ae6b8826d1a19306e02c8db124d61a5c09f82ff18fa129431d863924d201dc20383f5014e0cdc13f8c1b080149ae25280591b6249ac31c84a524d201dc31d840707ea0cdc2008059027e029c2dc80ad010e17142ba926d1afa31f460d526d82820e8c10e887aa4d7016409f863b0c7249a403b840724b20fd468c833718fa100405380ad183549a66bc8c7d1abd496603a8639044e00a431d840707e936c61698679894a04fc31d863905d201dc20383f500520cdc200863904c6029c11380ad1a250ba669280751ae209b4681413f827e0ba40529259027e0ba40528db10cf1485600280628cf30ba491e8679014a04fc68e865704d64854930ccc51a2d496e91e8d168cf30ba409f80a50cf2066468e5259831e3472633cc71094a319a6d8c19d1a3b3474134826b1aee33346c34d1da47a34646908ccd1b6132b66d8925a994709ac32b4679a42a0ba433c819f198a04fc0528ccd1ab51a5e31d86391aee360488284a51af10e2e8ed84a51a5d04fe33c82e9247a0e2c09f8ca304d6322209fc13f033a498209fd271027e49ac1c5867905d248f4934413fa4e249b49359259027e34740ce8cad0d2e318268ed27124d60e2c33c82e9247a067c32b826b1a3a02fc62b413fa4e249ac1c5813f24c2067468e5271831e4982936d26b24b20e2c33c82e9247a49c493692698c7618e40cf92690cad49c6935925907160ba491e81431a3a49b60ce925a9a3b0ba491e8679014a027431d8639033e195c1358c571a5e11b425280f91a4a1a3c1fa874d06560cdc37c8379073a3472935d25907160ba491e819924b549a61358c571a5e11b42d68b6ea4c349641c582e9247a496e68c826b1b0d49661c582e924a748f46d851e58ada07fa6dec7af23ca328a6d8c26924c10e2e05286390b7214b41749253247a02741c58dbd1b620e8c92bc6f7082536f604e80a505d248f431c85b90a5a0e2c1d486f7082e32c61348d288def18ec31c87070eba1bdc1bd832b066209a463ac3f51a4931761348c888717485417486790716324c6628c8e8717029431c85b90a5a0ba4929838b1b0a36c40cc819d074631d492b8dbc8717029431c85b90a5a0ea41c58c5d196232d46be818d18c211b491bd0dd06fd32c690a82e9198a063c6584c5d995a36040c78cc087170ea405286390b7214b462e84c3033a48dc6be838b23f343741bd438b800a00241c54c5da42a0ba462e8d81198a35a262ec3a9014a18e42dc852d23f2066462e9257817e49428fcc0a5013a18ec31c8d7d082e1c1c3ae86f706f60cac19891f898bb068490a82e90cf2067c6628c5ca4ab475c383525188da03e491fd0f706fd333631c8ccca42b48542e052379b02066c630521585d2494c2e24ca7a4fa314e1318d18980f0eec20b46918b763612174cc53031a066434882e90cf2190c653826d04c2099c9008cb51a3234ec9228185242a301a653cc53031a066434886790c8632146538cf904d2098c6788cf3248a06145fe921589be058c4044d119a2209bc1388cf89a2334441368d8698a70ba433c8c4d0d2231c404e80a50c7618e490a8c57044e00a41fa8c67094a314c1368c612392137c49f521585d2099c629469185d2066c629819d24a90ba6348826d05d146be13d9184995b06440ce8cb485d31a441748cac8ea71dd43a985d2995b029404e863b0c7209841338d3b1a32089c922802907ea0ff2174c69105d203d48e491af04c2099c6568cab23ef49141fe51af814a027431d863907ea00a411382671955336617588da8d230ba407a8679014a027431d85e90bba18e46428ca7239206441638cf91a1a1a4435984a51a0644141fa8cff0052) (q (ReplayFast.packedGroup 6 0x45f4359468f86e6338c00b923d00b604fc6c69113016609f40ac8c5c85eb0f8400b863b0d621a3c64d87c722fa31ac23682f515751ac6205809f04d21bca347c407013e1a3c13486b08d1f318491e840d0146027c09f863b18ea45f40ae8025016e083c2968c710df209a43a68d2f18ae1a3c92c4c7598c248f400b8c5c98c3027c09f863b0c7231840ae8025044e33ea630c0170d6709b464243e1802e04fc321863b0d66324c6be8073233e057400c80c3185e005c9008c9323de1ebc203840d081635e46c083e11aed3166039919f02ba00640618c2f98b2029a359c269002e04fc321863b0d6648f46948c8900e6467c0ae80c3185e363462cc0ad01660622617c017191245f462b863b00e604fc0ae80c3185e00c43d78407081a102c3588d2f0de60f861f08c33874611b4606c06306f21fbe8d1866a8d23005c09f863b0c72324c68c80730d211ace09f86b319c601748ed87b984da33c2359c09f04da1aca379c017027e18ec31c8c970d223482359c017027e18ec31c8c850d2233c2358c017027e18ec31c8c991a4a1a468d9815c8cf31acc3584065a20a157200bc06504be019400b8d2900ea35c41308d0680cb005c3488d46802f1a442e080170d2204fc03283030cf21aec15492608cf31a4433c86f304c2303467f46f38816098467f46799a7e102c6064065802e1a440328679247a329a33cc01700ca19e400b826300cb1a4469d8d3f0816333466f40178d22170403283a30d22005c31d86390b4e1bcc17285b90b8a15d42b685730abe2cdc59d85f721851bce34880650fde1aee31c8d368cf3098467c40658d221704203840d00ca48f41d18691002e04fc31d86390cf20c0c14c82b50d76097c3798b6f043a2aea379cd4f08da316235dc3731a5e349462b833122ee11b434986fb06f119e6348927d00ca48f43dc40658d2201942e042779a2231d463c4065881a1a4403286791a1901963488065042e088e8f0826719e5019609f87ef05fe0c14203809f07461a4431c8c61044e088c0e681d904521bcc1308cc900660194337875d0d7609da379c6911a863344198803300ca19ac3b686f30caa0de4005846d08c602ec62c8d4b021e30ca630d1b11a251fbe34887ef18a733e43f8c2611a751fbe3488cde8f731a4437bcc531a251a4637b869119761ee23e3c40d1b591ee637b8691247a32c46be46f78dee1a4463087b9198a1f1c6b447b98dee496c09f82ff2342318400b863b0c72130c26f925f183609ec3f8821b0f711bde63086911a3a318437b8691247a1f1c93a46f78d2248f46568c610d2248f402d8017027e1bdc3f78cb50166029c928c07100ee0ff23f7c4c319011bde3488c610c7216e4296923d00b6005c09f863b0dee02cc05382f50f891bde26183a3002e137c31d84170fde1bda630c691247a3184662925124c2195c1358d16a4c3102c6ad525198c2494432b826b24b71a44662925aa4a331843488cc5081a35a46308691027e0c0c15a840d2342137c91e80170c7618e4928925f043a2e1a92fc63b1589496623680f8a4a3137c31d8c5708da2daa630c691247a3184656524586620f8a630c691247a102c92f8c61248a09a46aa52458d2248f46308d169903068426f8c8098c31034348923d00b6005c2da8213055e49d431d925104d2491463052518c76315c922c46d126546d665a82691955320631d8639158a2e1c10e82f51a311a466408691027e0bfc8d080170c7646d426f87ef183548de2fa90c299031a446408657027e0bfc189826f19ed436e31d863909be357e5c385a91709320609f869105fe0c4c6b18691081604fc17f83131ab61a4409f82ff062633dc3488407013e04fc17f831304ce436c6af8331190231c286dc6390a6616ec13d82231a65320600b90da8d231a446be869104da341a37ac6f50dff1dbc37f469780ea029a348c6910d2e48dc67c8d7700ba04fc8ed8c80a46f1a5c688813f19c601748ed8cfb84da33ea8edc63900ea088c8cac27d014d1a5e34886971aee102c68846978d223444205826d19fd1a461b9869119c63442348c69719f2344400b84071af20cc486d8c710a661a4286dc6f50ede1bfc1f146979a22101c134826d23ee33c200bc0170c7604fc34b84d69b7f018c00283789b3f0ad41814d978c7216e4296923697fb18ec31c83f580ee0fd234bc697002e103463e826b002e10345fe85c098eb09941378cf297fb1a5c5fe923d24c234625fec697002e103463e84051b222ff49228c749b2301e41fe4bfd8d2e005c2068c7d04de2ff26c6c05b014d338e2f285dd0c72338a6c3c3af08211a5e13486969a6f16e42a185c499c716e42dd85588d2f09c434b47c7827e46d234bc0170f8e34dc03a8d710d2d337e131826d19e5303631c85b90a8217123e3c63b027e0e2e20684d6802f0e2c6068d81002e0e2c6df87c704ca353a3e3c13f0f8e0bfa65dccc51ac50e2e00b838b197633061358c7c997709a41c5c639002e04fc6068c7d197648f41c58d1906060bfc2e08299056a0c148d08c57195602fc236921b028216b45604cbb802e303463e813f1a22099413782ff19e60c4c67b4c7d8cae361a63ac26f19e1303600b9253002e1a5e1728d1085d300bc03f40178c7618e400b82e900ee441420383f51b3e0cac19b8d91073a36b431c85b90a5a104c86d8c6685d3) (ReplayFast.packedGroup 6 0x1bae3b786ea8d531dbc35446418efa19023bbc77b0c811dce3b986408eb71de432047598eee19022e9c75b0ba51d5e3ac85d28ea31d5c2e946618ea2174a005c6610015197e32f800a8cbb1974005465b8cb6002a32cc6590015195632a800a98c317ec8fa45258bfe149262ec05b2189083602d820c8b3718e42cd421180b60842107c05b041d084e02d8212844f01d4113422180ea088262cc0752199089603a82248c6317f431844578c02115a25ac63b0969167e31c859e896f18ec25b44b98c7612e2259c63b09650e3602e838c820f0164083409380e2024a295c5ff0a55149e2ff85268a5317fc294445d8c02117222cc60108b11156300845488b7180422d459d8c7216722ccc6390b3101be02b806e8c6717f431946358bfa18d20abc07302ad0556039815482b701cc0ad44bb8c7612ea1c7c05d071d0e4602e839084330f7c10c4c3380ea30ca629c01723a930ee30c911e98030cf48774bf3808e438210ac05b04292fa600b8be897c3005c5f04bdd802e2f725ecc01717b12f5600b8bd497a3005c5e84bcd802e2f325e0c01717812ef600b8bbc9773005c5dc4bb5802e2ed25d8c01717612ea600b8ba8974b005c5d24b9f802e2e7a5d6c01717592f2600b8bc897cb005c5f247c787c2472a3dcd23500c11ae605d816102891ace280802a8d63058491a91ca8d2b1d3c35c466f85ba095232bc29d24590f86337875d0d4206921c9c05d07250e0e0c884d6868f136410ec19109a908660ac85e90bba08648be83e08433056410e82fd235e087410c834702b248141818bc5008606748bc9175234201bc358865721b617942ee855505ea15721a3c3830f5e056410e834684330e0c3d78159043a0c0c0ce92052342190c31d8639030a1a5410c889917e6049426e8b8684330564181819d04311a5600b84d10d291ac60ac8303014a338c1e183f88707056410e9205191e08740ac91a107064814181819d05fa345c26f827b0c76497c10d89bc870705641a3c303033a481410c421d82b217a42ee821d0586066417f91af0d6608741fe80b102b217742f482c32336468432186b102b206640588071014e010c2f485e50bce093c03781e9020600ac1c18355068d1ace5e2821da3ee056418982ff0132028404e924b0bd217942f3821d07fa010c909806f024607a4068802b06aa0fe234ac01717621ebc321863b0c7206145cf816311311a463b68694843b005c5dc8267177905660ac86910d65057605c80f682b3087491e805b0f7201cc31d815903160574012820d041e48a42a18cac82b308743dc81591af2355409e9201002e2f24600805b0162048c61d80b900de0e5491e8d191afa314c3d7820d0b16009463e915d0f8e02940cb8d771b0211b46cb4c538532237607b8689a2821a220acc21d247a016c3dc917d0c8617a42ee8c5306460b040ac9171041a084c12d88dd0026009429691ed015a01bc8ae8135072a02941e380731ac6495c6ad4c578a1e2dc2629c8dd025e138c31d87b922fa237410e812f099a48f41348c571a5a34bc626c4651269237610e923d11b930ce31c8226978b005c5e24c01808a01cc321863b24111fc660080f68f731ee4359923d18ba324a3dccc331aaa30cc3dc87f0986709a435987f1002e48f45de81291a2d1fc635987f10d2130be0eb81fe9837026404d84d68fe31acc3f8923d19591fc63f886b30c7210343e385b90b7614b460d8d791afa35dc55e8d8498371acc91e92630d6618e43f8840d0b7616e429682690f8e48f46948d331a422af61d0833123f1237600b826917791fc635987f11af236042528cb5247a32023f8c6b3247a1fc469282d31b4a18ec26f8ac5098a2af23f8c6b3247a09a48da8d2f094a32023e3c40b19991ee600b812917911ace359821d18a51ed602b804700dd1bde58382eb15891bce2ba806e8d77045c16346b3843a337a358d1bd237d1a3e66c88dc8d0b125427142f5879201ba10ed1f70439088e41f82ef10a1087610e826904ce33e210ec7b91a3108662528d68827f1d343424017802e088c35d82f5002e088c09f8303056a0a6417f8305247a01dc31d91a10432467c0ae86b302be02dc2038ca30d1d086609f82f50de6088a00bc2f5044604fc18182b505520bfc91e8643002e467c10c81b90651086600b813f05ea0c0c02f91a1243d005e17a813f05fe005c3d786b11912097c10e82191916468437b8c1b04f61ed237bcc4d081a102c64f84df24f2325a379c3030552005c64743e1a45647cc18982c284470bd409f863b0bd2177431c82ff06060c1414c83e100e645f48cf815d23920b0c0af8025016e0c4c11382230d1d0f8617a813f05fe005c64282612266322a17ac3e105ea1bcc67c8691a47a1a42379c2f507c21fc235dc5c1080e1aea1f0c3e105ea17021f0c3e105ea1aec17a8cde87c30bd409f863b0c72027c1f0815d004a089c348d27d0ded0f8600b826319150bd617a83e118fa09ac1f086908d67190c31d8c588d63005c6de468f98ae486c65543e185ea494c1f046798a8e16f21f0cd1105eb005c09f86430c760bd46498d7d00e6467c0ae8019018630bc00b9201192647bc203840d081635e46c08d77066230ca17ac2f524a21a3c1f08017027e016c6668d8d2226325c059827d02b10f8617a83e1002e04fc2f485dd19c601748898679058e)))) (q (q (ReplayFast.packedGroup 6 0x115a8d8c5f50e6146be213845aa33f18e4323519b8af6148a8bec0910801450630284f507e212cc8a08598a2f3109c8bbc36908b545c605984db032243a28a0c5a70986192a899c28505de0a8a88fc75b0e821642881c761202943f61b48528a1df030c0aa50eb8daa44548fe476988f61da422250df89ea166286dc1c1064543361f884b2a18b13e401550198b4e16f23b4c7150ed218a2393c727202f1c4422250158c0a18a2808c7610c5140161a485129fff03c422d4ff989f213dc0154ff7884e12ca77dc4bd1df53fd6907830a837f06fc0d780a69fdb122c26d4fd78342137a7e8c0ed08ad3eb623d8f289f57049c0c14f8989ea14927c2c27b0b813dae14382da9ecb123488d4f2d83b20892794d20b0c513bfe27485909df7107c2554ebd80e202ac0534eb9802207e2719c335077e43ea3a8c73f0ea134960d18d2500f538a61fa8337080136f619883a91aed36b623691b721ee03ea6d2c0371b0a365e0ae91690ced36160b4807a9b0317fc0ff4d7d89f616626bcc035073a35de1bd87ef8fde018a6b8c193019205526adc49509c135560588d238092437a681c3070f713326061818b02de0552658c155233a033c2594cab8cd6018a359c03300c5153628186b28a9315242a685f08edb00bc681434186820cfc2f84657863a191a0f8c25102fe308a0bdc17b19921db432b8d5b03e24012275c0b3062e0a0214fc67d00f907c67b58cb11dfe07c475e802f00c219b48e38d7100f907c677f810d1e5a02fc1898d23015a484c0258fad039e00cc92e87790cd619b43388299053e0a6c8b486550d521a8c07c84231aaa057c049822903e207cc14984eb195532c67b58313196235dc9258f2c9aef00c403086710d461de414c8d5585f6063c0d28f88996300c41898d5502c23cb47c48779031e32c26adc76d1ab605ea6b8c163023e3e226adc26d202135560898f8902c2043477f46578eda3dac0bd8cc91c66195c80280b10626048c6aa82811dfe3af40948229006e059463a8f889aab048c77f80b102523e240b081171e5a02fc02b8071025e4054666826f202e34fc80c46578eda38cc0bd9011200a3dac0918eff022e04a47968f890cae05848c84d4fa1e20a526a5c1691a510c6618c86469a8f00bc1d782c49a870ee4635ccd900c51dbe27a85228edb099c0bd476587a204d20bdccc90eda350c679817a858b0b14031417b99923d943b78e2902f63ae43b68c6b1f0a350c3b2802f050208a463a4d4386263f82635ccc90ede05ec75c876d1eca38a43b2818f062e02cc0178281045201ec33d919305f631ac7f0476582c605947c287651df5340e33b807c82f733243b78e291eca340c680817b1f0a350c640803300623eac77d8c932385350e056815f02c23bec025809304a2340c680864682f73f846a3876f1c5233246a1817b1df600c49328f6501760c7c7e891690d22352c7f6818f18d60bea6a5c2d30289351e0af8fe11a8733247b28fd10ede09a47f68317031e38a48e18fab0066044c7948cb10ef134ce8eb806099170944323476f9eca3324699876f1f0a3f8475c816301623f441348fed06260a041148123025e045c77d8ff51e5202ec01b8ccd00f63fdc0ce8c8a9a6733247b28fd10ede3e147f082691a663fb269fc19d21cd34ee19683789a6f16cc0534d3380e2048c09781171e523bec0b080bb1fea02c402b8ccd1fee0674873826b1ff134be06081069a5b009c87d4d29834a01f4692d1c70d3d348620483929a3b10241c84d1989ea167a341c6830cf5345e19a8d13881243ea688c67b00f9343614382d49a0f1b7420c4cff805207fa67dc2910d7e1b841844cf98a820e4a32ec0f90a8a1972679c09905fd33c6129864699bf0cd487d4cd9a4aa1062668c5fd0c8d333623281a5243203e2664ccc91fae099c7ff4cc984be09847e84cc5887e038265dc15f01e532d619a839299630a6417d4cad88160cd41c64cab8cc21af2653c32d06f5328e20580a6993f0cd41e08370993701340558253193305f40494c9786c244442914c9382fe191a647c52106e11c7638e8756991702fc33d867d23261a8c07b81a305320c1417d4c8987721062642c33506e132061f0806098f300dc63ac07b0d1a19f2635c299055648b479447818c821df6372830a86770cec19c85f08ef708a4049477980c21dd68c6922c8ee71b2435e476f82523f82162c66d238e01f215ec2bd0bc60b123b6cfed04d23f423b2c11f1fc11d7630591e68eab17f4875474f8abe440a3a6d0b3162d1bce02b86f285eb017417a44d1802e13423a5c05103f11d161dc90fc8a2f17dc28b45198bee146214ac5fb05290a4e2fd8292852f17ec14b44478bf2111a225c5f9089511262fc8448888b17e422242918bf60a42313c5f50c4d18ae2fa862a888717e4221451b8bee146a289c5f70a2514562fb85148e871d943aa471b8eca1c6a366c7650d991cde3b287368e631dd43b946b58eea1ad232dc75d0cb51bf63ae87428d571d7435546838eba1a0a32ac76d0ca91b9e3b686fc8dcb1b9c37246db8dce1b6a363c6e70d8d1ca639887288e3b1cc438e47158e621c523a0c74f0e951cfe3a787408e731d3c39c46618f021982385c7810e7d1b7636e870a8de31b74378472f8e5e1d12356c72f0d591cb63a6872c8e431d3439046a38e9a1a8a32cc76f0cb1) (q (ReplayFast.packedGroup 6 0x240bb83af069237ba0bbc0170f4a00241ca805d00b6016400e800d1dea13647f8812709163fcc1b885ff0c8e05dc65d90531e6a3dbc7f183a9017e419c6478fb90066073c92e866b22d219541ba80f8997700341ca805d00320e8c1dd9059191e3edc92e86710d4632ec0d24ff3a636411a7e1c3e11f853fc602e81271f3b3e4c1d18f909e3b3e741d18f9e9deb017477a812720ad3bd61d1812720c90f861f0925c9de738fc1cb8e449bdf017409393389bd70e8c8484de99cca422c1d790989bbf172c1494ddd8ec2376e35f92b09baf017402d8ff326263fc25d2cba507720eec8504ba5a1320ef484e40098f4a002402e80571bca3c441dd8f1707723c4c98e8c3f1e2a016c77c8ba5072a007400684d91dd6122c64783711bae3bca004c00907460ea478f87a5072a00241ce933b074e0e8c02b8ba500b600740068f1d1dfa3c3c78d84d91dda122c64783711dea375e32385050066073c92e866d0ce21aa435181f3034a06a4114815f060a0b8a5d0c05700b6377413782611bde16ec6ef47f58c4a1fa6330875e8013015c6f080091bb604b4237cde9073e379a004c05700b637746f5800904de37ba004c05700b206840998de7263a122c1ca8009003a00341b883970742125c23b8dd70fd20ddc2b6846e8fd3169c02b805b1bba2e843f5826d218511be3fa87e10fd211ac2378447261319943124deb80ae4c246f55343873639629a0c4e90b42145299fc4f30a494cf627385128ab71afc14b45578ab6177c2ab533b803a003430085ff06e230f299cd053266f0e748234c8f803a00346474177803200340bb80f29eb7148497c468382d21a0a751cea31eb605947574ea382d205847515335a2d203da999d2e50c554cc6302864aa65f0fc42cc532d84a20a02995c2eb228d4ca6050801922b54aee3b08dd98d7e0a426e3d2bb0c5537166e28ddb1b82058c6ec4dc59b8a371c0b28e029b8b05a40b08dc4a64f07bc2d2851a8d0701f434180e09c9b09bc1308e4d0b7638d2700d31b1c8135de02e80571c820e84725400980ba015c6f683a11bc9000e00480031aed37ee02e805900ae38041d08dfaa64b017402b8e1707423842991c2810b8944f620e913ca6430b7413d8328a63b017498e931f87460ebc786531d80ba015c6f1cde5072e378a98dc3a3075e411298cc61b059618ca73bc3a3074239da98bc41d088533ee1428cfa9af30cb46bc53158afe0f6a989c05d00b6015c1cf83b91c4d4c469598290a61f0b94163530d85be4c1a985c4670f414c2605180a109a94c1e31d8646a60b0bbc898930386124c063728788a5ff0b84048825ca4030b8490052fda53247f297dc4f30ab14be6006801b03fd1c76309871d227936fe33886f9074636fa97bc5eb0bde07a297ac32d07320de2380c3e3069e1bb438052f388160e327c3cf8307463e1a978c09b0b714bbe1a285f0a5db02a403752eb837e137a974c75b0e821632973c3df0b194b963b087350a254b8e24686cea5c3173c14a52df869a4b762748512a53b17242e5929c8877173421d8518a5b70fc41ff52cd89e64b3296cc2e10122096296bc2ef06154b5624591b2a5a7413c726839d20b54aae2fd92aaa5a33f3c7f0858b1fd54b3e8068ecb045a409a960c07700ea4b02966c5710a451e563e080dd0f294b2e03b8073096d4b2630c8632a58f125c31a52c5838e0ca23abc75725871c5422152c18bbe167a95fc5a70c99440e3989102a57b16c42df4ee78e621d843154edd9dce3b740b18e86a5771d8435f91fca5730a4c363876b0c514ade2438454a56b1454959c7390d853ab616e8eaca5630a1414952a385be01c403992a2a55f445463052ad8bea0bcc86152aba1e23182954c5ff0c8d4a9e3b086bf18c14a962748514a54707040c252a18436163a94fc41f08894a5e03b8073252d4a76222929b85264a663638716a52f109c25c5295801e00840fc5293898644c2948c7410dad4a1e3a0858ea467096c7acc00f004207fa756c07100ea48ca750cead1d413ba630592909d5b4a1c77481651d593a867508f589dbf1b1c76f5291854618a4333876aa51f0a1c891522f805e018c174d22f05d14a360dc83229d4b05a40b08ea4a5171d0c3c25017a02e1d62944c77708853b7e3b586269d433b7c0b48ea0a50f05840b18e889d670594759528583be083a941c3b50a1e2472933d2672503463407b527f83ca079c2f8527d83ae083a93dc1cf0ca949e6059831f050149de0ca8154a4eb160c11252738c1a1932938c0b3031e029a937c0b324db0644053526b88160e42934c24303b20882810cf91204240e40c7831705f5499676580371e151dfe3bf875ea4c74324313526189d21462905c5f5241642ea8ffd1ff0951497e0558e90a4b70e8c3f7837ea4af12941f14145817e0512662c03f1989495605c80bf1cf549360a2924d01f1494e29081fea4970154015523d8c3a17c291ac52f06f548a604d820f002601ba90fc1930192041a8edc40323b5486688a86e2a4130bcc85d90bf0c9d48060488188a3ef42f432551f589ce1452399c70b0e65471627391c4a3df186c2bc8632a3db17ac29151e7884e1b3a8f0c42708a9476e19e838ca3ab11542f38646a3971cdc3a451c98bfa435a8dfc5e50c8d46f631885df0a4946de14286c705211dde38a8776a36b068426e51b3884e) (ReplayFast.packedGroup 6 0x1e2e33880608ef7122c1ca839d07461e5c1d48017025a3a9c3c5877b0f7e3e7c84a86470f264d3497c8ecf02d23f0a3dfc395073a0e8c3cb83a9002e025c02d801d001a0dc43c98ffd1f4e1f1c0af81691daa024c123826720351e4e04b86470ada0a0417087bf0fc203743c683770f251f863ef83770fc11efe3de83770f7d1dee018809700b600740068f8d206640ac7ec8371191e14147d8925d039e3204336815f02d21aa4760877b03e51e5e71a8d8a8f170c1401880170f3e1e5c06e878b0f720b7c65e86469d4f04b41ca805b1d5e38d47534eaf87460e741308fee9d4f00c4030866d238e0e8c00b805d00b609847c38c81268e058475d8647269e3d9a726c4310be135de00481d30636034c1ca805b00b2015c6bb83a7073a0e8c99d87a51ff604cc0dd8e4d04c240c2726c017014200647818ed302aa3df40b2878a9c5b05a40b08ea69aef0c6c9858d769c4f1b8c6ebc763240535de18d8ff300b6015c716826104de38ec2dd8e7499732f7432341d380ae074c7228d7700b63934710465b806e02e49a3867b2326196c10280f68d5b1ab40f941d386360ea41d1805d03a64ce4833925d1eb63ee20e9c31b07520e8c833866d1972074c004831b0746471c01880a100320fdc764807d02be05940aa8f6e83a7002418d83a300b23cd405c805b1fc619b4340866b00620e5482e833124f6074c7dc9007191e10cc070815f1c4e0ff2688d07320be162c8054cb986360e741d190468637017418d8d1119724c6c8294cb9863601746888cb920b20eec8294cb980ba344418d800d003632e4335925d24a63eda65ccd110012016402e8f33017232e46eb82e5034245a407b82992042017402d82611fbd375e02e805b1fbe09b481c4d1199720c6c004805d1a223abc6eb902f077240b26ebceaf04c2375a757c12d197101ee11b807a9a230e5402e8d111d5d3d8e7b183af076a42727b1d0890776423a757ceaf063e017402b8bd101a6028c0508097003a3d8c32385bb24f20ff41708245039604b43cb878b01ba1e7c96a845707ea17ac2cd4f6380ba04b45d24eaf80ba015c5e883951e06344671a929e99730c6c004805d1ec63e447b48f8b1a22017465c805717a23c0a688c05d00623abc7c18d11006234ca7c1c05d014200640af81551d453da67b1805d00b609847c14f63a6aa00240b48f6300ba015c5e88f691816191a7b4cf6306363da402e805717a20fdc94f86469ed3017402b8bd1072a0fe471a86469ec7002402e809700b600343d284df26aa057c0b093291d463d8c049824b04ce3da29aac31b0f8e0022994d329269e4d4e25783fca6a30bac861534f814200640bc81548e3b107438e534d812e4cb29a5c09706320a029a3c16900f9389e04b800d0492024a0e9c1d30cb1381e01b807c8637015c02e8e410f4a381c27193470636393c02b805d00b609b47135349806e0594070431b8636028417f534780ae01745e78bd10c8d381e004805700ba3904096805700ba384402b805d1cc64d0c050805d00ae00640af81611c0d4d0e0d28f010d491a0e01b86829de7148c717c5eb08b511be1b48ef8801311bc004805d00ae38bc7798e409c5f00242378e2e9c1f383c70983971c214c7602e8057263a395c73183ad1cd14c7677e8e5f072e39ba717d3471c5d3c861cb8e2a9c6f38dc1cb8e38974309845d04df980b2015c6fc83971bf93bf61d093429c5f015c98e8de68fcb130c05180a100b2015c00e80190c762ea45fe915d08da13443f24ba184ce38ba237cefd075e2e84237805d20a6049c7884f0d846e01fa77ec05d00122e84822846f024e3c3277cc4f30a452e861d1800900ba4ce42378009073a0e8c0938f0e80130024237812717423be49a483a91dfa3c7a781c0970632322c1404efda6963c0c02d8efd0b7609bc790534b80b6098477e534980ae379a78cc12d03112e8677c83a30742015c5d08dec9df301749a48f1100ba015c6f283bb1df23c5a780c6dd08293be602d805d1df209841378f010b763c629a4c009268f049c2374df7843642da65dc6650c551f9e3638296801311bc02e80570012114c1c0cde11e0a0e8c783400980ae00241ca805b00b232ec3f38e451e6a3f8c1d4846d20ce323c7dc803300c219ac8d1916901fa03e4003820707011f9e0048cbb00ae11bc26183a31bc2048426f805700b21f9c6fb4cbb88de017478290530242015c02e8e4119763e427f8c6090c5111be00484c31fe211bc3d2811f09c13c6e3138f13a28a0a4a237c05d08de3c6c78983b91e213c6e1d383a31e3511be02e805708de37927f8c05d1fe24d1c1d383a320c54d1e82a83b920a53fce02e805702ee1d3c7f9839f1cdd4d169a2908b077a423a9a2c3b3076a4282989c39d07520e9c84b529f9b320ebc6c44177874e05da3f3c46d0fcd3fce02e80570e9e39ca0bbc3a30752429a004d29f26260e9c1d180090f4a05dc7f99062a67738d46c7531380121e940bb929f00ba4c4c1dc8ff320a54c4e02e8ff320a94a7e0bb87a500123fcc7f850c38efe480a7f9c11f09c53fc602e80571c82391c1cf8e449c0f05547034ef59dbe4ac271ac01d001a18042ff83709c63049c7244177801205dc04b805b00ae049c5e28e211786191c133826d04c238c471e8e35048a0c441404db19b622ef25eac21917a937be25e929e82ef))) (q (ReplayFast.packedGroup 6 0x28da99dc47d16e91f7600487dca67300243e6532985de3da2992c36b08014c7609e8f6aa62700948ad530b81a60a4a97cc36122f94bb60d0830aa5cb09cc186523ba47618a296fc47b16e13bfe2d08efea59b1844177864ca51f06ac053527581a604f40c352618376137a005c4ed0c0e002a892d1251a19494e2fd928ea49b0bac9019121a2423432918d1fd24134514901518d880e46328efc1e703b214928c6c22700520fd26ebcdd70f092cc623d847f16614596958911fa24e193282fc361259940ce1a48522a05b064c0648156a05718a477ec7610d7e1c3c77e5021a5321112703d2bb0c551b0636092b08e93181470387489bbf1cc43ac8761222a377c3134ef98ade3be280dc777089140363178e0c8e8b156c3b0417782ee1d127fec4c516e51da620e87689ff716845884ff5802a07fa7f9c5d50c8d3fbe20385c09a5f34bc09c4fd98efe18a27e1c5790a49164e27685a90b253ede1758ad69f630d34883476981ba1da27d3c3610a511da630487689f3f01542004f8d86c610027c5c6c705253e1e23d8f129bbb377485d4f13850a037478990ba9f0718143078a269efb1d043c3864c9ed33fd485d4f6786da3d7e0fb85289eb715ec1b083d69e9f071c26f4f4d8bea17e450e4f4b8316029a7a2c36d08013cce3988f318ec2480a797c2eb23a51a6e34d82969e5704d41e681309e4b112c94c82968fab00243ea4f23893604d2790c1df044d3c3616881349e07062c0e54f018b522b3a767c5f70b423b3a77ec4451dab17441494ecf89d2447a760c2d11ac93aee308920881c700fc07141d38ac2074a6fec0b31bf911d630484749be301c46f84eb381764d22757c0391e193a9e1d48efc9d374c4c9a24e718b424b7a71cc0bf2499361601b8d849c6f00bc91847e9832e1fa271ac1971cc11dee056877a9c5b00dc9a34e2b8b4249826cfc1991b3d1f9617791308f27067418042f581620bd2051c63b02b6009c31c919d014a0fd40ca81588143028402b805d17a218ec05187e509ae2f8229fc53f0f25388e02192ec9c3f10247194e0b890e136a703c7630c4d380e0e084de81c710fc0714dff804a00440ff4c99815632626fec31f0395000e00182089bf717b42ac4df9a31a018a697cd2f027537d602880f28b17418483a858b201911d623d841d08e937ce7168eb31ebd2e961d18f628e9f1874279855282ef05dc3a7474582ee39bc3a28e7282ef05dc5d24df180ae02a48734dd583b207f26e9c427096937260cb90ee9b8717c419d8d9189fe00aa6bbc60522ca192a6a5c32f07c5323e2a092f28963077c11240cf819e12c48ad47eba32248b21a8c041075a143c1a847e9880a12bc26947bf8a020fbc2cc479f8fee202c0f787f88f2f2bcc23d8b168f27177c2eb85e50bd61e468a8820e8ef7091c18dc04f0125074e30384e725ca189a00ec4e70ac2002e3f486268013016418d800b001200741d383a31e99007602c80571bfe0e7c6fe40098012016402b800b17520c6c1ca801d073a1e4c323401d80ae002c02c8ba70f2e00260e9801d025a016402b800b063600243bd8df100ae002c02c805b1be6074c004879104c237d23c8c64500b2015c5d48f032696370c17081690f211dee096864500b2015c5d4803107460ea43bd8f4f1eb63c94791925d0cda471c3cf8f311e064d2c74d82291b091e7e02c805b04c23caa03dc16900f51e5e5d486468f27016471a8c628d5719ec35581f2803b016400580570f2e37f40e9831b0ef600246fd83951c6a016402b8ba9003a003424583710f3e37d418c87928f3f015c02c805b04c237ca3cbc3950636002c3bd8e3500b2015c5d481d30012016c00e800d003600c41d183a91e9e3cac0968f2309160dc464785051e4a073c92e866b0cda1b9c8e386a9268e07cc74d82291e060fdc7988f4b04560cc41f292751e5d1dee02c8df9073a0e8c7a2465b872e39b21bac4bd083e110a102c64b217e18a2005cd4b1b22074c3bd87971a961efc1ca8e3500b6015c0058dc9040a3c0c70f4205872a015c02d8e350142098c7118647061e0bfa005c1d31aee1dec3cb8d4b0f7e0e5471a812d00ae0ff40058f0304c2382a005c31b001202e46bb847703a61dec3cb8d4b0cb60e843d2849709161fac1ba8f010d261a940ae81a5040a002c06d879e8fd71fac07c919304da1a8413081a91b9f198c3154dcb8b0616e232dc12d00b6015c6e58e2b1c2600dc05c865b268d372e3df83951c6a015c6e78dcb1e0638e26e5c05700b609847154d4b9aee1e5c00e80a317fa1dec0e9812d001202e418d805b00ae0fdc6e58dd31a9638ac70981691c0e196e33d919301f20dd432d4d4b801200dc1ca87971c6a1dec6bb81d3025a37546a593249bab00dc18c80a1012e015c00c862f0c8e0a0411482e100fe0b440aa867b0532464c6d28e029ba71dec18d805b00ae373c6e483a11ba616ec1378dd49c1309141404dcb9aee1dec0e9812d00ae372c705805700b609847044dcb8f2e0fdc3bd805b00ae38dc6e482611b95398625781569c6f0024712c0371a95380e9168e029a4b07e42944c818bfa126a3dfc0a123be05623cbc31b0ef61e5c02b87bf04c238da3f0c1691a491efe18d80570ef64c742dd87bf04de1e5a3e3c31306011efe73883971cc11e5e02d80571e4238923bdc0090636074c6bb877b0f49) (q (ReplayFast.packedGroup 6 0x532e170919ea9930bac93954c7a07e09a480554c595ca2c1c5898aff098a0ddc82b5209a4123182a61c0850309530621784b4a97f0bac46254bd93fa13144fd4dd79bae4cc221ec6050bee4f6421e8f32a93b52741fe4b3196622ca423e8b52a9772b7c23e8aeea9730d348794449851e1122a5bc1ef21951ede00487b68b23085c2c854b5823a0f522c8c3df0b2152ce04c83008b1b13a42c654b1888652be20e8932a95b18742aa54ab85de0c22a54c41f083a2bf2a53c1ef116552963c292cca947485c20a54a187762eca88dc61b2235527e307861114ed52762028e28a9374c04326477d85de1df496654998aee18c2a4bc49309c552562618fd6a9271c5498b549183761a129ebc41f27ad523e5b8847d28c22cf296fd2df16b5506ea0d85149b2313f46c8548d86be0fe2715c5a10bee07bc3ac91150e6e38aaa45c92908f624d2a44c4c5137150ae1a4942aa90f0d6422d54858ba212a228cc5a50a313f663028fd8a90716842fb91028a3317dc0f787590e6e445414b829101a6173c28c845aa54b1684952548187be0fe2a3fc2850c221d0a4e9c5a50b42274aa3ed217082151ee3738676a8f315844a450118c164042715ce2b087e0a5a4dac5a50b4226d2952c62521924a92a3bc6190ae618caa3ad299089151ce0f788d0a3ff183c21084c523fe193aa38c08d031151be2bf9430a8db04f40c1546b859e4a32a34c4e70ea54e7e30c939e8a330d2428c54678fca449e893938e9efb3df4a32499d8b522672a32c4e90b1d518e0f79311a6224a92943c75b09d24a1a90cd219052551861af942ea5df101c97783f499470174651545f8a4601540fc50c1a18218a2a2ec3df06920fe2a18c499286150f6a1e84b8a8b7009401484309f5704b47d5545981361352a2bc73128ab1e0c32553098c124c24883545389e6149a7d6c6091f5948f62ff84f32479514649685651229513e305860714dd513627c81f89e8b02347a24cbb9976111aa25c2850c160a82a24c4bd1711511e51a8a0f08fe285aa22c4bd160d510e7118130a8830fa41fc543fa8824e94a1f5441969a2d7c23e8b24a87f2d0c23c8b769a4b00a400a84f71a4950f620284d4a877063c0c14ee78bea3b9aa1cc07300e2061aa1bc60b0c122942891c5fb224550d6070918b034950ce2489431859e18daa17c0ed091e11729e8c0ed27a14c2e20d85d126154dc6304847d26e150b62f0844d0c614c0e981864ca857106c22a5429898a4cc2a13c5590aaa509620590faa8474b341779302a6174c2c22d542183ba07e2a0fc60b26e1507661183d6a197480c86587610b9e3762a0dc5cb262150660258092a82f15fc1e95093a126426c1ce8e6ca82b1d14315541381da1172a08d2b323e946de2d291b6a81f22942d28826a81b157ca05c5b90b7950260f788b8961f186c248913a94fb29f41778b0ea36f07bc8db54078c3a13fc2f85405809602b40495403898a2ddaa00cb89097e228a9ffc08d26494ff641c84bf14513ca62fa8f28a7f7159c48153f983de22da9fbc0ed08b54fd66118400a7e70edc1d883a521114f1e9e38b82a7e30d249ec53efa19218923a4c5650e924e129f6c5f522054fae8c38400a7d313cc2b68522a7cf01e420053e59802155a9f1c4ed276d4f8623e8b70a74f4e9c71548258b42168c412499b8b42266a9efc4070b85370e30e8dc2a36f17ec8db51818b524e148c092728cc7198c31353dd8b4e47729edc2ef19f54f662d0926325b94e8e13993a2a7af10845aa53d5a70a46049e552c38b4a1cc239dc34d1ce24b0c39d53d383de22ba879d0f325b94f460dc8188a79f08342ae53cd80aa0dc29e5c5a90c1a192a9e4c41f25114046142875320214f1e2628b70a78b06e40c153c3897a28a29e0c57f0c6d266e2d1899aa77f17542eb8552a77b0fd420385bca77711b474a53b98afe126431b529ba536112a9dbc3770aca11f49db502188f2107481053b78c521d9c9dac73f0a6d4ece0f791f189ce181c8f853b1850a185433049698b42168c4b453af8c0e2792862c52b0a4a0db486253ad8abe17129d5c5a725ca17029d4c5a7272d4e9e9598296a287450c2df51ef859a47ba9d2c47b08fe2cb2944c5f925114e7630d939ca6c74d8c85d52bb8c0a07bc14292bb0c5143c62fc90f0a747068418653a188fe42ea9cfc573273b0b34319511b8926446a9cdc47b14e94dce3039372a733169c2e0539784e6170a9cac5750b794e4e0e384dca72307bc9c7c28505214bbe1a192ee8fcf1f9c320538d8af216f29c5c1eb26e94e260f78296868b00a400a8344a70f026c9c1538589da16a42c651b7a36e19029c1c2811fdd4e067f9855c868b0d1419b8d24a6ff037481547978f2e2bfa815d29d20554df623d8a20a6f716a450146c185de1b029bcd0c90c554dde24d8fe4a6eb13cc2b68524a6e715843134ed59daa11229b8c5fb1e511dde3bb844aa6df235446b85a924e54db61e9804907b54dae20385b88efb1df43c453698b421cc29b3c47b11111f6e00487daa6cb43cc28a5363850a4aea9b0c12d05854ba627485a125d14d7e04d83f4a6bb47f4149828514894d6e2b2894ea6b3050443b53578e8a18a29aac0e9005545168a2862aa69f183c2628668a69b022405a534b814a0c029a4c24908014d1e01383f49fff0dac7ff534585ba334251bc5f50bee) (ReplayFast.packedGroup 6 0x2b6e3238bc517ba3dc41684a9b809a07e40f580790c86326c0ee84df0c06130c38e4a1d809a157c0fc81eb00f218ec32381791936137c2618a9b0bc2287254dc63b1e02077250ec4b90c060fc438e471b8c961e0c38d86bf1572318450e471d95b62a6c5768a0716422a7458f8afb160a17ec14384ed0e392b6e881822f0e362b74325471b8f061e1435f871b15b6318446c4adb95862b6c89e8aaaa207480c4ce90c3040a1d843af82eb0b4e1ad438c85c104e6455412085a315822b6489e8ab69e0312b41fc46b182e205d409d45858d62161404882a527d2021c1fc83e90502357e2dc85c09a4b480ca0a875f217a4dba502ca990aca2a324c5d24f132106360a68183031a03422c2c6b11a4a0244152858492db2c5c9018a05246d16160439382845f4c8c4db417b845e05ea24fcc611e0108be91b90c30bea08bc881849f1abd08be901876b0dca0c243af90bd0ec21afc91b858512da08bc9b7924d11fd25b64c58c6112d944ce3089132a7070fe49c183f4aa0302b4a8154eba5de0fe2358c091054a4fa42ff84f50a52148ca74808707d61ac25cbc2eb06151ac62af804d03d618e4711807103f2490c00d859b0b4e16ec32380a702f205fc64d86b105ca48dc5cb87830d7e23646308ad28d63126ca75943f0d6153a627a859f03b2486a692c091054a3492a70c5a30e913e763029203217e53a2706cf9d1c1939961cd8e64a0df40f47cad06b0c9241ba7b8c5dd1f56046c8c7927d058d1dce9c7877322652b7632782eb15b93c260a784b4953718ac1028a058ec2281435f8c6115351ac67848f711c8e3e54a7086b0a9ef1e0c3c2870f0ec64054a83537ba49e22c2991cafb15722da450e912584364492152c091054a15b40439322a4571784a1347b78c3a3f342f842a58f6e08a415292390b8945563b0876b0d6a1b9412085a315d648845544fbf85d628ea15bc03100c50a963db822924720fdc3db8229054a17042d3851d0abe013c2ff8f7f1932137c27184c3081a11dc6bb82b71a3216e2476d50111d90ade3db822909c611dc26f840d098653fc2d3834900e217fc15b801b004a00a41b48087014e132c218927f0c06192c3c1870f2a0d0a961fb836905491a3ea80868e854b0a9416882fd287e126c8128fbb84c640f27a9d4f726f50ade90d8224854b0da428e804f00e217fc152805b06b63f347a982b722aa17c491582ff041e067401284b708613d4e0ac804f0f6e08a4152835b00e2016c7e68c591a320a64290851d069217fc24d943f1f763efc15882af0be2106c7a98ad305d62c5a7a9c55f1c4640a465d80d3026605c40be8f7f2a0a3d4a814c90520270bac4794fbfa0523efc1159012aa132bec1758ab8aa0b3c0417594fa8def18ac3b0870f246e24a41ba86f6a15f0b0c156c0cd0be10a96a828071009e1edc28e852104520d6c8aa849b287e388c2ff90af1f761f6c15282ad03d217c4015842f21ca53640d582fea15f388c2ff82ff2306063c85790df02fe3dfa8aad1550b81541e4a283751261541602787b709360d6c04385210a3a08a471180712a0a541c3ed8fcd03d200ac072810329b20b1c0b885e101a1541e1149182aa0b388c03885ff21be16cc7bf921b02fe326400d90af014d540e97885c09f7740947dd822b201128e64fa821b14711ede04892390f6d493e92788c0a157429473b90aaa0d341a4832535187420eec72047b78f6e1712927c5651179486e110859ea01713d42cf92410a491ede1fb87b6933b26741024fcd8516402a7bfd4ff0c8d1ede3db85c09ea73f3473a8f7f1ea600cc3bc499d933a4d444c550ad833604e24c5c98b0b5226324cec99d133d1ede048924f215a148428e804f0bfe43f41ad87b729fe191c64c84df1e6f10342dc47b7809e388c0af85b9014a103417f81590c8e05e40bf8c99096e1edc012849b287e10c4a81821322a20a6415d82b11e6e3c24a708f950172486aa81c49b03d20a2c168813a8f6f1edc0278e2300e200ac24d813b05a253660818132a49f42b40489182801717d400550ad8a4214742af8091009e01c42ff863921be167c2d98221003643f40438647014e05fc64c9285042e169c71190af09be130c85650af893650fca75902504c23f92856cdd71342263c4b7828729b1421e85790870c9242b2805c28d00553dce8058fe71e723dcc927903eaa030bbc17988ee8f3b00243ce54ffa2aa0562860c60521813dde7bb900f1fd6410c9278f3ca9fb192c328860d15b60bac58f42058c0a0812a7dcb150b522c4aa7cd4eb02754dee6bb90c326f60bcc54d537b94b616a452c4a9b953616a454c4a05a6f62812a7bd20321861d7c17582ef217a29249e58a469e033c045684add95ba16a456d5069a0d2192481d54f5829e06ac0c154e9a9d21932a79d0b9005603a422b54f18aca2322a77c189030e06ac8ad54ed8986375aa75c2d1020a04caa74d2cd05d6290a5cbd273172d067e0d5819ea9cf02441fe54e5954613145504cd585d63352a71c47f1541538681e9025060e3e52a6fc2eb05a92d5e5a684c516ad2a3e54782f3149d537617782eb1495536e0a784b8a9b30bac16a921d0ca1535e3668784a9ab031406385f0a9a71264318528f8c0a527a78ccf1908ad06de0db928ea9a3063c17f512598c20bac89254cf850e0a1452154cd8bfe532a893d1272599))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0c6308ac495f72bec29249c1819e1bdc4b88bb102f20ffc1a4874b138229f624d822da06a3b5c11b822d1f963cb480e49c1a02a1d8438789c114fa265a5d8c34527be0fd257dc4f9044a2bec8008ec304623eca4b8c17912e20ff224fd0c1093e4dba57dcafb045608dc75f4afb9d6a08b47d7497192e20fa42b686f7019e357a4b8c17912e20ff24e0c62b0ebe42f43b0870f14fa261c4e08afb299129f61ba89ae93170bac16b49718dee033c5fb47d5933a244448794e112051d265e0815914fa2ed237bc0cf0b8a05e41fe83f10e96157c06781790b82169c20083490ded164e3ea800906ea1f6211ac98118c2257a0b9c0950501025e04b8280819f1d2c7bb8179019e4fa49ba836d03f2006c0b940cf82f20ff4067874b1eee34442de40cf8e9630541a28bfd1eee0fd403b83df1a22033c8c1919704e605e42ff855f08023d141a48d550a3a1484315876b0dca0c340d083090ec21c3c3ed94ab05d608d47e684d51f3a126c7ca802b03d20abc15881330be2034c20d8447202508d67a982d112e2291c51d8a490c923b3480782350e91033e3a58f7702f24ce4067817387fa4dd49f4836d03f2075c010856d03b62c841ad84f3230630542ff8bfd2456370c168849b1fca099c80440cf82f20ff43a590150ec21d1c5d88f771a224ce48c18c152332465c0bc83df00ee0d1406785931b6202cc6c6863b0bfe10047a286470a4205cc26a8f9d096a4bdc0154593940a262c488890f0436164a6d8c4d5210e04b483890750c924102067c74b176218ec7bb8d110b7a2ec47bb874b02f217fc2af856d0b760ff42008f45068a0d2428e85211aaa18ac3b0870f00ee4ce48c18c152332465c0af8f9905323f3424d84d51f3a00ac0f4906f05620abc2f881330836033c0698db1088e40a27cec15129813e6654a94fb255a29525d8c74b182a3ddc0bc8bb107f93e3e323922303093dfe26a84b69eef05e41fe840106920fc47bb8273202a1d843b5870f0dca0c2417588f306ea2b127bcc4f526ea16c4934859a9eef1d2c4854f7384360b527b8c4f50a4a402c7a6c0550a453c062b692bc9d734e94a284db19f323d043f58f789a234bc41404c1581360a025fbcfef17630d141fa4ba9a30a2fdc1168bbc963f00ec03e474b85be05e42ff8b1f0c8e1d2c5c7c27b23591d2e0dc82df030a06242c2874a83b717b40ed945e971306548ad4b21804a3ae258fc2df02f217fc32385e50a5206e4050c0a1030a06240398585018630540298159160b0cdc0154adda39e16e251cc0b901f109de13d825c82f305e416f85ff04ee191c2f290fd02f217fc16f82770c8e388c5e28a39062a44a42f3817522ed28e62ff82df0c8e490c4b6cbbd04d22f2213bc17912da09da4e2ca3912dd09de9ba82df060a388c038815f0bfe191c2f280a1178a2ed429483f702b20c4c18a8bc1176227140c18bad021a2ea405f81a70d3e369c0a384d114fa021412a8d3f250a09da53ec639230636c24e2c3f702b218e42c28091044a36c24b6c17905be388c2ff89c50382191c5e2896d143b049c27149c582f20b7c71185ff138a191c5e28127287e2f724e2c17912db013416f85ff0c8e25b404881f892db0b7c9e285858052009431d915b231e0294152cbfd02b105e62c280ed02f21614152848b08b905ee1488c61050a292a0bcc585054a05e44b6817b0bde4fda4b6c5ff237e14a20bdc091248601340bc8585054a4fa42ff81f9004a00a427c81d70a4605ec53e89c50b3625b24e2ce2302e205d48ad845b08ba06540c985e1143a04c24b6c5ff054a161402681f914fa4fa40bc802909f2148c0f58e2315ba0b9489c8b050abe4fa42ff896d138a500c5f08646960b157c901876b0dca0b9489c838f23aa03b47d5818325da531256ecadd009a07e453e81d72486057c26691d501da3eac5658183022a3dca56ec04d03f229f4014817b0abe075c92192030ed61b940af84cd071e504c0768fab0306068408a8f771ee6192418594c494fb109c9fb417b8b763dfc3238fef17f905e62c282a527d217fc321817902fe05f4170845b08ba17842f585ef084e10a421584770a52148c1c7804d03f2490c2af81d702f6166c2d38a7d05ca459c4a64a7d899a2874a6382bf14fa2b2ea018b8894fb13347ce94c482f7157ca75817b14fa33cc56e49c5945e27145659125171d2b7614085c094fb01340fc81d7248613347118a1d02620afc08380a524260fd43ee8a7d29ba500c6888b208fbb407c12f900282f707ac23b817b05ca18ac3b586e512da4774184417b88ee01340fc81d7248607ac1c78e23143a04c415f8107014a0fd42668f53298a1f740bd4a1d943a0b4238dc47f166916162c2871b0e3b11dc903471b8b0a024415293e90bfe1c6c294852b0bca13dc27c84f50c8e05e40bf817d0e3a2b72251c6d30ea6128c16b4afb938616a44e04add89be43b41fc471b812201340fc80290e352b6e2fd8f4c8fbb192417592d329c91c762f5815f096a130c04684e30abe17b42f58e2300e201e456d87dd0056034408d810305fa527c38e88ed1c7a0f847c74adb8abe177c2f68f5321860b9429f8a9b857e287608d82c68e37161404882a527d2388c2ff804d03f2009427c81db0a46157c50e8adb009a326c26f84c30c8607e4012924303d610c454d81dd0b36180c2d38d770e35) (ReplayFast.packedGroup 6 0x53540154fc581a647f423b91449b9312e46e484b29c37386c1d38fc4aa1b0da422a550b881a49baa83c40d080a35f2a82c64304aa1d22a5bc6050b4a52daa7dc601260d53de05c9434a9d70a9419b8158a22f014c22a4f57a62e107488b4eeb85e60a2416a4afb89f62bea74fceeb1eae3a7aa72c0c3018e12d296bc5b11af93bae0b48e9e9d3b05a40b08e9c953340e42998fda94b32a641798a588da342dc17386d09dcb4c0496b4c7b8bf213043984bf597ea31ec0b48bf097eb05940b08bf49db73b6c7464eab9d563a02770c01500dd3b6e77581631dc13aae76d81631dc93a7e75581611d3d53861cc843f10dd3d5e0b28f56a9bb254c46c81ef118150860239420a2a3084c10782b122a1532605f80f8a98f0b7c0c24f1f9e3e0e8c78b54c583be150c1074bad81462eb2a60c467090152ee305860914bd527e1ef84b2a8cb0a2416b545f832e0552a2ac48b09c5506e6d3869ea82b011c29181fea82713cc2b78524a7bf077c10653d588060cf41c953c9873e10429e2c3f109714e9626484daa197432c2e3941aa72703747f8c4c1205519963328ff0a02317ec808538789864c129c1c6070b52192a945d28b0c9d1d463a88536a6f713ec2aa536f9fde16cc2cc533983620be419353238e7e1e1a989c5a71f094bde25f8730a27b13a439c8741227a14526b9c2dd1ae54a1e2fb92868ee718443b952ed894a3d8296ec18b02a94b4e2328a38a58f119c97a52c386620de20f3d1830442079c2cc52bd865a0e64950c43f069d365e6cb8e2ca4ff13d42cd522ba4561b82927c15d006237e291ec05d00ae0d7c1ea442581721094239522b8da64862911c0dd2561486614382d6a3b3068c8ec8062a3bb0e7484a51d586ca466a8dfc4c10895466696694d72211463e02d80590bda177c161518d850e19828bbc6bf050e4c2c3304cab806649ec655515585120b9c150513da06e07ac10b8254a25309ec2e2511f84f616fa881c05d00ae3d6a843c61d02f217b41634e2f9c5e14a283ac19d060541be93f8226a09f1544107407b806e01ea825c09107fd16362d0858ca06f1684a3250358b2e463280ec5a125b937c60ce8df0946f17ec51b4dbf8c360b34963401d8bee0072615c3af185530366df83a30a8a03e400380011819404e2fb92c28eef17e43bb500f84f2029a805c0dd23f940262458456a007122c9c95001a4322e5a3bfc77f0c553f2e2cd8c590ab93ece26d84e3035e43a27d7c07100ee0ffa74dc07300ee12e2732ce9b1cb639947394f9985ce0c227cac4f706ba148a7bbc4bd27912ba657485a915d53d4e8d081589daf17b42ef82c09d9b153c2f84ec385be07040c44ebf898613720bcc61d0ab1025e0bc89c1012d3ad668882588857109c215915a9b8713e40fa85248e973c8468885548e3b477c1134097812e0b840bc871d26ea15b40fa874b04b2170c688c5b1044d32e624d813895c30b8495449ed8316456a38ec1790802025c0bc82e10e96096438e852129ce170c9ef87d58b2e16e23a5c1790802025c0bc871d05c217fc3a581bb0142191a3a5cbf305c2126ca1f8cb88e3b0b842ff825d0e3a09f43ed836d00de1bdc01286470c7602845e2811f29dd1c7612d852909f213d411346f7844e096a2c9c4ed2541111e175911f18c1033e15985f0812f033c38e8096845f086c11e41db898646d4185417ba97611ec23f8ae0819f05e44e0943f012f1d2c0bc85ff019e164c37b93e926ea15b4279834900aa07ac928836906b60ff42de85c5270e169c04b81bf1c522ff426f8b2103f2076c26184ad095e075ca138dc30302180c0698205045e515435f870f02f6111c20e8a268b27033c3a581790b2610041fe834906d20f7c9c38e2924c2130c25787d5118227b42d1895893db255c9ea89588fab181431482050ebe1dac2d390bd0dca16f42e091470abe09cc3ea830d05d606840c080d311e632ec2e8841d257227b25d4cd110b892e7e5e08ba9173d2676143898a8b2705e44e081790802033c27a874b02f20d241fe83f10b262364489890105d6255ca7b950724e61c342d391d11339164e1fe83eb07e2494430286290ec21c3c2c98ebf1d6a170275fc5a7040a06fc8b74eb587fa0fac1f89251232e06fc6d8c4d709bd34961ba899697ef08ac1844bb186ba10a422d4b0586d24fa257dc5b10b3529f61158d0c940b169c2618650819f033c0bc89c186d210024cec59b12e3085c68647db8c724aa237bc4f526ea15b42d894e90b3631649f240cf819e253224fd31304410d1681b904b0c92413a11ad2f10b8508b603b8b04819f25c437b80cf0e9605e411693751e5a0ff49ba93e906da07e40eb81db06b613cc5d893e50c7648ac2d3923d21820b4424d8269201108b6116937b0e9640543b086bf12e21bdc067817909362bec0f58345046a27fc6308a04868b40543af90bd0ec21afc24f423585d62b3c2b28aa4845b1d2c37b8971019e05e411684c314fa2672116c9c10e9640543b586e512e21bdc0678179046a12cc24d85eb1dae08b42928999131207ac1758b971c4a349211ac6f712e2033c0bc8a7d13823e743a587db259625c41a290c503d640543b086bf019e08d42e185a722ce0bac4c449c192e21bdc067817917620ffc1a489c1202a1d84387945106ea4dec35f849b15f607ac5fb84430ba210741488a1e97ef)) (q (ReplayFast.packedGroup 6 0x45c46729361189e119c49c556184fa237400c801f2ac245c44a45561802201bc2ff83cd025e046409295691aae359c62d8d590a1e11b45bc53618216045c08880c9240232346578c3502c22022864c5bd0032007c23684671b6a342469f826d1afd237646e8bd6965f11ec59748dda19209ecab58103174e0a6405b88dca193432413d80112ad6040c01385ff0baa176c2fe8601072a55841b8858117960e5c1d58bcf17b6151c9b050c9802217fc01385fd0c0243241ca956106e216042dd8bcb17ce0e5c5e785472adb09bc5db50c984f655ac14c80b72192030446e8ba6aad717f41688bc2a1932ebc13d827d219255a42dd956b0e0a104aab5cbe7174608a48e38d85173a091c1358bbaa1932e8c5d784df17be105c383870923261a8c05b8011034a05848648c8d178603240378c5b026a49641e38d58a19317f41688299020605745d39531025e03748648c6d08f628d2ab2c5ff1bfe31ac0199564aad3006400f85db0bb243a40cd819701a155960188c248e9709f41ca95612ad21d2c6d78d8b1b320ea484c8bd69f674a1493e825a8e9755acab295692ac20e5432285bd17ae362c7d9951b04b61d2c1fe556baac236baab4d5612ad20ed46d75569aac255945eb55678bfa0b446b55565aac20e5413e806f0092362cab08daf076236a40978d60aac355841d683ab075e36dc5f19563825e35aaab0c3952ac2388cab1951b1b260eec5e5551b809e546aab1c88d07420eec5e755618b7a0e542ff86450c025584aaf83fd04b6165c19b83710026089a3a5c5970bae175419a951b25e6004c3a555619b260eec1db8bcb1b1e04bc6ab555f8bfe180402a955d87fa556e19b8370a6f716c49bd5559800e0de29e9c21327be2bea960c1b309c11c9e20f8727094d34962d2834d1a493efe17582ef14851fa6269809d014d1f661778fbe899f231c9e9890c801300242de85b30b8a133c31892c124de178427184cd09aa065c9e244cf892e133c88584cc8f87283c8fe8aa4899f16f42d985c50012133c3e18197014e02b43ec87e907f91f663e18197099e16f42d987d909ad1f0e2de8e0907e2125c2d985c50c721f0c668555787460e5c72f44cf801e008ca8a84cf06e155560589099809201ba736c3ad2131382624b84cc8fb3171400484cb21d202b43ebc3f107f91f0e25c84d50bc217ac04c86330b3e0b3c704400980121f0a3e6ce6d0752426a3e1c5c50fae1e9431c849704e617f431886370c360c643e193050f991f5e3d287d7092e18c23ebc4c30bc2433400487d7098a1f62aa9c1ef2249554620e847b0889544606e9510a3db0d948f692b69eff0da47d74ee59dca1f9204ec09f013a01dc0398f7eaa9f01c400f800f00e603cc08f8184a5d317dc97445e38bc617b42a9554d892a0f6a800c28720013d8e2af83a91ec5133e04f809d252e122426744a9884212a2754c1651d513b6e35f938e9d473a8c76d4dfb8bc637eaaa5ce7f0a1e3a2aaa4c2cf0c65551e03b80750b3d55160b181a4aa83114c1b8553fa3720deaa9dc09f187616e27c5d1c30b891d163a292029c5f0da4717473da03a4f6439e85cb1f15215e42b84c1156154be013842d2a5b12e4a2f84b2a7df4fbc80e552b87d2132425955238c762b22a8ac07500ee34627afc36f1ebd2e1e27c81f521f9228645084bf170d526e175949b172d14fe942853f0b3548ae9158b96a1c717fca9f488d97c622346d750c981ae28e46364fb3876a0eec1d48d8b2a56366228bd0c90a2d37e61d18cdc9bb3130c8664a0b87d61662446c3a31b4121c61d18d9a8f4331946bc8c628f1f1cd43c6cdd90b9e145a21ac4af21c5035e06b893483ab073c0ea82908413073c10440d781ae11dcaa081bb0f1a1e84a919515087e10d423f80dd1f6654b4438878f2a5e223206dc60b1dbe4e3a06bd541038e1e8423b80d30bfa1804a9d80d705a2284c513843f08fe551450540d7853254ec23b954103761e8406985fd0c02284c5138835087e11fc06d80d714165514094954718d631a46fc80faaa8f2f5c5d3868901f5551609b8d57079e35aaa9dd541037617f408981112a76289c41a847f01b62f0c6358d60aa83550423b84e3144133fe02a8cff06e1550ea048946aa83545406e95412a4611fc43886850f79550606984770f4255042ff920109c650245b8554188ee138c2ff85fd16e22ddc86585a5240226e2a9fc24f03f554f62e78290aa7718045095539864a0b42a9bc5ff008e07fc0ec81fb0c8a388c5f98258aa6b120497a9533a3461c7aa98c601125154be2ba9170aa5b139c3038627003a1d8414787350a2d46268c48512aa570154a8d552987660ee46c55527964a037443a483193d220c40a08a0caa4717f4a914fb38bfe3ecc511552581ba21f2879c5a121e5548e51385fd0c022d5406e8890aa43228c06e8b5eaa3f11fc5ad551d80923212a8dc5ff0c023212a8cc0a521d11f8e20685528f2b034c32285fd0c0250e43ca87e29f67037444547a3aa1616f23d0c55f08ee54543d088cd0f4603744028935257a3eca8b8c5c522e2138aa8bc0dd101154563008924a57b07142714b4d807e4af23efc5d9013e3a6c26747bd8c02222451080dd16991e3630087df0f1a03743de4d9d88ce11946ce55138c3a0b1a16dc28704360b6aa88c4c1224512b630090d686870d0c25683f4aa1f) (q (ReplayFast.packedGroup 6 0x4b43ba82470f7a34ac0488dfd031e09a46bf487190e236a25f8c3e10eea00cc03086750dba2fc46ab8d6108260e541d1951b1ab12fc66c38d608eeb0f8401981eb0192191413e827b04b61dd4031866b22d2302460185fd05a2301414c8beb17e2046c0ae8bee97e330145f58c1101ae31bc27181bb0bfa0b4414c811317fe2fbc9168bf0980b17f41688299024e043408f8c1117de138c6024c098eea4a02602cc6f01f92ffe03a927703163c0c0ab85d50bb617f4168812d02260b1c9d28d8c8eeb19141f081eb04b603242ff85fd072a1d2c2dd85810eea303c6d9826f1a0a016c2a381df27be366414c839d074e362c6d483fd045a014c6208d61055e04b46348d9719791dd62fe85ff072a1d2c2c085bb07c20e8c3ba925d04520ba23bacc191816151c1378bfa87c31dd46fc8bff25061dd494083e118ee30221f0c7751bf24a0c94085ff0c0201540ff81d717f60f8460c85bd193e104c60587070a6a46e48eb921518cd0f863ba8df90bfe01540ff81d717f60ff400d8f5907c2101c938826d18094a0e9418df90eea2ffa941c775181e4a06114922e9bf31dd41148bf9245e17fc2fe83950e9616042dd8ce119d60e8c66e854704de331a65bc04b01e51dd612783e1048e332c1348774992b104c38286ff07c91dd68d08cd687c30f843ba8395192a093c66d8ce12a3637e264ac39517fe33841d183fd180233725ffc3952abe10023bac27b04521dd46709213245e303a3bac3e1019218041148775192a2ffc65b8c091c6e057c0b48df518792ffe2ff805503fe075c1218229245e2ffc1338bfaa467104c864c7071abb475c0334c958c02329466d8bf91c6e057c0b48c2518ff014c079477587c2093c66d804f0192180466c80630062309404880f287c300d41f0824f19c20ebc0318675049e341c67044198a66331a1f0c3490801063660e8d8517dd03ee2ff864504fa465434b8071246503262ff85fd04f637fc0c680c90182030c1f082d1024e0a6407d8ce5189e31fc91686930dba322467040fb8c0217fc64a8011004e0dc406485fd04f60f84093811f09c60e5416882990182063405b87750d6631bc335867522d21b7407d841918d132560c6827b0bfa0f8416882990192030c06087751aba3254631922d0a8a19c4a9486b29abb09ec2fe83e105a20a640648127023e03040c680b70eea0ecc359866b0cea45a436e84e318de03ec6448c688eeb09ec2fe83e105a20a640648127018603040c68c9d219231b43ba86b287c306342ff8dff19a6009c00886011ac254c41b88d5707c20ebc66c47a1853208321f0cc2b1ac103260c685ff1bfe0f84612803101910f860c68033019303242ed85d90202034413d85fd031a017c0c5813105a20a640cb8d5d016e180426f849b072a0f84031928118d119e6827867887c306341ca9564819335740c685ff1bfe1e8408a811b019232bc6468cd3186a05841f047a18bfe37fc0c6802700221e846708c2500624a0c2ff860106e2336c6d5c3af18ef336461547a1816e17fc0c68019003e46540138011004a18040198dab2a620dc43d0874b18d51e862ff85fd0b7616043d08c770cd6497263bc5fd0bfe16048b48c7708060fe263bc5d70baa4f3c14c80f68f4314b463b87a10a8e09bc6285531831a00cc941c39518d536ae0c68033016e357400c801f232a009c008802504fa31a4a98866b22d24a0cab08d9924b236acab484050aea368c107833124f63412ab0c40b078a16f2941c5ff0bfa18041b88d8b250636bc2dd85811b6614b46bc8d990a8e09bc6825531a4ba0632937c39d1b3135766ae818d0bfe37fc05b827b19ca00cc7608299020631b407b85450ce2018c864c18d004e00442ff8601072a0dc46c783af1b513b062fe8ec09abb063423b85ff1bfe006400f8d6f09c6136c9378409080a35740898db9184a31040198d429b7300c406b8d431b32119c6344d5d88ee017c2ff8dff016e009409b8103041a35846698d591aba33d41dc83311955237661a87bd98de035a0c6c011004a09f446e806f031a16ec2ba83d1041e1ef409486851ade36e41378d089adf24d4637c5fd2a6211ec4a647bd9ade09bc67a418d84fa004446e806f04f617fc6ff8019003e175c2ea85fd0c0216f486485b5014e0404ab8818d0ab255841e183c705a2334c6ab8d650a1e24ac4a9847b126d06362de81010032007c01285d50bb619142ec8551041a55d48b895770582048cab4818d1b3a31bc6368c431b6a11b43de4c6f926a119c2318c6eaaef00941068019003e34fc154893518b635642368d66aaeb04042ea85db0bb204bc09282c1032a0342ab8c52d072a02dcab38c73053203dc34986fb2ac215446d0837f06f6119c1968db7079a364aab0c5d50bb61764a8982c3032a048c06850c984f609f446e85bd0032007c01285d50bb6083c864956702060b1c1618c731a7e048c0978dbb188e36dc9b0c46501ad4326ab08025041e09ec46e85d50bb655c4ab990c9020604bc16150c984f60094107956104fa2374ab895730b7a006400f85d50bb645c49b082c7058634fc0918d9d0a6631446848c292192035a6cecc651b3630fc6ce80d6aae717f41688d590a6633d2ab8c5bd004e55baab0c5bd004e5584ab7c40b0725558646e85ff1bfe5584ab7812f19a555be2ff8dff2ac2337446e8019003e) (ReplayFast.packedGroup 6 0x37ac72d4a47872e0e7473548dd9d3e3b723f5cfb716351f7e57a82eb15651ef63de8a5705e62a5a3dec2ef05d62912104ca5905de0bac523415d94aa0bcc54a40fb977e0c1c5e340c9841203240ae8baf0f7a047c096811317462f6c5d380d708ce11945e78bdf00ba03ea3dec20902ba2f0a0c6c5810b79057606485fd04f606341688caf02ba04ac760415d84f617f40c682d1019232bc0888c5b02ba30d402b80d708ce11946ac8d6701f7064407d418d81920634094812f17e232fa0c6c0c9195e06340958d64831b057461a80c9195e015c06b8111019232bc2ea85db18b60b042338465031e35646b380fb881203ea0aec0c90246047465740c9841203242fe860104fa09ec0ae829905a255ac0c6804500de03cc1ca815f1ac21dd60d286599a0e1a921f0c32d2469063613d85fd02ba0a641688c3504520634601816918f1063613d85fd02ba0a641688c35041255ac02b81a104fa091c1278e230086345434287bd1d8204643ef82691aa505760d0820904f608a40c6877502ba55ac5d383e102622e8c1548da5178e2e74123826917750f862ea85db0eea09ec104815d2ad60f8409382c1174e063406486450cb23ecc10587eb00a236023f5c18d04f608240ae956b0c8a3ecc10583e100b6068412d8d110b7a15d45f7819d01f6541c79046598c0232dc0ba815f0fd62eaa0aec3e1024a063446e83e1025e1dd43228bff27be083462d8cd3186a096c0e680b902ba00f4711868b078e0f3432c8d59065a355a5ffc18d11ba0f84097877500b617542ed827d05821f7c0218bfb809210025f7c5fd0c02137c24d47df825e06840378685078e0f341e885bd19a61f7c6b585ff18b635646ab8d6708da315a3efcd3f033a1f7a46ec04717dd1dd61f0820902321aa21f0c1a109c61dd41f08bfb021623746b24bfb83421dd41f0818d0192180409a804501e602445f7864504fa3ecc12d86f303be34442de43e183420f8409c4775834208243ba8bf117b51dd609185fd04f6063416882a9055e06841148bf10eea35fc1238c1897e3138c6b7474b8e960d56205835497df17fc6174355a09e15440148392831b08242ea85db0bfa09ec114818d176e0d546848cf505a2048c08b82c71852314406b8da508ce11945fd8cfd1a16388c6f8874b879216f21aac12f19e90636104818d06aa0f84354c11b17850f8610481a117b6138c5e1810d0f7a2e8a1aac18d0216045c61a81a1031a046427181170f7a35920c6c22906aa1aa40c683e1025e316c6d28125025e30d21f0c12f1805063635483e106aa032413d822917de2fc43a5818d181631946d28c3e831b4f2438387052326471c0c68bf588ce03f25f8c60102460114079815f1806316c6ac8d6121f231d25f7c5d50bb63b043ba812305851aa61f08355041217542ed827b045255ac5d38bcf173a0b0c6d28ba3024e2f6c23380fd0d261b749e48bd687c30d540d082090baa176c32285fd0c0209f413d822900ba0f8416882c70d522e9c5ce8da51746553c09384e317de16ec1378be697df2f6c2de8d3f189a2f7a354c5db0baa09ec2fe835507c20b441638123025e08a43ba81a10c8a06242fe860109c61aa45f78c1d02d2035c440847b11451aa60d084e30f7a1aa42dd826f18951aa60d084e300ba09f411485bd0816494407d8d3f032a1aa23bacc1118da3694621474b981e31046d28c688d53068435480b91b4a2fd46668c128d53313462243e1841217542ed827d04f608a4161956b1806316c6d28c35008a01bc1e1840086ab0d542ed85d7049e091c0f48209048e03243a5805d00e2010c71183c300560cf41fc435587c2176c2eb824f048e07a410480c904f61aa41aa874b84ce2eea1aac07100ae010c711812f00560d541e946a98baa175c2ac85db0586559cab988e887c3091c2dd86a8841317f413d8775048e2fc41688bff055208242dd83e10d53099c1378d3487c333bc1358d0e84132fc413d85fd05a22ffc15582a905321dd412383e100660324114874b0d6619ac33691690d5e1aa4602820904de14b40e7826703e634c4299850f1a6a347c68d840b196930163008c5102ba48b46148c8302ea32da5ffcc0917e22ffc08d8c0504d2317a602cc0917e22ffc0938c0507c230240e885db0baa09ec2fe8bf105a22ffc08d82c700b60a643ba8071006603242ff80b902ba1a2c2a286590ce20cac03183950e96160410585470056013c60f82691af5307e61583a31b1130262ed85d504f617f45f882d117fe046c163812705321dd412383e1006617fc62a8c2d02ba15143388063072a1d2c2c085471a4e0e8c68f4bff97fe09ec2fe8bf105a20a643ba824700be03243008c09183e04cc65b815f02ea30e46438c550fd632a261ccbff187209a46594c398eea017c2fe827b17e22ffc12382d11812307c0998601019232dc0ba815f053209a462f87eb1921307e0868c05185930265ff827b0bfa2fc41688775048e017c0698133055e302427187bc981334ac1338d0897ff09ec2fe8bf105a21dd412380710baa176c13e811f025a044c5ff81b3181246841638d8d09b610246dc8d7f183309a46954c09985a09a460c4bff97e217f413d8113025a047c1688775048e2ffc6218c2d183a31bc604815f02e2307c71c82d3183330e41548267185130266fe818f180b09a461c4bff97e2)))) (q (q (ReplayFast.packedGroup 6 0x7c01281e3014e089c74182691d12083c2b58c828b2b152c76642b99d02099c74182611d0a09b4744826f1d3202dc01281e317da2fac18191a105fe089c14c828d1cfa0c141898595215e0ae43f88e78983b09bc74081df18ad19e61348e830cd6468c07a800704da098c7408e850cf23704942852d0aa2319c746467983be4a149ef85430cf12f7e6088c1d0cd6468c8b480f7000e09c474c83551d1a319c134852d17bd30765f68beb18563a2c19d8063072a0e8c1dd8e8d1d2e151c1c74c11800a000401980f71cfe1a4c93e86fb0a5a319c746855104e23a625ffce8d072a2ffc29a8e81190e105a5ffce8d065a0e548fc40cf851a03340674bf58816078c9288c5497e3344c19e833507f50d460f1826518aa3a120f1c3511b82078c1ca8e9101323a1c0978e9321320eac745435183c63a441a88e8d014a0ee41d78bf11d251cbe1e38c0083c73a440f18e89033206540ce8e7924aa3a543978e9308ca1a2407c472f8e5e30a20f1c1e304da3a02397d2331d210d460f18e8106a239e40cc8392871b0e5c69d435183c63a041a8846d0e5e3a521a8ce91181a37045ff8e91195e078c7408bf506a20e325f8ce331d151e8627d85970aa91cbe0ce839384da3a221c6c29d1d110d460cc8195033a39e492a92591d29078e0f181991d121e8460e81e383c60d421becc131d110d461a88e7883c72fc40f143519b820e3474c837d03ae39fc01980610cd645a41c98e8906a2098c3974393832a0e4c92a80f8871b37041c680331cfe09941358e850aa749a4741438d98221de473d8271032a3a220f1cd15180a2fb45f58135054e0ac42a981e306820df41c686790b85154e60281351d2639e474684670aa64b0449a45539d1a345415882a91a36077c942822706fa14b427d8e991a1e154a68dc1971cf63a2469a8e829a2b08349ef81e31d063a3468a8e791d0e04bc74984671a3606740cb8e891cf634d616988f49a374f7c10681e31d1a345473c8e87025e3a4c2338c0509c224d268ace830332064c0cd81191d1239ec74a8e9305a6118c47a4d0f8132348c74582991d220cb41cb827106f63a2437c8195033a151492a80ff1d290df61078543209e3a346878e97041a041473c837d08da3a540ce8bf106a10df610681051cf23a5c14c820f0a5a03f434985450df619c45f88dc10752018c002837c9a1f083c2a18e97209e3a3410682990a5a3a4c1d281051cf2119c91f80fc9a0f11b41bf4c1185324f7c62b43519d120d4414c87a1a7be33321a8cdc1014a1e8473f80330ef2018473d866b0cda065c8b486eb1d2a03f407b846d08ca001c7468e931c663a2c1a88e908f431e8474c8dc11a1e3a341d48d0700ce3a54335819722d23042687c55124f9341e2368c0d1d211e866e0826b04e209947418e891d0a077c0cc81951cf239ec9348e7f00661e843bc4c2997e237021c9c1df1d06075c73f802100360e4c2a8856b18523a321c9c1df1d06075c73f80290042006cab78e8d08da119c74a8e93081a34fc1c98347016933be0ef8e8303ae39fc0148021003609ac74c8ca91a7e3a542368e8d19671544ab74ca984d63a6412f8e850ad60e4a357c199020d000e14c805f196619ac8d186af1952000c74082a9250a3a24666c2691d05000e1d48533000532ce1d180669953370429683a318ce001463547e3a7be3a0a33cce79180a02c4928829900b6083c296861d195201bc1ca8679026a3cac1e38e8b1d1a0cb41bd86f90a8a48b407e80f71cf611b405b8e950056065c27e87e318a919e61078299025e3a4c7488cb30cf23a32659cbf5195f4f2436e869299533a5c02380492a96514c7458e8705523a2474883ad059201ac57382eb154d324619783e4990f0cb438391b906f614b49428c5784d63a0a397cc571d0915ae04d8099012a15ac6e08c550ce515ae2a88e8d0a863a5c01983a900c619ac2b5867384be3a122b5c0b31cfa3a4404c9169234600cc2968bed17d615ac74683a324b6319c03180070ce21a8c134826b1d123a642a5854f019639e423680f71d2a0a643c982ad860a06a2065c2b5020e032c156456b9d22026c01985471d2e0eec031852d03d619cc33a872f0dba099c74085471d2e0eec2b58c892a9638cc749439384ce3a046438e8d0726083a643c0b11b823a441d18cd90d650e4e014809b072530b62368c2c842b468c6098c5d042a3a34296854306fe0ea474b4c839d0e354473f4c5f81620f242e2438d8792151c914838c98af16ec74b4c5580ae02c4053411382263a1a628c11b1d0d313619d924a98973a1c1578e788b5730e42d58c45988a3a122d5c33123f22ffc19893c90e0a1bfc1f285ab0b763a62622c25f04c209947418e81298a3a6261fc41318730e7c5ff4c1f815e497c6e08c1f0d651d2e0ef81d70e960b7412d4c2d820e39e23a5c1df1d060bfc1348e888a4f102c2de41e383ae004c73f81e30e9601ba0f1c1e303be3a0c0f5809b01623a1412b822b185a0f241e18e970a4e552c45d4c2d805243ea614cd3f2775307e1d1839f1b8204ac7494c1d855e3a1a60cc26f1d010d0e202834298270aa47434c11a45a39ea604c3c3213130160948e8697ff3a4c5f8c12f1d0d2fbe0338dc097bf4a147414bab8e0e104a5d1c1171d0d2c6e8759218952f0f04647408585c202140c44a5988ae3f448774a47948e) (q (ReplayFast.packedGroup 6 0x531c17f4c5189ce184c2e94c4d884e0fc46e4845a98971684a5c421589ea090c3e392db03b2092410a4c4586c214aa61fc5610c0e473216bd1470f061b4c392948505ad30e620287f086830d0487d4c2d804a00a4862837098530b249464c1f88c60de4a998480983b06948c58cc49833163c94882d498270b74a7d4c118186055a603c0c30316055a602c341071d2ffe66a8a5097eb132c7844bf1805208825f7c50304852fb6012801103f91e8688287a115f52fae39a86bf25c214525efc5fb21b12e8e1b5845a96bf16c49ca4abd80a2011c09b4a9784ae40d41fe487388020ff43f8c33707e91fbe0e28d5a8fc71304439477980ee1014936474b8bc217bc160467985be436a190c27b0641078e02d81e28ce704f416984b907be46022f1c4c101ba4bf4225455386be117221ac36508b217ac8cd43938b4e49fa1c4c5a7223d0dfe151846522610d4610d8eea868f169c8a142bba0be025a158c5670a350abe0ce84d484870fc42cf4215a21608920efc02b2172521a089d44916bd032e2f685df057d02de8698280810b470c869921280c30b7c192400380c20a641578e81000645cc73f8ca90fc501860658215000602d41578e810006018474480851d0632a4641408580c23a241578e81022639e40658dc1042a000c05b81df010a39ec3bc802d006639fc12181f880c33a441578e81022639e40658dc104e2304474c80610cd619e499a4085a4ee021411042af819637041578e7f24ba19d436e826f1d323a441308e850b76301c74b42af84c23a141338552842b000c0598e8504c63a2412f8e8304ca3a641308e81022639e40658dc1055e3a34158866b042a1fc42368e93068e3a52158c00301663a141578e8d04c63a241308e81183e320a157c2631d12097c74182651d3209847408c1318b90aae26c843483c7075c626411398a23a4405b81e3020e000c0658dc102263a14059813b055e0aac1c441138196000c1398113016903fe1ca8c008007000c6148e9100b6000c13981e3056249440538bdf1d2e000c13982bb01fe3a3215dc52d019637041dd800304ca3a6420383508563000c158854304ca3a62158ca970007032c6e08e8500063a5c15d837f1d02151c158437f86fe3a1215dce8d0576032c6e08e9107460d442f181e300ee36341c945e397da2fac33985e3182919ce0018e9717da2fac2dd8e990c8e091462b45e386323a1a2a7c3a300c50aee15d83939d020dfe0018e970b7619ca15dc52d06fd000e0658dc1000614b415d8abc86ff032c1588dc08577000c92881e30a6214cc74c8ca31d19000e1bf87ab06fe0aec30e805d00b6157c6fd805905863a340658dc100063a4215dce8706fe0aec02d838987263a021bfc54f1d3230643a5854f1d3249442af81e31b1a0e2474685e31d22032c6e083a924a202dc5f68beb06fe39fc8b981d70c3a31347458c39006a1fba1c4c0b707122e8c0168c1d21e92e8e0658dc11d220eec635474b819637043a58abd85623a021bfc0cb1b820ea401980b703c636f40318e8f0cd610148d18e9506fe341c6258c2c8e97153c339c26f1d31153e92880cb1b82078c748854f014d0d467478c710df619d41a8454f880e3a3c2058e8d18e21bec33a83bb06a32fbc065ce91019619cc2968bf11d1a2e8c74c83511d2e494402b81e30742029c2038c3f1d1e1c1c198953e819719cc5d18e990e963a042a7854b01623a140f18bed17d62af473c826301963a2255ec74b1d020d4474b80b11d0a3a445f88e8d074219cc2968057016e104c38391b906f630e41bf826306623a2c7448e8f009233bc116474b81620984742467397e23a341a88e970ce63a042998ba31d3249440f18c291d0a319c7488abd1d1d19ce928805703c64a141078e83002619cc053806f072a1d2c6028e7d1d22105c384825f0d463a140d48305182919ce058867297e32fd45d18e9917e2102c62f839097eb2e8c74c8bf51d0a15446144bf197463a64205925100ae078c0534ba38b4e16f41a8c351188916ae1e4854724520e421a8d2510b563a641a88e868b573a440f18bf518ce3a342d58e8e86a349441a88d551d163a441e48bfe86a335547458ba31cf204bc749835108ce11947468bf11d290d467488e930756301459684e117e23a342d58e8f080a0d42633c40718a930e61cb8ca6985309847404bdf9d0a2a5e10781df04be3a0a158c2131d223a1c157c299055e0aa415882a71cf22f7c74447f1816e078c2338e79056a041a3e3c4f50a5116de19a8a96868f10341a34435880a10d22b5c597044d0df624e8c1a8577078c3e342b9813643ea07fc5510b85033624e84d6816f009415c820d0ad63a641be8e8d05760ae405b81e317da2fac14c828d0fe214b42a185b70b2a3a5c066842f1cf2135c74a80ff0d261bec68383a11d211fc615c8025041d15ae15c8025041a09c43f88e8886fb0ae42b5837d0572009c1388cb31d311fc660982b88ad70ae4012820c85770ae4012820d05720aec74c827106f90aee15c80b7004a15ac205840d080e3a447468e951d1e1fc4108829918520aec73c846d01fe43dc96142bb804a0ae43f8821117da2fac06682bb056a3a248378ccc98530e8c61c8dc08fe315ac29684071d1e103474a840b1d1a0ae405b802503c6089c74182691d120c0c6cf82991b5a39e22b5c2b90032) (ReplayFast.packedGroup 6 0x14dc29c84c30a69440e170825480bb440c3ce40578f3a017402b85752a9a1e92332c6650f393d0e83e8f42a47b0a1495e4665801a017402b82d109324c5202cc47b0cca1304a61400d8f4a015c02c879d092a04e40dd800d247a1e7229ac5350a66375aaa5c4950f49550e2609550aa83186431a47f5883a1fd2a9fd32f0bd64332a61c47b262d3d0683e8f40a3bb06f4a6151479246254c2b18956974b2e9473791dd213939a62af9128974b2e948a38e689a2334442c050f185120a1c4f04ef386d23bca80dd0f10526174480d553d8af212448de4435891e10d2a99c2870d7e31843a981eb09ca14924dcc9b908f626ba8e5d01d23961632a98c04500dd54be71183fa9ddb550c4684eb19d6205940b18eec9d63000c0b08eb09e97224c2628888985f388c6008c2f07f501ce0398f4aa89351245144eb59d9605a47cb4e6da67e0dc2617c049078601bc15cc33507860ae22d5c04703ae30bc037809b24fa3ad42d58cdf28290e6e1cd8e6ca9fb425c8508397214d479642f814115c53ad602381d7185e49f48f28bf303fe07e47118eb4a42f485c20a4eb5a6a63ad28f2c04724fa075c10694fd008e49f40eb91e49137226c2628890aa5305048ff5217a42e01faa78d0b908b541f683e846d08ca41ea83ed07d08ce4212617cc2f29e2075ca0a927c985f15ec617552388422bc2a87c63b0be2541e217842d0055505602381ff09e65052936c5eb24d953f60eb874f03fd53ee19b8de8a9e3075c023836103fd534e02381fe985f011c61754c589c6064426d50e588a24392a5ad4b509c552e66fa8c7f0a51521602681fea8ff0ddc75145038a06087c2cd546da7da0edc73e5463885e0342873c07521cd514e23294c8a893131451050bfa17642fc966540788fe269a9fdc057008a543a9e7c40d0b814eee87b94c88deb491437a92c2a76f17141fe80ad26b53cfe23184651e7d4e960cb840522ba009c5fe535b87fa0c6c1fc49d393a6273c2d18b9aa6ab19143218cf1049a100429085c4a6a74dd42b6824d0b894ce624a9170a66b07ac630531987e235f2988c2e110214c06a8685eb21f948ae09e922aa5fb123c2a94cb399660c2a97ad2991bdd0b6610b82d8a5c727f4417814113cd43ce2fb90f2a5c3065c8ce52bf8496094c29483f70b3d4af63058f1aa54f21d425f8b349bbf17d46ef5291952e1702946d4f111a94a0e17581368fe3101c3f8528184c20c22713c4db09c6130c7134ebf8dc21e0c1858ebf2655389e0d08ee484af01c412b41379c4e0c2a00cc027002a03ca006c00d0032015c09b5277a7f624327e9c6051e350b5e0a084bf05ad20fe4ea883f01ba28f2111c0550a42327a0e8c1d1044504de079813683a30bac93b41cf83a2073c7e9527785e6210275fc1a11d7d49c697e8dee93af279c8f589d6a4db03446c8525fa3a2172c4c55255a4aa430292dc2e728c9495691f82eb10ad492e2f68d06a47f2bcc2608866a4530d342f1521595ee16a457c520f91f6168447f4df99bf240527fdcffb1629483646b885d01ba2ada8fccab3244621628e6c26d04d23f3a8dfc1eb1e5d466e0b08b96a31f4a6414a518b85d63f628b2c0dd22c90b5613382d4a2cb0bcc8b2518185e644c28bfc421098a11c28a7c0e701de00aa393c4bd0e4d451e1d09556a2870fb4a97422f8b4608ba22cc48f08b130162eb8c04973f46b45cf466f84f619ba89ac02f00c544be24a92bca1eb118c97a50ef85924ce2603c16f180d43ae31c95228327064c8bf443d8b4210f286dd33129f93eb62fc8fac8eaf17e43ab4f7d8b423df2857c5a12621422630493b6803b181c00e506f89164842050c64301413c660768f18a09f168ca3150178bf651fa13bc2dd04ed3ede14594069f67159c9ad4f6981063e32799c335067e116a76ecc0107f93b3602891349d8306c41934de9895e43b21f0c39b07c1291e6f48a47074e0e7c1cc8e589bd337a476083b30756398a760d0890772395a700ce0120a530162ef85ed0bca301274fc0f101d2364274cd2e30bc23d922bec57d06c2148c2ef94d29d2f0da47ca85230bd613e422d8fff26a93a5636682a09d2715e498c4e91841e49f427c85249d1f09ec92482769d1b186497d9173267d3a2e24791e69d130b7ca7d4c2985be30a222cc0ef06ce1162743c20b03d13a1630782eb24424c043274e8386ae1152740c0d328d939fe60083f89cfb17d47994e7b8c32453a73cc2e728ca05847b44e39834209cc91d4df9a41e2e5a6f5c4770409370627385630a6d0c8616e83209b7b03748df4db986e2013c1fe4db383a60d249b9876122ee1d7a6d6c3ed06b60ffa6c6c5a10b4a267a6c3c5f70bf22c9a6b3c22704ad34d627a80971a370d848cd47a38f46171268ac0532a81343e5908df49a0f1e441614cef82825192666c5f9202d32ce89782a0995f182c654c5f52419329e179898e99470a243a944498e1e17ec2248752990717ec3ad86410e721b1c6414c878b4a07bc39a86bf190754f428a4c7189ca171c95f859a98cf090c2f593c498bf4a9c80a4c5da226018262bc54d0b3d006e0ce8c57003631749a98c1a80b700a4a13401b833a103426a819d18ae44e416f8189003616ec27181270651006e0ce840d09ae017402d801b05be067420684af06060b24194918f02f216e413d921a98bb067469f807318af))) (q (ReplayFast.packedGroup 6 0x34c0c1813d2ae61b7e8f98d7285af099c16b8b428a0f18e425642d784ce2bb453282d708ee389a16bc26715da299450882d715560a24283848b1c4d141e43e8b45165627b4a8885e324e216841a48b3b22162d2216bc267168a299455582f305fa0b5cab0850685af16842d28b4913560b5c31c8d5321ad141e1338a1115da2aac17e8a6505e62d146c38b3b0c760b5c6a990d71356559413a8cfa85af28445768a650376498427184c3024e519c900956484cf141c13388df05ae1b7c23b87b110362a9459e8877251646cc35e87c290ef24642fa8141166e16842d287af2af2269a40dc50704ce237c16b86df24a223c417984772006130c27190c30abe1e8a3d8c50710011b7e80a87610ebe1b4c36f87b105e651949458141134a2c8a3d8caa70f62304cab447b1a02a1d843008aa32026260c16e919f29062aa236fc8531d76130c801887485af099ca6188df202a1d8436982d705e643041358eea86ff555c59242d78a0e099c46f82d7202a1d8435f8a9f244627a216bd0150ec221dc42982f32182169c7c286d3103647ac775821b202604f410b887b18ce1f8a16ac2dd233d099e283911f04ce1b7c16a87b1154a11dc305887506fe130c16b864f166a1e0c8d986bf0f87034c3e1437f8512182c52691eb0daa1b6c366878906fe2cb2526c13d0282374c59a47b1a02a2a943b0875f0da64a2ca32887502822cd216ac6df0c16447c5268477227a0b5442f84db09860b5c3278ae30f061ec435f80d3256227da526d0151fb21d843af84c30da6293494594652b0a4792526ca8d2652122c8da46dfa23e28ec5268aa121622a8423b86df21762e5a36fc6df217a2b949954aa19fb237e426181a114c2122c26e426784ce2a84a1f8477223e44f40bd82d588ee0b52593cb2f164d0b5685d82890c160c2c65986e10da60b5289ece27151942ee0d084e29faf47ec9664ae58986136a550c26723822972133d11f1542182c57286290ec21d7c36986c904ce2a92572caa10c16447c80a8fd90ec21d7c26186d30d922b94133c28904cd2b965468fd726512a8688f8a3b149a3f646fc84c30342137c5304679838219e4506c303033a137a4d2c2f3202a1d843698a0d18be4aec68681eb15422692283c5071235297e2d0913c8a0f141c0e088df11e24af452f4aa1842e19ba52fc1c12b01141e88f8a5f15424554ac38ae50512182c2fa8b3d217611dc0768fd12366106c50795890a0e430aac4cb35098a2cb2ac3d5611541561675d94951bf14556550956115492a8648d8aa1223e297c8aa81bb02f656028aac2890c1606ec85d847709ba130c32787830f0a1b4c36682d522a942ee85d95838ec21dac36986e51dd6097c9105581a2de3aea550d11f14be2a7c5528a8d15424ca4a4a8fd8aaff02440c24a5f94c228ecab08a4d14c206ec52e8a5f08f645bc8c5528b85e642f48e891310986519409e8dd2a3a70bcc0a08b370a1a474a283d28b0a0e519a59bc141097e2cda9f2d3df27c955f60e080609b0f0bcc1448611168a2cac6c3841f097a433c398877109d21e0c8e88b491dd6085c638555f81ba3c6aaa6c2f30512181431487610ebe1b4c36482d528954d6617982890c0a42ec3b0875f0da61b24133ceeb04ce0a8259bc77123a247aa591d359166d1f8e3f1886f098212fc591511f8fb229343ec82f3151935f6aaf8d7ca15f0a4485786c30abe1d04aa6911eaaf709fc2e0557985ba452aabbc2e30c8d36ce27386070bea36caabac21b1dfd2a8e42984bf154555aeab588c8aae72aacab291d2aae34e3c95881eb2747034c9d1530b86924c2c808556b83de22c20efcfff03bd55a651d8983257627a29d1d20127464bfaab2d5651421489e1709226aacb07bc4d5543b832a50eaab0c48b240d549e3048ca8a9e3283c59a95271bdd003600694f0a1cf00348734073801a01caa87c00d2a1d541e0069506a4db00349364ecd801a3b328a7c00d229d4ce600693389d3f003474f47a3801a1e8a74bc00d1d2d315e0068c568ef300343bc4c2d801a30b2975c00d25d536460068d9098bb003462e4d37801a34da0efc00d03bd1ede00687b69ff300347fc47e9801a1fa2a8cc00d2a3145c60069170a01f0034807550b801a542a0dbc00d036d08b6006822ca9e70034a794fcd801a3f32862c00d21891a5e0068696a32b00348ca4ebd801a3af20dfc00d037d34fe0068d3ea227003488950e9801a43a2053c00d014d00ae006802aa173003485c555f98021572aabc4c110e932c665884b6aa9f0c2410b827325b155362d3858caa970b7c6685525892e481aa61d43f08ee4842a56c3df25ad4dce96b8580a62b4c540494c9989b6138ca4e80ab19324d6c98ac01521d93f2e27d8fca8fc712f43f152bd88ee138a8e0c47b14bd42d62b0891e954311ec5504c3f9b72442a5fbc5f10a9b00342a649edaa4a2caa3d8c477236605ea1c9c21707251eae1ac84548f4f003404892ff04fa48040c3807329ce0fac1f486f7004a27b23d2c20b29591e76196834e801b00343d281c70d0a1e723ccc287187d199616f91c086670e341bc8333088514e61ce8fa08a6b130c85a405d838e1a1202bc2e717ee42da006c00d2a961e72006c7a5001a199416687b100ae1eac02e87a70ac21e649b9876b0dca1d9c39f84e70c0e1e7434281a1061a09cc2e085a709b6) (q (ReplayFast.packedGroup 6 0x190c32281e10c9200649fd8cb88c9304143108f228a9701ac2288425059249442af85c5222606c48ab8105057a154430e82c105160a3419186450c863b5c614854b003231fc9fd83d68a97157c0358425059249442e29113036204148948c291e564fd40984471aa2e24a2228c55f00d6103c89482c90a96026417c81b1020a460c1919157057a1d2c76b86430aa21924077847100de1142238c48f08e11926098813508b6123c84c4595a44a49442af91130b89152e928854b00d5155e928854b8abe16f42e285b5222511462af85bd0b6a171413f845905f244a49288451080230844b6914c88a3180430e805308a20d64a758fcd0632165415f4549884e372222cd251014d0e1698a93b686cf168445f4341a7f2233a15ac09928b10a0e16e8e8e82f311f449b40838c0218ec21385f080d70a0c928838500d606741a0939480d70e141418083091e49442af939500d6082c1aa82b505520d9c1e9818f06ae453c09a406b8506020c1c293950b6a123c928855f08b201ac1ed81791bf63644036810301ce2a8405344598506020c1c2861d0abe0d9c0ca8dd30f4252321eccbd5173d0e161418083091e49442af91570b6a0d9c082838526da0f4c843835729d6082c2a5836a86cf0a0c04191570b6a123c928855f014e01b41af83dc80d7123c035836707b10e161c283552a2617bc22c8fcc88e70d7c1e944718c0249442af83d326da0d5c3db43e194ca00aa1b5c60121721eda1a0c5b50681020e04184c3050649448ab85a70b6a0d041b58387892a53121b5d48b04090d0626a912f014d020e14185570d760d0404184fb0b624cba041c34105060dac2a4820b0aae181414c9251070e020c3f782730c521dac372875f0e321d8438786bf164611c4463890708e62a34794864918c23f641f0850d0fbd2c8e238923e8fdf157c2e185a708e749542394471a4422a32041c47101050e1e1f4838681073e7405380831ed20fb401546498c521dac37286491e520c247fd4471820a11c2212c5b522ad0d06141855706d6455c2d38341084a0812207c5b10b790e1e2da8387081d0dae2af836a88e7430454693ed05d63fea238c14f033d1096262893e87c3554420e9317084a11c423980f721ee0f822abc55f29160dae912836a8a930a0c2af855706d6522c2a486bb85ca157c80c90c08a930a0c30e92510abe152403587ef0d760afa2a4c2830c3a157c2a48dfb15360f6a2a4c5490c760a0c9288385275a2c8c2ed8fcd06c6191c7b4932d08012c8e1b982830c0a157c2ab836b291618a43af87190c3a0b1c54d80f502060f7459185a7068211d44944b238abe49442aa83631b211526141855f0aae49442a4806d00d6029c08295130fdf37ec1c28fcc8a930a0c2af855706d6522c8ab9251275a15246fd83850fde3f340568f8c8a9318742af8a9b0a9227a66bf826d1a11152630e8a9b07b62f741c2861d058e152408184308fdf157c30e87a105060e142ab9251014e0414a898fcd0b8a0a041b1808f07f512de5ab933086d7494424a87ef2582029a1a0c90721820bac47a4283896e2c8c8ab85a70b6a0d042f7828d05160a0c26184cd09aa08140cb847714ca115411684b885070d04145828d050617bc8ab86050b4e2c8c25b9277168611dc10290c1165a0bac7fb89e92572034c22d836b04592d0e1a085ef22ae12dc5a1845509fb0cd4a124341a2ae169c59184b70c021874928834109861334102863b084e11dc27e85f08683455c2da85a7164612dc300861d06822d0c23b820521822cb4172863b084e165454d4b43896e49442af8b4302f2082c5a2cb3708ae11541ac914e966f10a459b90b89687494427e4341a84a10a419a834108a92cde8a7836b08b913f627f84fc966713540cb84b8965f17ac74f84568683180460090fb06823fdc00a8f33002e05648b68b2d1c6113f62f584fd229e115a591c4b715c7122c50844b795da455c2d38b2315c5020e25b814f0106029a596d5891657159c4a3408387fa12cc04195069647455c2d38aed040a130c30292770abe171471c84de84b30954a42825895db293448b847b12292b962b388fa95c749dc8608ac585d623e2553c4bd15892a8e0649196954306549364a8d90ae483c9f6496992d2235a532d11708ad29362b38a1d88fe24aa508d2510abe45c24f9cecd08b527a64f4856713e527b608a84de8aaf16d41c3855683bf03b40ef49ab8ace4f824d3c4c110712696262932a930712fca94476989821da243bc4c1097a225240dc48723cd1f0e0a894628f630be40534743883a03748c784448e534b3436cd3dd29550b5e97f94e722fa0154aad420384ce299416b87b116862aac5a2906f10fa0a242fb8b2b098228444f68203135655942d28d4e84071b6459d82dd0c76191c2eb85d50bb2284414485f705e6184491186bd0d8e42f436491d1054247ac6868203027a085c25a84b90cde2ccc26183df03d610746288653215e2d1c2d38d7d16911b6614485f70c22050420f91eb0daa1b643a1872909ce13a43e18efa8f63099c3d88b428f872d1ca568b488f630b5c1338b450f8655843d847c3955619e450881c105be299417987c32ae604f450e81828f8718ec0e08d7321ae17645fa83028f63099c5958aab05ae28440e08b3b0f624af493847b184ce2d1455582d71422070416f8a6505e6) (ReplayFast.packedGroup 6 0x75c3109251149a025c9ba806b0abe343c59082d10b7a16d42e29197223a3154083813083af29349ba81eb00d608f473481d714ba2ca44d1862314ba4e3c50446238d7a47441a88a9e83af08f45268621012e01ac2af85bd0b4e075c23b8623142221d45078a6122ca2a9211ece690479132e23e8924847b132c526937500d6157c0f588e1125e22cc479860505e60d442d1821b0dae1b6c34a8789047a4ea432644cb9cd2132a2abc4c11091132e23f81d780d62934310809727d20d249ba81eb15da01542ff855f03f238c40eb93b70b7a17142ab8c0107ee16d47148ce309962a82718d36311a12bb647588ab0ff6168c260877701ba230a526caed149a38e47348e311bf5099e31082669ccb01ac46f4e319c6249da71cc06b0c42159c1334e31a02a1d7c177876b0dca1b244698dfda502512a6fdc06b11cd2936035862104ce29346f5c06b0c42099c2b381e11bd6234c4a888bb05e6086c89090149bd701ac46f856711cd361e09081270645353e1b4852a9a1318243038a249a0f26bc25e89bc99f70d6c2914cb981120ff2659c04d00a206220dbc1b703112e7e27992fb066a509a4d3c9a7142d032e1ae80ca964b0da42914abd89ca40ca1e9d50709650dbe9c284c3293d0c3e88283d2849f0c3c32340cb89e60dbc1b5406b80d6157c218806b0abe032c2de85c5049e0a0482f92f106ff13d468d424f8abe01ac12780cb819601ac928855f06fe3e5411a8abd1b862ba685c914f20112b962068fec957b032c2af85bd0b4e17141bf906f223a137c27184c31bd52a8632b84de93e7132c26f423580220dbc11a855f1f2a17fc92885230bd617942ef89f28e9f0ea41d08de686ff01ac2af843106fd147e0d98130886317fc2de85c50862147c203940b1f1209348cf451f84f60ff4a7f8c8a8863171413d85bd0bfe4fa49ba85b526a60d6c3238ae505490dfe03580cb0c42025c1bf855f0b7a28442e2896d276e169c23b8f890b660fc47488bf30a3e1d3c68784308e9f041426b89ec8a3f49e48b7820488630af4275813086ff4dd48b093e926ea0154279861d0bfe49442af94271f9a082c2de85c5276e543c2d885b5238638a20eec2c905f2041415e40cb81960774035430b95fe11ec57942c3a6ce2202127cd1b0bbe17942f583610ede311482f85ff225216f4a05942108163d6a0eecd1b0bbe17942f5855f06c21dbc622905f0bfe07741ee83d32842100412785c3081616e20eecd1b09ee157c622905f24a20b0c0ee812f1eb655bc2de42c39a3613e427b905f06c2040c08c802b1eb601349ea83fa83bb17b40ee4235a4a2157c295852506de3fe20eec5df05850346295835b2189032e2af82350616188403580970e9e2d5c065836d157a08d428f943f202a1d84387835b0692126c2ff92510abe2f740688103056600ac0ee91df03ea106c218824315420dfc2218ae916510346310806b012e1d3c5ab80cb06da2af411a8b2524a20d6c7e6943f0936157c099927d01a2178416382e5031e43046fe91fa81a32af4164862100d6025c3a78b5701960db4592849b026650fc80a875f217a49441ad8fcd0abe32cc6e1802b01a22e7c0c59141233932ce93c85c4846b2af4164925100d6032c1ad836d1f9a18845ab849b0e9e025c2af8525218a3e242f58103164a03445cf813300de02c411a4b9f8abe062c7818dfd04692c96310943f202a1d8438791630692126c2af80d3024605dc1bf844b12292ba69f685a313452af6928806b01960d6c1b68fcd0e9e458c3108b57012e157c55e830b0c42126c2af8177122e2454400876911912af62ff92510abe149486285eb0bca177c0818d0686172fcc2e242c39d220b0a065c74f00d6157c2918c050bbe17b42f285eb0a5607ac3b7862116ae50fc24d86050bfe49440658ff90206341c55e830b00de02a4200430b9a0e0b24732830a957b034c0918e6526ae283a065c74f00d6157c2918c050bbe17b42f285eb0ede14ac3108b57287e126c04b85ff00a2011c0fb8e6501962af480a87610e1e0c2c0828ae9099a510426a4ae98c4250fc5928d7109690c2e80a876b0dca04cc0d09151058e0b941858ae921812af602380510abe2af409d81050396447411a40cb8abe14ac02380510a460b2409d927d01960c5c2e24b57a4a2157c5a1cf9506d23bcc2918b2d89f2453a592d4f116492a862b289488e9f1874310806b27d20da4a1f849b26ea157c279835b284e16ac5ee85ff00aa4944105802b29aa2a8404b94d90e9e2c8e04d80a503951d3e03593e926ea01541ad92510c3a157c279942704163f343108369287e126c2d585ff2a1e43ec3a785a702ee56241024ae597fa0bfc2e283fd049e465a550d3e926ea0154279861d0abe0d6ca13820b225207e2439c5bd10e64eda53ed0150ed61b943b086d305d6317c53e9220951b0bac9a7496d8b7a4dac9db48738b4e4b9a3f7c5a50b422742324c477142101ae03583850c921f7e24a8a108d774a1493e82548c9301ac2cad479128d152e16f93d088a31d2c3c84425835a0c8a1c2cfb3216a3ecc48e41e783ce16720f0cae511e101ae035855f03c20be42ca41e18abe01ac207912924a21714614827f03c2071c2de84df081a43a4265838510e5078630e806b0592157c22885c504fe30a431092510a96109405381b1020a0c8c76b82c1057a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c0408f99061618943b08f9da47e2c442fa93689f33020424786cf061e106c2ba89e700162c4a754c5a1195126562578197234908d611a8ca313292af6387841d262e2af43a94e9d86920a6c9f48a029947524457f49959946020411a81bb132a5244305843302f618943b0873524023aa24cac0d3132939c673889f6932b182c04085f50c4e1d8435f8e9d25622654500841d09d2279c3a94e9d8c161afc3a392b1140227ec23d8e9c9947020411a9491194655840bd4ca38c16328c75386250ec21cd47544ea783764802651c60b01a603b477a89f8846b08d46518aff8c42025a11acca30102182c11a830b0c4a1d7c5798aff083a417c58984ed1c5627fa651c2350102182c18586250ec217d45798aff162210742748ca3152908d611a9461216508d675380ed1c5e07ac11a4ea78102182c31287610e8e1afc39a8b111ff613a480e9341069207ac2c88ea69bf707ac9804889911212fc5b5499593f626546fd8b009f1b4ac45004f698af647b27b1c1f50a51279e14289e69e47189c3b085f509d24f643a983491e45015e9c788bf00ae23fa7adc8e118f61fea7aad2f9012d3cae23a901c9e47106c95b4f0383d638ba779c6bf271e3a5c9584ed78af63112074c0f101d23fe2762ce2f21fa03c40748f7f1ff13aae30586250b421d7c142941f086e2412754c90d099e4d024f3c28913cd3a9e4ff939113313a762d08e9c85371074305829a9d3b4a9427493ef08eb07ac1a48590853713b400583770a760a6c23a4e9783d6034c717433f871e0cfc22a4e8f89164462746c5fb23191e9e17087a69d070b748ee4385870a451a734c60f22fd30b60108c2c8f4b13fc3d24e65832a467267dc33921c92a2604d8a8889ef13dc67d4e638852521a72bd1bb0022028c321863b00860114a774e398bf645da718c56f1d19340e0198d0298a317dc6284c2d802630b252cc42b14b138ae2fd93b09a1f343c4e64e299efe3a5a544c09f2a3125f60408a89296e25f22c8d2270b22412a6fdc285209d37e631587610d7e1cd4274930b203937ae8269059072e419a687d407135d06fe0df8182969749448b844378bea13a49ec84370cc129a643f84bf1695210e42184c1097a211a421ca69097e210a671c869097e2c2262ac817097e261a5aeca6d18f6212a5abcaef18f6218a595c85d09822ada574d52315dd2a962fa875919521cdc2e386090c16144c53a41078272041c357430196ba130444f41e181ba554209dd39b14d9041e09d80c10271020604081070abe123c187419f891e115c2478e83229d05360d08df88103041c18081e1012201ac2af912905fa2ba40af8229072a1884168903b1d8a51f40404101829a04040cf455798c24e3c5224301860211dc508948a86032a942ab806b03c2157c8948213014a0c04310806b05a22ba4860826f1fb52ca60648646954b50342abc10720be041c3ef8b292916157c57490c10b4e4e5c574948b00d61814314876b0dca155c1848ffb15492ca673481e08387070c13f806d01692b8e1ba94b090af3aac74e8ea91ea9155e2ab923f1f32215a535c60b275d25b67fe8b8483c307844b681070abe31147a2944d1a3507864b68107292207842ca496d8abe07844b649d7a5c6275a324c35f291a10049ea941c88df15844874235a6c627fa0f0c23503c2518408341e1820e417c0f043478bfe434a0f0c235020e5244a458107046a52440f08ae90abe430480a87610ed61b4c372834700d623bc45c8a5506a22c520f0d251046a0784083855f272a171486a85a70b6a444c0d682df08de18ec784814f0c8e0abc1918fab096f07ec7768ce488df1814314875f217a12dc8608aa705e611ba0f0c1e1020e524411a41bd8132026c0de830318b90786083905f272a169ca4581e115c6482a0f0c06b03c21924576928714fd155e2ab8a6a963306d44f94aed95da25ec2d0897c95db168c2d28a88954b522c9f6499b9b1a266c58c405180a200aa324caa503c2086c3244ae980d61a3a412c825281d2b8e86082f3241d2a9603588da9037123c8f04549936a26c42d18b62846b041c82f81070a9208d43fb84c1116622e42438a10846b041c11a8aa51016130425f892b128e206c4a04aa5820e2a9423b92bb0ff21304465848711a12a962af8a11061e08f611e8928846b041c035855f0ff6130411a88e5090e0c3a2a4c549154a0d9c45d4aa58b4616944a845498a92192430581070abe3ca423b8a11061e522a324c06b11551526083855f27da11dc508830f0a9223448db82852246202c06e892a8a9307842a48234861f0d7ca4691e7061d152603588c31c56239a237c06b11c908d603588e083c301ac4754107820e2d5c23741078a92041c11a81e128a108d6083928c83c32a94324823503c23992552c235123526ae26080dd253508d611a85498c42025c237c107070908d6083928d020e5144083806b0aca11fc474860b0c521d8435f922310190786789880082f315248d9410782f22b8c08341799236041c928855f135611bc0bc8dc31f2a08d457441798ace37ec0f0817926b111be2af846f165529367b18ea71cae0eb47314a09a6a239141d490529357157c4d5846f88de041a4d5cdeb08ee28444d549a38c0a1932265c4cb1229188e35e86c92211041e526855f0862041a11ec4c11011075e347864c820f) (ReplayFast.packedGroup 6 0xa747f34ad596622e045b484791691041e083832295a300c40178002949b29345d24a7197b22f341cb8bd0941328245384a5d9c02297499b8e44954b11b482d4a719c96419c1d190588e171c2c3864a678ade4b2252ed31b072e38fa52dce17201a3852528c63b255129267178f7f06d22ec4200804d001a2e1c049809b07ea443a50ac4db07f253148d2497d89b6138c2ba87a292ef13b42d493cb08c614da4bac45d1c1652d4a629158906725d441b84bd106525d626084bf1429201e40384bd1005218643084bf15e1163639a8747203a51742c6488390ee2d6425f8882909f2d3c260888a9083227c25f8b848ed3202425f893e8e03450c7e641679dfe0cbc380415182a200aa0a6c60927c5015e4ce919b23f9002e005805702ce296c3b4884f11ae0204901876b0dca053423b84e309b60684261830d27ba375a0a6d39314e2122c271814d14911da631081670fa2059c0dd800b00ae235c4be82e10122137c200818529f6539a09dc47f2725015e420813b0016015c31f80810c0a189c7ad876080af1814040800b0276210473e85a300ae20544ba895b0ed225da02bc00b0276210404086270ec21c3c35f875f00ae188416884310af615b45288a5d13ba21148058a3e94bb15ec2ff847b083a554498b883f069210047118bc519e214a42728e8d118529465338a6f14ba13b42d490889083059c6518056886b293c56894371082189406e87610e1e293caa88a50827718840b3848b086a015e56a800b13c6295c02b863f02ce020453a86090c4e1d8435f8aa502762d740dd8ae715d325ec53e8a4495cf4804069935c954b2b54552816695ab1814040862727b21d841a4874710c752044314ad1949e11ec52840578102002c02b8ad11cfa16844f1884b14da04ec9bf4ad18102002c0b3805703762b444f18a7514da04ec8158fad01a648045764ad18b4232a4a4886090bea52ec6258a6680af002c04081670916015c2d08aa58916138c0d0800b14ae02043de813680af32a430489dd1bbe034c02b845c943b212425f8a7890db3dfc71790fd01ce03bc7fc41678016239202bc3491549002e005816711ae182c04086270ec21afc3b586e50da6015c4884167943a002c305808111ae0a140b38ad110da3c6c906860b2b06189a436c00b11ae28740b38ad1050a182c0408ae910d92b46142860b010202f423b8f1b1d2e4d8a0b3c00b11ae0a1450e860b0102244478d8167101e037449741678c16020431387610da6235c1428f1b01a6036c31085f525fa203c568848b25aa402422e841b06921d4c101816715ce14245bd8ad508fa39e20b3c4bf02ce496c5644ad191ae0a1430580810c4e1d843698f1b0c42080c99d8e7915a12ba6aaf8af895cf02045524abd9c46097250ec00b0c16020450e86270ec21dac35f86e52ae2235a50ec621143a06ec3e894910122100490084e329ce0cdc68a4a1d80162c524fdce231c41035626080d488eb13a49ec84752681279e9f584e290d72d6c25e8b8290c716341358efe90bf2e0c25f889c886b02f4ab0836905a210d422e4851953e11f455647d1a922025a3cdc0971a363b5c27c8f451eaa07e2353ce231aaa097221ac43508010b5e30586270ec21afc95880d31e06036a14dd37d142d08d650e8b268017182c00580810c4e1dac372875f217a1ca2050c09105ae45f40508b2883e703b475340d5897a219205ecf7f170e2cdca86400b817a07cc11a860b0102189c3b086bf0016035414d85a3120a31ec3ff429b92be2064911899281ab08d404081f3017a002c24586a70bce109c64c914a8017182c31387610d7e1884168800b120a03543cd89fa81ab182c313800b120a1d7c38c87670e7e1d842fa841d08f61f4406a84c1105e0a6c428856d2a651f4624a857b20d9002e30586270ec21afc2458f6910be002c23e87d113f5217e35f89f70fa337ec9c7400b93ce122c836856d0d4e106c2f5800b1ebe1f445c390b88d4f122ca864441892a1a141fc84db084710141c1430ba7aa0f520f6d4a915d102f618582350102182c31387610e6a1afc0f680bd084639c44fc442382f63aaa0f6ca0110d2488c57a40bd872a182c31387610b424f6435380bd13f627e423d84411e5102f630593d90c4e1d8439a9341008213a42d0875f0bea0a140f68caf0ea62d5c21b80bd08464432353c70f1bb620bc4fd954313f10c2e0f98235061514d6274851328561982185c0810616182c31387610e4a122c35380d325aa115c22e841b06924f645808a0115ce2c24671847d283e40442c3853509b51a9e30586270ec21afc2fa8f8d256216849ec882f0e620d2425f91e113f90c2e04092fd0c16189c3b086bf01a63e344f38f2283e70c2c11a808121662af4353923f01ab182c312875f0e321d9c39f87610e1e03544fd89f713f23a7488340d58a0a182c312875f0e321d9c39f87610d7e17d4958938f0e6207ac01e85a326ea0a6c91180d515be2bbc57b84ed06ee07cc715429b90be218c430829b10d51a9e55e88c70102182c85986251de61d820f9c53b084649ec0ea86a703e52af6040860b216618943b08f9d13fe02048598df9162110d66109187184634ba185c2350c1602042fa8f990af610d418586250ec248fc62281eb1db627ec4fc89e715791e6e9118862886b10d48ea80ef01ce1e6c7fc4f99846a)) (q (ReplayFast.packedGroup 6 0x1d843698a8301b607ac33782171dd623fa4bac1b51f0a169c91b82e5104f071c6b948158dce44fa3dfc35f12e906d60ad87bf102a14144138b19036a271c73e48158f7e056c40a92030ec21afc3af8827163226d463d8979251626ba4dac50512d22bb4911928b13692c6690187610da652dc46b835113c1209e4c494b713e120560ad92030ec21cd440a47bf82b6480c3b087350f7e169c34b881524061d8436985f70a0a209c72c92f7028247ac5764827a4061d843698e59097e404c73e85a113192056282879f2682235ca5b88268f7f375c2618f4e8d2f2c64928957b0b824d6c1f4911286c7090c79c821f2a0d0ac6047836325b506d64de84bf1045056e0da82dd0c72452c0ad92030ec21b4c35f88d111ca036c0f5866f042e3bac47992230ff906d60ad92030ec217dc0da87310562502486542b1a4061d8439a93fd134e109c79c8e0b189906d690187610da614142d281b51156036c78e879e836b16944b3815b82b606d42d88f84836b056c28292510c4209ec2e28e71092a16020adc63924061d8439a85051e4620545af84fb0b622bec96b957b0f7e4cbc2e083eb04ce088434b8013004a06d4a62809302b610046f183491a2a1804158831911ba1e7a40ad2030ec217dc79187310c42141440a84bf0156233c9fc90ca81570fc41fe910b276e4d6c0558e970b0120567918505102a1e7ca5b91f110753d562138f39a65e4334794c5a729d925f64be88329e4714142d288151156480c3b086d31e3a036c4544f1d9e3a22b278fc40522253c7677591eb042e04f40a08c670681205640a88130f3e036a787c34d1c9907260da81c892eb121c4ba4ee5898a47fc0b08ee49e071d843b586bf0da61b9402b4effa3fa318406985091d1a106c8044efd81ba0a5c2888ed49de713ec3db4ed3842e537a75fc0dd1bbd25f6a5b881c89ff49444be428b89fe0a2a3d5c601233d10a621487aa93a317dc8c4496b85d63afa0dbd439036d257627a92be8e8713043a14085a1c602124adc47f1cf11e664c6879913a1236e142828711b51fd64ad895d12d6258c4b0828909ce17d423d87f497eb4a8ca958bf49da34c4c91b4a5f9f0a169c52f4deb8b4e4ab25c0cc0117010c7618e8e709a1f4acc9934beb8ac223548db88e8968322ec2b088bc92eb47844ba49b39dda146c8fa8a3324061d84a5b8beb087e26ca596c621288e52dc687406183720182526ca4d025e37aa556c47f26112146428847b29c529461708a50819717fc31d9297084e47847db80ca87a708b41e945f18bfe17c4596845694274cec5a0487f95de1dac37287610da61afc509887f00ae2ab2755c4211d1903a62f580e908b53a862f585e5249529662138a5881e3004407894ee9d0f5354a5c48579d4209b442b428b85163a1a753d3cf09a92ec616492c494b329645d84e9d899a41ac82a90631c8e0e8cac44e978796138a74ac3cb09b539e606e929d1dfa189273bc0dd28ea488a739c0b1213201bc24580ef08b939c62e084e3298a07260e48d3699db451491142e985d233b2737ca91223e0ddc1044a21944211f45074e6b8366071469b4e5f8796126a72ec77907f9396e7d380969cb3238c4a188b706a223da72ac41d1009393623f837497ef157c7c48080939718e45fb49c7939616844e34e3b8252138a6bec4fb1af92dfe2ba85c29663085c1ef8d188ae315c45984a8b883e52ba53bc42128d129265248a770c262a2a524c6150c2e2dfa493d1791491201e40384bf0982249a70ed48b1299385e2af876f010101562e091c324d2100402a8b2886770cec2944b9b8026024a4e7c9cf1735153e019854e86770cec7264e0faa02024a705c4e520092fc669b859a8a9b15345f8802a9c033804aa349ad89ca486a40ec81d098212fc4d64e018bd63a6a185c30b07f128fe51e847b147d37ee92d8ded216d37e61e5910a903b207425e882082bb3efc0ae4ded842e04f46334d259e3e37b24c9cd25132514e67078f1d075e14e26f3c35f0801374626185a72a7d2fd65fa80a683a307445478a9100b223b2656d1db195a16621dbc3b71ba1378e200955b26b5376e93585bc910b11e44424887897a13044434ce3a15a34ba66ac38309c5273e56b821b139d1dde6578a7e88771d6c3bb92890e7210ea622c50117e32fc46224bff8c22193474a878495232ffc1798cd515212cf659e951f17291f363e683bb1cee399a1cdc39b27e6338c84a839f211d0e6ea7e839b21220e848454ce387560e6484e48619caa420c1d1907e81ab03544304a8f951e0bac1778a3c9953420472983a320f5328e2fb936499334bcc8ed81e69897150c2cd4c4587de167a5d8d43d09692d76a758400876f2d7476943b597620ed41de83b1076e3962610d1db25e6437a5ecd31f1e1e0e747884bcd9bc6379a5d8c3b517620ecc1d58e6e9763397c1dc9094974b009c1b84b279c7640c41d1902e876b2c9c1da83ad075e39ca1dace6b076a429a5c3c5b125ae4f9457d4b818b623f2a5b4c4f90a512d761dc83a31da12d3e600926b21bd14c65a78e208a5f14bc298853320b514be7ef852f1fd52d6e6008a5c96af2bec93f8580969f3f7c1d18fe2966330042a090de8cb7397432d8e669653166c2ce80770a992c9e84b90910776396a57ace1d1f920e8c7e34ae780a60dc22a8c55124d50a76ac4903f1e72) (q (ReplayFast.packedGroup 6 0x5d4099429b803604041b18505053616944e343638c0a18943b0873506c64d0446b94b70f310d8e2828eec853714143029263136508fe075947083d30fc404383fc835b134c8bd8a0a820302ac8889547037a040483a8061035a1de4a858598835b02ac00d9111020241d4aa381bd21aa0d8c0cb93c5099904060558505003607ec16f919f02023bb46694101820202ac181819505be006c8cf85051f560a6c25b410181564444aa381bd00c2127c0559111035a006c03093d304e6023403c9547037a14140fd82df233e176c86a815f06460d8c080854d03d2085c11f8b2d072a3bb4652877519c108fe0558505096e3eac11f813d0c561d843698c871ed6262211fc62b0ec21814866850503f608fc5af87f5289251cc673423f8e1e1ad428282670f56169411f4363a222551c69b8a0b18b906b60558363060606b40ca94c686c702ac8889547037a0b7c8cf806106c6127e0d68d371416444a1b1c50503f6006c05582df060a057c0c483230246361c1b1829b937252dc14d436399ca32fc5ed80330f71006e05581c109c6137c23b84c300360d8c3158761086b321c21a446f98c2263221ac8ad1d7622aa00dc0911ae6006c7c243638156070427184770c0a18943b0873509be4a8c16f836311ae19e42c6901d1f56169c1a481970b823c7c1fc43638382138c86a911109be4a8c16f81bd0cf22fd47d58197093e2fc2180c0291fe9092ea5b898483a30b7441b419fa2ce37443bf415b891e2cdc0cf40ab83a2159c282826702b6002c5af815b03a2159c28282670016140412583630ac211bc05587df159e15842fb91d3170902ae2b086210bee14141f8948d01560c045678dfb0daa1b6c88a86410a1a3182055c15301550d8e0e885670a0a099c0ad8561086a0d8a280c24b03a210d42b3850504ce056c00588090ac228445af84772a9a216a21ac15b0ac2159c2828267086a002c28083f10b862874521815d14f254a453945c394222d7c3df8477272629ba280c56100164b5c474443580162d7c426424b82b607442b385610a0a099c1b1824b0016159c2828267086a15842af850113fe28cc2d885c3289209cc98245018ace14141338561001628448ab8b5f08ee169c85f8a02886b15841f892d7291a0fe450d834900b228921b1c00b16be2792125c00b16be20ea0e8c15b049607441b192030ed61b940ad815d246e10d4224c265061110d654a8a5510ce2c1c0a0875c86c7181431387610da628a40ae89e1107233bc4f842b181ba3d2a0e8c15b0496002c1f881d11fee130c0ae90c283a3056c310824b0016192404e85010562442c1a481d106c6430c2f58dd8863b4b346e887e484970c743df864902b6002c30281530c4e092c0ad800b13261814313875f217a054c3108505086a06342d384488e53139c8444449a8522a4491b444186ee11f473444358c0a189c3b586e50ebe42f43b086d30d7e056c21a872916162a4c77f8db2886b211c529424b8ed61b943af90bd0ec21b4c12589d70e5227544d289dc863b18140ad800b0c92264c0a9862712ce1d843af876b0d7e1b4c85e86e5063a20ac21a87290c4e1d7c85e815b108639f4220887f134a28f2220c761088211ec51f8f03108911063878def06ea20fc2888c5e886b189c3af876102b617dc06a81ed0e6225e421a80db0a221424224431d8ed61b943af90bd0ec21b4c0ad800b1326054c3f1831d13ae110402c872913b911061a48440932718e42d88afb0b82264606482450c8d259e0ad800b0c92054c31388230ed61b943af90bd0ec21c3c282826712ce3c3c547887f084225e418482730b82169ca14497995ee293c2738e2a92cf189c3b586e50ebe42f43b086d30d7e20ae0ad882b0e52211a4b2c5810b89211e5208057108d20ae5788a5324462192411c76b0dca1d7c85e87610e1e092c3f18f0f13b21ca44fb47e38ed61b943af90bd13f21ca44ed424b8ed61b943af90bd13be1ca44fe4153a4a20fc441b910b07fa013c0448251049617046338c5702a634da3d5c9611e1e2592324c7ab02b6181432486270ec2002c3f1815b0c4e1dac372875f217a25e439489988fc71cd42d294b7202620ac9fe47ab8c0a192431387610d7e1eac4bc882312ce488c4d7450182b6002c28285008f571694a5b89a68c9319240ad800b05c61eaa324c7e30c9125f624a84da8fc7480c3b586e50ec2056c2828621001602ac4be9013092a138c26d81a10986375c2d385c104e60c3445740ab96be02aa324c15b00161f8c32489738b6213ec96b85c1265e0fac8cb911d1b611f8e0ad800b0a0a189c3b0875f0ed642f437285010fc6404c4b98729132114061f8910b1b7214042168f388c93056c00586490c4e25f43b08e7d136a1c3c80985bd0b8a169c1398dd70986136c26f8477034248ec4c949b58a0a18842c046498c421414055415b82b6157c894815b0102159c2af8505136a099c5af8648936b056c4da815b0102157c1f885c504fe4d6a4dac0810abe14142078b41100e2faa4d6c5a70b19269e4d38caf13c120de1f893070bb2175c25984b9265e065c65c8d3683933ab47c281c9141a35ca415c42707e23134a968349004a26b4289431d8bee20b44158837107620d41448a76836b0c74271415ba406056c0da82dd0cde1d9a4bac2dd0cdf09ec52f415b92ea056c46b81b52406) (ReplayFast.packedGroup 6 0x2f94097863284cf18ec31c80150c42099c0408097014620c41338621012e18e40408a531476214c527923d03d603744368a9e94a71884133809714a605044004a538c762462051c0a30bca18e45d68ca10a2e01bc2b692f0949f480c90487611db628ea150c6110542535c8984a4389e615bc30c9173284d290677c8e1f1c6128fe38786bf18f622fe2608efc8ac30bac2b0924d04d648da411c06b296d1ede57a8e1b07720e7c70c40578dca1b1c36d80568f4b2b4403142c38586228a3a4cca712fd1b7e48982eb120117b64ab8923102251fc49e45178af6145c2948d550b81145e5f985c086b32d1c2d48b4883bf1b744f2408b947a022c0fe861d03bd0a9630293f083fb006c00541df811618040ef863b084e3a2494b8fff00160d640ef929701163a2400584271ffe17b46c88e9f0dbd077e0ef85eb09ca49445978e9f08ee116c1a481fd0f4e07ac28b862a83fb11dc04581fd0b4a4cca0fec47726f2407445f41df90463ffc045850524a201843d282a50f6e28fc0ef857502b2539c8b681fd178a1d241548bd48f6f49444118fff00c218041acc7b706b2398c649840083bf49447ff85050f4a0a940ef8a3f0a86170432193f707ee355478c8bc4947f2f940978d6c83bf441428287a524a215742da83f5004e077a3d2c60100523edc10587a507ea44142da855c8f4b539c8c287a49047022c30085050bce17bc9ff925100c242e4105882300cb4bbc0324823a7fe494485c94e723061e960fd828a8117022c03045958c3a170a045c4fb2a8e16c496b8afb265e0fbc3d2808b18b216542ba8a3e8b2b18047ff8594811713ec31c850301151e9696b83ef09f616c499795470c72208c3d2808b85c2022c1b54a3f8bc235f251ec06b00c128ce7218e49094a3812514cfdb04de410a512c0811cf9287669f85c09437157c8f14a1796be28362b68b869417173c7698c7094070d8404b49f99802458c1fc49ad8b8a17042af89ac8fcf17ec3f349f7890e154a4f8c54124d527961cb841293c345a48d1846d2ab249624efc4992885277679f8f4293b7393c1cf8e5093b30eec1d08e4e93af00445d249d597524e323b2cdc50eca0e8c75149cb8c3618d24e3ce051ede0e8c7b649b99d8e37341d18ec8936b0e3c82a49b38d8e314214bcedf052d26be2278cfb07a9269e0359236933315d42ac498989823d5a3f5c7eb2a522b5a1b2c5df1d4103a61b280e90a451d967588f5d1d623a94771465b8cb6424a0fbc765026103466e1802b03ee034232dc65b07460ebc846497989f23d8a0f0c4c103c107762dd81dc903f2084262881e83bb14fc0f381dd2225259e2d485a328ad1f361f8952c8be31f34855435d884e4784532835d1f9a17c243fcc0522c6148a433c4fb18b2312a42dc20f28b61e42423c35b06da3f32422c22d07f90286170956103760282421cd370b7920e6611830a906f0374498482b936e037441448238c3a2bec62c937a8feb24a425e893e8fd3183430789388fc713345f0443b8bee10ea379c63f11a224a449a894911f20a1c37947df91ae07bc45f44518c3617f422882bc8f873bc41308eee8f73050451747ab97b22f32212c4c907d232c217cc2df05f210923ccc4790ead1cee20e84790e751bce20e86f2847f0b7c0dc823e8eaf107430987568eff2b942e0475d82822aaa121d0cd265e090c9e282b5032e439a379c6130d691b7e08187c2829f4cbc9e290cd0b66053c15a87e88d6b17dc8e241e787d6079a33cc4a126551926a228af28997132c23d847f122d170e5c092d68b2b18e477945679c462fec03745559c461002078c1eb01a61e9a045c08b01e115361a491ca8047003c01183711f5d095e05285b8811b3a6ca9580a680eb01d412b406180360184055800b0c7214142a6809105c24bfc04692488a9b032486b44358abe2e1c1c240618036002c28280610abe15842a68a11081e235423b8b41257623a2030c5050c42006c005855501561534168826700c21814ab081bb24c2138c26184770c4a1d8421a88228aab1534a4880aa8a9b141400d82fd0c420b440fd8eed02ba3ed2030cc4507e20ff496b8e230b020182280c37115ce51c2046c08d1f3d134e5ad83f8896f0fc461f449f825a049c9004363a786285a00dc01b0ace14141b1805d04cd0d8e00d80810ace14141338b5f0b290a9621494f285374d1c8ad414986060c8a030cc991411006e030801b01560b7c8a590d502b203b42a583f708b5040685c89ca80c302ac16f801b01da50ec181401b815606e4055801b01221b7ca63401b81560184888801a80c306e4055401b80360b9403085a7246d0186055836321aa006c0ce8f0905be0294080829b047e14149ca84b705be069c11f849e803702ac16f81a7003604041b19183014a0a6c11f850500c2052426985bb0a0215641068029054a191c6c182691a6114060fd910502b2191c7768ce889a7069c2829395093e12de106802907ea0dc41fc449f8aaa12dc2ae41a78bba3fca0a4c0ab05be0c140af849d261a53d40a7948b1b0e327465f8d7f1a560b4c0a4941b034d0d8e055810100360a6c2829251037a0c0c16f823f21aa18841918c5d0b6a16f49ca86f304ce0d8c25b849f041a0094014915b06e23eac523449f893e4e0225bd105193e0fe224fc5dd02b2100c2ae436387d20ff425c921f0936)))) (q (q (ReplayFast.packedGroup 6 0x44d471041139892311c323409d83d223e40e98113047a37dc10d86d1013a1b6c3c4814f04e615e47eb422f8b4e4b320e9c22f03a502760f48299013a0be4144c00b1299053e47c81e9022608f410d86d104e637dc36b87410daa1cdc117863f146213a481b85a70b7e157c0a78514847b08bc17c88d6845f0be41a8834703d223e4144809d05f2044c11e8b11043607bc9c8904f0d86157c34a8741045e4ea481b435192960d1c47c81e9022637dc36a9115029e31821a3c09d1216044c47c82f90fea252c31e91252716252217cc7f503d223e41f882f306c2169ca9f859d0986085c898921d1dd507a60f488e4847b027458a41e9847a07a49ce423d847a01ac4a641e983d2157c11e42758af6025a11ec113013a253447c890b24061dac3728275244107a62af85730af2053c379894683a727fc04ec7f5047a0b7c0898229013a0be498381fb029e0b24669414f822608a4776409d829e006c04e823d0fea044c310863b05be4aa45668a7f06c6169c98c808117260d448e893950ebe2cf4315409d8fea08f404e911121aa074c1f881e9265e536c69b41d3847a1fd40a781d30c760d1c47c8949071216a4089863f0c0e189c3b087470b260e26089863f17264ecc46b43638fea044c56682f3029e268c1b0878317261b4c1a841d3a1aa074c04042f9847a1fd431d8346829f053c17c8a34829f08f43fa863b068e053c5ca82f9847a1fd431d954a829f044c0f7814e83a74444121414f8fea08f486a9111029e08f416f87f50c763344983811304522b4c5cc821b230607ec66541d1845e4abc35b41138fea074411e811303a622e404e82c901220b7c17c91a9201e0fa4a7341d183a6074445c41139172074c089838903a302740e8411383a608f445c871d06c6044c00d886a871322e41b181d307b2006c542861117322b4c17987790abe192409e91eb0db61e241c4864c8ef318fc11e88b90ef20d8c0e9801b150a3bac10b8a828ef313a436a86d70e6e1d0479593408c9308f445c81d305be55fc74186490ef2539a1ecc1d3047a22e438e8363172a29fc04083d88c93074c11e90d509690f661b181d3047a22e438e8b9503724804069923d14610d8e1b181d30bfa08f416f83d886c7074c11e9345063b02445c74187830e085c98e41d386c622e43eb83631172294411e8091063a18fc52a86490c0a480c3b087350e8e11d458a83f125b64b5c1a481d31625295647c836314aa22e2538c0d31975295611e831d05b30b84901928305d61d843b581a10da61b94abf82d90611294611e80e5063a2c445ca8acd14a228c216cc273027a0b6496c4a51847a039496f82870c56371c7038a710ed50c7618e87d7962e08f41708a3514aa2b4a18ec23d01020c7432480910fad0c76035823d063a0394030886a863b0204035823d01ca018453f831d159a1e0c3698dfa8ce701ac861463d850e0bac31f863d0c1a16a4276927318321e0c3698753133a106c339479b8c1e18144dd46a789d218fc7be85cb18310dbe97f91a725b10d8e2fe823d06de0f648e4863b06c62a9c5584363847a472431d8363047a472431d86490c870bac53243d9a60e341a1b7c23d05c222e21b0c61105e619343c186d31dd637b48f5435b83d62fda14dc63f06de4e0a12dcb551586178c51341f587d60ff20d5c1510bfe322c1fe41518bca03940a884f70a4a148c1b08f8b0c8606acaaa91aa835718ec31c93bd02b20f646a88bc482a305440d58521269106ae31c81511e42190c31d85e50a520d843538bb9035609745ea903504de2fa20d5c6391e422ee41238261178105462f2864302a2096c294825507ee35540ac8bbd05ca16ec660415181ca05448e185e50356346c71141ab977a097c5e041518a421002072c5ff05c2024407292012afe030c86b8a511f1e2e240528b5c81cb533404882e103563d141fe925101ca061c3d381f502a2101c9c6879a81cb45f41ad925101ca2a3c0684151853636b40a8471d8e3a2a3e2bc879a8e3b1c74541c27b25b11c76a66871c94ef402c35e872323a23bec5988f6a94e307ac37293a294df17ec32086db255607ac5ef8d0d04e6085c8814a6594ca034c8fe86bd0d7e4744370954f1a19299604882e12402061c0d0922a94bf109c3e64a5585d6024452a86e10d7e1b4c8fe9275243129565cb9221034209ccabf92ff027a46fa529c5f9203502865709491014103a604b857b01d1293e2fd87588507070416f827719660a0a51dc5fb0e61276e8398aa51e790b4e65482d313b527762a1927c935327747a0448388c6120a429c0311a85120e1cc90f50df21c842414831a8f601f2226c44d06e120ae41588311c260e7c70a483187460e9c7d2482b9f4238441dc8fa285a70ee41d3907884cf1a7c6d380bf028e08b624e84cc8433058c7654203905625ba051c1fb29ba33a200bc015005218e400b875d014608345dc820317aa089c5d042038c7618e400a8027005244141168a70814700543ae8bc511e200543ae80290146157c1068bb90c7617942ee8639040648146198bd504322f245de910518a6447c16985590a6609ec3d7821b1351080e9d680a384ce00543ae80a304062f942b988df002a1d7448f88f10c7224842d482f318fa2b745e4475d9c4601bc04d917516b9028e31d88311676025c43e875d014520c62ee85790c62) (q (ReplayFast.packedGroup 6 0x3f8c0b6839500020f0c0858fdf1e4e119c00387032791001e8d1916906f2001c07c40019fc607647f380fd1fba05b41ca8e210002019c0a78eb680cf0144038941907ee3f8420887070e0a475c37f80630d6600147d483e5238609249688fd51a7e098c7ed40019c423e04241816d072a057c15c8eb70272057c71081d91fce120c7f28fe302da0e540ba8f61034a1a8434f86a523ae369c36e80630002051c24e910100cd07667f184831fca05b40ec8f8102123c9c1738395227d0b9e23291690e56514c2638f61093a301a0eccfe3090603f47ee816d03b23c9c0d0839502720f0c7ef826793c244fa0eccfe302da0e540858163a466388207ec4831fca3f8c0b6839504ce3f9c07e8f270216076207ec46502c6131c24e80fd1ec21a24a2940fd81860b9c0ab8411032a1c1c7ed919305ee03f2173c15f02ea0be475b426784ce3e0408e848309023f8a133c349090605b41338f270336042c1ea840909a9099e7f1816d072a099c1738f610186065c71a841302ad0b9e7f1816d072a2eac133859309063f94aa28eb7035215ac710816d2372464c963922d1fbe10241e482af1fd20d247ed82e7060e3f548e18fa90a56143c56645939fc605b41ca865884cf057c0d2869f238e2c7c75b817504ce3d822b5cfe302da0e5463b4483824a120c7f1454f9aba3882241ce2102da0e5491942c5a7760e3215cc02f058905b60b681251c420ae47ee8fe30ad63f7463b8fe2877b0a1431192b082db3f940b6943f05723f7402883bd1fc654c4240c4cd093a3884615866b0dce352c7f08405043a42b426a43bd9fce18847f282b91fba01441de848318763f7c1c783910c6a0054052861b00de34ba1dec11d0212388479383b308ca245a15cc05100a60ae47ef84811fca153c7f384630779153e240816d1fca50fc15c8fdf1fc60e7c48b83d908ce3c9c08489cb19c512060b6810f1e4e0494710849b05723f7c7f18531181a11b47f3848115ce0cdc7048fe1093a20549224481893611ce2bc938d00121034533940a877b245c1d3854e8573014c0b68cf519ee32141de8c7f22c613cca6a8619287e4dda062c0c7018a0cd467a8cf705710ef60b6805300a211cc03783bd1fca38847d4925d0cea1b746448fe2877b3f9402882231fd2426471083bd123511ce0b68053190a057c09281211c423e0434684730446458c24d8619173d11ce338925d1f5105b606984331fc6164c7f284730b3a3f7c2df8f270c9219fc71086f3066a03b409c8a0f10ea068438e84810e3e1c848b48671299244d4359869b02d91c762328d131fcd1bce33f86d79c423f8c35bcdab1fb919fe23980512a61192602883ab07723f74710805300dd16fe2c98fe51fc616fc1dc863d821638822dfc59308e616747ef863d01da30042df463d9a2e478488045bf9fc23f9c7fb8b35205a4bb22cec5931fca3f8c1cf8473122e118c2338fe71e4e066c52c84cc88e7164c7f28fe308e60d7c7ee85bf1fbe0f541ec859c8b7f0f240ec459d8b260d7c7ee8473072a3f947f184330b7e3f7c1e48e211856167433845bf86be3f741ca85931fca10cca9a459d8e421202239c59308e6164c1af91e10b3a1b3c2f087a107f116769ea948c8b27123c7f184531fba15ac21981251c4200d4615866d0dd61e741a78fdf065e30047f0456b875e0494710454f80de388229ecacb00c24f1a0f4c1e90cd90e2608e8f8082fb3e040be835199ea33dc32342b98a7a0e3a11ec1151e4d07a6375879c82c71cb4384841680cf4f247ef405180a2019c75b40518712014411e8fe3013202a40578eb71f020ae47ee835102be05a40b18ef71ec207a460884139fc2127440a8d4a86a302a475b8fe305723f7411e82f9a8fa2c7a15cc2f905723f7a17ccfe3015e3e040548eb705f23f94028823d27921c1c38291b90dfe471c7168ef706a200141bc83d988ce0df60858f2686a302a475b80af1f020df41a842f985f2019c1c48eb686a30264716807d248a0d42033c23d01523884209806683bf077c33a41d99b5638820a7ccd9226901467f380511fbe053c0ec8eb686c7042479341d98a9e08f41b18e2101623f5412f8fcf07b21c1c38291b90dfe471c0ec8fe106624b0c92b83e308da3d8424e81931e4d07667578fa903b215aa2a7cfeb04ca3f540588388829f01447ef814f015238847f1823d18ee3f740568fd50a9e097c7e7454f809e02a47f184130a9e09247968dd50a423dc22a7ce210a9e3ea20a7c14f0827164c33a414f815238842098fe280a33f8c7f3814f1fc2014475b80a91c420f6438391d708270fdc209405180a219fc2c9c6dd07b101467f3814f1fc20cf404a83631c4202c40578fd51f02099412f8feb1f9e165c8828eaf1c5a3ea477b94e503b201420a7c23d07b21c1c38291d70dfe471c2c98fd5015a02c40a78eb68b2708f41318fdb0b263adc2ce8fdd226a0ae4710459d9a962c7c24e84a502be39947b04593847a02a40338e20882730ac7ee43d9847a104c7f143899c420d8e0178fe318d608f67f1809b072a08f47f283ab073e3f7466f8fde86a33bdc0f48fe0847b0d4404d823d1c663f721b0c169232228e211ecfe3075e388405480af047a3ada1a8c2f90a610d1e08c8f2685f302a475b8fe3015e08f67c094a31c5a049477b41e982be058c7b080c31cc1074e71a8f60829f) (ReplayFast.packedGroup 6 0x46e406340c580a201c40ce80c480e73f941ca83ab073e3f7468b8fde80873f9c03980e30086030c29880ff9c463ada021cfe71fc6000477b80431c4203f60188c6a8087010c07180512131038e0218395006e3f840398fdf0662000477b8051079a0f2c7108fe90062018c928854f0cd61a648d1916906f614bc69f8fdb04c609a47e790e7032e066c7b08f270176058435c91d90da203da060c1df185502fe59984cc80e7387c021c3f9006f000477b80731f0200dc0608eb6806f3f8c01b8fdf008602fc6008411078e03f201bc03701c603fc03b8051014e06747ed8271239a098c7f58fd50b2e091c5cd8224806f038c07f803700ee01448be80a7033a3f6c13891cd1fd6165c8c140e39fc600dc7ee83971fce104438390c92372038c71040ff9fc600dc7ee839700e63e040008ef7080a0fa47f380ff034a10440af81610e063d844f0902d1e4d03fe01b8fdd00861a848eb8c2b1c4203fc3978fde81ff00dc7ee86a123ae30ac71091b91fce038e025838c817f00dc7ee8395072e30047ef4073806e3f74021807700a23f8c05f8e21185619ac34880e301fe3f7c201833d18020f147f481151e4e029c039818f1ec2499c7ed8271239a0bc47f58597029612741fa40ff806e3f7405f8e21185619d436e803713ca3f72071c0011dee02e411e40bf8256010a02fc39724b211b434986fb1a7500de02180011dee0fdc75b805f1fbe00dc0b481651f023d840958e210a621e9433581151e4e27841558fe6808702fc75b83f70dae02fc75b83f71fba3f8c7f280011dee010c7ef806781fe2d32021c0bf1d6e010c047809100023bdc7f283f71fba10fc01f8fe3075611740338f6101760cf40718fa902123314437868707921bc47f4850f06a5042608483c905ea323c7ea82651fd504260008ef71f523f947ee843f08ba3fa429586370a1e2d9455980810282442c5ac40e3817e3adc0a78043800202fc75b83f708ba3f740288ef700ce3d8405d8fe30086024c0af810902f9010e0008ef71fca10fc01f83ab008601347108fa9185619b4375868106a6529c071410980023bdc7f280671ec202ec60e406780ce3f9c25781970212057c8ce41099fca02fc75b80671fce12bc1fb8fdd00023bdc21f803f02123c9c970817129ee3e02084c0671fce12bc0c940ff8dda031e38393c880cf3f8c05f8eb71fca031c07f81711f02069435286dd00ce105a07fc0c7017e3adc7f284c300023bdc1fb8fdd08ba10fc26d8880818f02fc75b8fe31fca000477b815f07ee3f741d584110e0e464c9698d711e4d02fe0008ef7017e03047c040bf817e031c9f380f380a23022063cfe51fbe3f8c1cf8fdf00023bdc7f1803702be05947b081111e4e099c7f384af25c1030e0008ef7018305a401b40bf9fca000477b8e210062350c7f14067873e03fc7ef40379fc6000477b8037294601f202fc3bf1801014e05c92588097118c23683471fc9009e2e28bf30a49001e7f18e2100023bdc01884151a661c1a000c0010096001c793810909c5001e7f180271c42001c35b402780be019c0618f610002012c0038027004a014c7ef8fdd1fca04747f184e1017e0f247f48d210a5a505420b8fa90e0e010428791930dda1bf41a994c908f615a205fc0531fbe0004025811d09c210246964067800e3f740258fe507563f8a02fc0f5017e0004033805f1c420114a2a80f280bf012c02f813880cf001c7ee811d1c4236ac7f14053800e3f740258fe5017e0e64029843308aa031c0338f2708ce530438f91a322d2278496194c91fce074c7f0406780a6001c02584331fba3f941cc810b1c4200d40f4806280a702fc0298eb700ce03047934067817e00040258fe5000e3f741cc837308ce245c7f183f907aa0b147b0811d018638d46ad4053a7ce001e7f180531fbe012c7f2839f028e1c1c38191d700ce3f841fb8eb7226a38840858f2708ce001a0a3c0531fbe012c9e48fe480cf012c7f2839f017e46e48eb92c308c60f647f38e21226a019c75b405380963f947f180531c420ee4864814680a7014c02883c300dd051e7f1804b19123f9207cc3950786058a062c409014d012e0a3804b01f23b72025c001028e012c24384531cfd012e000814700960fe424a8c00809705b405f804b028e0cd41df8c7f22c60314736416d80a202fca0c814f99ea33dc6784147824a05167f1853102c503f62a7870681f3125400040bf817e3adc0bf8350817f00040af80bf1fba03e471080fd0572138c26f8e1f0a6103f607c815f000205bc0d781c11ec20d8c07e876d1c4103f68b48691245a0514178829905f63f6a07cc3891fc6000405f8fdd024a3f940af81a109c203e47ef839f06fa069423380070d3903e61e18d16817f02fc7f2812502be38846a38fe2817f02fc79380f90c7a3d841d991350ce21a8caa281091f0103e60b78f810076057c69440bf8076057c07e846708ca3f7c7f380bf02de03e205fc4090076057c7b080bf00fa19dc33e86910d46051c0d2849d07063e0207ec03b02be0a7c0af85450d4653240d28f6102de3e0207ccd291f0103060608cb6800300040848f2703b23f9c00084831fca03e42338fdf0812087207cc00101fa03e47ef40fd83b23f9c0c880510812116207cc4831fca3f8c0b6839521f2001c33580f900c6388207cc11d000303f47ee84831fca))) (q (ReplayFast.packedGroup 6 0x1dc27184df24a201342ff808d0af2525c9c684730b8a13dc206862d21f616e497d94131df203fc6a882a702422c84a7581e2811b1f4403b84df009a17fc04f9375011a4c1c32385e502a214a461c814e811b013403b84df013e4dd40a6814f068602cca808405012600541fa89f301190536026809f26ea02cc03b84df04a23cdc2e040b3813e4dd403b84df24a201341fe949d080a27cc05991951abd02ce04f8ed7080201dc27184df009a52749ba83fd080a502c2af89f3066e37a468e84c324a205342e095030b4e34fc0e98327024e375c2f6409f80ee137c928804d0166027c1fe8401293a101429089f30b8a04840a6d11305c5027e059804d04a6027a059c07709be01342ff93070c8e52740a8809fa38605c42e24077809a17fc04f80b300ee15ec29084011936191c04b815102e103ce523812d14b901de03b85bd0b8a136404f85ff024244740e08aa1238603cc2004121849a02de0a892a880ef027c2ff84db0f46171403b8f530cae191c1268172816715e405b8523009a4e342e280f3016654ec3d184da81e746840ac840729d502ce2bc84d90b8a02cc04f85ff19a22a841268280816f15e404f85e50bbe18cc2e28cd1049a49e204fc09f0af2125c8de409f813e02dc26d40d58c1a4c0a05bc1c701e6027c0d981bb034211dc095812d022a122c0908bc5255216f42bd855f0b8209cc9ba804d0bfe4944171919504a20bfc0d58403084a10048ce8349016e0af442d8603033618ac91d876101aa07b4387844315f22b7c5778af7242a05320cdd31104b6066c0d440b7801602da079c09f038e06cc0e281bb0342136c095812d022a122c0798bc5035f0b8c95440f3a6ea136c23b804d0bfe10c417f855f0b7603cc005862b06ca0af43a587610a524a14046870f06921f744038ae3205103ce2d380f312ad027e9ba81c7035e013404f87a30abe3ca44ab85a7034203ce30680f283a717fc1c582e3260d06be0e385c1036606ec2ff81af260e132417181b324a246520d7c4d7182a10140d541a986b2276a0cdc9b9138e05941c040b7842623b4514409f813e16e2026d515009a02dc0c9ce6b0b8102de0d7804d0c7217fc32b911c809b013427a85ff233e18e40c98251010a02b405b852906da024a0c9c04d0bfe545431c81a9035e0a0418c81930336084c0ee8e90835f17fc8cf84f5086209142dd859a8337137c0fa951509ea06a4053819b033a10041b4804d1a36555431c85ff08e60af469a8a170c3e3a1c28f41a987fa0fc460d84de809b170402681af07fa0fc454b84f50a5217142bc82750b4e346c26f84e31e0234742af936f098617fc8cf95151836135c6918d3f032e06a423b81d28353169c2af847705c63b040938765035106be2ff919f09ea013487e8d1b12ba17142bc82750a520fdc9ad84df09c6167c60d85c1044200943e685e128be079478092851c460d242d3855f098611dca5c82e3035e074e6bb8922835f347426184770c7206bc1278381138e38340b081a8835f11dc54d81a9035e35dc12d8a4906ee262449841af9aee255a0d4cd77102101362e2857904ea137c2ff919f0a42442c2008253009a306c04941a5828229da0c9cf791e01061e4c782eb134105f6306896682e314842b68401009a383a0b7c8c3115607bc473416d892e138a0b1d4dd19a5053e1fe950126b5052e21483e0828f130473c414590c2276483c83a91ca104e604093d8826b249c1b4848b01de10a405e840101264d7c1fc410984361a9a07fc4f30a4638cc71840f9a72e488207bc89106ee21f2079c91329362402071c23500ba4b7a063c2e10122061c91340c58c6e15fc0378011008a1abc09a40c389ee290a039c14123d5019e17589a680a315b4894404b8102549a021c3c122c500de46d8292800f2a648204001800e012c07980431fca3f8c02580371fc2000477b8fdd007e0cbc1d5843f069e1ba437786e70e4232442c1805107923fa4040848480a300dca974043808604ac7c0404b80863e04028811500023f7c7f280671c420e9c77b80310095019e0218f81022201467ef80431f023c9c0a2805108ce04ac7f24051828a3c9c01b8fe11fbe014496180431f0204ac7f1839f1fc901460008ef70df2151451c404b98d63f8a021c0c31d6e01cc7ee80671fc6010c79380c5009613f47f5826504d63f547e7877b02be4d0a025cfe31fbe012c298839f00a1012e01b8fe10662475c8dc80011dee0de402582b71c4103167f187070829010e0008ef7017201cc7ee80431fc61054383870923261a8c07b92d324b206a414c8fe51fbe0c141768e3326963f6a039c06701863adc7f18dab13f5019e7f180371fc2000477b839500ce3f7c0398fdd007e0cbc6d584111c421c1c1e386ed25423f92039c0671fbe03e47f14067872a010c7f180371fc20cc40398fdd00ce3f9423190dd06f101ce01b8fe106623f8c6d584111c421c1c02591b906f1019e1ca8fe3079a058a025c04b0085014608c8fe4808701cc7f580671fb6010c7f381a1000201448e690e7033604d2039c06704e23f6a033c0431fca000477b8fe300ce214c710406781863adc0218fe51fc63f9c0008ef7018a3f7c03980671fb901ce0218fe51fc601447f380c31d6e01c469f8feb00e603147ef80371fc20cc40638fe9079e038a063c0c72469038e06180fe818f) (q (ReplayFast.packedGroup 6 0x4d040f5875f09d242f43b3873f1f5e2d141458135042228b209ace3911ed01de065801f010201dc2748805097e181409c862706921d843af8a1f1c722aea065c01f052e032c0a5829b026a222a14dc14b097e04d45b6414b910e29a2065c01f052e11f406581350f7e2472065c04d110501de44784bf16dd007e23b8621054a007c56a91e100ee032c23e836916f5032e1b4891c80ef02ac23b8621054a007c56a91e1069246cc069863f010218140b987610e6a144c2e78f1b11ad007e152829708ee007c055860502720d248f0847709b6130c90880770ce5007e23b82a505ea478421392970c0218ec17b800b02e61d843af8747217a0a6c19380cb1f6e007c0a5432786d2247423e8b7885ef11dc908829685eb0a5c0268234854b11dc8f382a505ea11ec17b829708ee0c9c02684ff16c10c9e14b80810b5213b417c805d00150be630481731bae1d9c23193b485ef0a5c0268b6285eb0a9423d80ab125e05cc3af90bd0ece1cfc3b082970c1211ec23b8081027208441a4925109b613fc4d694c5288216342618ab504e6444c7429214854b0a5c31f84770102479c152884f015618140b987610e8e0bd421e813906920fe427f83df270a2d4217ac88f09822d4a152c04d052f0a9404e847701020a5c444860908fa2344953855301a63c6c14388f8852f027423b80810c764a5c8d991e101a60d2417a8a1311a248f4858873d05e24c041ae81eb0c060a5a17ad1e701390a9604e8477054a03b48d942f1a7c22472152c2a528c20272173d1fd11f10a96152809d08ee284c076845d0c0a0d2409c809d06d2523a152c2a508ee222423e92a70102375c450809d0b520b9a152c09d08ee020415288a11112181423e86272b121d9c3af873f217a0844173c30f0aea2102152c2e7013a0204072809105ea523c20082a516e90b9e0408f3105ce0bc447c809d0da60bd45b58b7509420b6c46842f588fa5184ac442f1813a11dc444847d2b120d7c176c30f1bce15d441c42e7a91226f216bcc6111f10b1690c816123f90ae646b80812681007e012801f168a275a15bc61929310ad630591150ec64e3c1ad862685570b2c5e242a78bf62f7c955864104e607ac36d897104a90a8e2d08a24853f1864316887f14110a0e27a8b2484eb24a430d913b128e1264307809d01b63ec49cf939d0e2625242af873f06ee139c134c53b04de14da133c3191411096e97a92b0849f060c0c48e230d62487c4ef42498672113211ecfc31cb508be7bf8b42843b17fc19d42198b4214d2108c60d12ed07a6526839a83934b2c1e941bd898239da04ac0950379036e48d81c92a4a036a0e4c91b0392240c40080db1b7e237c46481e9122a07d606e9223077a1af485e826f259907a646481c91206036c6df87d911be125c0f486c12562068435e84dd217a4a4a0f4c0db1b7e237c0e489030fb2125c40080d32366246448b84bf1dc9072606d81c9092e246a0e4c8c901b644dc46f82850c220b3c73d8637122e247c2af8579123a246c0e381c9264255ac35a841d20de24520e4c04d123a16942d088b1039224820eec2eb1415036e06d891b12460774035806103c7013448e41dd9192248c901890303ba200478188f083bb246c48189230376558426f84cb0986462c478414d8b4211d206dc9231192036c2af806b0102237c00d8b87123a013470b8bf706d207ac75c936281b7036c48e804d1235036e49188c924061d84a5b88b104f614142e289ad0b8216042d88920818724740268a60817b024414140078afa030c0a6805111a2036c00382d11bb6077405e8a8116e62c4c0f184912a7a07ac17e907d0ee5078e54080db16e6185c0288b1311f223442fd8929083a54cc3708783045e03e205ec0db00a2234400382d11bb607740a680bd013a24a40f186130c2a29ca0f1c8f91236376ca6788e505fa07a42fd84e50b9a3f0c291953303d60d243658c6103c61b1423b9493126907a649a841d0f323a341a486bd266a14aa05ec8d100a2036c00382d1092202f20f2c5a9088d078e151907d1269077648d805101b623440038793029a0ad40a2812f21320e6a0a6c05102b9001e6e18211029a253431b86330bbe148c0ee82fd02ba001c4a441dd877e21fa0a6c00b09ea3e240f588f918c21af48e8814d0b3e05744b8414d80163e240f5876f11f23184363876b0d8a1c5427a94cf0692346c1b483f1195a24a430282fd02ba0774072814d1532189a0eec1a50e3626aa06dc05111a2157c2bc856d03ba253400587c703d6036c54086070c4e1d8435f94cf052107762bd85790abe147429081dd01ca20220eec94d123643f40ec4051a25215e44a6805122520774547880883bf11fc49441dda25223440ee857b0abe181c16e8151229624a40ec80dd1dea29820eed12903ba227c2bd8afe83bb15ec59f855f11a22a0416b81d9813a256c49441d380d60b2419082e51da106ce0a088f8818715cc0619374835715cc20741a984ea325c04b4175884e46bc96d8c4d02ea4f120cdc1ef09d2168c10d8c610d861af43a091d10b1e09c468640d189ee03420bdc0dd125105ce035920282e315bc61d93e91c620efc19a8a43267d053e9ef917304a9053643c8e4d112d048606e8a5281ff11b41b040b39e9a149204fcf7504323e5a049c5a3144902361c585c080ef05ec1758850809b) (ReplayFast.packedGroup 6 0x2741fa90ed014a2c8c8a9919d06c6036c36f902903962ab46f9880483971b7c8148a8b19750546067813306b21702099c57b0af20ff41f887db252216ec1228b56819f15ec2b680cf0a523014067857b1c4615e4026835b148e036a067c57b06c20d74711808900e203940a885790ada157c1a9804d0692211c28e836907ee02dc12885c106b6458ca1f82571d4e0bfc0e58cb106c604cc74e85ff0566033c10e4133a87e036c593882b060e04cc48281ed14e22c5a1b1d08505a656221b0c1510bfe2574323435d8af20a261a9804d05110d6e436849a86b316ec6b3435385ba02da13bce2304ed0d467f787d4869f0bbc14286e50cce0c241309108868f0a144948743113d01a60f780688677125c61d42afa2461744666424b915222b43fb85e31165089e5f995550a5507e60b991b10ec1068e12589ea831723ec17388ac830317fc743400f801e35920abc40d055d03fe82385211f7102ee57d8f89070902ce0268580815f287426f409fa8ee17f42bc863322524c342f085df1f8602cc59081f924822fbca9683e92815026624880c480d3169464140538b4a07bc95a938e808b488c06e9020807707bc21d402d81ba3f4a007c0d7186900167118ecb001e026404d80b1015e419c813805300d201140168f971d9600ec0af809f1822300424e9061000a1c1420a40058dfe471c1f1800500fd00ee63a803b19be4132022c00f00d202bc7cb80b11c463c2c0228eb51d9631e47854053a0b2419c029906d00f70e7c06d4053801e01a40578f970162409c7118ecb0232049479d8f0b01fe41c4022833b1b4a0c1418382990f264102022d0271d9600b61148237259e49047de400f9c463b2c03787b5213201147de904d1e16003c838802d20b2014c33d86a1017641b40958f971d6a01ec6c281a3204e08a4182828081770cb421f8399183d00b6007907100de011400890991c4602ec016904d1e1641b421f8ecb0302044479d92d30d161bfc3408eb31eea062c0ab8c01093a352c83041819e163b2c7128f96817701bc0228f0b213200540098e2302563ad411390fa805b01bc00a834f21f5003e0378015001e344c82c400f9c4642640378011002a0114016800f209a01f4836812b0302065c8ad84af07fd01f61cc80da805b3c2c8268ecb02be3ad40b2812b022206447ba906d1e76055c71a849d20c2344c82c839908ce1bd2007c06f002a0d1c00790fb20b1003e0379099209a00b40088e231d960cb40078f75032e055c71a849d20c220c41f1400f9c463b2c0378013001e426482680451e160d447cb832d0f6a3ef401680bb06a641b408c8f3b1b2e01f414c867724f608340004353887e1a0a1a8c12b20da2d14a70434788120d1a1a7c15f00de42640098e23044e0d1e82c834720cd014e8dc919321ea41b408c80531e750d1e84c904d065f0e5c06d4227a09a3b2c201840b20c20cbc58f86770dce0f942c182270b150cf614b94d28677388c0928ecb24ca1f847854339906e236219ad0710a66415a193d52d0bd6167a190d17d29ce1fc42de430f8b4e0632063c0d3018d0be613d919f06dd0bde02688d085eb03a404e42e7947a0b9a0bac34902e90b9ea5b88d085af0b9c46842a587e2372214dc7b913e90a5e923825c852b2f148b5806e8517493c639421185ae23420f8cc35186e191a0f1c1e31a25031616780c483c7102469085770ea907166879390831f0dc4027825c82ef05dc8b183b482cf395c3ae40c5829618dc2bc8107128e041c31b8167018a44dc0c7855f11ca0a14a0488b9052a1694a08418f86424c840c7830282db0b7ca354167820e55044a4414b820e2342062c63501a6178422b814b018a041e0e3816c818b234406e913710120b7c0dc946b020e0ca405880c482974844494413993c60374425413596fa1fac5c640cb8b0216c45ab40779a7e0c92025c0cb00ee41bc00fc01f010239f403b804b001611dc09a8b0302e61d7c26d90bd09864cac560413580ee032cab0804d0096002c2d08b01111605cc5118f03157d038e0e294548097007c025847d0c12032c03b80810c4e038c2d087bf03c5038e065807701c61efc57540e391ae01dc06587bf2ac221ec7818aa8819701dc23b80810c4204d423d860901c6002c065813915aa2be4313876b0dca13fc2718b670342139c9d582f88273032c09a801f0b42012a065c0e3001601dc09a847b019611dc040823516c613fc5b084ed0b520be2071c0cb01c604d4304801f01023aa403b8621029504d603b8621026a04e40a5c05d15a904e606581350272007c51241398b42038a09ac6210016032c03b801f010204d45bd8ad516a6235c0b98761292228fc447413588ee39f40b985a10ebe08d426d90bd09fe130c9c18b788197013403bd48b026a01dc23b80ca826b01dc069801f08ee02045098a211bbe1684178930103d61d12065c6cf0bce479c1af8429291a452c1878de707ea15d418581f11fdd01de23b801f010201dc97e8a1305e243cc1a4845c80ef11dc1b4845c803f0a5c23b9207003e201c065801f052e11dc03b860908fa04d40a58139069228520a5c08110f627dc06988d72462217209ac47d010212fc09a8b3913ee034c46b9231159104d625f80810c12189c3b087470e6a11f42198139268201040b38217015611dc30481390692020431387610e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c2fe860117ce2f5c5d98bcf29ba0e7c5ed8bc3093604b426f84c304e23f62088c0ad003e17fc2eb85fd277e30042cc8c2f17c6020406481fb29ba2eca056c01f015a02ee60080bb1db902b602d85ff015a366406481fb19ba04440199216815b007c06d85ff0c020e8c1d383a9073a36bc6d48d8b019207ec056811107fa0cdc6b08ae7025a31047128cbc80b717fc11481fb00b500d601a803319b5016e00f805b014702c42b3405b8452028c088805b0b762e745f38bc324720c4c1388bc68223016c00f80db015a303c1d18edd181502b600f85ff0bfa16ec2c081631ac20444056801f01b617fc2eb85d50c8a18046cc855d073a362c91c927906360c4c6148501005208320b1c0ad003e036c2ff85d70baa18041d18163253e157418d804f06e248e40148d59062630a41064163803e044660080bbaa360fe202dc01f01b6016c6d78c171c4622345f1951b053d016e00f80db0bfe17f402d80bb010253745fc8ce11c465282051c0a30452044403c801f0bfe17f42dd85810bae175476e855d10ce12c2051c2290222016c00f80db0c8a180467480a31b5e08ec6b5946d24f202742718cc3024e3894089405b803e17fc2eb85d50bfa157c1c2840f044a12c402d415581b617fc3008daf17c60e5c6c989d7185a01244224111803e01e49f38edd0222036caaa81550746349c1188ce082ab2eec1188bb2822333741188d1e803f49440f88155059206c400f81110c8a0c8c6cf81f701a6058c0b9876100ba1afc16b416383e2055416480c902c507c600f81b10aea084a0d8c01f02aa17fc02e80c903f616ec1838cc704de33aa0b2cd6f1ac9055608886850c02027400f81550bfa157c13985ff019215d42dd81fb056614fc0b28d6f099e53746e78ee705d6483a0b2ccd319d60aa41388cd682ab0324551811105660a0491c912f0baa176c32285fd0c0233cc15f8a9b058e040c086818902aa27a442b82c2822306c418f801f001e05945e1400f82220f241e8811d18b635646b28467001d05960dc831f072a17fc322860104f2334c87181fb1bfe37d4601822925ba07c471b8165191909e60e38317063e007c1ca85d50bb619142fe86011ade359472f83c51b0e04546ab8d5903e2316c160832d017232ac6bc80010a5a084a0d8c0c92239007e1ca82ad003e06c405883db04fe0bec14c80c90bfe17f40fd94dd02c62ecc093811b053906c600f82ad0bfe175c2ea85fd05160d1c13c80c903f6537419a8cdd03624f4c2ac833284f3007c13c43478516007c1ac43338bfa255c10984188517032414042798192028a00fc3950c8a09e4199829900d60d1c6b5835b003e04bc093811b17c60a2c089435b9546210a199d3390bfe01844a34279855a0e5405880ad225e0f6c1eb8477069209e430280610c521d843878601013a17fc494931716e109e6300809d00d605cc6d08be3182e36bc3b0913512521c3c335931723460cca0d8c6450592058c13c900f0f6206c41914347859235aa156c2ad066a103c9ea8cb507f10ab61ca8645068e012c0408d6b1b6e04b41e383bf024e046c6618be31b5e364c0898c731856493c33882990d460ab4ab34347868e0d662ff85fd019253740fd805d2306332c4e789c502c60c4c1648cd717321d240cd8ad2868f0d1c89785fd12990d1e2938aa3014d0cd6052809b1085007e00f80811b6d058e2ff85fd03f6058a183c5ff1dd90bee06482b3954617f416885ff03f6334c267816f05f60bbc6a940a38bfe17f4051429f875e364a14ecc4f249e309212bc2eb0f0109161a78640844f015c3c44221850e10da059c0b30b7908767359454836f264ca2a8e6b031903ae1708091299603242eb92ff052e4dbc0db80eb1b010486260812083db0b7413d8bb083cb34943a781e4839f23440ec889c835f47e441f409f80c2027a0c7c81d106652dc441417189e213bc356865e82bb182c303944f14d62134531847f028d0516776821081874f340c74005800a282205bc08112d22bb44128ced0a91027e04e8776810b08848c180250f99002631d81ae800f47bc2be80850af200240038619016d001e04f8579010a002400386311482275204fc2cf010a013404f84cc810b051406280c3022a3a4c2bc921f2866001ca1882cf0c66177c7e18b210a46177427b954b18fe073c04281eb013e05c41c7821308ee013400088dd1e960cd449c883b068e2132061c1450af250cc0039431059e18cc2ef8fc31642148c2ee954b18fe027c74981710426073c11380c5009a141409884eb018505162bc939d039e001c2bc81710afa376c113919705f605740a280da82bb01340ae41e59e2237941dd8f1681870a7c14e80c2839f15e42e24007809a47bc00341cb839601342ff93070999072e010935526ea02de544940a804302dc010852102a3094c20041339d7a1002067d21307f501fe30681e4804315b4067807f16d204cc0a88d550af601fc014856d071e15e4067886d009a0d6c5b4813302a20d4c2dd834909f2009401080e50abe0ff4a5c81cf07d2072a0e7c229287e073c139919529f206842d789570c0a48ec58941cf9db2428c73a90a9074648ba0a8c5c126d60ff203fc0cf080215e4067886d0af60134a1f835b0ada083c28282290a3a458c09986f706b2145c0a8824501b60edc3db8039039e1aac03f41cba87e) (ReplayFast.packedGroup 6 0xd601183d1016900ce0078023006600d4097805a8083048c6214035806a008c32280d30312388c0078023025e0e5401a80d302be00cc0208063197e1dd46d44035801e008c097800f010a00d401985a7003e010402d80631a92098c86040638c0210fc494405b810a1804a458c428083180403189290082016c61e40858246008a020c023003e0102031c023003e363c020c3cf0b8900d60198601001e008c2ff80db03be01046da80351b1e24a4468804913ae0dc463f8029188607241584041825e008a01ac60103be17fc6d483ad12520d340e74033801e008c09784dc801f007c00780330b8a008c1e88164806700cc6b5803513e2356201acd6101b600d41cb8d56806b008c2ff860100920dc419b8e2307f900ce00785fd01b618040198d59074a00d2019c00f0bfa036c30080331aae0ec401ac49b1ac900ce01185ff0c025472007c023003e171400783d1006635642a08d1d0256137a019c01f0b8a008c00783d101b634e46b085ff0c020e5c6ab812b00920dc426f833707fa37c41318d52801f358400f85c509c63594019800f1ab100ce01185b70792355c017c3ab01b5003e011801f1ac217141cf800f01b5008e01785d9006602b400f85c1081a008c34280be805f17640178033097202b400f85c1081a0e0a019c033003e170401180350bae17540208999015a0fc479b4033815a007c2e0840d099a0e0c3428022805f02b401784af032e007c046402f87f2032405a80fb0082008c01a85d70baa2664056801f0b8210342dc801f008200d407a801f0046160c056819701921704873840d01820f2c2eb85d9005e3af427181ad269a021c042402f80460e5405680fd005e0cc4031402f805e00cc5fc406380c619ac3738c1b093a0f9a07ec041003e35041308d00818300d40118395179e2f4c19880c10b0632545eb40c1808200d401185d70baa266406080ac81f7490c1fe40c9804600d42eb85d500822664056859f01833cdc05dc01f0b81010601180ad0986007c32285c50b82157c2ba89dd0b4e4a1412a8041199e097c66540418bfe17f46eb94dc806b00d401180b5078a2f6c00f86450bfa18040208baf09c602ec19280fb0f2d02ee01180b5078a0104271801f0b82055c0564041808202b42048191026502d600f85c48083008c00f83c10b8900d6011801f0b8a0f042e085ff02720d541808023072a00d403186750dba01042088d8a8083008c1ca80630cea1b740aa841104c23412011c0bb0046036c02083a707723662020c02301b6007c2e285c117ae0e7c1d58bcf0b6e2f2a011c023008217fc2fe83850b022f8a020c023003e2efc2e285c10a8609845db40238176036c0118041075e49ba020c16301b5008e0608d9b0c0217f424d801f0b8218042ff8023015a13640648d9507ee02d469f8040819302b46cc801f1a7a17fc30083df082a36e4382832b0dfe098c1f18d75093a067404640c18bfe180401180db015a007c1d18da9018213642e080c91b72368c014832b036203f467041b18bfe0c0207ec01f1a8a02b492e82630cd635ec3738d3f07ca097c9a68583044a349a064ccbd003e351405685ff0c020cdc1fb8ae7279a303c05a8c4119c234fc0b48d031af5030630080db074632046d440ad819202b400f85c5036207c407e8c6918da0f141e58c650182318a07ec1f1003e17140d8839501fa0f2c08d8d5718ee358207ec1f103620e540568da91aca043407e8c4283e303240568ba70d522f6a0d8c0c9015a007c2e085c50bfa18044f881b1174e2f6c4f6849a8363036c2fe860110e2126c26f811518d20e8c63241639b12362c1d18bca82ab007c6a28dab177d04462a08580819302b406481eb022217f449e88cd18be23d2088c01f0b8a17042ff80c9060204e44ee81111a9a0984685411188da044209cc40b19f1044600f80f59a7a098467e40c9815a032407a801f0b8a157c2ff85fd0222160409c815512ae139c2fe80f50222255c00f85c50bfe16042e0864502c636d467383cb29ba0fe41a8825482c7184c30085fd1262107446c801f0b82169c2e2855f0be611b43a882871201055600f85c50abe17042d380f5022217f42ff85810272180430286250ece1cfc0aa892d09ce0814236853682ab007c2e2855f0bfe03d408885fd0b0204e44be801f0b8a157c30086050c4a1d8438785c10c8a027417388b9262e09541a4835107f104e62ff85fd0c02254c49588d3028e202ca4889468223007c2e085a70b8a157c2ff85fd0c0216c42da85750a86036c08887a912a624ac4698147128e4bac40541118bfa180408889310f66256439d809d09824bac40841118baa176c0fe82c705ca4302064c5fd015a007c2e2855f0bfe180449b893d119a24940a38805296e4bfc45a40ad8bfa180423b84db1c39028e09c8a6c80b711ec06b4041803e34f41318d74806b00d45e580411765007e05680a300b6007c2ff85fd070a03242d88081118102b605185bb003e028c0aa8551015a04420aac0ad003e175c2ea815502c6509c5f1801521c1058e2dd80a282ab028c056801f0bfe17f49358581022336845f18e2317e60552051c0ad003e036c2ff85fd014616041c28be3016255540378d93002a0e3c6d083992ac636da051c0ad0222028cab68be68147007c0514111803e04440648547014617fc0fd80ad003e)) (q (ReplayFast.packedGroup 6 0xc049808105ba021400d80fb218e4c1c0168113240648f43b086bf0da601cc0699009035d044e0018085012603ec16e9307005a43fc00d8081148a05045d6920903d609da07dc0810036212c452828524061d843af90bd00061b4c30282dd0bea4c1c42c802d255a46041798eeb0b12128a049c00305a9021600d88d280c7000c049404581b601340228565129901162af8f8903d6255c03588e926c62352016c045010a018c0169525160d023652e80da810b02140228007018a00b416f808d03720b3c99081fb12820d04127954b024a2ed2046c02d008a0214046954b01e30b2c06282df0556395c095916d0645023603180451b7e2c1a042c04528de2424031c8cf011a02140318341224e09949ed408d808a02141778299060a023401640ad8bf60912046c2e12392069c17e912d02ce2f22042c04511c636fc0424063808a001c4a04045815a251401680450016018c69a894080c725140308045928a018c022882313de25140318045011a05cc3b0873500d640741a4874701af5204aba4045811a018c4a2802d008201140268a8f1c520272022c063011a011410d894500d602b4584924d1455011604680630b46251401681f9008a1f1417a8ac680c700b403180d701e2039456340f1805a018c4a281730ec21afc07880d700c600b40728a2a81af00b4031808d128a05cc3b087470e6a01ac302814c80c725140468583137a013403189be811b25140b9876b0dca02b406b808d132e261c033d22104ca019a046c94502e600b44a18d3501f61d7c85e806b015a0b9c41189ef13fa023494140fdaac20b9a07dc0ad16122b1c51580f5850e02ea06bc003005a035c87590d681af035c016894502e61d8435f80f198c203c48fe40d7928a01ac056802d05b227f2064d24d04d6019a056c003005a0b7c8cf80c9128a02b400d81730ec21d1c39a806b0c0a00b40a689428193000c4a280ad003600b416f919f00c705cc3b0873500d614141a0934100c60ae2060c1eb047902b64a081a90059024e16f919e810f480c3b086d324623a0416d405b85de1af435f90bd0dc2076c3f2402d80b600b4484405b80b6251449f84971b7e389c471406d869a036a02dc08700da024c056817301823c0c02d8ac702e61d8451f8aae8183016c03680ad0126225441188210182264c44b856110a90306043805b112a226440382a2815b05cc3b0870f0126021c0168865120a078457e406d927e01340364093927e024c01689fd127e02ac0b9875f0ed642f437289ef172e0236a4a932a810f02b404380ab005a05cc3b586e5127e2a4c245945509b653140d092e5011902b649f80ad010e02ac0b987610d7e47f4069828700d6321c39a875f0c0a17d424590090432106c74684e7005a02ec4cb8b0b13262c3205dc76b0dca1d8436980b5a442097ca6f40ad810e02ac035893f005a27f424584e303424a0c4f74087927e024c49f8087127e013403681730ed600b45848057158d02a62718e6b0069024e0268a2a810f013444a4085961e001c13a893280ef0084117406d805a00cc0558a7a80bf2fdc9808fc51c5d00b6016893e808b0134563402d919e017c0228945005a013445b88231281018e4e188231715017e016804503a62512022c04511a2011404c946f01b6031423b8893125223e40039229170501166df802d808a018c02d805f015629ec44a8b5910ee0a1406e902b005a11dc5088b8280c7016c02280ab20de2e0a022c0451289017e0228a2f01560bdc5154045818a125c04c809d28de036c468889314f224a40228b6a80b7013449f40418b06024a019c2990156008c0198b10806b140c17140338532008c0558869160228047c3890500161f3c01992b101a6402424580e328aa4b542f584db298a34dc211859880670a6401180ab10d22c047c389050c161b1c3b587bf0c5211f406d402385de00cc1398023273248da019c2ef0c16198c011c55f0b7a169c2af82ef0c16478c981401f826a229a007cb9105ce2722001c0bb0046003c0018117025e048c00f803307920f3c6ce8035008231b46d48d8f1b6a02e402f403380da007c011800f0c8a048c0978117022636dc63993611b75007e011800f0c8a00cc2ff81fb008e3604091801f052e045c0548f59025216ac00185d50bb634fc163805a8067000c011801f00660f442e2403380c600cc03b80d6806701b401980630f2a000c0078023003e17fc32285fd19ca36dc1e483cf1b52366c6c794dd04ba02a408b8c6d0172017c6da8d3f13d2150c35d40778006003c01181290d0a31ba036c55f0169018e00780350083008c0978040806b11dc00780231c7635ba001c023003e191401a8abd000500d6a9b80228007008c7118023001e048c097803501b600cc32285fd0c020624031800300da32945fc8ce502d2221406b406d806617fc2fe94dc8007007c6128c31046e000a031c0db0bfa18044db8203188611e44dd4035801e04a40114033801e008c09480330b4e130c01a8dd680b7008c036800f022e04bc00f86450bfa3c349288076806b00d4019800f0046007c32285fd24a201ac0368d3f2a7100d601a80330986169c06d820508fa035a01ac00f0046180401a80db025e048c62184e303bd00d60078085006a00cc011801f0c8a17f408b806d00b649440358d3f064a3c3202dcf290065) (q (ReplayFast.packedGroup 6 0x23e409d88d10a0a01840b981370d7e0a1c63080bb099d04eeab0813a824701ac091413b826e04ec030806b188a524406d870f0a0a12dc0168f0f120a048e175812282770184622949100d6141445685a51cfa55840d184b7097a00b209bc76102e6018206bc2eb2442286c09140ab8a0a02ac0b9876b05c6035c09b80a312d104de2d085a50a0a028c4cd882500ae263206bc2e3015605cc3af90bd0ec204dc06b81ef01be17d439886d3005a315497b8287103219e44c540d785c602ac0b987610e6a01ac06b901d0146235a06bc2e3015605cc3b087470bea0d2409d88d701be00b497b882d01ae204a09dc1730ec217d4885802d02764bdc417413b82e61d7c85e87610bea00b497b8139905a269441a4137815605cc3af90bd0ec21b4c35f873500d617d49a085150a36173c1a4829111ae442c01692f7105a0774417413580d6063c0fc4133917e130475f4123826e525486141178c721bdc2c28184817b0d4c05e411388f2036a041c4e50105042e8b7864e8203037458d40fb948e0f5406d40f3805a18ec04f40c798c247f40f580c68007000c17c40ef8006322a073c0030f21037e00193068103000c7db406580060c62022c00321fd00ce0018646803f3a64a30801f091e379c0408c2316be011200fc0651d161efc1af8faf02b625e429e8a37091e11542f3841b28c2379c1fc83df01be024c00f80610065007e00182fd099a00b4a0088ed003e434483b851119e23f0206fc35f07f2379c745848f08aa10a41fa85e7229609447f74033806629fa051c003233d025e001957680cb000c1af848f285e4bf4073845501de17842f585ef00ca551c0808de707f2025c2cb821f184650145bf830a812f01946f392fd01de123c214835f08aa039c40d942f1652025c61189af02720f7204bc06525fa0d7c1fc83eb07be379c24784550bd6551c2f085ef0836034c40d942f01122bec18581230216047416087b12272356c7b2876905ae00b435e86c70e461dac253817315950196032808186be50bc24782ec80cb123c1af845508524bf440d806507f20c2c1fa812302160474052874b26420bfa032c00306be123c40d8faf168a11542f785eb0bce17841058065291901161af830a804f15c45a7400981b6028c02680df00120204310809711a20764404400981b6028c02680df03be188427a800906a600842918a0d05a20bf40228cad208239bc82c4009814600242b680270f8e188406f809703d6036c02681df0abe057431287610d7e23449c781d91091009e05180df01b601340ef8621012e00242af856d02ba18941a480f3014600242b684f5195a14841a4855f0c42037c04b804d013a036c0ef83f1265e0ff472f85bb1c461edc593824b04723b9a004c0a3141a000c051876f09ea18e431080df012e036c02681df195a00242e2802704cd0026302876f06920134004862901e700b43b0870f06ea24a206fc0a3022603ec2b680df09ea43f48b08c210a4218142af8621012e036c10a85550c3e045c22e845b08ee106c31287610e4a03cc92189c081e70134266802d1a320f7c079865b0f5614e47a5816102d612aa08bc00316424584a8a86391d9a113c52341138146037c31080970226249ca0c89c08227002c05180fb0ada4bc4abd40fb8006028c7ca862101be025c6a7929516420a0c07d85eb0bca177c766892681f72c9405140df814618841448021050502de910822b29bd028e030807380e602dc5888073016e028c52b40b7816e037c46882f1202a0d3c3b540df816e01cc051c0332ac2028a05bc0b701b625ec4f18a45022e29f205bc07301b602dc019884b13c629147818117202902de05180730a0e002a051c07301b6028c019884b13c604ec53640a38016028c4828a57140211fc14290151bba1d843af80d901be1afc38786c90f7a512c7ec90c11dd2075426185a7016e0dd4262834b0cb902dea9f802c8147028c4f18a1905de11fc9d090c10ed61b9436c40a3814602dc23b847f03be29b44d88ab3037625ac35f86d30aae42dc115938709b902de3de90150ebe1dac36486e51bfa2ba2051c0eb0015027e00190d6812b000c98640858006434a039c08520de02540428605013e01cc05186290ebe4a2c0c540a38036239a04fc095010a109c07d847723660a940254085803608d400d80fb010a1884051860b013e02dc363876b0226189205bd35d1d7606ba04fc4c3010a028c3058095003601cc07d81330c4a027c3b080b70d7e3774a9f8deb035d04ce3108113886a020204fc01b0c1618943b086bf26ba06bc95685a70d2e027a051c01b01f602144258a6d01463fc204ac0fb010a036c089813303be0252099c1c701f6006c0898883005a01cc0428605046a04cc0519363283e18a43b0875f0d7e1b4c85e81af23d63bac8c081410466207a099c02d0036137c2618c1b26b60f7c3938ddd14d9044e8378112822f11f453a4113803603ec3028a7f278e0bc442f802d0c521d843928113095206cc40541139d762afa07dc0fb1d1e152c00d8e2305be3a248a593c70fc503ee001823f05be01cc042801b01b607ec8cf8647260e02043ae8bb5005a2f14495816f083e12f423f920320223b9c5ee87611f561c9409e84ab0b0e1eba04ac01b14fe2274789892880e701cc00d894680e701cc0e092a304f635cc04a80ae80e7) (ReplayFast.packedGroup 6 0x243401188e6801f0c742564005800a01840b987610e8e01ac39a814c800b006c03081730ec2001436986bf001e015409c806102e61d8435f801b004a47f4069800f00d61cd43698005009618fc00e863b0ebe42f46d980830c3a03f40228b1c804b0074007806100d605cc3b087350d7e1b4c00d8005009618fc02a9143004a036c28286210f922cac560805915b20c3c3944059884e18ec30e8081229e020a02ac0c711fd012e002801b00c205cc3b086d30d7e003c02c80550096031c560404b80960154002880e8097006c02a8059003a0014030806b001e012c560814716a6304c064890680b3009406d801b00b216849b84059800a006c03081730ec21afc04a806102e61d84002801b0d7e016463088fe80b3034c02c8005001e07ac3d3880e80b301840b987610e1e009406d8fb1003a18ec002801b0d7e1dac035800f0a0a39f4151807500b2034c8fe920e80eb2adc02b8071808a241202cc061003605cc00e800505461dac007805900ae304c002891080b34b5447c401d804a036c00d806102e61d8435f875f005a0074630805900e2022c284937080e3016400282a31275016600d806102e61d8435f801d0da6003c06380050c7e0164403806102e61d8439a806b0a260d2400d875f0c0a38e202cc02d097e13a4407401d801e018403581730ec2001400e805911fe01562d0805480b300b425f87fc80ab07e4030401d81221cd42008349203a23fa002c01b000a018403581730ec207ac3c78349001e0544051400d871e300496b400580b2009428286210176001400680cb0b890036310800f004a02ec02c80050a0a087c038807507e20fbc948914f011e0fdc00640058c421414007802501ae0184099863924a2001457d92d709f6091c10f83ef264a0daa002c00f00c2009413e80db003605cc3b0806b0a0a18842c089f903d200141a4909900aa1e3c0bb802d099a049c2f881e512da0a3c00e84211269035e92881b681770164012806102e61d7c85e800f0a0a188405d80eb01ae49444c9818d0b4e39ac26f84c321b5035e01280db00c205cc3b0870f001e035c02ac63907e204dc70092d700aa00444c883268177009400785050c4202ea06bc02d1e1e24a205dc99312c901c69b985c4804b009431c800f017603bc01280bb00e2035c0c98684804b045c00f801b00c205cc3b087350ec601ac00785f50272168480e87590692201c01280de827324bc51f880e8177003c03080bb05ba3ab413d85c1038643bc69b91a881af007c494806102e61d8408b801b147e202205dc117003e006c03081730ed61b943b0806b08020d243c78139147e02ec3ff87fd01ae027209cc803120a3c0c47940bb8ec21c3c35f8a3f1daa1ffc14780bb0ff9045e00d806102e61d8439a806b001e045c3d381eb22fa0d243c64117801e007c00d806102e61d8404882e10ed61b9438780d30ab607ac97f82730272045c04f4139834206ec0dc830d013a241caa88904826b2f140194095a3fa23fa033c1730ed61b94033401b8036234202ac6390e02541c9e290cd048635c489c85df01ce0b1a00dc01b0c72003c2828621132649440198055011209442e285c10b020e1c69b40558c421414007801b026a018404a8055132634240a9925102e610041fe83eb027206342e085bd079653148ca41398ed61b942d38a9704e604e426184df03420c34a5e4139a3ee1d7a02ac6390066054c4c98dff04a6093402a84010b8a16cc2c083cb19aa3a5209bc21f17dd04d600780eb003504ce283800e812b006c02cc639008a003a00dc06102e61d9c035800f11ae0164337805900c205cc3b08735057207ac3a388d70b42003c274806b203a0d242c880df00350166030806b02e61d8439a88d7203a0d240078025880209444d6401b805a05cc3af90bd0ec217d497b8139105d003e04a800f003605cc3b0806b0a0a00942d282e7190e235c0319251188a028c0da906f026a0fc425b8df9276d009604a800f003605cc3b086bf004a235c3ef846e804b1414007801b02e61d8435f8133115a018c3cf80252016529c8378144804b003c00d805912c2007c2ca800f0036018c02c8961004a00b400f80db02e61d7c38c88bd08822332012c06b07e2297c7aa8179084e4b5c012828d0bbe11dc9e2820f033e35c49874059801e141400d806302661e7c0b9876118f6144402c8962826722a400786390a0a006c0b987610e1e1afc0358c61028a021440b813320de261204ac095005a003c00d806b02e61d8439a93410b421afc28285f525ee1e7c0a2800f003601ac0b987610e6a40741a48faf05be00cc70183f92232452420293a50f62361c0df4095801e006c0b9876109d216843a386bf0a0a02540a289ad10e616ec34b4123896600b207ec99d265604f426184a10157374c016408b8c123aaa041c427252e46bc7318ba306923f340418512801f02ac282813700c201ac0b9875f0276003c04580fd024616844b480f51319048e045813b00c201ac09b87470e6a048c4c6814da03a0d244314123801e04dc04585f502761cc404e806100d605cc3af812301fb17d46c6898112be267c48287310c0a0882045c13700c201ac643813b0e8e1cd446b901d06920fe41ef95751189003e07e9561011604ec4688505029a23e46d9800e829b14142d087ef133615844c6413b8276)))) (q (q (ReplayFast.packedGroup 6 0x13d4002813b008206942f18153069253a42944005815e18fc20e80050223111494c82d68057545405780e500d603f401284f51ece402c0d286bd02a647442cf8217043e3dac09e811102ce03dc015419194b6384c03d8e108307060c519819d20ae3db4252905081b7068c0c880db1c89068e0d18e4a82b74a3c0ad90ce82d302049298168832f05ec7204189a08e39140cf9052830b17240c4414fa5ae008a088c111029e059a0c1c1ad20b9056604087e6817b195433b4011a0de00440838085830a03f2008c0d303820b7c0c180bd1d86380c008957d0066065c026915d04024e945f695051be21702008c1c105be060c0cb92a322261034202808522ba05642de801106260fe474b8294835b41942528f6e8353002c22b41a791d2007447341a3833a419a016c13d0059036e1d080da833f0e7406d419d8746036a0ccc3a701b5064e1d780da83230ea406d418f8766036a0c5c3a501b505ee1dc80da82ef0ddc06d4175893a456a016c4b50059059e25c802c82c312ec016415387e200b20a7c3f3005904761f6802c822310b401640f7885e00b2074c63b0059030e00380e88123134c06d408991a204dc06482f7146e000c05780890c72028404080cb05d64d3c0a9802c8113000c06580c905d60bdc51b80af01121cc43c188d1026e183c12b94950c9d022600180cb01920bac06185a70102022431d802d11a202442e08137293a137c8d091e88187000c06582f7146e061c05780c3005a234406482eb01ee02840758c7d00460444353821725b216ec190411185d61cc43b8915f25d21e0c8e885cb0ca212944c540f781920bac057808100aa1dc48af817b24bd030e31d800301960bdc51b80af01920bac0448f8322bd022611480810142022404e40af81ee030c0888153015d030e01185a10185044602a811d0222008a08ec5a30b42017c0728186822318e402a8111030e169404f805e822334d402a40af805a02bc00180f780be1694061c2f7030d02be31f80c901960baca948136812701340b4408980be02840074081818e024c24580c3005a4b5431d929701660224213808120de007c214952b21f6036c057811d09c5030e25f80fc8167122c5a24089812605cc063863f0c1a030c0c380f7003e05cc08884c30166007c06d85630c961e0c39a858d01124cf2088c427003e036c2b184df1fee374c86683df1992008c22d85a90a9903de0638093003e036c0b980c3030e183401684bf02ee03dc08880b38b4e02ca088cdc12646192a061c04d018d01c603880c0815f0bf40b082d2812703f42608024811305d401140879f2218bc7d14079850e0a14043404591a22c6c47c402982de328a004c1ef0b424e9c9c483490d86100439c869500f24d0450d8240800709ec7568003008a170400491ad011234fc05784db062a04ac5e24009904e000e001800904f60d4c014814f022100a6049800305ba09ec1a980c3005209642e08d110b89053e04980030935002616e8353001209da088c5c10b8a044407d40939826024c0a784cd02ce0b748a582c91ad1053e0f6809385ba452c00182dd04f646b40a78e23178209845dc40038006024c011400384f60b742e08003031e02947f7840d1962064426f818a83230b74001818f014a09ec7f785c1081a32c40e3818b831e09ec2e08fef03220b941a981870b8a157c4ba85a7031605cc3c3860d02ce194a0c8c2dd02b200ca0c7c18b04f6372c2e0418b8aea44a2007c00f11f2190c468400f801e045a0c4c7830c9d00160029520830f00144a94185800a0ce20bdc005053505e6002818681ef001407b4177800a226a0b9c00512ad05be00294dc82d7001436f4169800a2b4a0b3c0051595059600289d282c700149884161800a23b20aec0052a11056e00293d682af0014a014155800a1f020a8c0050fe5053600287ec828f00143e94145800a2d5209dc005158504e60028b76826f00145134133800a2a7208bc005162d03f6002881081eb001445140df800a20a2065c005140d032600289f4818f00144a640c1800a26da05dc0051399025600289a0811f00143dd408b800a263a043c0051495020e0028ab880eb00143e54073800a25fa035c0051201019e00289ba80c3001449e405f800a25ba02cc00511810156002883c80a3001446c404b800a244a020c005112100960028930804700144ac401d8ac6036a00dc1990605002e213802c8013388c5f9833c800b00240b987610d7e002c002801d009a006a00ec005001205cc3b086bf003a034c02682d6803b001400481730ec21afc71781eb009a084200dc8d1101205ec16b40058016002400288d3128e202c00d88fb02e61d8435f8005201641bc495401b8016001440588d3001205cc3b5890d00ae23ea005c009000a006c005890d000a019c47d400b800a006c469800b001201ac16f81c1017a22ec0318951010e23ea00dc04d001700240b988d10016242c07a88f8801700144a383530016252c0028947001223440b987610d7e22e447c8c61008207ac02f809c801700144a3800911a205cc3b086bf09ea23e40608c6080130014004801b001623444a388b911ca23e446d82f3056a1b543c28f731dd6268c1c9894a80170134002800a80370024002801b00120014028894680370134005c05d00e5002600d800b09ea346c004401b800a) (q (ReplayFast.packedGroup 6 0xc00f80cb0bf602544838147009a2c1406180210e9a05cc4fc8081098a08b40bb817d20ae427c011812f001d003600680218012000c7bf80e900c6030c04b400d8012000c0068369003e01642d18023009a2c14116815702e61554015800f8012000c1b4801f0506009c8468e670326426a006c009001e024c004800305d600340a681370bf601ac0618040801b0bac4c18a8d0bf6003402a400f81020024001800f00ea030a007c0810012000c006807f03d63b12006c009000605540614009801e00340048ac4801f0024025400d8012003c0068139130623e2006c00d001203d2007c00911a2002447c80630012003c1758116801f00340048081030e003c3078138801f17dc0018065027a486436d87890c82193c2d084c30042008a004c0090006007c24580e328aa136c007802d1ce600a409a402d8006122ca6280e324a21dfc053402984a23972007c003003e122c21484db1a265314a2a800901ae00a408f8129201206a45e88343019a0ff4077877e801349440c3800f0b4a0034004813700e6019a004c00f0006122c0068187005a008c00484db01c64d6c0698343201100b600180b3001a018c0168035014500b610e8002801f000c245800d00c6017c04780b3001e059405480a2801f018c04a800d01be02040c385f70c82015c045400d80a20184007805d0006003401685b303cd0036001801f001e0184622800d00ba00a4116815720ae00c47e885e10b860e142c090a48063057c001843301da3c54097811b1cce3d1c01880b901c204fc3c54061801e141c001400f80ba01840018023001e061c47c95530175018602e804b80c6045a014c0610052012c007800280c3000c01481f3009700a4001956111f201440c3807103de318435e90bd00060184025407f8006318435e90bd00c30bac797813d00c201e6307864f0986131405540718052000cab080ba80d7190436d8759222a0b143c040678102061c2fb8003269e002c28c8050805301ac038806702ca008c0c384e9010217dc3ad874110e6157c01440678006007c040806700f205cc0bb806080f3061c2d285f725ae01e41ef815302ae404c0c290d080cf000c00f806702ee05cc05d807980c625ca038c07100c601ac040818700e601a40bc407380c6032c17580c880e301ac001801f070a157c04081870b7a4edc20785a707be4ba4011406b8006007c040807300e204ec0bb806b02e501c603980890102061c2fb807902c601fc025805700e2190203fc0630006007c0b98177120e015c3c4830f24e501e6039807901d201844c180fc80f3452c001404b80c6012a039c06302d501ae09d81870bee01ac9a780718b42264c011406b800604ec30780630266061c2fb806500d60084002802307be1684767825f21b101ae09d860f030e17dc26189950cd216840a740658006002c2fb80ab02ce130c0a986690b42008a031c00320de031a02ed561000500b60058153017e00860a980058016048a001c06500420b7c035806300ba01940168021059201e404e8adb000600143ac9115052207ac0b7823d09ca056a035c0e900650196042806300ba00140b4406391a201760268021000600b40fd816f0022017416f81c10066138c0938c2680bb008402e804d0042000c01681fb02de00440318c2700ca17142e085810a861f0a031c04d00322b9c09389e6805b01440108003000a031c026801102de056400180590cca018c139806b03a2008a012c5f9083a183c3304021804a23440258025005a008404e800525562b6c3b891d114761b8414380b7017500b601288f88043009447c80050096009404e802105d629ba010c02d0042012a016c929004b0094028804b005a1af435f90bd0dc201ac1758b972442068413984df140a1702016c04b00d62b6c002802d010201c4320402d85d601340c3828723fa31840f780710c8212f407480a10f1206ec01685c7021501c614386e50db602d2016c64108721e6c2e94021800a020404492530112020400280dd05d6058c1534005818e01fc0108005030e169403880c1005a044c033402d830e168401185a50c7e061c0368067262e1c348e8802d0b862bec30e82171dd601ca016c18700da4c5c389873f0c1e05cc1c284e7005901c600281870b42008c31c803324a201fc01085a50006264c0b18173031a02bc30685a7050e0344041807102ba089c326408380da020a068c4771cd6138a041c9ab015d01fe0108005030e1684011863f00fe264c0b98385031a020c09d84e70c1a05dc2d3806d02264c5c385853680ff00140c385a5011500b60bb8268804300140c385a1004616940108067005a524402e80df011605e44c18153225e4d6a016c021000a061c2d280ba804301ac0168139005a24a40168005030e1684011802101d603d2010c02d000600140c380af0b42008c0108a3f02e61b842ba85b101f2045a016c003000a061c2d080230c72264c019817302c602bc0168145120e037480081a10d0900b60028187004a0086143841d1366402a002c0050046168c0d180af004203945018a8f05760254045852b02e607ac03f4021809a24a402681a3000a008c2d180af017604e40e5802102a203d408b88f901a20bac4c1810101ee00b20d1c0050046168c001804d017500ae0bb8138800b0134494802b009a34d4057837f287e) (ReplayFast.packedGroup 6 0x10400d802d006300c401b80b48043515447c806308660084020803b008a012c0a08143098a01e47cd87830d7e084416b803d2869012e2628f7a808b515409e921f008a26a40698f3308ba115c045842b0782029487d403ba8aa02ac0d4813d01a60112010c22d0986183c32787830d7e0b5c069803a8007000c0119018800716bc4a7804b0b5e169c00180210b5a2552010c8d50a0623f402c82ef0f5a0224532880d00ae1c5c028892d004211dc713894880a301045a240038b5e012c46a8059117a4e440018948809f2a1c0158a7e809716bc47480438056239201dc041035100e6036801d09ce044c20e87570c7e2742002c03f0842107403380710352001401c803b214211847a4403b88d6117c7a8402d805a154a000c49f000100e60868000806f04a4000403581060002019c055000100b608f800080370004096800e80330bbc1428019040e0a8200cc4e705de006c00c830880370a1430885fb0dc21b8c3a986cd226611a4402401985de0a1400ad3dd040e2ffa005c00100fa138c26d81290035000e03e805a8003005403e802d002a02044fc80190002041401d8bc50066000c2028ea707fa03bc04b4003802a006408780810016000401d8035011a04540818105000500ce0008019020a135400a810f0102002c01d8035011a045408180038012000c1fb804f049200ca001c001002a0204059800b000600dc0ce8e251b9900de7128ec6806700dc0ba812280330054040803b0122000400a8081007602cc5e2804100ea00e40988019006605fc00a808100762f1401c813107fa0cdc0048d148073000402180390bde01d40734043800201d405382c08077000400a811900ea00ec16085e9015100ee04a80150102159a01cc001002a045405c403783060582017c5a5007500860368dbc800300b400a8081004200dc5e2809f00c6002c1098001012e0e44050802e8003000403180a104c2407a01bc015008202040048e230071008600a804100120084021804b013a005423b8027128e01b422587170d8e00dc468404b8042009ca8b88d08087020400a402fa072067471e402180fa0056025806f002a003c0428051001601d40108d23008645d410980b704da0002010c07b005e014403a8085208a00848e780bc80df003c05f8084802b003c025808500a201d400a90250b8227c4005905501760cbc8248d2322ea3eea00ac0850096002c05d80b12aaa01bc8248015065e26d205fc00b017702fc05d8043032e415205fc0bf005e05ec71f40bfa092064c72340bd80f641142058409068902ee03d819d1c8d02e605382bc816f40e403d903c816b02dc05a817b00f6393a05bce5120f2066484040b59ca6067483d40038abe02d40bd819d0005006e68980fa8033006400d8ae6810f01cc0474003810e000a05ac191000502ce9ce8002815f06ac00140a988a2000a008c01103ad029e00894d08147446c00140a180221a3a04dc0110f7902660088208812f004460a4095802233ca049d4170005023e8968002811750b40014089a256000a042c6370005020e166800281031264001407f8926000a03ec497000501de318800280eb186c00140738c32000a038c48d000501ae008890c80cf0044482406580221ffa031c01105f9018600888c680bf0044488405d8022242a02cc011121d0156317800280a318d4001404d802222ba024c4890005011e00888ee80531434014403f8022241a003c003000e234c2d088cd083a028445488c525120bac80c81088027000c219809d098254943fd400b80064ee4005804720a5002e00880030016300401f80490002004c248939d044609840679022807f004401f804720a61024205934b20d1011e0018013007e026c3da8e4503d6002c248837301b6067c0c480ff19fd00fe00180070006004c005849119fe0c040fd904721f608a4829808d065a04640928e230256011c79a8f071d923e4c0ff80b9007e36140e680bc8093000c009947724f9004e001800700063ee4005849700263bb201cc40100925572009c0132046000ca3b825f200e098494280008027004c764800304a2358c6684013800608a47dc800b007251dc13e804d02320494095955500de3cd47838f93208e004c00a80b91b0a083c1c786770002414c196927a809b0ba4722400b800630ec831804d00a2002c72240518006013431b8021071e026c770404da0a6000c00890630316419c0cc8e4500fa411c6aa90230c6a348c30d94b304c640ea005c18f22c6411a002c003001611541ab82b703c64f54002404ba782000a020c491000500c68b1833e804f009c494402b8676000a013c003004e125c0088e271209009e47080031b7e24a200bc003000e24aa008c003059e000c0158107013a031423b8017002224a420e8110802f000c015946f002e01040628477100a249447a85e300da002449b40118022005c020802b08e1006e28e8180802f000c16f80312a9603c40b681b9047e0ca400182cf018a005c8b6801b004e04c2018c0032a9615fc01840418296000a01acde1033a3c12018c0030bba5522016d4770005009e001831119a2473c83a802701d22ff4268402b8132000a014c50b1e49009e0ca8cc90291008e2b980028043000c2b98390801f30ec001400d8afe000a004c007000700340048077000500360048063001a))) (q (ReplayFast.packedGroup 5 0x2a009c007002a01b400d800f08ee002c00980f306ea1c4425e80af003a293c2d0894a803b00ac00d4013802a01b400d800f08ee001c009801d005d004e00d800f003a006c05780110026001c2fd83670489007603e8018802b006c007807d0029006e01a8003002200d4003800511d20a14a1182612331005600a89288033005404e4017800a013a005c017101600d400a8017004e001c06e84c1000a004400c800b14fe488c3628715088a10745b8400b802a00140088017004e0064005802b150d002e00380dd050a096c4d5834907f20474005401988ee003c5c880351c4e2a1a00bc011002e00d400a8005004e001c40681f511d1005e007807d002a009c00a809d001e11dc057800700da005c00c880f01ba00a40904019802a01b404e800f08ee001c2d081211caa4a2200bc015013a43cc003880f13560a1401a88ea802700d4021401180d600140088059000e005401180af00e601dc23b806700be01942d084c101ba0aba008c06b000e004c00d80af00be011c27482870022034c0cd92010099004600a806700220a4a009c059000b005c00280070026002400c803511cd0066004806b0b5e08a496691270f061afc91192b1101600f406c80f302e2107c00f4017802a001400385fb0c1a16bc004806b117600d4473809b2846449c3be82390342457c04e807d09c5004e00a8017000b00540028026802300fc01286bc800b001c2d7860d000a141429680350032069c036801300d243cc45588eb0c72027c3fd8a3f0f060042009c0350025006601a800d01022d2c47240058b5e007404084e7000e023c2ee8005003200b420e803f224e00842868439015900b60de801f00ca524402e40198a1e449c508805c800b139c00c8349005a014c002402d8b5e185414285fb0ea20dcc049401989ce071400281bd003e00b40264005801a107c20e8005003222d200ec4e7000e007403681c5006200fc45a801f083e006601080f301ba0062018c615000e0a1401c401f8b5e405ca524007800e008c46a8061000e00cc30685af118a526c0d084e311a1001e00a80090076232c469806d119a044c307800700624c5c38690bd0b7a169c00f864c800f005446588d1119a1074307803b0226018400488d300da22a42d28f77251200dc07484c111aa02bc3fc800711ad00ee00688d100fe2d2a01bc4e7003a16bc0bb85130e6614da018c015119612f426080e9013e1fe2016c09f00c9008617792b10d7a1afc85e86e108924b3200fd4bf00c1005601a80a100c6008400f802d003624e400a801b009200c200ac03f11f229cc87885af002a0352016c02128aa24d2010c02100c6) (q (ReplayFast.packedGroup 1 0x1fa400680a30006171413980992605001e00480108003002400d80af0026000400e8019006a25440038017002217ec12285a31175000600d800f0002) (ReplayFast.packedGroup 0 0x38001010e001400480011292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37619 : (runProg 6 (evenMask 217) (s37619,get4 s37619 0) p37619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u87 := (R u23 Z1129 23)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37619 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4909 u20 20) u84 84),Z7639,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5346 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6060,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6762,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5014 u48 48),(R Z7787 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5489 u48 48),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6240,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5619 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2550 121),Z6426,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,Z7121,Z3665,Z3665⟩⟩,⟨⟨(R Z700 u110 110),(R Z5222 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5812 u107 107),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R Z2716 u84 84),Z6592,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3881,(R Z7413 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4929,(R Z7690 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2095 57),Z6108,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6808 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z5038 u48 48),Z7828,(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5523 u93 93) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,Z6288,Z2299,Z2299⟩,⟨Z3471,Z6923,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5134 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1654 u128 128),Z5648,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2602,Z6468,Z2602,Z2602⟩,⟨Z3729,(R Z7166 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z758,Z5245,Z758,Z758⟩,⟨Z1824,Z5957,Z1824,Z1824⟩,⟨(R u62 Z2777 62),Z6646,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7469 u104 104),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4953,(R Z7739 u28 28),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R Z5423 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2154,(R Z6150 u104 104),Z2154,Z2154⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6841 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5071 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5555 u93 93) u107 107),Z1390,Z1390⟩,⟨(R u62 Z2367 62),Z6340,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3566,(R Z6987 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z609,(R (R Z5166 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5689 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3789,Z7261,Z3789,Z3789⟩⟩,⟨⟨Z800,Z5287,Z800,Z800⟩,⟨Z1847,Z5988,Z1847,Z1847⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6713,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4308 u90 90),Z7536,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4981,(R Z7757 u28 28),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5447 u48 48),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2193,Z6200,Z2193,Z2193⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5092 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5589 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6382 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3615,Z7061,Z3615,Z3615⟩⟩,⟨⟨Z653,(R Z5198 u90 90),Z653,Z653⟩,⟨(R u102 Z1750 102),Z5774,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2668,(R (R Z6550 u28 28) u104 104),Z2668,Z2668⟩,⟨Z3859,(R Z7322 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5320 u48 48) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4570,(R Z7591 u28 28),Z4570,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4914 u20 20) u48 48) u84 84),(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5353 u90 90),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2021 71),Z6070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6780,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z5022 u48 48) u107 107),(R Z7798 u104 104),(R u102 Z289 102)⟩,⟨(R u57 Z1248 57),Z5495,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z6248,Z2280,Z2280⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5119 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,Z6434,Z2567,Z2567⟩,⟨Z3692,(R Z7133 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5228 u48 48) u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1803,(R Z5821 u48 48),Z1803,Z1803⟩,⟨Z2732,Z6602,Z2732,Z2732⟩,⟨Z3886,Z7428,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4935,Z7701,(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5390 u48 48) u90 90),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6812,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7845 u104 104),(R u71 Z361 71)⟩,⟨Z1372,(R Z5528 u93 93),Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z6302,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3489,Z6933,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1658 u128 128),Z5668,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2611 u118 118),(R Z6476 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3739,Z7221,Z3739,Z3739⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),Z5253,(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨(R u63 Z2836 63),(R Z6674 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7491 u28 28),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4959 u48 48),(R Z7744 u28 28),(R u65 Z65 65)⟩,⟨Z1108,(R Z5427 u93 93),Z1108,Z1108⟩,⟨Z2161,Z6164,Z2161,Z2161⟩,⟨(R u63 Z3231 63),(R Z6845 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R Z5562 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,Z6352,Z2429,Z2429⟩,⟨Z3572,(R (R Z6996 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R (R Z5173 u20 20) u48 48) u84 84),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨Z2651,Z6518,Z2651,Z2651⟩,⟨Z3805,Z7276,Z3805,Z3805⟩⟩,⟨⟨Z804,(R Z5293 u48 48),Z804,Z804⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R u57 Z2940 57),Z6718,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4408 u93 93),(R Z7557 u104 104),(R Z4408 u93 93),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4985,(R (R Z7762 u28 28) u104 104),(R u76 Z178 76)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5465,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2202,(R Z6214 u104 104),Z2202,Z2202⟩,⟨Z3341,Z6867,Z3341,Z3341⟩⟩,⟨⟨Z473,(R (R Z5097 u20 20) u84 84),Z473,Z473⟩,⟨(R u23 Z1555 23),Z5593,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u57 Z2512 57),Z6394,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7073,Z3632,Z3632⟩⟩,⟨⟨Z663,(R Z5202 u90 90),Z663,Z663⟩,⟨(R u102 Z1755 102),Z5784,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2687 u56 56),(R Z6560 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3863,Z7336,Z3863,Z3863⟩⟩,⟨⟨Z859,(R (R Z5328 u90 90) u93 93),Z859,Z859⟩,⟨(R u102 Z1899 102),Z6028,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2960 121),Z6744,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4602 u107 107),(R Z7595 u28 28),(R Z4602 u107 107),(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4919 u20 20) u84 84),Z7654,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5361 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),Z6086,(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6786,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z5027 u107 107),(R Z7808 u104 104),(R u102 Z293 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5512 u93 93) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),Z6258,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3428,(R Z6896 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5123 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1634,(R Z5632 u48 48),Z1634,Z1634⟩,⟨Z2579,Z6448,Z2579,Z2579⟩,⟨Z3710,(R Z7153 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),Z5235,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),(R Z5838 u48 48),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2744 u61 61),Z6620,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R Z4094 u48 48),(R Z7446 u28 28),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4940 u90 90),(R Z7723 u104 104),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5397 u48 48) u90 90),Z1082,Z1082⟩,⟨(R Z2131 u107 107),Z6126,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3118 u128 128),(R Z6819 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5061 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5544 u48 48) u93 93),Z1376,Z1376⟩,⟨Z2339,(R Z6312 u28 28),Z2339,Z2339⟩,⟨Z3503,(R Z6941 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5155 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1672 1),(R Z5676 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6486,Z2620,Z2620⟩,⟨Z3763,(R Z7243 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z790 76),Z5271,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1832,Z5972,Z1832,Z1832⟩,⟨(R u120 Z2852 120),(R Z6684 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7517 u104 104),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4966 u93 93),(R Z7748 u28 28),(R u65 Z69 65)⟩,⟨Z1116,(R Z5434 u107 107),Z1116,Z1116⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6851 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5568 u48 48) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6360,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3589,Z7018,Z3589,Z3589⟩⟩,⟨⟨Z632,(R (R Z5179 u20 20) u84 84),Z632,Z632⟩,⟨(R Z1735 u38 38),(R Z5756 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,Z6532,Z2658,Z2658⟩,⟨Z3833,Z7288,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z817 1),Z5303,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1864,Z6004,Z1864,Z1864⟩,⟨(R u57 Z2947 57),Z6727,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4452,Z7572,Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4993 u107 107),(R Z7766 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5469,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨Z3355,(R Z6877 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z484,(R (R (R Z5103 u20 20) u84 84) u93 93),Z484,Z484⟩,⟨(R u23 Z1564 23),Z5609,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 Z2522 57),Z6404,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3641,Z7084,Z3641,Z3641⟩⟩,⟨⟨Z680,(R Z5208 u93 93),Z680,Z680⟩,⟨Z1762,(R (R Z5796 u48 48) u107 107),Z1762,Z1762⟩,⟨Z2695,(R Z6568 u28 28),Z2695,Z2695⟩,⟨Z3873,(R Z7358 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1905 102),Z6038,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2964 121),Z6749,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4636,(R Z7613 u104 104),Z4636,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4924,Z7677,(R u65 Z25 65)⟩,⟨(R u23 Z1027 23),(R Z5376 u90 90),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z6098,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5032,(R Z7823 u104 104),(R u71 Z320 71)⟩,⟨Z1341,(R Z5516 u93 93),Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z6272,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5130 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1643,Z5639,Z1643,Z1643⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3716,Z7157,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),(R Z5240 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z5848 u48 48),Z1820,Z1820⟩,⟨(R Z2766 u118 118),(R Z6634 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7457,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4945 u48 48) u90 90),(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨Z1089,(R Z5413 u90 90),Z1089,Z1089⟩,⟨Z2143,Z6134,Z2143,Z2143⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6834 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z5549 u93 93),Z1386,Z1386⟩,⟨(R Z2346 u110 110),Z6322,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3531,Z6965,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1694 65),Z5683,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6494 u28 28),Z2635,Z2635⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5278 u48 48) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1836,Z5980,Z1836,Z1836⟩,⟨(R (R Z2877 u87 87) u127 127),Z6698,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z4224,(R (R Z7526 u28 28) u104 104),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4973 u93 93),(R Z7752 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),Z5438,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z450,(R (R (R Z5086 u20 20) u84 84) u90 90),Z450,Z450⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5577 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,Z6368,Z2487,Z2487⟩,⟨Z3595,Z7033,Z3595,Z3595⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5188 u20 20) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1743 102),Z5762,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2663,(R Z6542 u28 28),Z2663,Z2663⟩,⟨Z3840,Z7298,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z843 65),(R Z5315 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1868,(R Z6012 u104 104),Z1868,Z1868⟩,⟨(R u121 Z2952 121),Z6732,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4482,(R Z7583 u104 104),Z4482,Z4482⟩⟩⟩,⟨⟨⟨Z247,Z4997,(R Z7777 u104 104),Z247⟩,⟨Z1222,(R Z5481 u48 48),Z1222,Z1222⟩,⟨Z2244,Z6232,Z2244,Z2244⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1585,Z5613,Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6416,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7100,Z3647,Z3647⟩⟩,⟨⟨Z686,(R Z5215 u48 48),Z686,Z686⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5802 u107 107),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u120 Z2703 120),Z6580,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3877,Z7366,Z3877,Z3877⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5342 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6046,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6756,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4905 u20 20) u84 84) u90 90),Z7622,(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4911 u20 20) u84 84),(R Z7643 u28 28),(R u1 Z6 1)⟩,⟨Z917,(R Z5347 u90 90),Z917,Z917⟩,⟨(R u71 Z2016 71),(R Z6062 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6764,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z286 102),Z5015,(R Z7789 u104 104),(R u102 Z286 102)⟩,⟨Z1235,(R Z5490 u48 48),Z1235,Z1235⟩,⟨(R (R Z2267 u12 12) u48 48),Z6242,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5115 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5621 u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2551 121),Z6428,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R Z7123 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z701 u110 110),(R Z5223 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1792,(R Z5817 u48 48),Z1792,Z1792⟩,⟨Z2719,Z6594,Z2719,Z2719⟩,⟨Z3882,Z7416,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4930 u48 48),(R (R Z7692 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1073 u87 87) u93 93),(R (R Z5384 u90 90) u107 107),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u57 Z2097 57),Z6112,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3079,Z6809,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z329 71),(R Z5040 u48 48),Z7829,(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5524 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,Z6292,Z2308,Z2308⟩,⟨Z3472,Z6925,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5136 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1655 u128 128),Z5664,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2607 u118 118),Z6469,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3733,(R Z7197 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5248,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R Z6654 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),Z7470,(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4956,(R Z7740 u28 28),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5424 u48 48) u93 93),Z1103,Z1103⟩,⟨Z2157,Z6154,Z2157,Z2157⟩,⟨(R u126 Z3199 126),(R Z6842 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5557 u93 93) u107 107),Z1391,Z1391⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,⟨Z3568,Z6988,Z3568,Z3568⟩⟩,⟨⟨Z618,(R (R Z5168 u20 20) u84 84),Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z5691 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6512,Z2646,Z2646⟩,⟨Z3795,Z7262,Z3795,Z3795⟩⟩,⟨⟨(R u76 Z801 76),Z5288,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1848,(R Z5990 u28 28),Z1848,Z1848⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6714,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z4322,(R Z7541 u104 104),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4982 u107 107),(R (R Z7759 u28 28) u104 104),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5449,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨Z3333,(R Z6864 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5094 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5590,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6384 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3616,(R Z7063 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z654,(R (R Z5199 u90 90) u107 107),Z654,Z654⟩,⟨(R u102 Z1751 102),Z5775,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2669,(R (R Z6552 u28 28) u104 104),Z2669,Z2669⟩,⟨Z3860,Z7325,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R Z5321 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),Z6022,(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R u121 Z2957 121),Z6740,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4584,(R (R Z7592 u28 28) u104 104),Z4584,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4915 u20 20) u84 84),(R Z7649 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z958,(R (R Z5354 u90 90) u107 107),Z958,Z958⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6782,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,(R Z5023 u107 107),Z7799,Z290⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),Z6252,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6438,Z2572,Z2572⟩,⟨Z3696,(R Z7135 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),(R Z5230 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),Z5824,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z6610 u104 104),Z2735,Z2735⟩,⟨(R (R Z4050 u20 20) u84 84),Z7437,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4937 u90 90),(R Z7707 u104 104),(R u65 Z34 65)⟩,⟨Z1077,(R Z5391 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6813 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5058 u20 20) u84 84),(R Z7846 u104 104),(R u71 Z362 71)⟩,⟨Z1373,(R Z5530 u93 93),Z1373,Z1373⟩,⟨(R Z2320 u61 61),Z6304,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3491,(R Z6936 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5151 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R Z2612 u118 118),Z6478,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3750,(R Z7222 u104 104),Z3750,Z3750⟩⟩,⟨⟨(R u76 Z785 76),Z5256,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1829,Z5966,Z1829,Z1829⟩,⟨(R u23 Z2838 23),(R Z6678 u104 104),(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R (R Z4170 u20 20) u84 84),Z7495,(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4960,(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨Z1110,(R Z5429 u93 93),Z1110,Z1110⟩,⟨Z2162,Z6166,Z2162,Z2162⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6846 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5564 u93 93),Z1427,Z1427⟩,⟨Z2431,Z6354,Z2431,Z2431⟩,⟨Z3574,(R Z6999 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R (R Z5174 u20 20) u48 48) u84 84),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1714,(R Z5753 u107 107),Z1714,Z1714⟩,⟨Z2652,Z6520,Z2652,Z2652⟩,⟨Z3806,(R Z7278 u104 104),Z3806,Z3806⟩⟩,⟨⟨Z808,(R Z5294 u48 48),Z808,Z808⟩,⟨Z1858,Z5998,Z1858,Z1858⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4416 u93 93),Z7562,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4986,(R Z7763 u28 28),(R u76 Z182 76)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5466 u48 48),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2204,(R Z6216 u104 104),Z2204,Z2204⟩,⟨Z3351,(R Z6874 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5098 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1557 63),Z5594,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2515 57),Z6398,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7075,Z3633,Z3633⟩⟩,⟨⟨Z665,(R Z5203 u90 90),Z665,Z665⟩,⟨(R u102 Z1756 102),(R (R Z5789 u48 48) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6562 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3864,Z7337,Z3864,Z3864⟩⟩,⟨⟨Z864,(R (R Z5330 u90 90) u93 93),Z864,Z864⟩,⟨(R u102 Z1900 102),Z6030,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4614 u107 107),(R Z7596 u28 28),(R Z4614 u107 107),(R Z4614 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4921 u90 90),Z7656,(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5373 u90 90) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56),Z6090,(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z3032 57),(R Z6788 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,(R Z5029 u48 48),(R Z7809 u104 104),Z294⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5513 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,Z6260,Z2285,Z2285⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5125 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1637,(R Z5633 u48 48),Z1637,Z1637⟩,⟨Z2581,Z6452,Z2581,Z2581⟩,⟨Z3712,Z7154,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),Z5237,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R Z5839 u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2745 u61 61),Z6622,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4102,(R (R Z7448 u28 28) u104 104),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4942 u90 90),(R Z7725 u104 104),(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5398 u48 48) u90 90),Z1083,Z1083⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,⟨(R Z3119 u128 128),Z6823,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5063 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,(R Z5545 u93 93),Z1377,Z1377⟩,⟨(R Z2342 u110 110),Z6314,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,Z6942,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1674 1),(R Z5678 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z6488,Z2623,Z2623⟩,⟨Z3775,(R Z7250 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u76 Z791 76),Z5272,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨(R u120 Z2854 120),(R Z6686 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R (R Z4184 u20 20) u84 84),Z7518,(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4967 u93 93),(R (R Z7749 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1119,Z5435,Z1119,Z1119⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6852,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z440,(R (R (R Z5082 u20 20) u84 84) u90 90),Z440,Z440⟩,⟨Z1461,(R (R Z5570 u48 48) u93 93),Z1461,Z1461⟩,⟨(R Z2451 u127 127),(R Z6362 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,(R Z7027 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z638,(R (R Z5181 u20 20) u84 84),Z638,Z638⟩,⟨(R Z1738 u38 38),(R Z5757 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2660,(R Z6534 u28 28),Z2660,Z2660⟩,⟨Z3835,Z7289,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z823 1),Z5308,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u104 104),Z6006,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6729,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4464,Z7574,Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4994,(R Z7767 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5474 u48 48) u107 107),Z1182,Z1182⟩,⟨Z2212,Z6226,Z2212,Z2212⟩,⟨Z3357,Z6879,Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1566 63),(R Z5610 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z7088,Z3642,Z3642⟩⟩,⟨⟨Z681,Z5210,Z681,Z681⟩,⟨Z1765,(R (R Z5797 u48 48) u107 107),Z1765,Z1765⟩,⟨(R u120 Z2697 120),Z6572,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3874,(R Z7359 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5334 u90 90) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z6040,Z1914,Z1914⟩,⟨Z2965,Z6751,Z2965,Z2965⟩,⟨(R Z4668 u48 48),Z7614,(R Z4668 u48 48),(R Z4668 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4925,(R Z7680 u104 104),(R u65 Z26 65)⟩,⟨Z1032,(R Z5377 u90 90),Z1032,Z1032⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6801 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5034,(R Z7824 u104 104),(R u71 Z322 71)⟩,⟨Z1355,(R Z5517 u93 93),Z1355,Z1355⟩,⟨(R Z2289 u107 107),(R Z6276 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3454,(R Z6912 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1644,Z5641,Z1644,Z1644⟩,⟨Z2586,Z6462,Z2586,Z2586⟩,⟨Z3719,(R Z7163 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z749 71),Z5241,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,Z5858,Z1821,Z1821⟩,⟨(R Z2767 u118 118),Z6638,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7458,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4947 u90 90),(R (R Z7736 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z1095,(R Z5419 u93 93),Z1095,Z1095⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6835,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5067 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5551 u93 93) u107 107),Z1387,Z1387⟩,⟨Z2347,Z6328,Z2347,Z2347⟩,⟨Z3547,(R Z6966 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1695 65),Z5685,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,Z6500,Z2637,Z2637⟩,⟨Z3782,(R Z7255 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z797 76),(R Z5283 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1837,Z5982,Z1837,Z1837⟩,⟨(R u120 Z2911 120),Z6702,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z4248,(R Z7527 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4974 u93 93),(R Z7753 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),Z5439,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2187 u110 110),(R Z6194 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,Z6859,Z3321,Z3321⟩⟩,⟨⟨Z458,(R (R (R Z5088 u20 20) u84 84) u93 93),Z458,Z458⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5579 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6370,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩,⟨⟨(R Z650 u93 93),(R Z5193 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1744 102),(R Z5768 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2664,(R Z6544 u28 28),Z2664,Z2664⟩,⟨Z3841,Z7300,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z845 65),(R Z5317 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1869 u104 104),Z6014,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2953 121),Z6733,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4486 u48 48),(R Z7588 u28 28),(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4998,Z7778,(R (R Z268 u5 5) u8 8)⟩,⟨(R u120 Z1223 120),Z5482,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨Z3375,Z6885,Z3375,Z3375⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5615,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2544 121),Z6420,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩,⟨⟨Z689,Z5216,Z689,Z689⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5803 u107 107),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u120 Z2704 120),(R Z6582 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3878,Z7367,Z3878,Z3878⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5343 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6050,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6757,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4906 u20 20) u84 84),(R Z7623 u104 104),(R (R Z4906 u20 20) u84 84),(R (R Z4906 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7646 u28 28),(R u1 Z7 1)⟩,⟨(R u23 Z928 23),(R Z5348 u90 90),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u71 Z2018 71),Z6066,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6769 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z287,Z5019,Z7791,Z287⟩,⟨(R u57 Z1239 57),(R Z5492 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6244,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3417,Z6890,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5117 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨Z2560,(R Z6430 u104 104),Z2560,Z2560⟩,⟨Z3690,(R Z7130 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z702 u110 110),(R Z5225 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1794,(R Z5818 u48 48),Z1794,Z1794⟩,⟨Z2722,Z6596,Z2722,Z2722⟩,⟨Z3883,Z7417,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4931,(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),(R (R Z5385 u90 90) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2099 57),Z6114,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3092 u64 64),Z6810,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z5043,Z7830,(R u71 Z331 71)⟩,⟨Z1368,(R (R Z5525 u48 48) u93 93),Z1368,Z1368⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨Z3475,(R Z6927 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1656 u128 128),(R Z5665 u48 48),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2608 u118 118),Z6472,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3735,(R Z7210 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),Z5250,(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1826,Z5960,Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z6664,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R (R Z4162 u20 20) u48 48) u84 84),(R Z7479 u104 104),(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4957 u107 107),(R Z7741 u28 28),(R u65 Z63 65)⟩,⟨Z1104,(R Z5425 u93 93),Z1104,Z1104⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨(R u126 Z3206 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5559 u48 48) u93 93),Z1392,Z1392⟩,⟨(R u63 Z2413 63),Z6348,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3569,(R Z6992 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5170 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6514 u104 104),Z2647,Z2647⟩,⟨Z3799,(R Z7267 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u76 Z802 76),Z5290,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1852,(R Z5992 u28 28),Z1852,Z1852⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6715,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4392 u93 93),(R Z7547 u104 104),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4983,(R (R Z7760 u28 28) u104 104),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5452,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2196,Z6206,Z2196,Z2196⟩,⟨Z3337,Z6865,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z5591 u48 48),Z1553,Z1553⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,⟨Z3619,Z7069,Z3619,Z3619⟩⟩,⟨⟨Z657,(R Z5200 u90 90),Z657,Z657⟩,⟨Z1752,Z5777,Z1752,Z1752⟩,⟨Z2674,(R Z6554 u28 28),Z2674,Z2674⟩,⟨Z3861,Z7326,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R Z5322 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),Z6024,(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u121 Z2958 121),Z6741,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4590 u107 107),(R Z7593 u28 28),(R Z4590 u107 107),(R Z4590 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4916 u20 20) u84 84),(R Z7650 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5355 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z6080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6783 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z5024 u107 107),Z7800,(R u102 Z291 102)⟩,⟨(R u121 Z1277 121),(R Z5509 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,(R Z6254 u28 28),Z2282,Z2282⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5121 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z6440,Z2573,Z2573⟩,⟨Z3707,Z7145,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R Z5231 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z5826,Z1814,Z1814⟩,⟨(R Z2740 u61 61),(R Z6612 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨(R Z4086 u107 107),(R Z7439 u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4938 u90 90) u93 93),(R Z7713 u104 104),Z35⟩,⟨Z1079,(R Z5392 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z6814,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5059 u20 20) u84 84) u93 93),Z7849,(R u71 Z363 71)⟩,⟨Z1374,(R (R Z5542 u93 93) u107 107),Z1374,Z1374⟩,⟨Z2332,Z6308,Z2332,Z2332⟩,⟨Z3495,Z6937,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5152 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1663 1),(R (R Z5673 u48 48) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6480,Z2613,Z2613⟩,⟨Z3754,Z7232,Z3754,Z3754⟩⟩,⟨⟨Z787,Z5269,Z787,Z787⟩,⟨Z1830,Z5968,Z1830,Z1830⟩,⟨(R u63 (R u23 Z2840 23) 63),(R Z6680 u104 104),(R u63 (R u23 Z2840 23) 63),(R u63 (R u23 Z2840 23) 63)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7506,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4961,(R Z7746 u28 28),(R u65 Z67 65)⟩,⟨Z1113,Z5431,Z1113,Z1113⟩,⟨Z2164,Z6172,Z2164,Z2164⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6847 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R (R Z5566 u48 48) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6356,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3575,(R Z7000 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z626,(R (R (R Z5176 u20 20) u48 48) u84 84),Z626,Z626⟩,⟨Z1726,(R (R Z5754 u48 48) u107 107),Z1726,Z1726⟩,⟨Z2656,Z6522,Z2656,Z2656⟩,⟨Z3823,(R Z7283 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z811,(R Z5296 u48 48),Z811,Z811⟩,⟨Z1859,Z6000,Z1859,Z1859⟩,⟨(R u57 Z2945 57),(R Z6721 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4422,Z7563,Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4987,(R Z7764 u28 28),(R u76 Z185 76)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5467,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2207,Z6218,Z2207,Z2207⟩,⟨Z3352,(R Z6875 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5100 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u23 Z1558 23),Z5596,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u57 Z2518 57),Z6400,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7077 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z673 u30 30),(R Z5204 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u102 Z1757 102),(R Z5790 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2693 120),(R Z6564 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3866,(R Z7355 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z873,(R (R (R Z5331 u90 90) u93 93) u107 107),Z873,Z873⟩,⟨(R u102 Z1902 102),Z6032,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2962 121),Z6746,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4616 u107 107),Z7599,(R Z4616 u107 107),(R Z4616 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4922,Z7674,(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R Z5374 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56),Z6092,(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56),(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z3033 57),Z6789,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z5030,(R Z7810 u104 104),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R (R Z5514 u48 48) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2286 76),Z6262,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5128 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1638,(R Z5634 u48 48),Z1638,Z1638⟩,⟨Z2582,(R Z6454 u28 28),Z2582,Z2582⟩,⟨Z3713,Z7155,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R Z5238 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R Z5841 u48 48),Z1818,Z1818⟩,⟨Z2758,Z6630,Z2758,Z2758⟩,⟨Z4116,(R Z7449 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4943 u90 90) u107 107),Z7728,(R u1 Z39 1)⟩,⟨Z1086,(R (R Z5401 u48 48) u90 90),Z1086,Z1086⟩,⟨Z2140,(R Z6130 u28 28),Z2140,Z2140⟩,⟨(R Z3120 u128 128),(R Z6829 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1384,(R Z5546 u93 93),Z1384,Z1384⟩,⟨(R Z2344 u110 110),Z6316,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3528,Z6955,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1689 65),(R Z5680 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6490,Z2632,Z2632⟩,⟨Z3776,(R (R Z7252 u28 28) u104 104),Z3776,Z3776⟩⟩,⟨⟨Z794,Z5273,Z794,Z794⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u120 Z2857 120),Z6690,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4200 u93 93),(R Z7522 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4971 u93 93),(R Z7750 u28 28),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),(R Z5436 u48 48),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2183 u110 110),Z6186,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3317,Z6854,Z3317,Z3317⟩⟩,⟨⟨Z446,(R (R (R Z5083 u20 20) u84 84) u90 90),Z446,Z446⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5573 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,(R Z7029 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5183 u20 20) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1739 102),(R Z5759 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2661,(R Z6536 u28 28),Z2661,Z2661⟩,⟨Z3837,Z7294,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5313 u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u104 104),Z6008,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2949 121),Z6730,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4474,(R Z7578 u28 28),Z4474,Z4474⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4995 u48 48),(R Z7768 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u23 Z1184 23),(R Z5475 u107 107),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2213,Z6228,Z2213,Z2213⟩,⟨Z3359,Z6880,Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z493,Z493⟩,⟨(R u63 (R u23 Z1568 23) 63),Z5611,(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩,⟨(R u121 Z2538 121),(R Z6410 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7090 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨Z1767,(R (R Z5798 u48 48) u107 107),Z1767,Z1767⟩,⟨(R u120 Z2698 120),Z6574,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3875,(R Z7360 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z897,(R (R Z5338 u90 90) u93 93),Z897,Z897⟩,⟨Z1923,Z6042,Z1923,Z1923⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6753,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4702,Z7619,Z4702,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4927,Z7683,(R u65 Z27 65)⟩,⟨(R u23 Z1038 23),(R Z5380 u90 90),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u57 Z2086 57),Z6102,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6802,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5036 u48 48),(R Z7825 u104 104),(R u71 Z324 71)⟩,⟨Z1358,(R Z5519 u93 93),Z1358,Z1358⟩,⟨Z2295,Z6278,Z2295,Z2295⟩,⟨Z3469,Z6919,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5132 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1646,Z5643,Z1646,Z1646⟩,⟨Z2589,Z6464,Z2589,Z2589⟩,⟨Z3722,(R Z7164 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R Z2769 u118 118),Z6642,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R (R Z4142 u20 20) u84 84),Z7461,(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4950 u90 90),(R Z7737 u28 28),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R Z5421 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,Z6138,Z2147,Z2147⟩,⟨(R u62 Z3189 62),(R Z6839 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5068 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1388,Z1388⟩,⟨(R u62 Z2354 62),(R Z6330 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3563,Z6976,Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R (R Z5163 u20 20) u84 84) u107 107),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5687 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6506,Z2642,Z2642⟩,⟨Z3783,(R Z7256 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z798,(R Z5285 u48 48),Z798,Z798⟩,⟨Z1838,Z5984,Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6704,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7529 u28 28),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4975 u93 93),(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),Z5444,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2188 u110 110),(R Z6196 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨Z459,(R (R Z5089 u20 20) u84 84),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5582 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6374,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3613,(R Z7058 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5194 u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z5769 u48 48),Z1746,Z1746⟩,⟨Z2665,(R Z6546 u28 28),Z2665,Z2665⟩,⟨Z3854,(R Z7302 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5318 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u104 104),Z6016,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4506,(R Z7589 u28 28),Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5000,Z7779,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1224 120),Z5486,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,Z6236,Z2250,Z2250⟩,⟨Z3376,Z6886,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5617 u107 107),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6422,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7102 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z692,Z5218,Z692,Z692⟩,⟨(R Z1789 u3 3),(R Z5805 u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2706,(R Z6584 u104 104),Z2706,Z2706⟩,⟨Z3879,(R Z7388 u104 104),Z3879,Z3879⟩⟩,⟨⟨(R Z913 u84 84),(R Z5344 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6052,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z7625 u104 104),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4913 u20 20) u84 84),(R (R Z7647 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u23 Z935 23),(R Z5350 u90 90),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z5021 u107 107),Z7792,(R u102 Z288 102)⟩,⟨(R u57 Z1242 57),Z5494,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,Z6246,Z2279,Z2279⟩,⟨Z3420,(R Z6891 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z5625 u48 48),Z1614,Z1614⟩,⟨Z2564,(R Z6432 u104 104),Z2564,Z2564⟩,⟨Z3691,(R (R Z7132 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u110 110),(R Z5227 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1797,(R Z5819 u48 48),Z1797,Z1797⟩,⟨Z2725,Z6600,Z2725,Z2725⟩,⟨Z3884,(R Z7418 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4933,(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z5388 u90 90) u107 107),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u121 Z2115 121),Z6116,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6811,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5045,(R Z7844 u104 104),(R (R u71 Z333 71) u87 87)⟩,⟨Z1369,(R Z5526 u93 93),Z1369,Z1369⟩,⟨(R Z2316 u61 61),Z6300,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3488,Z6928,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5149 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1657 u128 128),Z5666,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2610,(R Z6474 u104 104),Z2610,Z2610⟩,⟨Z3737,(R Z7217 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R Z5251 u48 48),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨Z2825,Z6672,Z2825,Z2825⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7481 u104 104),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4958,(R (R Z7743 u28 28) u104 104),(R u65 Z64 65)⟩,⟨Z1105,(R Z5426 u93 93),Z1105,Z1105⟩,⟨Z2160,Z6162,Z2160,Z2160⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6844 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5560 u93 93),Z1393,Z1393⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z6350,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3570,(R Z6994 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R (R Z5172 u20 20) u48 48) u84 84),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1706,Z5700,Z1706,Z1706⟩,⟨Z2649,(R Z6516 u104 104),Z2649,Z2649⟩,⟨Z3803,Z7275,Z3803,Z3803⟩⟩,⟨⟨(R u76 Z803 76),(R Z5292 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6716,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4396 u48 48) u93 93),Z7548,(R (R Z4396 u48 48) u93 93),(R (R Z4396 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4984 u48 48),(R (R Z7761 u28 28) u104 104),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5464 u107 107),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨Z3339,Z6866,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5096 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1554,Z5592,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6390,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7072 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z659,(R (R Z5201 u48 48) u90 90),Z659,Z659⟩,⟨Z1753,Z5779,Z1753,Z1753⟩,⟨Z2680,(R Z6558 u28 28),Z2680,Z2680⟩,⟨Z3862,(R Z7327 u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5327 u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6026,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),(R Z6743 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4594 u48 48) u107 107),(R Z7594 u28 28),(R (R Z4594 u48 48) u107 107),(R (R Z4594 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4917 u20 20) u84 84),(R Z7651 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5356 u48 48) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2024 u104 104),(R Z6082 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6785,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z5025 u107 107),Z7801,(R u102 Z292 102)⟩,⟨Z1296,(R Z5511 u93 93),Z1296,Z1296⟩,⟨(R u76 Z2283 76),(R Z6256 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5122 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1633,Z5630,Z1633,Z1633⟩,⟨Z2576,Z6446,Z2576,Z2576⟩,⟨Z3708,(R Z7147 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R Z5233 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),Z5833,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2741 u61 61),Z6614,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨(R Z4088 u107 107),(R Z7444 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4939 u90 90),Z7714,(R u1 Z36 1)⟩,⟨Z1080,(R Z5395 u90 90),Z1080,Z1080⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,Z6818,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5060 u20 20) u84 84),Z7851,(R u71 Z365 71)⟩,⟨Z1375,(R Z5543 u93 93),Z1375,Z1375⟩,⟨Z2336,(R Z6310 u28 28),Z2336,Z2336⟩,⟨Z3498,Z6939,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5153 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),(R Z5674 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6484,Z2619,Z2619⟩,⟨Z3756,(R Z7233 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z788,(R Z5270 u48 48),Z788,Z788⟩,⟨Z1831,Z5970,Z1831,Z1831⟩,⟨(R u63 (R u23 Z2843 23) 63),(R Z6682 u104 104),(R u63 (R u23 Z2843 23) 63),(R u63 (R u23 Z2843 23) 63)⟩,⟨(R (R Z4176 u20 20) u84 84),Z7508,(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4962,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z2166,Z6178,Z2166,Z2166⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6849,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R Z5567 u48 48) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2449 u107 107),Z6358,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3579,(R Z7011 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z629,(R (R Z5178 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1734 u38 38),(R Z5755 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,Z6524,Z2657,Z2657⟩,⟨Z3830,(R Z7285 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,Z6002,Z1860,Z1860⟩,⟨(R u57 Z2946 57),(R Z6726 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4448,(R Z7568 u28 28),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4992,(R Z7765 u28 28),(R Z190 u84 84)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5468,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2209,Z6222,Z2209,Z2209⟩,⟨Z3353,(R Z6876 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1560 63),(R Z5608 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2521 57),Z6402,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3637,Z7082,Z3637,Z3637⟩⟩,⟨⟨Z679,(R Z5206 u90 90),Z679,Z679⟩,⟨Z1758,(R Z5792 u107 107),Z1758,Z1758⟩,⟨Z2694,(R Z6566 u28 28),Z2694,Z2694⟩,⟨Z3868,(R (R Z7357 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨Z882,(R (R Z5332 u90 90) u93 93),Z882,Z882⟩,⟨(R u102 Z1903 102),Z6034,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2963 121),Z6747,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4624 u48 48),(R Z7607 u104 104),(R Z4624 u48 48),(R Z4624 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4923 u93 93),Z7675,(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5375 u48 48) u90 90),Z1023,Z1023⟩,⟨(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),Z6094,(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z3034 57),Z6791,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),Z5031,Z7813,(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5515 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),Z6268,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1640,(R Z5636 u48 48),Z1640,Z1640⟩,⟨Z2584,(R Z6456 u28 28),Z2584,Z2584⟩,⟨Z3715,Z7156,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),Z5239,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5845 u48 48),Z1819,Z1819⟩,⟨Z2761,Z6632,Z2761,Z2761⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7451 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4944 u90 90),(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨Z1088,(R Z5406 u90 90),Z1088,Z1088⟩,⟨Z2141,(R Z6132 u28 28),Z2141,Z2141⟩,⟨(R Z3123 u128 128),Z6831,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z387,(R (R Z5065 u20 20) u84 84),Z387,Z387⟩,⟨Z1385,(R Z5547 u93 93),Z1385,Z1385⟩,⟨(R Z2345 u110 110),Z6318,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3530,(R Z6961 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6492,Z2634,Z2634⟩,⟨Z3778,(R Z7253 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u76 Z795 76),Z5275,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1835,Z5978,Z1835,Z1835⟩,⟨Z2863,Z6694,Z2863,Z2863⟩,⟨Z4206,(R Z7524 u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4972 u48 48) u93 93),(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),Z5437,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2185 u110 110),Z6188,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨Z447,(R (R (R Z5084 u20 20) u84 84) u90 90),Z447,Z447⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5575 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6366,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3594,Z7032,Z3594,Z3594⟩⟩,⟨⟨Z647,(R (R Z5185 u20 20) u84 84),Z647,Z647⟩,⟨Z1740,(R Z5761 u48 48),Z1740,Z1740⟩,⟨Z2662,(R Z6538 u28 28),Z2662,Z2662⟩,⟨Z3839,(R Z7297 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z840 65),(R Z5314 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u104 104),(R Z6010 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2951 121),Z6731,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4478 u107 107),Z7582,(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4996,Z7773,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R Z5479 u107 107),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨Z2242,Z6230,Z2242,Z2242⟩,⟨Z3372,Z6881,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u63 (R u23 Z1571 23) 63),Z5612,(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩,⟨(R u121 Z2541 121),(R Z6412 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z684,(R Z5213 u107 107),Z684,Z684⟩,⟨Z1773,(R (R Z5800 u48 48) u107 107),Z1773,Z1773⟩,⟨Z2700,Z6576,Z2700,Z2700⟩,⟨Z3876,(R Z7361 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z909,(R Z5340 u90 90),Z909,Z909⟩,⟨(R u102 Z1957 102),Z6044,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4904 u20 20) u84 84),Z7620,(R (R Z4904 u20 20) u84 84),(R (R Z4904 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4928 u107 107),(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z1056,(R (R Z5382 u90 90) u107 107),Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z6106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6807,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5037 u48 48),Z7827,(R u71 Z326 71)⟩,⟨Z1361,(R Z5522 u93 93),Z1361,Z1361⟩,⟨Z2297,Z6284,Z2297,Z2297⟩,⟨Z3470,(R Z6922 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5133 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1649,Z5645,Z1649,Z1649⟩,⟨Z2596,Z6466,Z2596,Z2596⟩,⟨Z3725,(R Z7165 u104 104),Z3725,Z3725⟩⟩,⟨⟨Z754,Z5243,Z754,Z754⟩,⟨Z1823,Z5956,Z1823,Z1823⟩,⟨(R Z2770 u118 118),Z6644,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7463 u104 104),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4952 u93 93),(R Z7738 u28 28),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R (R Z5422 u93 93) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z6840 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5069 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5553 u93 93) u107 107),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6334,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3564,Z6978,Z3564,Z3564⟩⟩,⟨⟨Z606,(R (R (R Z5165 u20 20) u48 48) u84 84),Z606,Z606⟩,⟨(R u65 Z1700 65),(R Z5688 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6508,Z2643,Z2643⟩,⟨Z3784,Z7258,Z3784,Z3784⟩⟩,⟨⟨Z799,Z5286,Z799,Z799⟩,⟨Z1846,Z5986,Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6708,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z4294 u90 90),Z7535,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4979,(R Z7756 u28 28),Z141⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5445 u107 107),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2191,Z6198,Z2191,Z2191⟩,⟨Z3325,Z6861,Z3325,Z3325⟩⟩,⟨⟨Z460,(R (R Z5090 u20 20) u84 84),Z460,Z460⟩,⟨(R u126 Z1542 126),Z5588,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6376,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3614,Z7059,Z3614,Z3614⟩⟩,⟨⟨Z652,(R Z5195 u90 90),Z652,Z652⟩,⟨(R u102 Z1749 102),(R Z5772 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2666,(R Z6548 u28 28),Z2666,Z2666⟩,⟨Z3858,Z7303,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),(R Z5319 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4554 u107 107),(R Z7590 u28 28),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5012 u107 107),Z7780,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1228 120),(R Z5488 u48 48),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,Z6238,Z2256,Z2256⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z5111 u20 20) u84 84) u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5618 u48 48) u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6424,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7112,Z3663,Z3663⟩⟩,⟨⟨Z695,Z5220,Z695,Z695⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5809 u107 107),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u120 Z2709 120),Z6586,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3880,Z7394,Z3880,Z3880⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5345 u48 48) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6054,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6760,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4908 u20 20) u84 84),Z7637,(R (R Z4908 u20 20) u84 84),(R (R Z4908 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37619 ok37619)
