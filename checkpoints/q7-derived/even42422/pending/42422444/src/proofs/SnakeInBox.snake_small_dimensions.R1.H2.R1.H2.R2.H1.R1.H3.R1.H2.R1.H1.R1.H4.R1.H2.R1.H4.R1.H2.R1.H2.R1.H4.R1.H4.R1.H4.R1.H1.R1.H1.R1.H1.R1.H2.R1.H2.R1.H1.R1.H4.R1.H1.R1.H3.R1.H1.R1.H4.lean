import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s21599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130514566540247052) (lf 90117) (lf 90117)) (node (lf 100617059360931) (lf 7453223277486374420500) (lf 100617059360931) (lf 100617059360931)) (lf 14295916691) (lf 3277145)) (node (node (lf 42334217805837) (lf 1130525563669954602) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879694480) (lf 792723704705744922) (lf 11879694480) (lf 11879694480)) (lf 141302345375905) (lf 102263910383674)) (node (node (lf 10537312403) (lf 6125012661583527231496) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 1071953479344177188) (lf 1663171) (lf 1663171)) (lf 131407076245678) (lf 16644522042)) (node (node (lf 6936696433977169445004) (lf 5682272791614206427148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416455883) (lf 1044939579503476798) (lf 120410416455883) (lf 120410416455883)) (lf 3244301) (lf 981886979388473402))) (node (node (node (lf 1597579) (lf 138001058545686) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 7674755343157132083220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1826967) (lf 3457387)) (node (node (lf 647215) (lf 138003608961118) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 1044936278955327514) (lf 101717107859607) (lf 101717107859607)) (lf 128108474179749) (lf 15301959786)) (node (node (lf 1499287) (lf 7010510420318724866056) (lf 1499287) (lf 1499287)) (node (lf 117111478853765) (lf 96768164036646) (lf 117111478853765) (lf 117111478853765)) (lf 1728691) (lf 13422641224)) (node (node (lf 6375858207) (lf 6272613637970259607564) (lf 6375858207) (lf 6375858207)) (node (lf 130306155323533) (lf 8781532989073698357310) (lf 130306155323533) (lf 130306155323533)) (lf 3326231) (lf 136352864206912))) (node (node (node (lf 9463472261) (lf 137999044771866) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 738672808166719510) (lf 103915728511141) (lf 103915728511141)) (lf 9224371956933029609626) (lf 3408255)) (node (node (lf 5435957261) (lf 1130534362313244752) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 7453223284083444187168) (lf 105015911276699) (lf 105015911276699)) (lf 16577847527) (lf 16644276252)) (node (node (lf 101165137297544) (lf 101164197281800) (lf 101165137297544) (lf 101165137297544)) (node (lf 126457663258818) (lf 7453340383171314171946) (lf 126457663258818) (lf 126457663258818)) (lf 2105595) (lf 15302656096)) (node (node (lf 10805829789) (lf 855785093665898508) (lf 10805829789) (lf 10805829789)) (node (lf 1712335) (lf 8781587035567761784900) (lf 1712335) (lf 1712335)) (lf 3195179) (lf 15302557802))) (node (node (node (lf 9731907717) (lf 1130534359360454692) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 8191210135125922136086) (lf 4228243495) (lf 4228243495)) (lf 15101321435) (lf 15033524320)) (node (node (lf 1543675923) (lf 5903624711100845686792) (lf 1543675923) (lf 1543675923)) (node (lf 860289795624386718) (lf 8781505950983259668512) (lf 860289795624386718) (lf 860289795624386718)) (lf 199018987479114) (lf 102266795671606)) (node (node (lf 8043492070650799079562) (lf 5534689831825006821388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14027399305) (lf 1071961176730878014) (lf 14027399305) (lf 14027399305)) (lf 17249018081) (lf 837769593363054646)) (node (node (lf 12013854883) (lf 5682272796012252938260) (lf 12013854883) (lf 12013854883)) (lf 6510223437) (lf 3506497) (lf 1130494775062216712)))) (node (node (node (node (lf 548871) (lf 1130534357749841932) (lf 548871) (lf 548871)) (node (lf 126455515504802) (lf 765693306419363860) (lf 126455515504802) (lf 126455515504802)) (lf 14698569923) (lf 3473755)) (node (node (lf 81000834017453136196747268) (lf 13557432394) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 7010510430214329516058) (lf 12282388627) (lf 12282388627)) (lf 9445746397716005126304) (lf 918844284475113544)) (node (node (lf 14295474325) (lf 7453178234893030866952) (lf 14295474325) (lf 14295474325)) (node (lf 15235375299) (lf 101166076330020) (lf 15235375299) (lf 15235375299)) (lf 24696963176) (lf 14630469696)) (node (node (lf 8117414155484147122316) (lf 7453160222693544607756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981897982156300426) (lf 936859785516154954) (lf 981897982156300426) (lf 981897982156300426)) (lf 3211535) (lf 136351924617274))) (node (node (node (lf 873787397950750852) (lf 1130525562327777302) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102815948431523) (lf 1071938082557329428) (lf 102815948431523) (lf 102815948431523)) (lf 189122443157576) (lf 3441009)) (node (node (lf 1433745) (lf 1130514569895690302) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 8781505947684724785178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1044961022799544484) (lf 8043555121041219354652)) (node (node (lf 10134659209) (lf 7453250292487068925960) (lf 10134659209) (lf 10134659209)) (node (lf 125907840311429) (lf 909828290939273254) (lf 125907840311429) (lf 125907840311429)) (lf 16712130743) (lf 16644669516)) (node (node (lf 14966595743) (lf 720652912099065868) (lf 14966595743) (lf 14966595743)) (node (lf 8707800064226900869260) (lf 8781560010671462629438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3277083) (lf 123152416636992))) (node (node (node (lf 10000375941) (lf 1130496975696117792) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8560054944608236683286) (lf 103915460010125) (lf 103915460010125)) (lf 14832853197) (lf 3539327)) (node (node (lf 9731940489) (lf 1130534363923857512) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 7453250305681208459296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1908841) (lf 837755296893321244)) (node (node (lf 50031738724379) (lf 855758701897170952) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120437257) (lf 909820589123387434) (lf 44535120437257) (lf 44535120437257)) (lf 2105581) (lf 15436906598)) (node (node (lf 123705863938193) (lf 101164465717260) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972619) (lf 1044946171204403274) (lf 14966972619) (lf 14966972619)) (lf 3359031) (lf 136354878750822))) (node (node (node (lf 106507) (lf 138001058676774) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 7674755344256643710998) (lf 11879702695) (lf 11879702695)) (lf 14967070879) (lf 837769595577647158)) (node (node (lf 10403094675) (lf 7453151213295266594824) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 8191291205416773091360) (lf 105015575691422) (lf 105015575691422)) (lf 15906480301) (lf 14228570166)) (node (node (lf 1286173) (lf 6124985642184786214924) (lf 1286173) (lf 1286173)) (node (lf 128107132035209) (lf 111062486286410) (lf 128107132035209) (lf 128107132035209)) (lf 3260675) (lf 981884780365217846)) (node (node (lf 8338730055520019054755) (lf 8781325800401094754324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 123709085556937) (lf 3227973) (lf 1130507969201946632)))) (node (node (node (node (lf 548899) (lf 1130507970007253012) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 855785094202769428) (lf 2617548809) (lf 2617548809)) (lf 120960574963908) (lf 3342687)) (node (node (lf 112711552966797) (lf 138003608895582) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 765696604954247194) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 125358016913484)) (node (node (lf 10256632915856606773254) (lf 6125039683181291503624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111478853827) (lf 909817290588504100) (lf 117111478853827) (lf 117111478853827)) (lf 2023651) (lf 868416)) (node (node (lf 2214846487) (lf 6125012663782550487052) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 999913478834339920) (lf 44535388921869) (lf 44535388921869)) (lf 3178773) (lf 125358554169402))) (node (node (node (lf 2483101701) (lf 1130494776270176282) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 7453178242589612261398) (lf 837765199679471754) (lf 837765199679471754)) (lf 52232909840411) (lf 3539313)) (node (node (lf 1695883) (lf 1130531062570352702) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 7674755346455666966554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 196819964199015) (lf 102265050841116)) (node (node (lf 12416376969) (lf 909823890879496200) (lf 12416376969) (lf 12416376969)) (node (lf 8412634141899923931268) (lf 8191291208715307974694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141303956300009) (lf 15436775526)) (node (node (lf 12819095703) (lf 747674509863337996) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 8781587032269226901566) (lf 1695823) (lf 1695823)) (lf 3211553) (lf 981894677043822664))) (node (node (node (lf 13221666949) (lf 1130514567882424352) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1044931880640380950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101304989) (lf 1008892087766876188)) (node (node (lf 10805715081) (lf 5903588682303826657288) (lf 10805715081) (lf 10805715081)) (node (lf 12685107373) (lf 1071953479075741728) (lf 12685107373) (lf 12685107373)) (lf 136904835916005) (lf 8265123215508996046876)) (node (node (lf 85232590957989897477251082) (lf 8560172030501967134728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57730333810761) (lf 1044928579018358826) (lf 57730333810761) (lf 57730333810761)) (lf 1941693) (lf 16644882534)) (node (node (lf 2617548835) (lf 8560145011103226118156) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 8781695128555888640080) (lf 16040845519) (lf 16040845519)) (lf 3391803) (lf 2056368))) (node (node (node (lf 1155211) (lf 1130517866820010022) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 999881586957287446) (lf 12819226795) (lf 12819226795)) (lf 53332690018337) (lf 125356540518454)) (node (node (lf 12013723795) (lf 5682272789415183171592) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 792724804888477732) (lf 175926223028256) (lf 175926223028256)) (lf 7449960527) (lf 12214681654)) (node (node (lf 18143888187405) (lf 7010429357724455305228) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829174317131) (lf 1044949474571255888) (lf 58829174317131) (lf 58829174317131)) (lf 3383707) (lf 136351656181814)) (node (node (lf 125355869642914) (lf 7453178241490100633620) (lf 125355869642914) (lf 125355869642914)) (lf 8265082710607389065360) (lf 3260747) (lf 1130525561388253192)))) (node (node (node (node (lf 1335429) (lf 1130491477466808342) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7453340371076686266388) (lf 1400875) (lf 1400875)) (lf 1827027) (lf 3359079)) (node (node (lf 7527046286980976582794) (lf 138004682637422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091763) (lf 855785094605422618) (lf 105015777091763) (lf 105015777091763)) (lf 1035953273856082082) (lf 125358956437594)) (node (node (lf 10256632915856606773254) (lf 8560009900915381501960) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182403) (lf 855780697364217894) (lf 125908377182403) (lf 125908377182403)) (lf 2056403) (lf 119860189937736)) (node (node (lf 4228112411) (lf 7453178237092054122508) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 7453367415764194721854) (lf 114912724082885) (lf 114912724082885)) (lf 3211543) (lf 1008908578226700346))) (node (node (node (lf 4630618117) (lf 1130507970409906202) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 720658409657204758) (lf 103915728511147) (lf 103915728511147)) (lf 122610245001371) (lf 3219847)) (node (node (lf 927837191354318986) (lf 1130525565817438282) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1531963) (lf 8191291202118238208026) (lf 1531963) (lf 1531963)) (lf 16577798375) (lf 119857237147676)) (node (node (lf 12416458889) (lf 855785093397463048) (lf 12416458889) (lf 12416458889)) (node (lf 1695945) (lf 1071953479746830378) (lf 1695945) (lf 1695945)) (lf 140754200477880) (lf 15302606938)) (node (node (lf 53330676293661) (lf 8560054939110678544396) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989323) (lf 8781650082664010203198) (lf 6375989323) (lf 6375989323)) (lf 3227943) (lf 1035937872572366920))) (node (node (node (lf 319495) (lf 1130534359092019232) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 101165136805910) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 94567328989228)) (node (node (lf 14027071633) (lf 630578720528236552) (lf 14027071633) (lf 14027071633)) (node (lf 35738356244535) (lf 7674701306558673305632) (lf 35738356244535) (lf 35738356244535)) (lf 128108541542600) (lf 16644407340)) (node (node (lf 120407060603027) (lf 8781559980984648679432) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027399365) (lf 130854233178222) (lf 14027399365) (lf 14027399365)) (lf 25636487262) (lf 954865387798216758)) (node (node (lf 11476967587) (lf 8191291194421656813580) (lf 11476967587) (lf 11476967587)) (lf 53331750412361) (lf 3375425) (lf 1130485978969063432))) (node (node (node (lf 1155085) (lf 138001058709546) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 7453205266386399789082) (lf 16040583343) (lf 16040583343)) (lf 123710025212065) (lf 918836587893719098)) (node (node (lf 1220629) (lf 7674521149379438624776) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 909823892758544420) (lf 1614019) (lf 1614019)) (lf 7449960527) (lf 14228602938)) (node (node (lf 121506572230805) (lf 666609716570521612) (lf 121506572230805) (lf 121506572230805)) (node (lf 99739700883462732043010058) (lf 882809992917844030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260681) (lf 981884781439172662)) (node (node (lf 3691372583) (lf 7010483405318030360596) (lf 3691372583) (lf 3691372583)) (lf 1008921229187940496) (lf 3244369) (lf 1130491476795719692))))) (node (node (node (node (node (lf 155653) (lf 114358605185036) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 792724803814735892) (lf 127005875298467) (lf 127005875298467)) (lf 1794259) (lf 3293529)) (node (node (lf 80999653353768227677749252) (lf 1130534359763107882) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879678096) (lf 7453223280784909303834) (lf 11879678096) (lf 11879678096)) (lf 1153045214564942032) (lf 136351925231674)) (node (node (lf 14295408787) (lf 792718205939564552) (lf 14295408787) (lf 14295408787)) (node (lf 1728707) (lf 855785095276511268) (lf 1728707) (lf 1728707)) (lf 131407076245678) (lf 13422362688)) (node (node (lf 8117288054694580748428) (lf 6124994649384040972300) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410282221763) (lf 909834889216999492) (lf 120410282221763) (lf 120410282221763)) (lf 3260685) (lf 125356808339514))) (node (node (node (lf 1335443) (lf 1130507970141470742) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 909808494495481876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16577716375) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 138004682702958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 7453340374375221149722) (lf 105015642841255) (lf 105015642841255)) (lf 130307497435301) (lf 16644866187)) (node (node (lf 12282159251) (lf 7231871349203642138632) (lf 12282159251) (lf 12282159251)) (node (lf 125907571875973) (lf 1044931881714122790) (lf 125907571875973) (lf 125907571875973)) (lf 1126035161941164210) (lf 16644636744)) (node (node (lf 10805829787) (lf 7010483400919983849484) (lf 10805829787) (lf 10805829787)) (node (lf 121509793800333) (lf 7674755366246876266558) (lf 121509793800333) (lf 121509793800333)) (lf 3162395) (lf 15302557760))) (node (node (node (lf 10000343173) (lf 1130525562596212762) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 792724803948953622) (lf 97318390243469) (lf 97318390243469)) (lf 9224362949183415074970) (lf 3441023)) (node (node (lf 2214731785) (lf 138003608223832) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 792724804620042272) (lf 105015911211163) (lf 105015911211163)) (lf 16040911015) (lf 6863008536317934354460)) (node (node (lf 101165808402568) (lf 7231979435594699227144) (lf 101165808402568) (lf 101165808402568)) (node (lf 1646665) (lf 855777393594843178) (lf 1646665) (lf 1646665)) (lf 2056429) (lf 126458870415456)) (node (node (lf 123705863954589) (lf 882806691430170636) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966989007) (lf 8560289157077627813956) (lf 14966989007) (lf 14966989007)) (lf 3244331) (lf 126458065141862))) (node (node (node (lf 13490069641) (lf 1130496976098770982) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 8560145016600784257046) (lf 7449468967) (lf 7449468967)) (lf 15101321423) (lf 15435874315)) (node (node (lf 1812111379) (lf 6272559592575707807752) (lf 1812111379) (lf 1812111379)) (node (lf 105015844192430) (lf 7674755349754201849888) (lf 105015844192430) (lf 105015844192430)) (lf 199018987479082) (lf 12214337590)) (node (node (lf 8043618172539944263818) (lf 5682263784414951669772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15638012041) (lf 936856486444400708) (lf 15638012041) (lf 15638012041)) (lf 17249009888) (lf 1116994974383554614)) (node (node (lf 15235080355) (lf 7010438369321756573716) (lf 15235080355) (lf 15235080355)) (lf 6510223433) (lf 3522881) (lf 1130496974085505032)))) (node (node (node (node (lf 155659) (lf 1130488178797658132) (lf 155659) (lf 155659)) (node (lf 126456052375714) (lf 936845489449074708) (lf 126456052375714) (lf 126456052375714)) (lf 14698569875) (lf 3162463)) (node (node (lf 95118293082253) (lf 138002266718282) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824099) (lf 747682206444732442) (lf 12550824099) (lf 12550824099)) (lf 1153045214564843680) (lf 1008916274136809483)) (node (node (lf 14295408773) (lf 7674539163777948139528) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 7453340379872779288612) (lf 1613893) (lf 1613893)) (lf 24696963152) (lf 15033172032)) (node (node (lf 8117414157133615890572) (lf 7674521151578461880332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 981897982089117834) (lf 1044946176573243466) (lf 981897982089117834) (lf 981897982089117834)) (lf 3244303) (lf 8043681238323460374586))) (node (node (node (lf 1089541) (lf 1130534358420930582) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 5903651740395191353366) (lf 783720904639398026) (lf 783720904639398026)) (lf 23086235737) (lf 3457393)) (node (node (lf 1695889) (lf 1130517868430622782) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 7453367395972985421850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1062975421309026468) (lf 8264916049926136627228)) (node (node (lf 12416376981) (lf 101166882029576) (lf 12416376981) (lf 12416376981)) (node (lf 125908377182341) (lf 101166210547750) (lf 125908377182341) (lf 125908377182341)) (lf 2023655) (lf 14631469146)) (node (node (lf 10671579287) (lf 738667310608580620) (lf 10671579287) (lf 10671579287)) (node (lf 8707854109071898132620) (lf 936853182003937342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3391773) (lf 8486421118188385828936))) (node (node (node (lf 11074117765) (lf 138000521756704) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 909823891819020310) (lf 130303739076749) (lf 130303739076749)) (lf 14832853149) (lf 9329000455)) (node (node (lf 10805715085) (lf 5460866824533992112136) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 765699903489130528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7047274569) (lf 7527109337371195686940)) (node (node (lf 50031738740763) (lf 8781505937789120135176) (lf 50031738740763) (lf 50031738740763)) (node (lf 57730333745221) (lf 8560199070791429079082) (lf 57730333745221) (lf 57730333745221)) (lf 2105565) (lf 1867882)) (node (node (lf 15100813457) (lf 7453340366678639755276) (lf 15100813457) (lf 15100813457)) (node (lf 16040714443) (lf 1044949469739286608) (lf 16040714443) (lf 16040714443)) (lf 3408183) (lf 136354877751398))) (node (node (node (lf 221195) (lf 1130507971215212582) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 909809594007109654) (lf 12819243183) (lf 12819243183)) (lf 1008928926708908190) (lf 100064886784054)) (node (node (lf 12013707411) (lf 7674512142180183867400) (lf 12013707411) (lf 12013707411)) (node (lf 860289795624386718) (lf 8560226086891635212320) (lf 860289795624386718) (lf 860289795624386718)) (lf 1957999) (lf 119858981978166)) (node (node (lf 18143888236565) (lf 6272559594774731063308) (lf 18143888236565) (lf 18143888236565)) (node (lf 1044949476249731208) (lf 1071967773800644682) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3318163) (lf 125356539904054)) (node (node (lf 125905692565667) (lf 6125012668180596998164) (lf 125905692565667) (lf 125905692565667)) (lf 114912724066449) (lf 3162443) (lf 111059801817096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130514567077117972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 909828289731313684) (lf 7046750245) (lf 7046750245)) (lf 120960574963860) (lf 3408225)) (node (node (lf 6346382602072256233604) (lf 15570698344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 909823892087455770) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 136353133191244)) (node (node (lf 1252017190627065862) (lf 792721504474497032) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125907571876035) (lf 999889283538681892) (lf 125907571876035) (lf 125907571876035)) (lf 2023635) (lf 2031680)) (node (node (lf 4228128799) (lf 6272586616372495335436) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 1044949475108126800) (lf 42336231399437) (lf 42336231399437)) (lf 3195157) (lf 116560715661370))) (node (node (node (lf 4630585349) (lf 1130496975293464602) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 693636811892932630) (lf 1417261) (lf 1417261)) (lf 190221820584010) (lf 3252619)) (node (node (lf 1433759) (lf 1130534361105285182) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 909811793030365210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1612349146718330918) (lf 109961632350236)) (node (node (lf 10805747849) (lf 96766150770696) (lf 10805747849) (lf 10805747849)) (node (lf 8412670170696942895236) (lf 8781695105466144456742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 141303956185273) (lf 1736810)) (node (node (lf 14966579351) (lf 8560036924712169029644) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 999903577189843006) (lf 5436465227) (lf 5436465227)) (lf 3244321) (lf 1117012567777820744))) (node (node (node (lf 13221798021) (lf 1130517866417356832) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 1071953478404653078) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832804045) (lf 125354795687964)) (node (node (lf 11879456905) (lf 792710509358055432) (lf 11879456905) (lf 11879456905)) (node (lf 12685107357) (lf 909828290536620064) (lf 12685107357) (lf 12685107357)) (lf 128108608659657) (lf 981870487788011548)) (node (node (lf 85232590957989897410068490) (lf 7674755336560062316552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852041) (lf 114361558761552) (lf 48933703852041) (lf 48933703852041)) (lf 1810621) (lf 2031722)) (node (node (lf 2885984291) (lf 7674755338759085572108) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 1044957166320730200) (lf 1712209) (lf 1712209)) (lf 3506491) (lf 16845881406))) (node (node (node (lf 1269899) (lf 1130525563401519142) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 6125039693076896153626) (lf 16040452267) (lf 16040452267)) (lf 53332689952801) (lf 100064887128118)) (node (node (lf 12013756563) (lf 6272568599774962565128) (lf 12013756563) (lf 12013756563)) (node (lf 21475368992) (lf 8781397866791225835556) (lf 21475368992) (lf 21475368992)) (lf 909415) (lf 16644489270)) (node (node (lf 1279039888305635348) (lf 7231790286609372577804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 58829979623499) (lf 1071971072335528016) (lf 58829979623499) (lf 58829979623499)) (lf 3178761) (lf 8265042165009354391606)) (node (node (lf 1026915284114751620) (lf 7674539170375017906196) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 941365585509941392) (lf 3490125) (lf 1130534357481406472)))) (node (node (node (node (lf 1597573) (lf 1130494776001740822) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 7674701299961603538964) (lf 58827831877675) (lf 58827831877675)) (lf 14967005335) (lf 3424615)) (node (node (lf 7527046286980775231620) (lf 138001461477438) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 909828290133966874) (lf 101717107957927) (lf 101717107957927)) (lf 128108474425541) (lf 119856096428122)) (node (node (lf 12282159251) (lf 792723703497785352) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 882802295128490022) (lf 117111747322053) (lf 117111747322053)) (lf 2056371) (lf 123158724870216)) (node (node (lf 6375596059) (lf 7674539165976971395084) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082829) (lf 7674728344649111994430) (lf 114912724082829) (lf 114912724082829)) (lf 3227927) (lf 125356808683578))) (node (node (node (lf 2483200005) (lf 111061009776666) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 8191075027137100775446) (lf 97318390292621) (lf 97318390292621)) (lf 120410684874907) (lf 3416479)) (node (node (lf 1187857) (lf 1130534361910591562) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 8560226083593100328986) (lf 34638576050203) (lf 34638576050203)) (lf 15638257831) (lf 15302098972)) (node (node (lf 828750302433935496) (lf 882806691161735176) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1892553) (lf 855785095679164458) (lf 1892553) (lf 1892553)) (lf 136905708339384) (lf 126458467762266)) (node (node (lf 10625612834976808796176) (lf 936845488912203788) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731147) (lf 7674755369545411149892) (lf 7449731147) (lf 7449731147)) (lf 3260711) (lf 136352864485448))) (node (node (node (lf 1122313) (lf 138000521789476) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 7453340372176197894166) (lf 3154468903) (lf 3154468903)) (lf 53332690034767) (lf 136350985707564)) (node (node (lf 14027202705) (lf 8559919828922833928200) (lf 14027202705) (lf 14027202705)) (node (lf 4362592315) (lf 855771896036704288) (lf 4362592315) (lf 4362592315)) (lf 136355080093896) (lf 6863008545114027376684)) (node (node (lf 120409073885339) (lf 8191291192222633558024) (lf 120409073885339) (lf 120409073885339)) (node (lf 15638012101) (lf 936853187909517374) (lf 15638012101) (lf 15638012101)) (lf 25636487230) (lf 8043618185729653817398)) (node (node (lf 12013838499) (lf 8560226075896518934540) (lf 12013838499) (lf 12013838499)) (lf 6510223439) (lf 3408193) (lf 1130488177992351752))) (node (node (node (lf 24740152582149) (lf 1130507971483648042) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318457409680) (lf 7674566195271317061658) (lf 97318457409680) (lf 97318457409680)) (lf 123710025113761) (lf 981886982677020730)) (node (node (lf 1243008891726479364) (lf 675614716802023432) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 13624713411) (lf 936845490522816548) (lf 13624713411) (lf 13624713411)) (lf 16040902862) (lf 123157785346106)) (node (node (lf 88521223348365) (lf 8191020978444014092300) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 909831590682116158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326217) (lf 1117012566569861174)) (node (node (lf 6912598055) (lf 7453205263087864905748) (lf 6912598055) (lf 6912598055)) (lf 1745107) (lf 3342673) (lf 1130496974353940492))))) (node (node (node (node (node (lf 286725) (lf 1130517865075179532) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 7010510426915794632724) (lf 127005875364007) (lf 127005875364007)) (lf 1728707) (lf 3342681)) (node (node (lf 81000833945388945089052676) (lf 16845832368) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 738675007189975066) (lf 12550856883) (lf 12550856883)) (lf 1013431976714698912) (lf 119856096297024)) (node (node (lf 117108525670547) (lf 7010456377123196321800) (lf 117108525670547) (lf 117108525670547)) (node (lf 1859779) (lf 909828290805055524) (lf 1859779) (lf 1859779)) (lf 7449944145) (lf 13690830912)) (node (node (lf 8117414157133615939732) (lf 792716007184711692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8043708269824413548682) (lf 936856486981271620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293453) (lf 1035930175722225722))) (node (node (node (lf 1597587) (lf 1130514567211335702) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 8781559987581718446100) (lf 96218878664867) (lf 96218878664867)) (lf 2023575) (lf 3375473)) (node (node (lf 1187979) (lf 1130511271360757822) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 855768597501820954) (lf 105015642742935) (lf 105015642742935)) (lf 1062977070778040516) (lf 136354878021734)) (node (node (lf 12282224791) (lf 8781397851398063046664) (lf 12282224791) (lf 12282224791)) (node (lf 125908377247941) (lf 1071953479478394918) (lf 125908377247941) (lf 125908377247941)) (lf 16712130791) (lf 14228750412)) (node (node (lf 10805829783) (lf 7453205258689818394636) (lf 10805829783) (lf 10805829783)) (node (lf 8707854109071898132676) (lf 909831584239665214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195163) (lf 16644735040))) (node (node (node (lf 11074084997) (lf 1130534358689366042) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 7453250300183650320406) (lf 103915728511117) (lf 103915728511117)) (lf 15101305051) (lf 3473791)) (node (node (lf 5435957257) (lf 138004682096728) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 7010510433512864399392) (lf 102816351084699) (lf 102816351084699)) (lf 16577781927) (lf 819740898383806492)) (node (node (lf 101165808386184) (lf 7453340364479616499720) (lf 101165808386184) (lf 101165808386184)) (node (lf 48933703852101) (lf 7453367404769078444074) (lf 48933703852101) (lf 48933703852101)) (lf 2056413) (lf 15033253984)) (node (node (lf 15100813471) (lf 909828289194442764) (lf 15100813471) (lf 15100813471)) (node (lf 16040730831) (lf 8560226109981379395658) (lf 16040730831) (lf 16040730831)) (lf 3260715) (lf 1008926170412744794))) (node (node (node (lf 109960827576452) (lf 138000521805862) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 7453367393773962166294) (lf 7449600047) (lf 7449600047)) (lf 15101321375) (lf 2031755)) (node (node (lf 1812127763) (lf 792714907404632072) (lf 1812127763) (lf 1812127763)) (node (lf 105015844192414) (lf 8560199065293870940192) (lf 105015844192414) (lf 105015844192414)) (lf 15906676941) (lf 109963377180726)) (node (node (lf 8043618171440365453450) (lf 5903624713299868942348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912455598217) (lf 107763951403076) (lf 114912455598217) (lf 114912455598217)) (lf 3195139) (lf 918834384642506806)) (node (node (lf 12013887651) (lf 7453160227091591118868) (lf 12013887651) (lf 12013887651)) (lf 101553310987325458780586000) (lf 3547567) (lf 138000521560072)))) (node (node (node (node (lf 286739) (lf 1130491477332590612) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 96766956077076) (lf 126456052433063) (lf 126456052433063)) (lf 117112149942421) (lf 3277151)) (node (node (lf 112710479126669) (lf 13960085584) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824083) (lf 7010528444612839030810) (lf 12550824083) (lf 12550824083)) (lf 1153045214430625952) (lf 136352864755784)) (node (node (lf 954848892909928580) (lf 693629115311538184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953832472922519257092) (lf 7674701308757696561188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 24696914000) (lf 1867840)) (node (node (lf 1302559) (lf 675616915825278988) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 1071967774337515594) (lf 1679437) (lf 1679437)) (lf 3260687) (lf 1117002671233499194))) (node (node (node (lf 872488965) (lf 1130491477735243802) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 792718206879088662) (lf 837765199746654346) (lf 837765199746654346)) (lf 23086178376) (lf 3482023)) (node (node (lf 1302667) (lf 138001460691006) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 7674728324857902694426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1062977070777794724) (lf 774704904928591900)) (node (node (lf 10805764233) (lf 855780695350951944) (lf 10805764233) (lf 10805764233)) (node (lf 8412670172896167502018) (lf 7674701309857208188966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781943) (lf 15034122336)) (node (node (lf 12819095707) (lf 792724803277864972) (lf 12819095707) (lf 12819095707)) (node (lf 8707854107422429315212) (lf 8191291221909447508030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3490077) (lf 1117004871196311624))) (node (node (node (lf 13221601413) (lf 104464342564896) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 936845489583292438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101305045) (lf 10470121500)) (node (node (lf 11879456909) (lf 5534653800828964536328) (lf 11879456909) (lf 11879456909)) (node (lf 9224218816401005428890) (lf 936845490254381088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 860263) (lf 8043618171436002656284)) (node (node (lf 85231410240267290920763402) (lf 7453367386077380771848) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166948361) (lf 8191291210914331230250) (lf 48933166948361) (lf 48933166948361)) (lf 2105533) (lf 2031844)) (node (node (lf 1008894837821505680) (lf 7674701295563557027852) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1827023) (lf 8560289163674697580624) (lf 1827023) (lf 1827023)) (lf 3424567) (lf 16845471756))) (node (node (node (lf 352267) (lf 111061815083046) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 8781559988681230073878) (lf 16040468655) (lf 16040468655)) (lf 1843297) (lf 918834388870463542)) (node (node (lf 14161191059) (lf 666607517547266056) (lf 14161191059) (lf 14161191059)) (node (lf 21475369022) (lf 1044923081460219936) (lf 21475369022) (lf 21475369022)) (lf 7449960551) (lf 123157516910646)) (node (node (lf 18143888236557) (lf 792714907673067532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 114361021169744) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 1035927976698970166)) (node (node (lf 125905692565637) (lf 6272586620770541846548) (lf 125905692565637) (lf 125905692565637)) (lf 123709085556881) (lf 3195211) (lf 1130514566271811592)))) (node (node (node (node (lf 1138821) (lf 1130534358286712852) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 936849887495585812) (lf 7046750217) (lf 7046750217)) (lf 117112082825364) (lf 3490145)) (node (node (lf 7526974222789667537028) (lf 138004279984232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 170428463505446) (lf 936845489851727898) (lf 170428463505446) (lf 170428463505446)) (lf 15504007363) (lf 16644735115)) (node (node (lf 1252030384766599174) (lf 7010483398720960593928) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 117111747289283) (lf 8781695104366632828964) (lf 117111747289283) (lf 117111747289283)) (lf 2023603) (lf 112163608428616)) (node (node (lf 6375612447) (lf 792718206208000012) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 1071971072872398928) (lf 44535388872717) (lf 44535388872717)) (lf 3227925) (lf 8265123232001670463546))) (node (node (node (lf 1409392645) (lf 138000521707546) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 8191048005539336503318) (lf 24741897609229) (lf 24741897609229)) (lf 190221820583962) (lf 3449251)) (node (node (lf 1695903) (lf 1130534361507938372) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 8560199061995336056858) (lf 16711622839) (lf 16711622839)) (lf 15638257891) (lf 112160655638556)) (node (node (lf 12416458901) (lf 1044931879700856840) (lf 12416458901) (lf 12416458901)) (node (lf 8412670172896167501956) (lf 96768432472106) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 140754200477928) (lf 2031828)) (node (node (lf 14966841503) (lf 7453250294686092181516) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 1044939574134636606) (lf 6376005711) (lf 6376005711)) (lf 3277089) (lf 1117015866312753224))) (node (node (node (lf 73735) (lf 10738139168) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 855785094336987158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832803997) (lf 85771235967004)) (node (node (lf 14026940553) (lf 7010393326728413020168) (lf 14026940553) (lf 14026940553)) (node (lf 12684992669) (lf 101165807894560) (lf 12684992669) (lf 12684992669)) (lf 136904835915977) (lf 8486511165991677591580)) (node (node (lf 102815008792731) (lf 8191264170624869285896) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729796874249) (lf 12349472856) (lf 57729796874249) (lf 57729796874249)) (lf 1153058959399813308) (lf 7379535399074901999670)) (node (node (lf 2886000675) (lf 8191264172823892541452) (lf 2886000675) (lf 2886000675)) (node (lf 44535523156041) (lf 1071984262045827160) (lf 44535523156041) (lf 44535523156041)) (lf 3522875) (lf 16846143582))) (node (node (node (lf 1400971) (lf 1130534359494672422) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 6272613645666841002010) (lf 12819226791) (lf 12819226791)) (lf 53332287299617) (lf 136351656796214)) (node (node (lf 14161240211) (lf 792716006916276232) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 7453250307880231714852) (lf 1597507) (lf 1597507)) (lf 909391) (lf 12482773050)) (node (node (lf 88521223397517) (lf 7453151215494289850380) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979639883) (lf 122057602613336) (lf 58829979639883) (lf 58829979639883)) (lf 3211529) (lf 1117004869988352054)) (node (node (lf 125355399856260) (lf 693635712381304852) (lf 125355399856260) (lf 125355399856260)) (lf 1008921229322190992) (lf 3178833) (lf 1130484879725854732)))) (node (node (node (node (lf 1204363) (lf 1130496975025029142) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 855765298966937620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728663) (lf 3391851)) (node (node (lf 253969) (lf 138002266783818) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 936849887898239002) (lf 105015777091751) (lf 105015777091751)) (lf 125909316706469) (lf 125359359090784)) (node (node (lf 1237139) (lf 8781388844198808289288) (lf 1237139) (lf 1237139)) (node (lf 125907840344261) (lf 909823892892762150) (lf 125907840344261) (lf 125907840344261)) (lf 1859795) (lf 15302459464)) (node (node (lf 4228112407) (lf 693631314334793740) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 882809986475393086) (lf 112713566560397) (lf 112713566560397)) (lf 3277079) (lf 1035930175990972474))) (node (node (node (lf 4630683653) (lf 1130514567479771162) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 792723704437309462) (lf 95119232770189) (lf 95119232770189)) (lf 9224371956933029675210) (lf 3359103)) (node (node (lf 1140957193) (lf 1130525566220091472) (lf 1140957193) (lf 1140957193)) (node (lf 172627486793770) (lf 999883785980543002) (lf 172627486793770) (lf 172627486793770)) (lf 16040911075) (lf 126454307012636)) (node (node (lf 87970997764232) (lf 909828288926007304) (lf 87970997764232) (lf 87970997764232)) (node (lf 1892547) (lf 909828291207708714) (lf 1892547) (lf 1892547)) (lf 2056411) (lf 14630600794)) (node (node (lf 10625756950164884652048) (lf 96766419206156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449862223) (lf 8560199085085080240196) (lf 7449862223) (lf 7449862223)) (lf 3309863) (lf 1117015866581188684))) (node (node (node (lf 4899086345) (lf 1130507971080994852) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 7674701301061115166742) (lf 4228243499) (lf 4228243499)) (lf 6510338139) (lf 12483387450)) (node (node (lf 7674638256168252833928) (lf 5534689829625983565832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362592311) (lf 8191210140623480274976) (lf 4362592311) (lf 4362592311)) (lf 136355080077512) (lf 819749694476828716)) (node (node (lf 120409073868947) (lf 8560289124092278980616) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490495625) (lf 104465416519742) (lf 13490495625) (lf 13490495625)) (lf 25636356158) (lf 1026922981836144694)) (node (node (lf 15235063971) (lf 1044912086343942156) (lf 15235063971) (lf 15235063971)) (lf 53331750395977) (lf 3440961) (lf 1130491476527284232))) (node (node (node (lf 42334217707533) (lf 1130514568553513002) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879694508) (lf 720660608680460314) (lf 11879694508) (lf 11879694508)) (lf 141302345490593) (lf 125356808953914)) (node (node (lf 1243008891726479364) (lf 8781325793804024987656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 14161584323) (lf 96768029818916) (lf 14161584323) (lf 14161584323)) (lf 16040902830) (lf 15302344762)) (node (node (lf 103914654638221) (lf 8559955859918876213260) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233317385855918090) (lf 936853188446388286) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3178765) (lf 8486511180285328752694)) (node (node (lf 6912663591) (lf 7674566191972782178324) (lf 6912663591) (lf 6912663591)) (lf 14698586323) (lf 3178841) (lf 138000521592844))))) (node (node (node (node (node (lf 548869) (lf 1130525561656688652) (lf 548869) (lf 548869)) (node (lf 100067236438178) (lf 7453250299084138692628) (lf 100067236438178) (lf 100067236438178)) (lf 1728659) (lf 3391835)) (node (node (lf 81000834017446539126980612) (lf 138001461411902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 792724804217389082) (lf 12282388643) (lf 12282388643)) (lf 1153045214564941984) (lf 16644137024)) (node (node (lf 10537312389) (lf 7231817306008113594376) (lf 10537312389) (lf 10537312389)) (node (lf 14161633475) (lf 936849888569327652) (lf 14161633475) (lf 14161633475)) (lf 202317522337872) (lf 1736768)) (node (node (lf 8117414157133615939724) (lf 7231799293808627335180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 927853687049044106) (lf 107764488273988) (lf 927853687049044106) (lf 927853687049044106)) (lf 3162383) (lf 102261695447098))) (node (node (node (lf 1597603) (lf 1130517865746268182) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 8781587009179482718228) (lf 102816082665643) (lf 102816082665643)) (lf 135254830104726) (lf 3408241)) (node (node (lf 1302673) (lf 111063425695806) (lf 1302673) (lf 1302673)) (node (lf 135802505322663) (lf 8191210137324945391642) (lf 135802505322663) (lf 135802505322663)) (lf 1062977070778040484) (lf 16644137066)) (node (node (lf 10805764245) (lf 792727002032717832) (lf 10805764245) (lf 10805764245)) (node (lf 117111747289221) (lf 855785095410728998) (lf 117111747289221) (lf 117111747289221)) (lf 2040055) (lf 123158993305676)) (node (node (lf 12819112095) (lf 7674566187574735667212) (lf 12819112095) (lf 12819112095)) (node (lf 8117504253868195217548) (lf 8560199081786545356862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244315) (lf 1008926169741606976))) (node (node (node (lf 13221568645) (lf 1130494776672829472) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 765694405930991638) (lf 130304007577741) (lf 130304007577741)) (lf 14832853205) (lf 3506559)) (node (node (lf 5436088337) (lf 1130534363252768862) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029098) (lf 747685504979615776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076870068535266394278) (lf 1116992773615435804)) (node (node (lf 1269787) (lf 7674701293364533772296) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 7674755355251759988778) (lf 57729796874309) (lf 57729796874309)) (lf 2056381) (lf 16644833376)) (node (node (lf 15100813469) (lf 936849886958714892) (lf 15100813469) (lf 15100813469)) (node (lf 1695947) (lf 8781587038866296668234) (lf 1695947) (lf 1695947)) (lf 3309867) (lf 126459138883686))) (node (node (node (lf 1138699) (lf 12349390886) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 7674728322658879438870) (lf 11879702699) (lf 11879702699)) (lf 14967070927) (lf 837769590141796359)) (node (node (lf 10134659219) (lf 7231790284410349322248) (lf 10134659219) (lf 10134659219)) (node (lf 105015844126878) (lf 8781559994178788212768) (lf 105015844126878) (lf 105015844126878)) (lf 15906676909) (lf 112162400469046)) (node (node (lf 8043618172539877081226) (lf 6051198665889813790732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128106595131529) (lf 936859784979284042) (lf 128106595131529) (lf 128106595131529)) (lf 3252619) (lf 116560446881846)) (node (node (lf 15235113123) (lf 675621313871790100) (lf 15235113123) (lf 15235113123)) (lf 123709085573325) (lf 3195205) (lf 138001058430984)))) (node (node (node (node (lf 548883) (lf 138000521658388) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 1044931880506163220) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 121510330671253) (lf 3318163)) (node (node (lf 112710479093893) (lf 138002669371472) (lf 112710479093893) (lf 112710479093893)) (node (lf 837769598262853778) (lf 7453250302382673575962) (lf 837769598262853778) (lf 837769598262853778)) (lf 15504023779) (lf 981896878281670732)) (node (node (lf 1237015) (lf 8559982879317617229832) (lf 1237015) (lf 1237015)) (node (lf 1459205866317692932) (lf 7674755351953225105444) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2056439) (lf 15435874368)) (node (node (lf 2214846491) (lf 8559964867118130970636) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 114361558040656) (lf 44535388921925) (lf 44535388921925)) (lf 3293455) (lf 918836585679126586))) (node (node (node (lf 1409359877) (lf 1130493676758532122) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 7010456384819777716246) (lf 837764100167843978) (lf 837764100167843978)) (lf 1794139) (lf 3506545)) (node (node (lf 1433739) (lf 1130525565012131902) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 8560172040397571784730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892455) (lf 100066027552796)) (node (node (lf 12416458903) (lf 882802293115224072) (lf 12416458903) (lf 12416458903)) (node (lf 7822338331541218279556) (lf 855775194571587622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023607) (lf 1867988)) (node (node (lf 14966579355) (lf 7010510422517748121612) (lf 14966579355) (lf 14966579355)) (node (lf 8707854109071898083468) (lf 8560226103384309628990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178785) (lf 1035944475950366792))) (node (node (node (lf 11074183301) (lf 1130507970812559392) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 96767090294806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101305037) (lf 981870490002604060)) (node (node (lf 14026940557) (lf 5682227753418909384712) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 1044931881311469600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 860233) (lf 837755299711893532)) (node (node (lf 85232590831888008332066826) (lf 8191237149027105013768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57729259970569) (lf 999892582073565226) (lf 57729259970569) (lf 57729259970569)) (lf 1941725) (lf 15435907174)) (node (node (lf 1335331) (lf 855760900920426508) (lf 1335331) (lf 1335331)) (node (lf 1958095) (lf 8781650092559614853200) (lf 1958095) (lf 1958095)) (lf 3359035) (lf 16845668388))) (node (node (node (lf 614411) (lf 1130514568285077542) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 8191291199919214952470) (lf 11745452199) (lf 11745452199)) (lf 53332690018385) (lf 981884783653765174)) (node (node (lf 10403111059) (lf 8781316786604770230280) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 8560289137286418513952) (lf 175926223028256) (lf 175926223028256)) (lf 909419) (lf 15302311990)) (node (node (lf 15944730714125) (lf 828743704692031500) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 999913478297469008) (lf 50033081294923) (lf 50033081294923)) (lf 3482023) (lf 100062672191542)) (node (node (lf 94569074278532) (lf 7010456383720266088468) (lf 94569074278532) (lf 94569074278532)) (lf 1008921229322191048) (lf 3244363) (lf 1130517864806744072)))) (node (node (node (node (lf 1204357) (lf 1130488178931875862) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 101165002588180) (lf 7046733833) (lf 7046733833)) (lf 990909030104334484) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 15973351534) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 170428463505430) (lf 96767358730266) (lf 170428463505430) (lf 170428463505430)) (lf 15504007331) (lf 1008926172627337306)) (node (node (lf 1252030385236402182) (lf 7453205256490795139080) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 125907840311491) (lf 101166882275366) (lf 125907840311491) (lf 125907840311491)) (lf 2056419) (lf 14228717640)) (node (node (lf 2080595991) (lf 7010456379322219577356) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104516) (lf 1071984267011932264) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162391) (lf 981886980462428218))) (node (node (node (lf 2483134469) (lf 138001058578458) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 7453205264187376533526) (lf 97318390292645) (lf 97318390292645)) (lf 122610379350171) (lf 3187075)) (node (node (lf 1695919) (lf 1130517869235929162) (lf 1695919) (lf 1695919)) (node (lf 16644513974) (lf 8781559990880253329434) (lf 16644513974) (lf 16644513974)) (lf 16040927463) (lf 14228357148)) (node (node (lf 12416360585) (lf 1071953477465128968) (lf 12416360585) (lf 12416360585)) (node (lf 1646787) (lf 1044931881982558250) (lf 1646787) (lf 1646787)) (lf 1153058410315186360) (lf 123159932829786)) (node (node (lf 1318945) (lf 765688908372852748) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 1071961172301512766) (lf 7449747535) (lf 7449747535)) (lf 3211559) (lf 136354744303688))) (node (node (node (lf 188423) (lf 1130525562998865952) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 909828289865531414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832738461) (lf 136349911965724)) (node (node (lf 11879587985) (lf 7453115184498247565320) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 7453340377673756033056) (lf 1564735) (lf 1564735)) (lf 136904835899593) (lf 14228488236)) (node (node (lf 102814874558611) (lf 8560199052099731406856) (lf 102814874558611) (lf 102814874558611)) (node (lf 57730333745161) (lf 127555698294888) (lf 57730333745161) (lf 57730333745161)) (lf 7449862207) (lf 7527109351664846848054)) (node (node (lf 11208532131) (lf 8781559983183671934988) (lf 11208532131) (lf 11208532131)) (lf 53331750412365) (lf 3350935) (lf 1130480481410842632))) (node (node (node (lf 1663115) (lf 138000521838634) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 7010483408616565243930) (lf 16040452263) (lf 16040452263)) (lf 1585320401457250336) (lf 102263910039610)) (node (node (lf 7748434236364146507923) (lf 7453160220494521352200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 101166882258980) (lf 5033730115) (lf 5033730115)) (lf 7449960551) (lf 109963645616186)) (node (node (lf 86322065875085) (lf 7674512144379207122956) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1071984266475061352) (lf 58829979607107) (lf 58829979607107)) (lf 3227913) (lf 125358554136630)) (node (node (lf 125355869642884) (lf 6272613642368306118676) (lf 125355869642884) (lf 125355869642884)) (lf 1008921229322158224) (lf 3211601) (lf 1130488178260787212)))) (node (node (node (node (lf 1335435) (lf 138000521674774) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8781505944386189901844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 2023647) (lf 3441003)) (node (node (lf 385041) (lf 138002669437008) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 101165405241370) (lf 105015777091735) (lf 105015777091735)) (lf 130307766132901) (lf 123154631311456)) (node (node (lf 1302679) (lf 792724803009429512) (lf 1302679) (lf 1302679)) (node (lf 125908377215173) (lf 936845490657034278) (lf 125908377215173) (lf 125908377215173)) (lf 1859763) (lf 126457259802696)) (node (node (lf 6375596055) (lf 8559982881516640485388) (lf 6375596055) (lf 6375596055)) (node (lf 114912724033677) (lf 8560172060188781084734) (lf 114912724033677) (lf 114912724033677)) (lf 3293463) (lf 125357747929152))) (node (node (node (lf 4630814725) (lf 1130517866014703642) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 7453223278585886048278) (lf 103915460059277) (lf 103915460059277)) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 2214731789) (lf 130855843250256) (lf 2214731789) (lf 2214731789)) (node (lf 172627486793754) (lf 1044919782925336602) (lf 172627486793754) (lf 172627486793754)) (lf 15504007335) (lf 10469851164)) (node (node (lf 101165808402580) (lf 936849886690279432) (lf 101165808402580) (lf 101165808402580)) (node (lf 1892559) (lf 1044936280029069354) (lf 1892559) (lf 1892559)) (lf 2056379) (lf 16644784218)) (node (node (lf 10625756967207516225552) (lf 1044931879969292300) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027448523) (lf 8191291225207982391364) (lf 14027448523) (lf 14027448523)) (lf 3162411) (lf 136354744336460))) (node (node (node (lf 9740205138888510980100) (lf 1130525563267301412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 855766398478565398) (lf 7449468971) (lf 7449468971)) (lf 12913153249393756454942) (lf 13422911560)) (node (node (lf 1204243) (lf 5682263782215928414216) (lf 1204243) (lf 1204243)) (node (lf 4228341815) (lf 8560145022098342395936) (lf 4228341815) (lf 4228341815)) (lf 61030076604459) (lf 837764092986343468)) (node (node (lf 6862900449933387776138) (lf 8781695088973470040072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15638077641) (lf 1044939578966605886) (lf 15638077641) (lf 15638077641)) (lf 210014103650366) (lf 8486340043499488362550)) (node (node (lf 11476983971) (lf 8781695091172493295628) (lf 11476983971) (lf 11476983971)) (lf 5436448841) (lf 3473729) (lf 1130493675550572552))) (node (node (node (lf 42334217674757) (lf 1130517867088445482) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318457409680) (lf 8191075029336124031002) (lf 97318457409680) (lf 97318457409680)) (lf 123709890896033) (lf 102261695397895)) (node (node (lf 151734483853330) (lf 5903651732698609958920) (lf 151734483853330) (lf 151734483853330)) (node (lf 15235326147) (lf 1044931881579905060) (lf 15235326147) (lf 15235326147)) (lf 16040706222) (lf 12483117114)) (node (node (lf 121506840682637) (lf 8781316788803793485836) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 104465953390654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195149) (lf 116560715317306)) (node (node (lf 88859811120685952352403462) (lf 720657310145576980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14295916739) (lf 3227993) (lf 1130507969470382092))))))
set_option maxRecDepth 524288 in
private def p21599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171c30785848f5321042a285410a7e036c06b883f105a123423a879905b61ea2643c0bb050120de0668cdc8d7f20dc35f812f190e335c41a8ce381ae32d61348280990f31b441a46bf906e15c441686bf0326329c14f88388d7f20d42a3854501f2061441b85710d7e2034651882f019a01c41488ce51072339c1508269102e321c13d8057196a20cc64882330b3a09740e9862319c5339e41b883119ae084409887da99cb20d42a3854501f2061441b85710d7e2034651882f019a0a4414e829f04d620c440b827b00b2074465a8233047616744198c910c46096c671c5c5043d328e03880cd0486328a670c1df04de08c266fc3cd08d5313e3548c4e99bb090c13f4cd984d2081a662c0170082062c0b245718ae2334466c4bf18a8a1464209479384da33123b7c269188d15c62b882e519aa20e429f810f0ede151428c84130f251dbe28c80e9188206bc5f845cb836a109a2b8c5710b961dba62fcc5f0b85336e246846a8c0f18ec30345cb99b633742e54cdb852e043c66d855d0c82337631d85d1198d336e287851908b2109a616cc950b85173e61685ce8b1f163c0514cd590721aa44114cd18a7e33546684cd98a7e33543c34cd7906220e428d850f0a7e205c15982930ec2335616f82db0edd15c615f82ed0ae2173a669c3cf09fd334616e8760999f22a41dd88b2999b06b41754ccb81d2059a354c1ab0d513326039853d0a7e03a40bb8164998f0b7c15f4c538196314a662c3c509fd330e41984df10792fb65f687da99830f4427f4cbf853e0baa64ec0c9193932f613c84fe997703a462e4cb983ae07ba406c80d19721fd40b587f6997305c40b6880a901b2034416816f0ff132de29f82b505c5329e6538817031e206265ac11101ca03844054c6f814631bc2e045bf8c6e16fa659c53d183a21f2658c6330b7115de3198576995f14f460e87ec995b015c0894cab8a7a0eec60e886e8acf015c2b34ca98a7a3072653c191032e20b22bfc6390afd329621088bc9947012c0494ca18c72170264fc5870c6e15f264ec0710082024a3cec53f09de1e7264dc5470a8a04b409481849933151c2a28041008606222dec3bf0b79325e2c580a28b7b01c429e85bc9913008c1184c558a7e3202601cc7b1095221629e83bb10b7307444546a980e631522f8c045180507de2f8888518e207dc13a85470a8a14fc29e829d18ce0bac10380ad016a06d40d6802703ae061c1c5884b106a1ff442d88771122222c0b68431046a1aa22f8c2750be2075c6444c939926028a64ac6330b35324e2cd86330b15159e051858b0ace166c08c4c9180d601b44194c8f906a065c40f4c5380e205ec6294c8d8c6e165a2f8c5f104ea3226103829d1109318e02b8c6298f309d414e82068be3151c2a1827500e2321c1278c370a7a00640138c79014e02d40c681b5012e024c1c5838d02d221dc0118c5d00da322441a8891111603941de843109be0df42f8814e9917188c2d44c7984ea31e2644c2750a7e3224175829d054a2082644c1b1103d321e29f81df046132161ac8330990714fc14e82e299030a441714c7f832e044263ec275055d31ee0ba8c6898f314fc1734c778c721692638c5470a8614fc129825700ea09c46384c758a7e30f60538c3c98e7095c638c1d9046131be31c858898db069c29f8c6b84d60b9a2f8c5a90c4617c2634c53f0a7a058e039816298cf14fc632c1a705cd318e0728c618146162c62fc5670b36044a62ec1ad1881316e2ce86230b7531662cb86370ae5164e31c859283ef14fc03a81f68b7b0e6c1c4456b8ad616f230ec63b0c39315629f853d18a907de138822c83e307c400c81f698af01cc62ac0ef02cd314e024809298a314f41dc8c3b983a22ea61bcc3b186e14fc17581b50362313e28c8bf0989b14fc625c0a701520baa624c275188f075c1034c4584ea310e0eb82088c571914284856f8ade18aa61ec0a905cd2f960238be4986f30dc61e4c418a7e14f461fc07302cd30f629f85190a1e109c0da82e7187709ac44c4c39879a120a61bc29f11450b9629f82e385ca02cc171431b863630d6229841083c707840f18522986704841574c31829205ca617c1dd005115c62b885d8985b15c42ec82ee8b93176431f85c898570fec614c4550212104a2b6c56d0b9a0a5a613c53f05920b2c145822a8c7b008c012849887f31564283863d0c7e18921f7c3ef01560fe2612c4a50a9e1042611c1db03b2306a610c2c9183601d40ec82710455307e1808bf2983b01dc1e3830107150b3629f82d10599306e29f82cc9833149c29d4c178a560d0260ac6230b39304e1a084b9896a12e42914c11816200a20eec1db03ba148a607c52b078e0d02606c0770fe20f241c54c0b8a4e14d2604c5110a3a109a603c5250a75182e31b860a980b113c1d74c0386d20192600c4e90aa92ffe1408bfd816607325fdc0d300c90d9e1b3806497f3035c1404bf78c6e17d25fac26d0a012fce03b83c707092fc6287842697df120423f855497db1fb421887f097d7109c2958be897bf01dc17d8bde97d30f041ac8be785f20d025eec3c117b92f9606a836500c92f8e0d4847b078611aa5f0c3c106c20d025efc399077e0e125eec36107ed2f6e22b82d50aa92f6622b8554880318fc31e40f581ea05821ffc3ff080200a25ebc2d905791ef61ef83e30f79) (ReplayFast.packedGroup 6 0x35e445983b71b063604423842100d6051c647881f01ca31542b34d839a3635f26c0c53d08d615142a08d7f98da12326bec7d5037601ac02a8d7b8842208c072819718c135e64388d4599e635126bbc1bb110d35d629e8d749a8b06ec6a24d7591562f8c4274d459a8a13fa6b9c1470a7e063c653884f054a0baa6b8c53d17c631b44554d6f8a7a35ae03b838a90e30f343ea479d89e61e72423c26310c906ee3ea8d2b0a7a146c287853f05ae06ec05d80c3017a03146b48d61057635ac03883cd1ada32a44388be310a2211c2108cf30566206442c8ca58526137c3b04871879a0b5c22c851b0a1e14fc45b8ca5104e21c4159829319e61d8426f88c09adb09a405c4d6b8a7a20145f187f89ad314f44258be3111d358629e8d5d17c6212467a87f89abb201467a887e9a93220c67a8808844316942e085ed044106ee29e8c1d037530161db87cd9ac630ea3c7c34907c91de603b853d07160bec1c4854304d2354c05c80cd180906ee0dd82bb03321f540358d2b00aa14f43bc83b10f1e108441280e5022616742cd86230c6617142d3814d0f9a358c45d83b7116e2f8c428816d1002222c038826919a11f361d8825d10de075411184f9117633cc445478f8faa06ec3bc853d1a560ec423582bb0a7e0eec1d9836f06ea1e3c34087cd1ac623041f680b904d222623e6c2d70a36143c29f84210566183a3bcc1bb04ba06643ea806b00aa028c2c4858b0c7218cc2d285c10bda166c3e6822108421de441247cd83760974035819900aa028c2c586330b361f541e68cb31ac61f32659c0550ef232ca68fc26909fd1f363ea83cd03760974035819900aa028c2c586330b360aec6b387cf19661f3467f84fa904f32944134cff842a347a3e6c26d0f9932ce210882a8f9f06640358d488f9b0f3416b8d2b0a36143c29f84ff08423344159882b052619a2110c2bb04ba0664035853f1a4a137c1bd82230d0208841c6800d03a608cc0a6816901021f343e7804b013506ee29e8c1d0faa34ac6b081bb19fe0eec65980751aba222a67fc1bb04ca06643ea806b00aa028c2c586330b3633fc6758d6588421de440e4cff83761f544208d650faa0664132806b00aa028c2c586330b3633fc6b3c05508421de440d4cff84ca0154051858b0c66166c16b842100aa33fc08b881e9acb01d43ea8d2b1abb099c668c5450a7a15041e6846b0172036c06b848c90830994035819910c610846ae41bb8faa358416b853d0a36143c29f8883117601d442088751aca0ecc1ba842111820acc4158be319a2039414988590ec205240dd4d65910601d4420887505ae346c0cc806b084235244154861910601d44208875042221826b1c27709fd35861e88d5b1a8221da6afc26110c935766a4881c9ab70f446794d4981ca0a4c2b347d599521f5267ac26719e91f566a487d511713566111800d0299355e0fb88869aa701dc6a94d5585f603341d74d53877e036c05c4d498a7a30746a448b3986e22ca6a8c02d010d35262188d511a9222a4135888a9a9310c46a48d4e9aa335242188d511175351e0618d4710a13546695853f0aae0b9c4544d4f8aae22ea6a4cd4919a609b44484d4d895e13f242fc53f1082217a6a5c0bd0ff93526669826d0862216e29e885a9a8f31b44454d438a8e150c29f8075045a08c405c81d91a85351613c888690bf08c442f88729a87033c12b4d4184e613fa69fc0e51a59001e003805e9a7b208c4128d2506fd34362ab8d0c9a0b21ec68288809a77155c45c47d588621f5269cc8290862209269bc8c7086230ea69ac82b07762092405cceb101632ca688cd1119d621ec4058d0a9a6718cc2cd8d2c996732cc1dd88829a5f342c6974c3b8a7a30ea698c53d115e307421888a89a5f21ec12f88b29a5b01540894d2b9a021f42694c13b1a4f330c422437f89be0dfa685c25d1a15349612e82bb001e00440a983770445348e2ab88809a43161c0514d1f896e225268ec2bb0f29346e68d826304ca21aa68dc87504c222ca68cc3bb1a1d217e0ec821110bd20be1178211105d345e2ab887a9a2b137c3cb4d0989be21ea3c0c2dd1a111da629e853f0ed20b7c3c0477981ca044a278c4f10ef12186441822f10c1344e12e88869a23097412f880b1165343e60e88b89a1b137c45c4d0b84ca220a628c3bd18a1342629e853f05b61d6a683c055022d34162ab88829a07137c60e88a89a03029c059828090232044070811299ff221c149881e99fb090c141478781ca065c03682bb0526053466e8c950b4d183e66887868b8f183c2e34cfb99f62112117c1d9045d33ee15d88828bd318cc2f44cf983b2094a67bc0cd050133d6038853f047608b2679c26d09fd327e64f80a299e307640f74cef8c7233b62c480a297ef028c1f28bf70b0d33ae03a8840845f14fc03a8237045d33a60eb8c7899cf013c65c4ce580aa02f4041805f19c315dc2c04cdd81ca044266bc2bb04391bfe62080e9031504ee09d81b70dfd32ee13382308dff14fc37f871105e60b6c2ed85d18c76174415f413b855615c402d813b056a1d4a420c53f19c104ee354851b0a1e04ec65d82ac9017130c28147a98c7617420ddc055018606440dd8111192a16ca35fc6230b890aae41a82ab0b97143c29f851904d60b9c0d885ca85571afc40585710a36143c41c87a9196a0aac0958cd6905b)) (q (ReplayFast.packedGroup 6 0x6fc0dd80070ef213ac0628d2b0b8209a4007809889d713ac15d8d2b0376001c05e80c50ef2202c05d85c10a7e14f433d83c11ad917062e0886b09d61de445981bb000e02f4062880b0ffe16f445484df0a7a017410a87b106be22c22e0c4eb043206ec00380bd018a1de440580c30a7a14fc15d8797183a17042ab84df0faa2f8c42845c189d60aec3bc85c110e918c631885e50bc60bca2e0c1bb000e02f40628779101614f429f805d042a1e2c1af88c889d7001c0628779018613ac0dfcd69037d13ae00380bd09d6001c05e80c3018a35843bc8d491a5617040dd8007017a03143bc83c1101714f429f888f115623046ae82bb0f2e137c60e88b68ef3001c06280bb1a56202c1e28cf30ef2352c4438071057602e413b8865000e06ec29e853f00ba08543c5881986be2252405c007018a02f405d8d2b111e201413680710fa70f3c05c47cd8a7a343a3c0c88511311de6447887704e6350a3b4c7810ed1001e00387d089f309c46a144f185760a4c3ad41bf910e22642ab8890800f06ec695853d000e33ac13481bf076213c440584ff18a21f3445983bb0ef2036c05c84f90d351f3662881bb1a5614f429f88410fa91de629e88bd116e1de423544f187620edc1d987cc837f001c1348d2b037e13c40cc8d7318da35c42c344f1800e09a4695853f05ce06fc003826919d606ec0358d2b00aa17b427f8d110146162c319859b0132206427887d2813322ac45980db1aa6026405c44f18a7a14fc27847d39a2e220a2f6c3cd079e17b400785570fa917b61e783c1118113c615d867b0aae02e406d88c0837f001c1348d2b037e06640cb8d7318da0a962c38421104506fe3e980071a5609a429f82eb054a0a4464182d709e233ac2f681be90c311cc34b47d389e2001c13481bb00d634ac02a853d1a22028c2c586330b361f4c6b18819116622bc60e8cd101330264454481984d233ac0dd8d2b0a7a14fc3ea881910830aec33d8cd0903301546b247d58a7a14fc44088c7183a0aec68a88b88fa720643e984f1000e09a467581bb028e34ac29e853f0faa035c05c867b0aae33ea3eac4590aae1f5240cc4f11a3e001a347c3910d1d17b6035805510f2097c051858b0c66166c66e88208b0f06640cd88ae89e302ac65a80079a5614fc6358006837f13fc4594007800e1f4a04cc53d00ea342434d400f878222aa003c007037634ac29e851b0a1e066400783b1013211ac679846d183a10841598d350f0206fc655829309e106fe29e88c119662f8c2cb88590c6e355a04cc53d0132314468c88c681330ec4679400f833201ac02a800f079a33cc68d80a30b1618cc2cd8d67001e001c1e6819900d6015469581bb19e6346c05185870c6e16bc29e846b08da116428d850f0f9e209c5f18421056620643c081be801f003c6798871000e003c6798d1b037614f429f8c1d013217b415d8d0d0f2d17b669585c18aae22f444080db108d02660cc806b00aa028c2c486390bda17042d281bb0a7a14fc46088611876036c15d81d51a4a0de433d8151043a0e34040816904660264404400f800e0f3c1e088bd0aae2302003c841001e001c0358055079a33cc68d8d7a90bf18e42f6400f801e21061d883b7076633cc61d400f8332001c1e981bb00d634ac02a85450a7a1504007846b19e6346c05185890b1618e431985a50b8217b42cd8cb31ace307421087cf1a7a123442080d7108f01d413380b886ff01dc1c4400f879a001e1e981bb00d6015429e8847001e001c457886b033630744548cf31a3622cc05185890c7216942f688a51185003e29e83b50766343a003c84719e6346c29e8c1d00d6066402a80a30b1218e42f681bb000e0d4c007885f06fe2312007c06b0332015405185890c7216940dd800f02a60aec45a8860800f162431c85a50b0e18dc2b98199037601ac02a800718aa0aec0a9800300bd0dfe1bf8d3a98ab14f460e885f8b1218e42f681bb00d6217c4304847908e1f4a461c37f06f221ec1c88cf50ffd229629e8c1d115206ec03585450a860bd400782f7029e229410a821102d222c442e835b0942014c65183ab0661217e2ab88b911020de467a8391100d211e02a83cf076201ac0cc8d1b0146217c4238353116b155c461485f8b1218e42e085a5033201ac61d88611a4a217a438c8730aae21d2423c007108d217e2c486390bda16940cc83b1015602c40dd806b187621841bc82bb071a0e3c1c88151116a20240b4804d0129211e29e8c1d0b1218e42f681bb0a7e211c43082bb06721e2a423c3b1016e02c40dd806b0aae217c45c837f1101001e2c386370ae6015400347d587a615042a28489037614f429f88c710b221842398d1c89d71ffc67a887a837734ac29f87d5037613ac06180c51aea31ac6b444eb8faa13ac423887104ea33040fb48719aee211e2758c550faa34ac0dd805b0a7e09a46b8884719060bac1528142908f21c4275826909fe34ac29e87d508d61de40dd8ccf191d13ae62a853d0faa051c6a284eb108e223c5f18421194e221469f4d578b5e06fa69fc06b00aa028c2c586330b3634fc40f44eb8b96351427581bb0a7a360c60e8cce9a8b21c40dd8d451165315643881bb18aa358c6ab88710faa14f4695846b18aa0f4c2a2854104d235fc0dd887118aa358c45983b7191f34446be4c5587a61f5469588710376) (q (ReplayFast.packedGroup 6 0x19208cc0070fe60eec3f0805902310dde00387f30557155c3f842a580f60f3c13384fe837f03042b34119800e1f843f787df0fae098401b83910182021e64f808680f701ec08c87f70332065c1524119823220e46ad805c8233356c2c3407b9922001c2a385450a7a15042a181bf05561fdc275807b0fd222a445980d309be226c09c8119043a11ac246836100ca010c02280411932203412a885d0ffe08d4356421d800e1fa429e8d310f8a0d8403280430082326440686d282330f342f6407b8a36143c15981bb0a7e0aec03d886f104a22ec02c81d501ca0a4c2dd876080f7146c28782b303760aec27880d300f6046443a881b1956088402b80e50c7216640894119857614fc14987790c1d01ee15d853d0a7e199c334875b0ec20dd43bc84df06ee039443a81d50f9e04642ce859b0c4618cc2b485c50b4e004c10e814d005601ec11981690126202227cc6c305ba1b22278c0070a7e1f843ec8ca50fe513ae15587f7037e06ec003853d0fc621ec43e8863103a220c06983bb1a461f3c2758be306c2212405f87fb00820192275c53d079a11ac00387e301a615142a0854310fe123406087fb008213ac1d2835d00c913ae020807101a6071c04a42ab8a36143c0df82b3000e15142a1826d0f2613c41558839107a1f6c4188817107e034c14983cf017201c427c84ea89e31e4c136851b0a1e06fc15985450a7a15042a1866d079e140c25b84f119a211ac038833b075612340db866f115235d445887ff115a0e441a886888cdf14fc15d866905ba19da278c79304da146c28782b30a8a14f42a184f101a602e403883ab0cde22a469888ab0d1e1ffa337c53d0a7e0aec334867b0d0219e469c8373052621ba278c51b0a1e0acc003853d0a7e1f843ec87e917da13c2336c79304da146c28782b3000e151429e85430fc621ec43e8863103a034c14983cf017201c4339866f09f30eac1b9866c837f06fc27c87f70f6204b40df84f90fee10843d881bb0a7a1e5c454884f1a6222cc26f87c506c2326c3c086d302da1ffa3e2c8af109e151429e8541091222ac23987c48f2f10843fb8c91102a1e5c2ab87cc8f2f0aec210810f0a7a14fc1dd84df0cfe1e5c218822110ae18e42c480a3017e031c403882706c21e0240ac2bb084214f429f88591a6e204c1b08c9b0f021b340b688089027231c2a285410912204c46047f79a4e0aaa2f6c3c10fee15042a28489076206ec2f688af10e6231c42b88bd00b2031c67782208bdb14f421885ed1026213c459847309be1f12409c53d0a7e0aec2ab879508e621623fbc8a90fab353c45c47b1800e14f429f87e90fda1fcc15d84df0f2e10845f6478b9156031c427438b800e1f7406387ee837f06fc1c5478180822fea1c5c4211a0906fe00387e3025a1e4c43f826d000e1f8c069883310fa151429e854110920f3c6ad80b9091222042188860837706ec12e825b10d506ee0df887a8277227421888a0813309b41404007800e01dc695853d0a7e06ec0b38025071602dc3c54007800e04ec3c080990f1609c413c88128f1714fc69582e7013106ee0dd87818b96026604c88871952001c09d87d50f0233ac41186a90f161f543c08ceb104614f429f80731a56059c07480df01321ec43548d0b00aa016c40a882510fa01b43fb80a30762301462888b7105622e240ac7d50f0233ac411853d0a7e01cc695816701d2037c04c87b10d52342c02a805b00de205405183b907760ecc46388c110572f8c09e4815800e04ec67588148fef34cc2c54781813206ec35487f70132216c3ea8d1b013206ec3c0806f0a7a14fc0398d2b02ce037c3d886a900aa028c2c586330b36015440f88298b82219240ac58b0c66166c69687798ef220aa409c88b10ee137c44c47d5879e358c04c81bb0d521f543fbc19d103d1f5604c83cf037601cc3548d2b0f6214f429f816709fe09cc06f8d5f00aa1f54431881b10de01b4089859d0c4616343fb80a28fab0f3c3ea84fa8fef146c28782b3000e04ec1ba87688fab026467f47b19a56030c6018d4a8713344c43b41bb800e20d204cc007027614f427c81bb1166340c0dd809904ce21ea0ddc4f91a56151429e854310321ec4675826903761fdc41183d300ee0e241c58d551ad91ec629e8c1d09f2346c40c8007027634ac02a853d0a7e1f5403986a918d2059c0dd816901be03a413387b1102a137c437882510260a4c017859702292056354887d103a067441447b1905620540ce802f0f62165e2cb86370b2203f22ddc1110b3a188c2dd84ed03fd20a629e853f00e634ac0b380df0d52001c09d805500de0eec26f8863103a0a4c088859d0c46163405180c3017a212463d87fa8377151c2a2853d0a7e06ea411c0071a512066055880b816e0a023fbc007027634ac41f88451aa6330a3eac00702762114418882f19851ec602a882b0b8221d23c5c19d105620943bcc4df1039170614981108b7b155c42144f984da334a275c5450a7a150c039807100ee1fdc1d5868f107906fe1308862837701cc634816701d202e406680d7031502660038d2b0a7a14fc41c887b00e632240b3405d833a068441486a91085001e695853d0376001c06180c5013206fc6a5884b111e16f46a384eb186e07dc43283c109f221dc26f805d042a20643d844eb84f2319a0dfc5cb0133001c06280c30ef2) (ReplayFast.packedGroup 6 0x38c4f241678226088a09dc46b0806110a089c6bf0b51028e594829314ad01762e5800e808718dc2d1400f8086227400780431135003e00786a9008601740d181470a36143c1568571014633ac29e853f00e6059c011820704ee0632051c00f028e146c28786a900860ab42b8805d0a7a068c63d85450a861464155838b07562f8c213405d801e010c02e81131881017635480e9027d010e02e866900ba221c02e888b00ba028c0078587026e010c089c1af189d010e007805d0a8e33ac1c485870276067402b804300e6151429e853f18d2059c0c580df01920194089859d0c460d842c683d08277017410e800e81470174443805d1116003c354851b0a1e0acc02e87691abe051c2b8813b00de0dd410e819d0442029c05d848901450886007805d0d52146c28782b30a82161c09b804300ca08841b48535056d0886354813b1abe08740ce83d10442038440744898d5204ec039853d0a7e059c06f822087a301bc2dd4221833a162c319859b10510876354881e82330384088405d80ba046411041bf99ee095208cc05d04d219ec02e800f000e19cc08c87f28377036c140411984d2001c03985570fe206bc668405d801e01cc29e853f0232068c0b3802300ba01ee29f8cba80bb003c08c86a90a36143c15980070376087429e853f00e6068c0b380df002e035c63d81470ae21aa403d837700ca0aac02e8361027615142a183ab091221f445d8825116e2004036819d02220edc0608c9280bb14f429f807302ce037c0a385710d5215142a1826d0f2602e41d583b107a201741c5887d104a22dc400806d037d0e2e1c5876885570aac4104377800e1f9a03dc1390ed2001c2a285430fc21fb43ec87e305260dcc26f807b0fe61e4c1d54119801e046445480070fd201cc2a385450a7a14fc1bb8cf504ce08c40118165031604dc44d437780de213c0a38cd503221aa409d851b0a1e0acc2b881bb10f6137c459879311561e2c1d980a30b1618cc2cd889b0322001c3f481371021063643c84df1145046600786a90a36143c159811901a60634117c2670501063600786a90a36143c1598119045e346c0c684f10232034c1bb40438086140a278c0d30d52151c2a184f105050dde039853d0a7e0a041bb80b31995063608c80d3026e0634307850380e6151c2a2853d0a7e3312244c7690ef20dcc2dc807a831b046409b80d30a1e15040c68041056e140c29a418d8a8e15140c5818d18d10dde2a3854505020a0c0598243031631a20c6c1af031a051c2b886a900e6151c2a2853d0a7e0ddc0c5816501be1f5409d806f0ef21224051858b0c66166c08885b98526218c26f8874845f003c354851b0a1e0acc11744f184aa332409f438b86e601ea155c29310d101ee03d8764845f09b433d81188277015c02c881a8233051c2b886a900e6001c29f87e10fda1f743ec826103260a4c08c87f309be1f8c1338231004631040d782aa823301bc02c80070a7e09b43c987ef07160ecc051858b0c6616e408c81ff039e075411887e2823309b46a6400f8232003c67586730fed046609d889b027619bc08c421d89e21fa209dc21d0232003c28d850f0b7a04e409682ad045e09dc28d850f055a1da4660813a8b7b161c08c8ce3001d08be451822f113913ae0d280b8843b003c08c800719d61f8c09c887882330874443821d1116087400785870232035427582bb0b7a183a33bc11b01ed13ae675887689130ecc1dd88c08233003c10e85410a8e161c675848910ee0aec2de81190a8a14f428d85170a1e150c29f867700ca0f341b1835d091a14d41d284a508d6108419d80ad0166082410681d7055a093c09b8097030a203427584df0d9d19de2a2853d0a82029c0558cda823321dc08c88908b7b151429e85430a7e010c0208c99008e20341d686cd0d9e0dcc3654489801e09dc10e8ceb1ac602c405a83d1091216f210ec21d001e088600385890fd1087610e80070fda1624007421d801e33ac648821d044216260698cb4844306646758d2f000e14fc3f987e30fba0eec26f82bb0cfe088431c8589014602ec05f87d7000e33ac3f182bb09be09a43ce84bb0a7e145c2a1827f0486129c3cd421d843a003c1348cc086ef0ddc42980c10ff10dde06380bf100908760078ceb000e0ddc3f488a910f6034c33988b309be0872306c0a30b1a188c306845e86ef003c134867706ee19ee06982808cf331bc1114677801e19ce1e78d628cdf001c09c87e88cdb0114032407b85b601ea117c53f057608ba334c00702721f92007c00f0fa1170607285c08ccf01d42a385430a7e31cc1164489800e151429e85410a7e1f944258891019210c405c83c50912223c23987a705b61e52307c36100c917b62c680a28b7b151c2a2818710ee0aec29e853f10961ff4448816d08621b322ddc88f0766028c063884a8b0f001c3f244f18272226a275c8c110120e443df42a580b21e1a117c4df0c1d003e680800e823310c42ab881280f714f429f87610eb60dcc3ab400f80f601d413382a5001e20e44228cd10b79003e152853f00f601d41338231000e04643f488b301a602e42c3800f0a0a22c208cc06b054a14fc03d807504ce08b41198cf5045e066427884eb0231161e06980190a070d8c0324119800e04643f644f181b60f0405c44eb80f601d429f82670462006406980b90672)))) (q (q (ReplayFast.packedGroup 6 0xa4c08c89f102a304dc54d40a390da028c0a884890fd613ac2dd84f114b603943cc8a19006a1afa275c1d50d5a0a94281448980f2096c0ea816d0b3a245c56b82bb0446170c64a8221025228da0a8c1d508b605444a286ad054a13d20a8c48903aa1ab4152815088b701e412d81d502de08744a285a50576088c2e18c950442049c47b421d8912096c0ea82bb0446170c64a822102a304b409989e4814721b412d81d500da016405184eb0f3208744a2891705760a942b8822311ee06f42e28ca1191633b40a8845b0842255210ec86d111216342dd858d14b6096c0ea8799043a19e610f863384660a0a2c6c1d502ce0a9407185038b1a279409b8a5689d7028c43681d509d625140b382a501c613d647b812711d113ae051886d03aa13ac4e58167054a038c4c4812912e913ae051886d027219e40bd81b396f607540b380e31425028e436825b03aa01b402c80a309d61e6427a894511ae0aec03882230b86328464a8ced04420ec447b80b9036625541de84ff12b113d612d81d50c661e640b4825b03aa01b402c8c9d0466087c6508ced03aa096c0b48c9d0466087c2e18c9509ea2b5c0b5850289eb0ec411084ff09ea29b40988b8c89d7028c0b4886d04b6075403680590cf2251446b82bb033201c411185c3194232546768221076213ac47b467990da096c0ea867913960aec11185c3192a088409689888cf3096c0ea8c9d0466087c2e18c95025a04e45bd822114ad0f6e0cc819714b5028e0b4886d04b6075444480a307b6251448b82bb02d6088c47485c3192a088447b812b12790f6e12d81d507b619e4319c633139519e60b487f10d110f6e136825b03aa01641ed87f713a50f6e3cc826d02d2096c0ea806d00b232741198245043e0b2c2e18ca1192a33b433c876107b51e660cc818f15ad0f6e1db8ba905760f6c3cc467997462b8c110816b14d204a451046338b3a0aec094822307162622051c88904da02cc12d81d500da01640e680a308f618cc4a2895912aa0aec0cc83bd0cf118ce444826d0166073423d812d0fe2272c4eb89d513120ef431947f1808201941f48094814702cc0e6888904da01b405187f70ec225143f989588ec33274020824700ca0254227835d0749028e4448ba312a6274c3f882bb025a04e412282a901460b2c3b047f780da272c4eb87f3857606641db86788fe3254c64e89d28fdf0e3404247ed81b60fca240c47b039911fe06686210506120423f8245048e1552021c2bb04ba010c2df87e7001a088a3f4c26b106d1f9e15d819902991f9613584fe8fc70ba43f0c28518351f7e13582808fbb0fec18d47db895e0d023ecc1bd010a16c62bf85b08faf04a452b46cd846a1b32365c02d017a1b2a3eac02703e91f4623a81bc8f9f07740fa41838196060a3e6c35316d11f161a98b488497092c12485548f7f0a4435447b1895e136a3d3c4b70a011e5e17c832e86cb0d943cb8b448f3b308c0f7479b84f214023cbc03d0d7f03f435f85908f2b04d44e24113829a044c111478f879e2f9a3c5c3a1012d1e1e0cb825181ca32b2126c2510aa209323c0c2f906b60cca3bcc04b019609240be80928ed30d6c60947658106001410f475b894207c23abc2f906611b4e15c82e28d9f0f640de46cd806e074c365c083105a087a17fcc9519590bf617f82fd0a451b2629982b68d8709e417446bf991a32b2356c16f056118fe0988a448c770d8c336418387ee060c1f942b181c6059a154c2a90a2a0ac2043c069010d18e6607842682cf09740b3463780da335a31ac0c50f1d18ce13087ce8c5b01a467246238a7e3082310c0d717fd04660c881188c3701a46a846198a7a303202fc05500bd0536035814c811301a4044421f80da087a0a7c06b029d054e0358152810701a4041437b80de0dea0a8c06b02a107fe02c81fe822b015c08a411780ae045a088c05702210de6037837886fb01bc1be408580d20212111c06d0445185e31a861a8b9b18d42e645ab8c7616aa2ffc6330bfd165631985948bd718dc69045e58c6e17aa2f1c5e50bc517562f285d48c2b185c30a45f38c2e17ca2d6c6170b59184631686208c0b18fc30c45d78bae1842300c5d70c0917ee2eb85fa8bcf188c30045b58c4616d22b2c6390ac915a631c85e6802715a400945658aca004a354c0e500ae31fa347c5270a711a2606a8bdc870b01dc1c2409b80e2026a04bc071012d0e1e03b8386846301d4118422b80ea08aa116c07504590b2629f82c8887f14f421f44418a7a1102221c53d088510f629e843c812b01c404a409380e2024a167c53f059d0b2e29f82ca858f14fc16340f580e603d20b0c07302c1057e039815e82cb01cc0b2405d86da017203dc07500f51a060038cae8cff01145fd45f181aa17c2339c0070fe519be00387ee8cd3001c3f6460f800e1f822e5c0070fbd170600387d68b7b001c3ed45bb82622dea2dcc12f16f516a627285548b4b23a40b788d683070e845f741818306154c0c045a389d2093a2cec59d02da05ac4ba459d934a05bc4fd459b82622a6a2c6c1310252284a2c5cad302d6284a0b3c06d03320aec0b3814c8ae301b42da85b10c4618e42e285a51ab1140e50c84f1826e2dea244c13916f50f4605485008717170c1c4c6330b3608821bac13916790aae09c8a9a8443066402c85c0843b039402b8c5e831b) (ReplayFast.packedGroup 6 0x91c3c5411984d6321a07dc11901f621b4021809f0366063449e41b3826e2dec15287d6823321b402180fb036624f404f80f9023212240b4812905e906ce04f8137031b04ac1c44119843a0f5449e40fb90da0754021809f01f6046413082b1031a06ca158c2b101c6059c4e580bf15ad0ac64fd80bf12e9063605d8131008201940c68ad7018e0d845d1418d83aa0a940c6816684c321b4021809f01f606cc43681d50086027c07d81390233251415888e881f707541eb80fb0576088c2e18c950442046413081310b150f5e0b4845b07aa0bd4096893c85eb075417a838887ab04bc09c838983aa251447b82bb044230b411142f5938a3274119821f0b862dec1c48a5684c323a40b58916823328dc0b589e481f728640b58ad6808721b44448043023203ec59e826b151e084410a8af5169620dc0dd89b5168e00b41308a0707ae140c5a284a103e208cc3e2862c84c30bd41308a4485eb084457a8215169609ac41b89b503762d1c547816f0a062d14250805301c60bd40358059032e1aa414881f907aa2b241ec823303e10f5613580d7034e09ec1708241184607d2130c26b03620a7c17440fb80862cf40218a8f168206644368261023201ac02c888904222bd40c189b501f60f5c1ea8221025629121eac02d0b3230542bf85790bda021402f83b1071a0d0c1ea87ed168d0f5e0b68135159103ee57a8183136a2a3c0cc826100b2281c071816f05ea088452283d701ae036c5648b4701f606f423a8b4887b300b4316808307b2327a1ebca8f15ea060c4da8a0702de01ac0978ac90c660f5a07dc16f01c600b42d9859501f50f5e016862d01060d0c2be85830bd616d41d883d9037a2d1c23683f685eb00b42cb4183819a33f208cc043111224a42b88889008624a44368b41167a2a3c09b8119140e26d4071803502de13d42cc82210c7d046609b8a0701c606640698041026204e40328a45159208845a4816b191a0d942d787d1168d010e436888903aa096c021811904d6060c17a8999005a06ec1ed805f0ae616fc2b242f5830609ac10888371505060e1358183031e0bd45fc8ad285eb060c0c7819704220bd4135825b03aa16344d283d70b3d16360c1818f032e084417a826b01ae09ec119812f03aa096c4c4858d0d9605bc4f242f585ea1fa458242f584d620dc51f812f1581060e12d81d500b2060c10a82f48b0b0d6c1a042f585ea09ac036858f0b8e15962c2821e85eb1f7c06d80ab04d60bd42b2816d0b3f1b2c2c2c23304f90f661ec83d50fb1159606d80d7015609ac5728ae3076e1e9c57342f593a60edc3f289d6830709ac67b411983062a8c08c8193033a29e4518812f153504660218183111221b42ce8999005a2a8c12d806d00b2085455a82f5023202a405580db15620f6c02f85730bd60edc3d38ab687b72ac41a98ab282332664016825b03aa0f6c54d8215156a0844541856504b607540958a310526046410f823303e21284555834d1565159653c899904b607544f881710b090bd65518a9b133200b412d81d501ae04d417a83db80be15cc2df867885eb2a6c4cc802d13e20f6c1a1825b03aa01b402c829301c204442cc859f182a15942b585ed05ea07fc1d887da8b3b03341088cfd15050f6e0978a308307010c43688890306033406b80db07b6272c56b8ba302da140c5cc81d504b61b2c11986cd161608543ad8ba68a0700b41a4839500be0f76670808487b71e6412d81d500da016415d82230b8617146508577192a322c2da8ced04420f5c3f3800301c6017c1ed83dd02562b4c3678b8887bb28dc3678a6887b727ec3678a2087af1674281898902da28da0c1c18303321e642dc83da8307010c436821104b60754444818307ba2dec4e583d715ae05b42c243d787ae05bc2c2c6330d950f76444886d008608440c1825b03aa01b402c82bb0446170c2e28ca10b8e15dc64a8c8b0b6a33b42c28221076216ec2e486ad0a061f9c001805f068604ac4e28ad3010a06f41c683dd08da0fc45c445038256140c4e246ad8762262451b802d02da06f402f808508da0f641a1838d07e229a22e4c59d0fce000c071805f12ea27ec1a18085037a0e341ee846d07e228822ddc86d04b6075415d82230b8632541108889008608440c181a5024e163609a8a56834b0694097858d138906964c486ad13c9060e0c18cfd1615060e12d81d500da016415d82230b8617146508577192a322c2da8ced044216ec0c181a50fce000c02f8cfd06860ec456081bd08da0f641fb8b0e834b05a46518b05158205ac0958a0083070ec40388007034a02e413685c902d205f43f3800301c6017c1a1817b076228941db818314411726651812f160916ee67e8a3e8b371724176458d8d5a284a1ebc1351431010e436888900860f5c484857181a61f7a1ebc25b03aa1f7c05380d3019a035c46b891702da063c2b888f7127a04ac1eb88e90572038c0894571831e09ac12d81d501ca044c15c82e68a0705b456943d7836209ac65f40a385ce0ba416987e0808721b412d81d500da016444480a301a6033406b80db1212251448b88d70f32254c15d816d0ae2044c1118043037a000c650857d19da0f5c04240a3814620ea08cc5c3192a045a01dc059023200ec070859689eb164c07d44eb84b6075464e8233043e170c64a84eb09e3166c51844eb80b2)) (q (ReplayFast.packedGroup 6 0x293a13dc02d14962794535826b02de0d4c13d44798af617ec2ba857f017a00b4042816902de07344f389e908da0d4c1db83e487430a442e1802f02fa069c2908515025e109c09a82c100f205fc174812f04d62f8c5264305825e0b042e4826b145905f601780bd005a069c28a8521025e109c2e18291058204d40be830507420e441d985c904d611f42ba857b0afe17ec0428169039a11b423c83e488fb017c23cc353152d0e860be81a7058201e40bf8c1d07420ba213dc27b046618b21d0c26b15250c1614881350a42145409784270b8600bc0be81a7079a0b0403c817f060a069c15582e904d62a52182c1c708d505fe0d384610c120b8c16981cc82fb02f4016805500d2069c1e6863f0d86065c0728cad0b32305463b857f0af2054c02f842f068630740be817f05d2096413585ed16ce0eec5b9417f805a02f40728197195a30542bc805f0b3215fc034835302fe0bfc0b782b9010a0b841c8826b0f9905fe5118a091452097c356417d817a00b4155847b07e205a43f7402f834e1454290812f084e0f342e18291058204d409c817f074201ac0cb80e5195a166463b848b060a09640a9842f0c8e19e4356802f034e0f34182826b0c7e282c155847b08fa05f404783f4805f069c1e6830504b21ab41358cad0b4218042cc85930d522f8c23c8b6d005e2d8a356c0c5076616ea23cc479009a069c1e6830504d618fc0be821115f51aa60d383cd060a09ac13a8259195a168430085990b26325402b863f0d862c840178b1b009a2c941dd8c97018a2c7c23e817c805f00bc1a680fd085205a423681cc8cf3191c28a8521025e0a4421385c3074205fc0cb80e5195a166463b8153085e04d409c82c10916069c1e68c1d060a09ac13a8479163a084457c46478522069c2908515025e109c1e685c3074205fc0cb80e5195a166463b8153085e307409a813909160c141358ca10c8e24c20a9c6d302a5191e0d383cd060a09ac13a82590c7e0a443618139123e249c49b81d509be1b4c111463f80ea09c405c448b81ca065c0d3848b02d2053415c82e104d632b42cc859312da234c01780fc891732b460a8579034e0aac174826b12da26f44dd88d3005e03141a9805e87430a442908515025e109c2e1813919020a2c1d08275040d0e8614882c10916265413583a08c1311840e6844b0311122e0d382c1079a0c14135847912062a1c1088a8085830b0417143a1852217220bfc291034e04bc0bf8985049709ac174417f8b861454290812f084e0f3409c81a705220c1413a826b148623d40bf824a82fb069c155817d02ea11ec28d83a1049e122c1cd860887430e841fa447d834e0aac0ba84798ef2012c28d85210a2a077403881a705c60a3423e424b8a2a146c29082150422294451e81dd009607bc364824a82ff11e40bf81cc8c6703cc61f447d879a146c01483010c12071c23e84790126300404a4609839a05fc09d45c9834e0ba22e1c1a7052202a417445bb80ae318217fc0e102de05360cb82ff0b4e05322dcc053005116d625584e509ce026a2d8c0b70156082400c8064866b0f1c19a45af8322324c08b459f89c60b5c10c82c68507182430884ef09c109f614180a904f9167622b80910315165e13582ea8b1b1854323458b889a10422b8c0e902bd1596277855a8a07158460544f589ae302a278c4110a3a1292275c27105d113061fe841085e3176c17844bd819e0fd219ac30106810cb6196801b0669122e06780968913111c1fe8412882f0c9420b44858a5e0ab2240c31f08ff0fec20a446787f6104a22dc52f02420ab21edc52f0242109a1ecc31f18490f5e249802887ab124c248802887130ff421e437582b60726201843e838707240e180b886cf09c41618ccc86cb01bc1dd85ea860b01c406580b88607112422142f5809a0252158c04f03e90a96158819705490ac61588a2f033e2a9a158c19d0332068451a42ab81b21202152c19b03322982130c4510315091e02080948487119c201843c844306ac077815e834b13a41d6418d815213fa0c1c48b0a961212041c0830b6206f20b3c0d302a3011c1b3411988061114230843c818715fc6508764813f12f42608522813b0c14021c3030a4500ee444886d008602ec01d809d1252030c06280bd15922d1c4da887d04222bd4651804b031a054204ec03b0086027405d809f159202fc06389b5168e046409b8b3c82332b245478a0701c605ac59e8041026201941b28a44813f0dd401dc04310da222401d80bd013e16744cc409f808600ec05e80c50186027c4368889023226944e9879502ce08744e5416783aa0aec11185c3192a08840d24119808600ec06280c310da222408c80070422060c629817b048611fc58741198086222408c81668307060c560421d84d606ea0b3c0430076030c43681d5013a027c444816715ae27ec15d80e3022605a465182111581059e01d886d03aa010c04e809f111208440b38b7b14262c1415d80e3194605a40894167843a038c0b381831615059e0ea82bb0446170c64a822102ce05a4651812f147d08760c18a0082a305f45f78281050602dc04883f481f70f041a0403b808602ec436888901f6242401d87df154500ee0a8803b133202fc1558a78807727c405d82ab14f213ac0b48cfd150613c4149803a81f7010c444811901f506ce1fd8410831b) (q (ReplayFast.packedGroup 6 0x79c0ec84a6903f08c40138d6a90271cac409873289a70c74269481d81de058240dc2dd0de1205e06c83f6902b0f8c283481385061cb23e1c4f30f852046014828d101f101c29146778a3a19da406c01b03e920260ec84aa8c231844322855a900f0ca4402c1ed09551f9616e87e4900313cc2ad47ff86520eba2d7c0570b5d05ce0dc81728ffb077c13782308ff703a408647e583fa1f9232ec4510cb9020e05f808286f30bdc1bc46a58d4a2b3a07ec0d70399038e07180fc805f036c017403b84d600ea0a6c0e5029918de12e863683e7014c0f944fd835e13f2042c03501091d8622b87608c370b742ae437588960dd2155c1a90555186605e861a800f001c30c41658a7a14fc0b2802502c602d46b581ad001d19ae2b0868e8083010433547f98ff2025c00c801b045602dc1c347f9815202ac1158027070d18be2418487024e2faa2f9c5f30c5d1fde134820c8fe7008c29f82cf058e078c169840302c11fc60eb820a8fdf06d4235438183aa0e023f6c04f02191f665c58b9709be2cfa13dc7d904f629f23f5c44d08251fa606d80d703051ee627984ef0f711ede26787b6848f316c08b40c98192091a0f9c237094207640f9457187fa10fa060c1af0ae1021e06083b7010d1f9e24b80288ed312dc34b44fd87921da227dc4fb016e13f23f2c4f30ab6190c2e682948fc309a410447db82ea02523ecc17102d626723ebc1910b4f0384656408582e202fc04240fd806a03f22cac5950b4d1f4622f85d70b4112c627984b08f9b13cc3e2c2dd0ab51e9e169816082fb14bc0be466987f6162a02ec05d0cd11e661088b068f2b114c0d9478b891e129a3bcc4dd09b6123c2554769887211aa158c4a105611d962298466882f0fec22984168ec313a404883ae8eb7065c63146d38da62384465816d11bd1b4e36988d102de23fa369c17102d6233a354c2d30d511b3e27385548d9b084449946cb89e61562364c2dd0aba1afe17685e38bc619222cec2d50b391aa6225815b03091a9610a8ac28d3f283c4728215140517a61088af686f30ecc1c78379061b0c342f485ee8d3730441a04697879e0d021e8c0ab07a11a56071816f029d1a1e0f182068d0b0b4c5ec4679880a0c2429146758872307a1c0c25b03fd090e2248381048519ae06480648cbb0b540c3826101d230fa32ac209003e02e2328c3fb0a5e148a219c52f084d0a0e14184328aa315442a78187030a012404b44d3891e134a219c45d0865138627684e08c9f0b54274809104a50c4e18983230051193616e82ee8c8f013404d462d899a1a92269c4d3094918261ef85068c0318044c5838f130d18061c8839314cd17b600f82068bcb0fa4246436588ae0eaa17fc58305fe0aec1b245c980e201d4129824d09ce15b22e1c07100e6115408481888b4b1134233436580e201cc1b282fe8b0701d42c185a502da05bc4fb45a58b0601c403a896b02d626822c9c3fb08ce149c23f85450ed214d22c2c07700e6111c1fe84428afb005400f81ee86cb161414989e1145605c44c042e18afa0d9432e80ad015e0b842d285930c9916fe140824c8b4b199405880af015a0294347854b0ac20e8423581cd09fe16fc2d2864f0ca2195422e84ef177116960a485a48b7f01dc03a8073151a2a8c5528aa714ee2aa423884df0d3d169634286970d3613bc0dc8ae08b2704bc09582fe8afb15f432e458580e201cc53989eb02e226422c1c07100ea01cc4c98a7502e227b22bec2df05b619aa2bac253015e0294140456d802a122e00f81f485ff01c403982c185fe0b044fc816f134511f62b6864285ff0bfc53b447987ee0eaa1d0c07700e60df6201844286df00b402f8ce10c350d96056837d0cba02bc1b2854d05aa0b841b7437d80e201cc097812b03010dbe03a868f0cea1a1c32d82d91676086c3534365985601c4039836f024e04bc1b2818886df30ac03880730302061c09583658a961a3c34a430582e205ac4cd42ff93de05c44cb42c182d605b44b8427b82de26a20f2c26f03be08220bfc269188505f609083fb0822109c1e6808882a7152c2a0812107f6109c20882f9079a304a0a5c1e503ce148a044c2f90b0901fe1c38d6b0892072203ec06f077217aa03cc38f072a272a01dc0d7034e02e2017c3c107e500461c8838f12e500266458583010900161488139058205f400285c904d6240a002c139026a04bc2908515084e170c14881a70d860b04017807902fe0f3431f8c1d02fa00240cb80e5195a16646508c7702a600ec002803511c623bc474825f09be004403f821e8077065c0728cad0b3215fc03c81a7079a18fc14886c300fa052c47489290b4a0bfc04482b904360b8413a803a8297065c0728cad0b32164c148801101fb05bc07e4011832e0394656859910be328447188ef04be137c1dd837b0022088c47282b90b2d01f60d383cd0c7e0e3403e88e907220e4c47588e708f60d641f8407d81ca065c17f82b905c2096413a826b124e32b42cc8ca100d201f42dd836f126101f603e8931123e0dcc0ea821e8013069c1e6863f11ee237447e88f311e200d40b7800917c623e2004c3bb09be097c0608391010a15f42df85e506f60df4004801106ca052c111417d8a2a14840978291034e109c36185c3026a0b04017807902fe307401680bd02fa0c141d0827b072211e402f83530fbe) (ReplayFast.packedGroup 6 0x1924a2c97913ea05b44ff4851808a21423e4c4cd0f9117b62f680b8927b10bc0b045bd83c6239a0b2c1650b7924c6016805e90b30efc42c4929835e057a493c06d00d6264a436c027004a21b2434c04503ea07bc27384a486d303541b483f700820fbc1df83ac900321ac434426f83be09bc10346bf8d7e2002442c309088610fc25482fb1109245e09081428613147421f84430612221225ec5210a2a109a1cdc39b097924262b0853491ff21c40778028877b0ee41da83bd178d11f623e855c807f13a413e401385ee00fc00948fd83c6082a47cc4bb011123de0cf85a6870b033c1df839b012a006c1c248cd931e233410a89828ae3111c2b848f58c36178c42948f3888e10f245ec2d9052922de18f84c090870244421480789d2201a017c35f005d111622288b6907b112c41e48a389ce22f23f9c53f11450ea614587f2874f0ea42a783a691e30d24019805e8eb701ac3ad48ef808a30ba475c051065d23a622e855c91cf243454282111515239603880770759238e03980770885238609188df9136109a46ec3f1101d235e09083db10ef148424240a385a601cc03a80ad015e028c43b48d189220c6425248cf9156110a464c2db0ded231e28f851105590e8622583a0918b116424348c3836a0b9a460cbf3001d22f624981eb094d22ee0f38230907f0564080818887430e8441f802891732c9c10889388187030c67640438a5e010a45bc461039122d60398075183522ce2a6818a915701dc45548b1966a26f411a8afc8db70b7416d86da915f0b6c15f483d82b220f237fc5550dfe061a220c13b08810ca628f81db065122b60d68c3e91570bec01448a9995a002c2f5427184e208c2452c4df043d228e01380230a7a30fc62e80b5114335bc0074307860e0e1244ec121111212140bbc275041105d60ba81770289226e1e6834090a70b6c177483f8896102c0ac883f110a110a41fc44b107e10fc1c3815918211e2642987888eab0b6c3aa480f8a5e203a1f8c28707e1226615b8144912b2f545da855717a50fc6144802887870f0c1f8427784ee0822448cb51176a0aec55f47898f120b7c3b8488f96562c241088940820b11541ff8029020a104a445c18b0312070461f48898a5e30ca440c09106c921e609082a88bd32c5c2f4892a90db0a3c17e47678efe0b7c3b3485385ba0b6c3b1484588a20f2a076c0eb01da148a421c457034920fe225843c8cbb0b6c40041c3838602e4045865c907b102c21f48158dc60b7c37a46258a5e158431248138a56131a3ffc0a9014e0ba23f3c52d098d156e2288561038e12321f6c5e30ab50f9e1f683e701711e7622a84128e6314ac2918495892a1f9a271c4ef09c51c9616e84ef107d1c5e03b80b88c631354605422b845630ac397450d87c61432312c2b50a711436318850c8a6f1c5c176450b89da12ce0fe84b2872f0dcc1cb437599be109a194c4a500a607ba115c50b02b630ac409873306ea08ac22c832909de132426884d70ffe1cc442186248457204c169815b10f2112c1ba88530f3a08ac29b47178ade177a2accc2b0e55154628486270aa21892285c50b0e4a0c7443e84e510260b4c26b88151079154630e840109ed142e615872d18561ccc38b872b07c613bc22e85590a1514de0ad82d31026112c1ba8329050a14a4422886d003215242a88881026a14da43dc3130949205643d84a48f3b13ac290851508860f241c3801b05f622043ce84ab0a92154409a853889d7306c27582c88457204c15a82d302b630ac40984d7050a14a411585490a71181630286248653115c27282d3107a0c7419484791029221e29482b50a751fe627d8b588ab3189420085588aa30b4c429853f030e154403880a90156309c05187f9027522161e483868457306c16482710455220e24784a8902730ac39a472598561c94395873306e6204a440c1850312032c04b480989de141a115c809045621fe00c8027065d21b643c8623094d2056169887909ca12942538317184621b23ffc72d102a1c5a047c45709ca023c3ff487d88ae139400d808f065220a243dc0730926124443648798a3e124c4224853815a214a23cc07100ee0294058847890ef01cc438447397962bb42398bd290eb2194163471587c20f8c38a4873834e0612438c2c9059601d4432486f80e601d4165486d85a621940148157108921ae4358bad08ea2b72435c47108de2b62434cadb175611cc5d9486585160a34014486380e601c40c446ad80de1ab2430c49303d121761f1850c905320a41d6485b875a033c1fb485985f60e1a2cfc53f0516124c291428386e60a0a27bc4f70b3e156a42bc4d10a7520f6252883d0959210e200884290a702cc0da8c2689a71394269485183ba07ba427c2fb17e5212e19287948983111c26048498a5a125c291484598360b24138822a8c2306e432644e189ee184427048098456124c40446858a7e1a12421c4f70ab11f8e0b087e30595210600c8cd887af12b4253832907ad20fe35f87c4907b147c311483b8096026a41cc04b012920de0678094906b051c0e4483386020f1c1c347e382c21f8a418c2c7035a0582417c5ab0bb520b6247882b8a56148a414cd6b077e0eba413c0b505d120960128d6a9047099c11848218046009411880b71ad5207e05980b5103d0f2e2b0855484e70f2c139881e83cf))))) (q (q (q (ReplayFast.packedGroup 6 0x98c1af835b12ee25cc01d8945108e25ac00888cb006625dc4d6860b12d20edc0378077017209ac4f6805e80df25dc1db89ad0022232c4ba80c305ee137c1bd89e10bdd00ee1e683c712f625d4037835b12e625e41a18011119600ec2fa460b895e2514134865504d2004446585f70c15084e00e8011119625141098215042e25a44b3896f1ada33a44b8897f079a155a33ac1e30411084e00e894504da1f4a008c21312da004413fc09912fd084e069896c802300444be8213095e09fc33a45b180ca16c4469427f81aa1da2132c96d12ce099c49a424784fe08cc452421384260f044bb801113c9084e4b6801112fa0074123885912ca25140698847123a35b44b5826b12d201b40ea876b12e20164109896103260d84149897703fe26b46588264802325b4069836300ca006c48f801112d117de4eb83cf12fe17dc4f2c50512f917de2fb895493af0a844a286548f7f25141e6896d04d21954150c7f701b625dc000c96f05220a8414e8961000225c23c9c79312d918d61f9844f07ed01f60ca807c8c170f044bb45fb8f7e083a2fcc945042a17e22bdc4bf098a148a0d0c335119611bc1da89ad12da06844be835b12e623c401d85730af6182c2fd845f0c6a10bc1c68c1e83430f1c28289d680770d0c23789ad033606540d0896312ca25c403988f10af617ec4f583c7007625b22fac05508de0ed44d685eb0bea18d44f5838d183e10bc30645f78fea24244bd897908de25fc0ef896b04be01b41db89ad004e00644f7834111f20d0c1b18973119601542fb8c1d0806078c2128961033e27922fbc3b707a625d406189eb09be0bdc2fb49ef92fe02ac19c89ef00ca232a4f7c3530f7107461db83bb12ee354c4ba4001833a00040e889e9935a05fe4f4805e8003067402b89ad0002000c018811112ce32540bf84c312fe09961db8265192d27b602c896b00da15cc2f5896f0edb25c40ce896103261db24f5c9ad07a625d406183b307c9229612f88a4848f251412c82468427084c4b3867f12d927a61a9897893cb325c4f0c57711e126b606280c71359275e5fa897e93ab052c11849ad92ca21644654955897608224a2c0a701660a044b645578aae25ea49ac23704fd0f16132896d12fe036c1e28d6c915317ec2d0476986c225545f046758a0a25da2fcc8cb048f24744b641d198b2341a008c04512ce25b43b5896112de034c09c89650322084c4be81d100b2011c4b9801b0ed225fc131801112ee087407d8971095e0a4c12381fe802325840c88979018e00441a28475076e25d41e383350a561d6c4b185f907ca0e3433a8307084d17e62fc85f5192a22a2008c3b300de031c1b1815100ca25cc008801b0ed225fc48f896900b2098c4b7813112f2258423a834503222fda48fc363097616c41a0491d81a602e248dc06d04ba325a2dcc2fd0b71244e055806490b304e44b74841908201923d1c29d12dd0d9e148896b06ce258a3c8c39910b110e621c8c1c8f071db40ca842112f51db609789648ed704c44b7475f8f460b6c3c8475d8dbe1dac16f87828dbf0b7416d875c8dbb1db416e82db0ebd1b6e36d86dd05be1b7a484c419083e078a3f1c2d10fc512161f8848491cb047c0a0464b8126115c1d240c3818628841c9897681870e541c7897480273054009406780ce097c26f83bb0c96030a469c01b0681218e2cc8ca10c6d0dbe05e836e90bf012408645f78bee217c1bd482b80a204323f1c2cd035a0b1a0e2c1c503051d564df88d3042a26b2352c6a512251aae16086aa8d33084c10a891c8cfb24d434c867d12351a8616e87548d3b05b40414699926a085c109891e8d23034c316c04700c9178e00c8027066512a61fd882a86b30d64252427b84f6251217fc5e30c35007600e862c85070c7c0d9401d8d2202c405780ad014a01dc0388021003a005403a801f00e6132434e869b1832302c2a485410a961534220813b0d4207343f182e705060ad434c820905020b8409e825318120d740f784a905fd0a0e3ee83fb08220c7c14146a18a4e1a8234ec69d09921494350cc2b0a6a14ec2a5854d0d32218a34ec0b10a4a1a4405780ad00ee007403a801f00e6132429a853b13aa15042a5854d056a0df409d87e3040e0b8460484c68d3301c400e801500e6043409a81868d231324281862c8d1b13a45ed462d8c5a0cec267868c8b930a042e4467d842a085c57846718992221a23cc4e508f20c744724653850a22d217fc07100e60604338865305fe19f2220c0b1015a01dc0398527121214d42a5844085071a4434e86a105061a620dec16d0379275605880af09fd0f5e27283d69377009c012828e936b13942524929804a1024181892908792016273832b100926a612a80cd819a02521f6c2db07da214a4d2cd6d098d1f5602987d506650e7e1cf82f48b4f06742d349a3818a23c24d0c1c508ca121a409c81d09d51376409833b09b9266e060843c933308a416649819302119a4cbc275053a1a1a4cac4e7094d237646e8028860f100c1834935926a2c8c1088afe9327065c0c7819b14752646013801f00320b4c43a498f8a9e154c129430d85ee0c341bd498b91420bec00749878256119a4c2c3fb07b5260e2d2844d13030144208478589ca12b21fcc4f307f11db63c282df0ed919360fe88bc8bc7178c32649598906036424349558036) (ReplayFast.packedGroup 6 0x2d415281cd127229545be8a9908da03141a983e5115209421c4c58f026630ac09a855f08b20fec2ca844710660e222cac14f08b2065460f82a5153224e452a8b7b138209441dc80bd0b4230542eb857908be24c4237834d16fa2fac5bc458f87f6157c22c84270912149c39f457783e207d40ec898e8ae702d40e6455f98560fec08f812f024e10543b284890fd620742af86d1153228440b789c10acf032c17a455f825e047c40e8a9908de04bc0938b7d0336036417a89c11422038e34a859501c5155e1fd8c2b11e6058229dc0cb0fb514de0278c2e837b02fc0de41798416082414882590acd00ce0d780e902f200ca25bc31d07490ff613a820c87f30be4642415382a61d4a1edc15f0455054e25b815282bf13a4342415387fa1d140a9873d0a4e14ec22e83f90e95054e0a98527096e14ec26b874a82a7100c29387331852122422384c10206042c29b84b70a76155c1ed815308d2057a2abc7111036155c3a784d10e95155e35f8710896f1c4415a84b68a6f1c441b384b78de2206c25b83fd0e8a116422e873d08060bb42ee85d90b9a10043e6874f0a560a5c087842681bb022c06e450b83720bfa26fc10b0642105225bc6c90de10fe61fe87450992135c26887210e9e0f8c1fc43fd8ea60ff431286f087fb0ff422c86c90e2112c6279862b0d951126188841087fb0ff42b0875287fb0ff41ec873287fb113439943d98b4a0fec317858a87a7135460343cb92b20fcc241415f8a420a14143815f119d0f1638f87030fca1b921ddc4ef09e61f2a1dbc44909ca0e0c18b83ac81e303c414743b587fa1694230811905f61e4431c812703050ec64dd809c873b1334285438b855a0abc13a867480a30fec233841100a21d5a1c0c61709610dee30b84b286cf0ad4347430d8c56157a150c31d0f090a4e3008a6484ff008c013887f07ae0cca132c39507262e8a123c1870092061211ac04f00960622111c1d5071618da109c0a5015a07320fdc4630782060a0fcc99b06f907ce074816083a3012441b41a195c62ac40b689d2832b03a40d18160829f032c04ac0490129002601c80bf02da00240a7417f82fe2ccc58a821112bd05fe34c8925042e2bca088c54b075d030e2a68553134102ee02780450281028614d820319d2262c40785b881272e0459f82bb154101f629b850880df1e9c163400b801626fa02fc4e7095500c6288851307b100be1d680cf012500462748880801b0e74427400b966e08d457f40038a9622ca000c0030022232c000896904b608444b6896b00de259a000c003014200bc0528011119625140058971078a25b44bb80010061000e4b68003005e02ac05480a5128a036c0e8897712fe00344b485f912fa12dc5fa400d8022232c1da83b712f625fc26187be80070034001896900171e8c01780a90022232c1068c4912ce085c25d897c8007003402f8961005e02ec05580a9014a004446580550bf208444b6897d12ce036c06b897712ca064400585eb0ae601f400185ba8017017c4b0802f01ae25940c8806d00d60d9c005407d805e02ec008817f1195003602f8961005e02ec0558011119601544b8819d12da036c4bb807d12d20a4c10a821112fa00344b3407d92da01f44b880318022232c3b78967006200bc02f896101b625dc0ce80bb00aa09bc4b5891b0aee27a204cc0a9040d01f603e8969013200bc4bb80db12d902664b680110002232a03ec29100be25844b8819d005e02ec055801111960154108821512ce25f44b680db12ee003600585eb192e159c2b98cb1001a23c40ff8973095e0222005c02f01b625dc02f896101760044465806d001625ac08881f3182a25cc2bc88f080df08dc13e405f824225b401780111196017c4b482a10a5601ba02fc02f12da035c4b2842112f6065406d8977076a25e423a801111960d4c3f4805f0176015403e80c306761dcc345809881871df4331809983f217aa03ec02f12da035c4b280db12ee25e4210897b00be02ec00888cb00aa12bc0d0897503f601f2037c02f01521fd420e868680bf17f4017896d01ae259406d89770022232c4bc835308ea10a201fc4a10f0100ce21b8160805f0044465896d042625f40178977006625a413484bb0bed00ce017897712da25140378033076e0ecc4bf897504da1c5a019c96d04fe25b4019803f12d6096c0178977135a00444658055013201b464b8cb1070201bc4a2805f12ea01dc05c826b12e20a4c4b084210aad017e4b68033007e25ac12d802f12ee26b400888cb00aa02640368c9719620e042c785c703aa017c26f826b04460b7c4b8409992de25b43ef876c80df00fc4b581d504b60044465896f005e25dc4d6896d00aa02dc1d883cd078e0f3c4bd897512fe017c3c1819f12c1017e036858f0b8e091a01fc01111960844132402f92da2514109897d0782017c4b4884712d607541af83f70c6a1e4c4bf802f00660a0413e803f04d608cc4b8806f0b6e3284452863712ea258c4bf84390aad01be13e801111961fd4108838112ce0a44120896f07960ada02fc2690976195201dc26f0ede0952019c4af042625f401d8335006625dc0178be9078209f431a81a4806708bc109897d013225fc257803b066a25d400888cb12d600cc4b9880b011100ce26f83d3077600cc1a480c3061900ee1a1860b12d2084c4be809912fe)) (q (ReplayFast.packedGroup 6 0x6dc01a88f5006a0b6c363877b02922a9201ac771006a04d42d287a4806b0b7c5bf402d813e13e2009c2d1018a0b54061816300262a7c01a823905a2031416a80c302c6091403480131522036c120823300aa0a440908057063600b202bca33133a2a1401b81d308da29f40fd8c6b0322020c05f8aa5022e09ec12e8599026e16bc650857f121a239c10f86191ada0dc403b8ab280ab0b4406282d50186058c0098035048a26741208a85006e036c23685530a9a08cc1718aa5005a121c53e84630326020c13d813711ce09a42f6402d80260b4406282d50186058c01a823915222a9412e824500d226741558135025e04e455e89f514660a9448685a700ae307405e8c95005a2aca01ac2d1018a0b54061816300262a5a016c3b9192d004e2a9854d0026121c016812f16aa15342a98013090e00b4097812d03760904134888e805b06542a685530026256423680c504660f0460e805b04720914120828104b200d4016836117ca06941e5403580aa2e92016c147054a01ac03381d3006a1e1c538898d11f602f401640358b32168465085d70c6e00d45d94195802611b406282d1032a307410e805b96ea2da402d8a4e832b0484171406b969e291c02dc19b00b5019e5898a4100b710c41dc87d10f0d01565a48b1114d6074c4318786806b10c41dc845e805b01ac21883b90c1a1d6c02a88fa802700b400989c900ce11ec00982d50a9a06540a18145023a217a009c46508f600b401a829905a208cc0cc8013131a1e1c2cc8ca1137a08e412089b71356074c10886371362273c13482e6802711ec01a805b005a0a640cc813d00aa019c06282d5070a08fc124824510be094406f806b166a2bf45b48b65149e074c0098786833304ac0cc429980b603e4210813c813f0b6c04f4035805a0a6460a878700690a66016829905f600d601a8131131a091452742fb8b8a03e4016847b08ca0b542a6810f027a0bec0ca82d1046626f411c89b70c6e31ac4e742fb85f626f411c8241136e074c4d542fb81f2043c09e82d50a9a0656064819500810a6601a8137033300041228a0c806b23641228932805b11ec033846d0466066414c816d031e06f404185b3006a00b464a878705f604ac09b88fa85f7279c09888ec853311ec42a419985320662158c52f18fa121214cc2d50466047456a816d031e020c0158035021a285a033c0c505aa0b442a985470a9a08cc1fd85a5073619a408180670242261c094842305c221b4085853703c6223a033c66917be15341cd847b0b4a030418a846d00ce04dc54f866908da0c542d2854d073611ec5ef8067026e09444e4854d0b4a04dc1cd847b08da066652c8787192a16cc0de8ad4813f0b7c362406784a2151c158810307f6107c5f482f90332027c39882fb00ea00745768b51179227745ea816d031e02fc03341998286040c14c838b0216078c0a581988717007c03a828f053606660cc898d139e26dc11189b0833306641c588fb147200b434e438b8f0e32542d981bd15b62b2c1118ac68563050c060810307f6107c5f482f907160e7c00f801d051e2afc14d82b111cd0e7e0818547021614dc2de438b87f6151c17d8abf003a1cc217dc4b5095106660cc819714bd07e61fd8beb0b1504660db88c4818b15342a982d1018a0b5408c83e91065031616882d503f20bec29780c507150e0e16e82db0dc103163a3878905c610bc36087130de606e428580c510990bee2a98403070610fc1be81f905a20b541c587130e8e0bec36086f308b2142a17dc4030aa6104417d854707ca1f74419438b83f21cd21c1c2d105aa0e0c06081f909121cd21c1c2d505a2088415fc403084d090e16c82be83f30b5416881f90a4e100c22284610abd07e62a6855305a20b5412181f90df215342a981f90d6e1c1c39682db0372214c2ed85d90f5210042ae844f115d07e620181b308ce302c1cf81f900a20f1c19d80888487153460582d105aa090a186c51f0715090e25885530a9a090c268838307520fa422c84c902a61c34186871d0b6e1432186c6fb09de0b6c18643a988060ea2121c5530962090c1c183408963149c20185530a9a12c422c855f039112c660584c90fba12c40a984ef061a0b6c37c44b19816132431884b10e1d0fb60dc83ec8b6f1d0435d81b90e1916562a3857b05650ea61d4843c8b1f12ac1ad84a687d30e0c08c846109060fa41d4455f8442109a227c45910690f96201846707ca07e4071833487cb100c47183bd8216119a1d4c4030392088431c439f8506100c0d9846718161a3c18c81f90256134444d863885330a64171410b8206042c01441bd831e06f21cdc44d07b10e0e1c189288713034c4204327817a24c218dc26b18c905ee1df839a81470084051414f82f6053a034c069124d0c561fd8982835706ac62b425f879e14f460e8cbd001d0946067839e8347077c1d440a3802a028a0cac44f0bc9038e1438848818b0fec6158251018a065450e84150fd6159c4e780e3154a068c07e8b5c81c7066c0714195826a2dfa062c45918560fec18d8453186a1d941938133062a049c08189490c72297c2138beb174a10f42958bab0772065434d8697018a2a945db875b04c6097c59781df1685094622c8c2b07f6157c213852b07120e3418d8453186a1d9419a81330f1e2fac17c8135087a0ef460b81950156) (q (ReplayFast.packedGroup 6 0x1aec3ae82c0822b09ec35d410f8306093444a800b0db621ac35540bf830208ac61f40a1832601ac023835d05f2028403280ab026e043c1a040a185f20d7402380a1022a02fc1018065014a046c01440bf86ba0e2405080bf022b0d7402382f9032601ac1a08425083a02c405b81290242083c13f8bf103c502861ae804705f2064c03580a10712045444d83410f1e02c405b820f04fe0fec213852707762d6208ac35d01420e2405fc047032601ac48982f9017e131426183fb021e040c08a81e3005222ac03a8071003a093400587d90cb104560fb898a821f02fc23387650a9e1e2c19840c78026095a05fc333065e13943c540a1808e0d7403282f906ba14bc02380a501560fc41a082ad040612fc05f406b808a075c03580650132029405480ab188614b40c984bf03f60be41f88029023602840218c75090902fe63a804280d7064c0358137047e043c1ae81d703fe1fc40bb823880db0b44163406b83ae087c13b81e50fe2011410480a903ea02bc14881770fc208fc087835d068607bc273863b06c2221c11c886900d604e405f8c0901be10e408a85990ad20eec1208b6115a22ce45b5819d018e01b41d9817884832f045138bc7007a0bdc18740438086237211fc35d03ae064c11f81fb03ae01143f88209023607d405783d510d108fe0c9821f03ae1f84528821f03ae1f8413b8a5306c214145264239918e21a210fc19303fd08760858414840b14f4291840b081200a20ffc35d03ae07ee02281f5091e21a20e9c601052626241ca8a68833f043c0c88993033e29fa0e7c04503e9030e0dd80b7018506f63f6882b095506de1d182f48333012c0fa419789ae3062037c06f059d05760ae8195881603da0c9c363123e12ec01385b1015208220a4c89b181103ae0758aeb08de11ca04cc09900c9046600b80610172081413a82cb051d03ae2388472818b0b8c43284ea8187036c1fb4035812213a4414401381860b442a985470a9a03ac08b87070a9a151c2a982d105aa030c07581170026031401a8192822f045c60540358a9a0d9c01a411786ce149c0d9811910da065201ac6f9006a176c17982ed03720b6437640358f5200d439b86ed0292090a01ac1b905e617742f085cd0c2a065c27a811707c600d423b41978dde19343a441178e32052408b419586b6226a0c9c2d105aa1ac406186bd01d615341b386af05b2166c32641178d6606e408b41198a4e0fec0c941178dee1c0c08c86e481d7004c06282d505a2154c07586c10e261d1c0dc81170c2611dc1f183e10e461ca43ee8734822f1c0436087130e8e06e42d5811701f2119c39a40eb8026031439f845d0e8d030e07582d10e02030c062873f02921c4c0098747037206542e882f0832b1c0416d871283271a3c4c3842681d714ac168854d01d614d426886fc81d71534075870d02c7134460540eb85aa004c061854d01d60524295853509a216dc08c83670ddd046616c85cf048503ae062854d1816134439c40c38a9a0b543608c0b09a21aea060c3fb0822261404fc2f91135024e1fd846702160be4208408397ca0da202bc0d10cd9014615b813e806b1cb422e872a8027004c0288035013e015c2a685530026031416a873f0d82052466385d30baa16b432481170232186a02bc2d100261c0201ac03500261bca028c0f90b4a1cd2009c66b0a06149c01a809f018a0b442a9854d04660b8c00984590906121c1ec8083036e0d7c2138405183a03ec26886e905ba0bbc2ed85dd0bb21ea42e684010f8a1bf416e88bd17ae331c14b81d50f0e166465088a5114d004e168803505c619ac2818527013e004c23682d50aa6151c2a6805707f6169433483d901820d6c436846508c6022425d8c13095e1344075828f00a2007c0e781350856123430185ff04a20f9c2b585b304b21b240ff86df158a2a240de89ae80af027c36480350dd101562a9854d078230e201ac055002611b406282d505a2154c2a680c30242058c02b85a50cd20e6c17c8463012605f45f48341091a0d0c3ee835d006a072c09a8429012a0b9c05c82a90bfa179c00f8075003a32342bc8193133e0c9c48741938bf6298c15d8a488127153402b839b08c619a417c85a5020614bc18a83fb05a2031416a80c302c604841b380550a8e0cec071802900ea0294057801d09fe0b9c2ca851f012611ec1f9884b09ba0a6c5f289168127154c2a6848d026a0aa44aa8092825b0b9c46b406b80d6129202bc54d00ad045e39f8c310d8102fe28f8676813f154c38387130cd20fec29385030cd6261c1ad82f9084e226c268870c810704bc243406b87aa07b42564069914621ea02dc35f06b1015e1b38734806b02bc09083150b4a19a409a82f900b5004e06180130aa615342418463091a00d41b3805705a2031416a81630e6a04840e583150b4a19a409a82f900ce0b9c05c887900ea007447c889080cf02bc02dc3f10561015e01a80558a9a0d9c1688700806b154c2a68013091a06dc241845905a2031416a80c305c600d4281866b026a04e42d2805500ae0bfc370405788b20b6c42985d90802157202ac1630efe1b8c16f8aa51756252416f847d0aba03940cb87870c82190c60a87a90b9a15e415e82951346096c1088b9d183a1ab4585803f80a600fa01ac54d01860b8c2a9848d036e120c22c8163006a1bd417f8762806b) (ReplayFast.packedGroup 6 0x17c4231812d05ee158a231c53f111604d41bb42f789ae205c17b82f0880b07b4178432f880a0edc19744618956150c291445f8a3a147c07b436d8036035429f842306da1a0206ac53f0082019405580d518960d4222dc52510ad0f9e113822910fa0f9c175444f850a0ad422d42db8f420b6c3c6444991921c0a0f6c1ed03d600a2078c1db01e110e621c844596be24b410a8b188883032c41c41118a920442132c25504ae099c33d40538a9a152413e8d01108e0952026c053009a0bba03bc07100ee0eaa03cc26500f2273204cc3fb06320cac04c442385c6003a20dc41b0846077221dc41f083207721b8c01706e109ae135806c887305dc01644378a9214cc256421b84361a9a182c1bb0c9d00be01783ee837b06f409f8436833b09540ce825680c3018453d8061060a27ca21bc057095510ae451802903da0b7a214c4e7092607ac255441583ba0ffa209c3370215103618f858a85ff113404940e381c60302154c32505fd010e25284a700a6010a09dc45709ca1bfa096c4570b5102c631280b1015e02b403b807306ce15042a5854d0276194c09640e387f6038c04942438a52090c15443ff82960e4203ac07500e2094a09fc13f02810cce114899080cf0cdc033428d87fe0a32023c0470665102e0808184880b209461f43f58a6e0fce013880c87d307f43a4404980920bba1e1c42f183d09de0128276806300c408742a58a7a3074007853f04d6230a0c7c48f054903ae22c80ea8013063c004433189e61822104c2d50661080610082088317041c0c5404980920f0a10ec3fb04390c3628e851706190f96086814487b30fec297812106e90f5e0908148820b201408243cb87be1c5438d43c789ce095a131c263010d04fe31680d1027d08060f28201037d0f0e1c88095015208c21dcc8b9160500460dd843b002108161ea8204876b01d403880a5015e16fa010c01f00421262148c29103750746064853b027900d622b8034829f053c0e8848c87671eec3d683730f650ea616382e9074f0b1c0d68c1a873f23940e6439d884a050a1cac0b7104d0e4e27787c2872326a4127438f8ece0b6c16e87588437196c10d868286d31ef41b4438b913612f21a8c5450a7a150c007898b06a10e2617c8c16870b10c44ab417782ee1a7a1b8c02506650da63d683e10f690d7e427800f18e2313441c435996421b3457e4351875e0dfa1a5c0d907e90cc629e844b0d9d09861ea8260865f0564014432980ea01c42ba431b8192159c44c430f80ea01c412a4307876a19a20f9c04102ce095a084c10905a222d40f9810a85170b440f9c28b0452306c3f181f285ff13943bc878485fb08a416042fb891e12a217bc4a10ec10bc608a819d03ed0bbe12a882304ad0bae3b088ab0021022e04580b88293123c0a442df852e0f5a117c585045d060624b8180838b11940e2403189ae00c214bc491052d01ee2a3854304ae01ec12a42d98a7e2042167c53d08810b2e43788fe858321bc43a42bd8a460bf420688ea85770c7c33442b18a92153412742ad828a039c0a1428d88261124085415d851a0572152c11d02910a6e27781528533125426341058632041214bc31713690a560838140841307941044277880e09da0cac10103290a4e1ff828080d3139c0344209841209a41274291815202dc1fa428182161faa13fc6fb05b61c2a13bc52f11c109861f8865084bb14bc1fd824084b7007426484ad094e0cac1ea42518a3e0ca425340578282015c09f414989220522124c33501f60e9a122c0ab0ae508be244822f0981090e43b8674831701340c542418a461514209423f80ba161a11cc62d02790666127819904a508be188810a832b05640ca421f87c21eaa107c09108ae061a103c45d05fd080e0548bfc83ff07fc1018391071e270a101cb83072a27120ffc9c717120e4c5c241f785aa07da0dfc1bf049d07ee0d6887283ef13a4048825483472f0c5de8431155d067606b822e8303080c3f3417989ca12da0bbc6a502e21d520b5c4ed0a11046e2768152822b0b5404884e904ad043e26b831f0a6a15242a584f081430e743028508813314fc2cf881080df03b4206853680d7124c0eb84a680c301840b7816d13f90186000816b134d002e2c4819300d60284441800b180e1edc5ab400b898601ac0508193110604dc09c80410132006400b8c7900161484030838904de081c0598403083201bc61f8181056e140c08a8689021e1aec0bc82c10d421e7a030c2b500d602840c9806082332bbc23a8bcc817f0f1c183406191061d32005c19300c2002c675826f053615ea030c4c50a9a151c030400b898a064c00585430a9201862bd853505360ada005c09900320054098800b078e30746b786390af611a421c81188017010403582550132006463c8061002e04c409c8137098a02840c9800f0af60a6c1c482070166109c00582610316112c05f400b88b20a6c10380b304aa105408d82cb02c210dc23083ad078605dc36b800b02f21b94359871b0a161c0a0bcc35106962d8a0bbc8b10dad046e14d828e8133019405280ab0236008c203809918f20fc4450857a8237028409b806501aa064c06980a701520294020813900d600a40f0811b02ee14f42bd4177898630742bd81f7001d046e0ef824d0406131444184030832060c05f80f502360ba40d1411b85d6)))) (q (q (ReplayFast.packedGroup 6 0x1d1c396870b00c61bb43e680690e3600c43a040698c8a15bc19880690e81018e3a080310e36018c322856f066201a6425872680c71c2c02d865d0df60b44142815309ee0e0430f405b8536054c3a3827d00b61d0c266816b0c52185c25986ed056a1fe202dc7410e8e016c26780010e35016e3a0874709a209f4449400189ae000202cc50706f618a202bc7bb07661382025c4910955010e1538674807b07f4433403989da0282015cb77126e085c580400d80260f1a004c0eb023211ca000cc191816152c2a085490a4e0d0c19c83370676000400482bf03920b3c20180ef087a221c47e812f025604c400684ad01220c4a006c0ef03da077413e81ef0056012c1c3838d0d3e05dc3aa86a5010a015c2c085ff085a24ca004c001181615342a48527021e003400482d7007a109c25e8c09080e129c252803906460e3c65c82b2807b00340048c0b0a920cec19b85410a4e10740d5888711fa00f428f80f1094d00f6605852705ae150460c8523023a124c170854d0a96150409783d50626091c21b812b11de07b4025827d087100366058001066e15342938c190a0600341428653007a10740918125053e167c164831302c2016c21b403d9816153432982850a821524604803d0032010a006cc0b0a92000419b854d1832140c02c8437094a147c60488b5001a047402dc1ed045501666058001066e15342938323007a107408f811d0b3e0c4c1658045815e0ba201ecc0b0a9a15242938503084e12f46048407094e00e43118cf1045620c2004c00106760cdc605854d0a8215242938009110e01141ae832300b2109c6048407094e00e43f8803c80b30cdc20e82e1023a00a40ee8090808b152460c8437094a1fc460482e1023a04c40f6803d84fa111201cc32900d1002644382e280030cec19b83391832302c2a685410a4e043c2818421083202f421d82b511fa000423587ef035e34040048137009e21c4016c38f088900260d4813d06ba0114080886880031064293833b1816150460c82b511fa02f421d8421066e0ce4281810f0a960d0c217846911c6002409b813900c60d741b0885111de21a422f815d017208cc27e815905c609640bc80c9071e13ec0008b9b174214145cf400180f21ad40168001139a272c01e8378805b00e402c81710059016656c8ae10a0a2b7a016ca0513c6286c4fc8a1f00b2064404340099816152c20c88e308d2149c19d854118320ad447e80bd0876108419b83390a9a1524087850300120dac18e849d0626148c079838708850026471842f06862fa402d851f022a07bc102823301be0654155813d0ff60314275830906060e341f5817b005a211c096813b02aa0dbc48c890f001225420aac8cd13722744111899e8277055c4d9412d827604b40aa415786de2444480800912450556490836f135d04ee10a812d1286235448a8009120904b626686dc805b1d5422286a506de00b40b68902822b013c025813d05560d2c11a84fd0759040605681af08be00a2074c32907e102f620c842106760ce4605854d0a9615042a48527021e140c256809105420d7419180bd0a06306429382b511fa03a423488850ff604f407e867c81d311ac680867c817b0cdc19c83a108d602b40d781a9081600a2048c4930b1d023e054826d134901de161827080bf10bc6b54057864e02f41ee40378ada0fd201ac4291146135c43f4025898e0f3c6a0400d823e204a003c517100e00442738007132a129418e800d194601042c3400d8a8e003403286910152199c129400d8a7a307411f40078a8a139c0068007046e128411e8025075d001e29f800d0ffa00442a3853d0a36145c2878519071a139c1198461063a0c5c0f981650b96183c02c803504ae170402e8037073209cc003866f0ce6066c13140358476161a006c517100e151c29e801109ce00d412a85b50b4600340b3805c806b151429e84a1006a30740d240358022139c01a853d0a8a128460e83a4806b328c012c5f10b0d004616a8091004a167410780e90022057c3468209027622b43f980b3016a0d441188304802300942ce82d5041e03a40398091002207dc0f68317076e30744214011806a1504012859d05aa083c0748073012200440f68317076e210c33c82c5103e18ca008c0250b3a0b5410780e900e60454008887d07aa017c18b80290452015a008c11504ce0b54012820f006a15040ad801113a900d62a080250b3a0b5410780e900e6144c28a8511100e00d416f805f0a620c7439884da80af340461f4035806a00942ce82d5041e03a4039809103da0c5c1db884300ae207c61f4057804a167416a820f01d201cc0f682970a6202441db803502aa0f9c2b140358a22201c28a80250b3a0b5410780e900e602440fb864f03d607b468082eb076e06ec1358c3e804b024422b82d509ce0704012808f0ec20d9403b8317006a062417881eb03da055c0ac832f104202dc5fc864e806b139c0128761062e115c03b8101080900960e38057004a0bdc01281c700ae228c01a842a80af115c23c4035804a024422b82d509ce04040c480ef02ae05641778035063a015c0e3845708f2024416a84e7026a062417881ed025a05640ab8035063a205c06180b71176193a17bc2f1025b024422b82d5094207b441f8034804b071c048845705aa009414b831709220edc421805f077e) (q (ReplayFast.packedGroup 6 0x55e1a9804c82ab0d5c026414f885e11aa0a5c42f06fd04ee2178bf2827310bc61f40c1887e0302099c443018104b60ad80c0824f1024060412588960302091c4470181046620180c0822f14f4060404380860ff208ac37d08d5010e13a8042821f0f84394410b8092200a084c3b11135041609a812f013d02161cf8084820320f406040a589e6029207ec53f050a148a028c0410cfe0142077c02301dd01de055853f00ed03de21e80c081eb15c406040ef85122272074c6a90181038e48384311299005600c801500360cac10e40c18ab2030206fc31906560fc2066c4cb009903261ef804c81831c24060873f0ac21894375873902c61f9439d40c1818201a438440c18dd61ae439f805b0e1206e417985df0e721cac2b78031009a19c442e40bd868a0132052c4ef0f8d024e308882f02e50136049865f009a1c8c03c8366809b1c7402687af0e46024c2688886809b12bc1e2804d014902be1f78091117d029625784fb0f72029202bc53f00ae08aa052c27d112d013638184f30d7e112416882850099024e0a986e50e4a1c0a048c71500b5021615683e481031b24374407b80b61b04389870102360fb2026c04d02a501be468810b0926129403784a680ef30f41a840758fe2038a02ec4d91831015e169884480a3005c0e7404d899a1542024c7290d82020436c40378a1e145c12f84c7077619ca004c74d0cd20c6442585a50012001c1fd8307009201340c18133024e109c01b84bd0a560e541e7810907761d443c4805712962ec41a98bb6809b0124003874d109619a40048307109e00f418a85a503f2039c18c884b09ce30ac003801307f62fa4212882d082a0ca406f40498e9a004c003884b0cd20024183884f007a0c6427383150b4a30ac1fd889b083e123c20a80ed065200a201ec53f084500de1c48426804306a411c401799f2095a004c05d0fba001c00983fb1856137c00481b308fe13042a78103007a01d419b821d08520a2c00b80210091005e00b8577006e0324220839c807b0fec26f87dd1856033400481b30a9e001c009803b009a0cec19b847f0982307c081854b00ba00f429380010d1e00dc05e8329008a012201ec2b70ea207fc01e8774809b1f7400486690521005e15b8527000200da004c00906220fec26f8013002e0bf418f802107f60cec61587dd002e01ec18f84df00ba004c0a583910a92153c08b874c8043149c3a6401780f60024188831f000e004c1fd80170b4a0a04081886f051e0cec03b8020802f01ec1888017076a0ef200bc07b00120c4418f83fb09be30ac3ee80070026153c2a5840f061e0e44026811d0676024400b80850a4e091402840918a9e0bbc11880a9036d021608e8013061e0fec26f8c2b0fba0e44003887110ca089c0e8859304ae2fe4028407b80ba0c7c1fd84df0f9e149c18f874c80ef149c3514045805221944cc4009863e0fec26f87dd07f20cec1ad835d008a07140d381b50362050c09e84270a4e1f240044045808a0d7419c831f0fba0fec26f8833062201740038013091601dc011843b0aae0312004c1350012016a03bc3fb09be30ac3ee8293045e0a34085802908d6047425e813d01ee110407e8077131d0116003807b008a001c3ee8c2b067201ec042833b0f360c441fd84df00262194048828d021600a42a7811d01ee01dc1c8409186761f741fd84df00260d6c188886518560d74419805d004608a41c882cd0a92155c6058909077605fa042cc4b0b2e0bd431f824c80f70ce419d879b06ba0d6c1fd8007036a06c42138527077600aa02ec7dd000e004c1fd85430a1e145c28d853d0a8a09040d9884f001e3134615807b012a017412b407b8a7a213c042805d86ba0172003c093000e1d32010c01f00e2008403d8522809b004c233847f0a9e0c841878028809302440244007809a001c32883d7014a0134003865109260fec2978481063e162c45b812b06ea02b420940a5809a001c328849307f603ba003c5450506145c40280070a7a150429f84e7009a004c1fd825d0822213c00780a5015e0a7c14e833f08660a943f781b500ea31c40a781c3020a08940f58860815f0ddc63a8064814b15140604093809a14bc1fd80a502420d9c04782b5055e15040f18092812300641ff404d809a02440d980a58a960d9a048c0a50a3e013404884e7094a201400984db067a03a2052c091009a19a4143848101ea104a048cc2b009a0a2414382850a3614bc00983fb0f2a11fc20880370a9e0122026c2870026013417f80a5015e1722026c04d050e0a2404880f5815a16141ec404d850a0a1c00d801500260fec4c0854f009a0872078c5c3042503be416889c81d70ccc115402b82fe1fdc01540e384de1fdc12740df90ca0a3a05ec12b0066109a05cc40301e9027e1fd847f013e109a058c3e3043d005e01180170c7a0b6202bc2db00ad02863cc893e81230be40144039899a00e2001c549033a000a047c2b50161021e288830c810b14f41af407d8a7a0db446040798a961504071406388ce152c605405b8e821d1c00080630e86054c3a384d10a4a123c277805b0e4e198438d83cb07de133c5b88bd11a02206404784fe80b7016c0318743099e1c6c269874080b71c2c02d86ed00d31c940a9405b82a613bc02d870b0a1201f431382d704fe18741688285058e08642714063899a) (ReplayFast.packedGroup 6 0x2e6c08383db0f2d0126004805b09ae013c0f883f303ea15b402440618012000c09a8059056a012c5d5886b08b20204383405d928e055410a805b16b61dbc596405b928e00245868211042e2d6c5968baf09aa1fda02cc05b00a300242ad800080970e0c40a403f8e0e0b74374401d98320022001c0091832002400184d707a613ec0528b948037080403a40038012000c292845b0a7215242a6801b00820074132827d16a5007602881f08037001c0048003180e2e3c49f84bb10ce057c5c2803f0141000e0048b8f113e001c19a801b127e057c0aa8b8517262f9c01f80b5079a149c347854b01ee059c0018407023a03cc00e400380121a3c2a6854b0a9219ac17c893d027205d41d588eb000608aa00dc05900360024347854901560d045f3804b00b901660048007183218ec1e880588037001c032801b0d2e01661c98b9480932194114806c8003002400080490eee016416b844f0ebd016638382ed0bb210042b287c080931c1c39287c08003000401cc70700d21ba2000c00900020ad41b381210a92116c13b8087037900ce33580088057216c1f74029805200ac019803702b600c6018890a806f2eec2188aac806705840ae80e2805700ac0b0815d129d00ae4ad815b177d00a60b581a3009a00e2010c0b909d5007604e84b911bd00560da814e801f06640eb82b080131cd4003c00f0e9a005400780090b4a105c1f783690056119c23f854f02460cac18c8007094e00cc0a9813b031e2f141ea83730d25001e00e800908fe0c64195846702461514615802b001e00542d2841706d20fbc003802103d600dc08f811d127a00a4455803995762f342188bc4806f0adc09f4021803a002423f8c2b0056003c00a85a5082e0da41f786470092276a00ec01d0012119c2a2854f0056005400780cd0ea2094417d401d803a002423f831908ce048c2d28015001e0fec0f680cd023a1d44295833f084e053c053802080670024233854f00560054253818f04b500ae0048467001e002422a8417000e11fc360831b001e00242d28015082e0fbc1b4802b08aa11fc24d8033006e00e43a8852b0132088409f4039801e00543d84037801e001c15b40338012001c00785a5002a105c1b483ef056e271c54e816f142900ae22a855300e601c432b80f100c100a620d8c11029d0026004804f0066005400783fb1096040c0d9830b063200a40f581ed115601cc00e869302a604cc064817280530fec0078015006600240278c2b109606cc25184a1000e20ec12880290cda035405480ab105a14043a883bb019a01244ef4029801200cc0d984a109460fec00780151856212c18c825119ce20ec01b882d0ea2033402488db13ba055c07d89da8013005400782a90012003c0148007097a116437986c90e25002600a80390cd20c6401580fb001e00540b8800f007219a461580090c8e042a01cc00f002a00ac1dd84fb015d00ae003816505f500a6019802907f600ac212859e805706cc18c800f0cca0ef2014c007002a003c1fd8039064a00a40948059105a136c1dd84fb00550166172807c805300e4195800705c2039c18c8029001e04a409581e10f120b8c1dc4039836600ce01984550256039c2298123089a0054007811f127a0f0c21081768067003c00a8149081e153c25284ab08a6048c226854507f6136c295833d084e03b429b83c3067e00cc0568038802b005415d800f0e99005619d800f0ea21f7400380c10de6133408d8058801f00542d2800f08ce048c1fd879d000e1c343a086ef0b6e081a01cc14f02460452018c9530862256a00ac00f000e00542b0839b08b21c3436486ee802b0fec07c8007001e30a438687410d761bbc049850b028e116422e80f4801f149c007816309a2123c2a485410a9a018c03784a7065215f2007c3fb1852212c0188527001e06cc23389810632040c46f812b0d1e30642a485410a9a128400a800f000e06cc18c83fb08ce149c01888df02561a3c60c854111fa1284094827d0bd1003e1fd8c29109600c429380070a9e152c2a28553089a048c3478c0b07de0414007832b06321284207809f023a047c098893d002a026c03c803902a501e613d86d302ae018201cc27d0d5e0fbc01c888d01621b5200ac30f082a00a2007c54b0062149c34781050246212c22683ef0a8a0fec614800708fe04ac213845900660f3408483350572053c05380950122016c0a9800f06e6074c0d0814d1561003e35a87050a161b9a003c079000e003c26883670a9605f2007c887000f01e400a80070206003a003c52f07f6023c03c8121029203f461580070b4a11fc12e80df0cae086c1098582801f14bc1fd808f00f204840a480fd130a212c03d8545022e0a940a58411001e161c61e862c80f701e40478121029214bc1fd8523050e01ec33282fe80f7023c03c812102920fec29780fd18561994130833d00f61d42047c07907f6103424082830a8a048c4c28103079a0cdc0a780ad04c101e603c854b06ce1d3203cc74d0366023c1b3888706b601e2060c10f00b5022e038808a808b04040608127008905de1f7836902cf059c5c44173872e17cc404417181921ca20a5c3c9029505ae4ae8385121d059e5c8843115390596419803c81ef046407b404d869201320b0c3550099057e1a6804c82bb0d1c026415b869e01320acc3e30099))) (q (ReplayFast.packedGroup 6 0xa8c62282e70232006c60d80091279000e000806f0a820074059811f000a12ec0c9800300e900160598001003a12ec1064003834e06c40a14001800200741b1800100e6007c006806f0a9a152400183290bd2219c1f980451112048405d83f080070004039800d00ed0006006806f0a9615240198005002a00440018001002e01da000c011000601bc2a4803300320f041fb8817019e000406381f5009e051200cc0330022000c037854b0a92005e03c8012802b0014019806f0a9200742a580830006010400b4005803a001400e8007001a00542f4400d803a01bc019800710320084061800300320044006801500f20dc42f1832d04fa01bc2a6854b00460bc40c582ea804700cc00386211056051200cc8190031008600380730e5d004e5f48012803f0124036401981a619fc020805280270f0419a802a8023004405e8157127500465c3804d128100360068941009a2f9c5c3400d817a055c5f3893a8017009c017889b00160e2c0068183025e00ca006c027005e226c00c801f001621941c58029068202dc05a82e9071e1cb4400812f02b2000a005c029004e00bc1a080b7113602d4174805b066a00f4005801900ca124c0118523083a003400880eb021a073409e4011816a017402a848308a20082006c027005e124c0148335007a016c2918119068202d405b889b041a2064005801900ca008c09c802d0022003411681e90942127c009802500a20242012c0370062057c5b64013866a192c124400d804e008c00f842903da00d4274800d00260e8c2aa4011805a00a40178027068202dc1068819066a002c00c80650046007c02e8061004a07b401a800d0022217c042402580c2000c2a585490926006411681e909420e9404b8024805b00a4013802f068202dc05a82e9041a2064005801900ca00b2017c0290016006403284930046007c02c804b00f6228c2a4854d04fa01ac25381e70532076c01782c7005900be2a682e3074e1b0a014c07d0032009c005806500960d0440c806916aa000c0ab892a8017002c003802701560d04025872e804b017400bc1110121002e05580270682000400c8023015602a4013801f00b2002c00b40018156009c1a080010096001c3974001803e008c00c8059015602a403185410002078c00bc4ff0531000605580a9000213fc0c0400180b2007c0118019092a00040ef80248003001c2908017003e008c00c8495000200a40f4841d0fda04f2014c0ab014e0164031805d0232053c003854d0a92005c01d854b0152009c00c806b188e178c0df805f005e00a201dc0a70171005e0008059003e008c00c8495007e018c02e854d0a92029c08c81390076036c0678017045500ee053802302720164031805d0a9a152402c80ab014e02a4011801f003213fc11582990302022c01d80dc807f1484031854d0a9615040c28187019e023415e8419017e00a408c4001815606340e5803f0126009c05580cb01ae036406883410976012c00385e300fe02a4040800103b6076403883a90122015a000c0270156035c06c80d1068212ec02580070bc60002040c0ab004e0d0401f804b000e024c04780d701b2034425d85e309d20202049c0270156035c06c80d1068212ec02580070bc6004c040408f807e02ac01383410196035c06c80d10976012c00385e3002e02060f8800186b2000405e8157125d01fe2a4854d00c2005c03bc1f10bd100fe01380ab000e305c1a080cb01b201dc06880a70046007c00c803f053206042a4854d04de01ac0f189090ffe0b042f18119027201fc014405785c6015c1c78b9a80af0b8c1c78bab02be251a01bc037177d002602b800880fb221c004407b82c6002201ac035001101e622d800880eb090c0044073832e0022038c367001101be347800880db301c0044069856a0022031c53500110186299800880bb1584004405b8a4e002202cc5250011012e268800880931354004404789ae0022022c3e90ddd00fe60580088003001c000401589421f52002c00905f20544055808909a2001c02340018012000c15a803f00b200140228a1b002a2974070800102d203fc2c88c8d0fae23dc23b858d0ab90056001812f000200140228059002a00fc2108bac802b116422e80e900962002002c0590006001414f81b1049604bc2108b6f159a11c45b6400580120164001800500020ad40a382d705c604b422e88e90c82181c21a4005800200240b4804500b211b400182b505c60e5415c800508ba005402e400580120ad417182d3024a07ec0c284eb000a1ba2022c00900b211b40018049056a0b8c02d80610002041c16980a3024a018c022822a80c70e540da811506020312030c00900b6012400182b505c60ae41ca8cb7026a04ac02c846d08ba018400a800914de2ba455c814d02da27642938c0901da217a030c00900b211740248003056a0e543ff816900c6018431f40638012012400182b505c60b4c0b4805908ba016c15c8395196e04d4095846d1836148428a899700c20ba40a7825904f229bc0cf8ab916622d345e780e503aa13bc08940618012016c0248003056a0b8c15c812b036a0176537814d1571016e004804900060ad41ca82e300b211b40d6824b000204b422e814f16dd01260048003056a00fc0048061000604dc15a805908da2eac4a3805d175e14cc024815f0002) (q (ReplayFast.packedGroup 2 0x8425d84d90416004c00540038242007400084bb01de07940c9800300de15342a08549000a01d405b826901120024007804700310026000801d0326002467381408013000400e8193097603bc03785490a8215340018087000a01d400480b7011212ac26c829500cd00260198203028500160f282750086) (ReplayFast.packedGroup 0 0x3803900d20004001806f0a96152400e8033000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21599 : (runProg 6 (evenMask 217) (s21599,get4 s21599 0) p21599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h58 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s21599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6080,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z7089,Z954,Z954⟩,(R u121 Z2119 121),Z3729⟩,⟨⟨Z267,Z6484,Z267,Z267⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z7309 u24 24),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2500,(R Z4408 u117 117)⟩,⟨⟨(R u76 Z467 76),Z6766,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z7521 u24 24),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z5338 u26 26) u60 60) u90 90)⟩,⟨⟨Z699,Z6901,Z699,Z699⟩,⟨Z1899,(R Z7739 u28 28),Z1899,Z1899⟩,Z3375,(R Z5513 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6196 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,Z7158,Z1047,Z1047⟩,(R u107 (R u99 Z2233 99) 107),Z3806⟩,⟨⟨(R u7 Z316 7),(R Z6560 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,(R Z7360 u28 28),Z1375,Z1375⟩,Z2602,(R (R Z4680 u50 50) u117 117)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6809,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1753,(R (R Z7584 u24 24) u108 108),Z1753,Z1753⟩,(R u121 Z2963 121),(R (R (R Z5359 u26 26) u90 90) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6934,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1966,Z7775,Z1966,Z1966⟩,Z3430,(R (R Z5596 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6280 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z7211 u108 108),Z1113,Z1113⟩,Z2345,Z3882⟩,⟨⟨(R u7 Z338 7),Z6688,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,Z7405,Z1485,Z1485⟩,(R u99 Z2656 99),(R (R (R Z4950 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z6844 u28 28) u108 108),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7654,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u126 Z3195 126),(R (R (R Z5397 u26 26) u50 50) u90 90)⟩,⟨⟨(R u76 Z785 76),(R Z6992 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7811,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3519,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6400,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),Z7262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2428 107),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u1 Z389 1),Z6733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u96 96),Z7460,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨Z647,Z6884,Z647,Z647⟩,⟨(R u99 Z1851 99),(R Z7704 u24 24),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u126 Z3302 126),(R Z5427 u117 117)⟩,⟨⟨(R u65 Z851 65),Z7037,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 Z2044 56),Z3618,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6100,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z7114 u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3738⟩,⟨⟨Z272,(R u58 (R Z6509 u24 24) 58),Z272,Z272⟩,⟨(R u121 Z1277 121),Z7323,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2504,Z4472⟩,⟨⟨(R u76 Z479 76),Z6773,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1704 65),(R (R Z7527 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R (R Z5344 u26 26) u90 90) u96 96)⟩,⟨⟨Z703,Z6911,Z703,Z703⟩,⟨(R Z1921 u117 117),(R Z7754 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3384,(R (R Z5519 u60 60) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z6224,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R Z7169 u108 108),Z1054,Z1054⟩,(R (R (R Z2264 u12 12) u42 42) u43 43),Z3828⟩,⟨⟨(R u71 Z321 71),Z6580,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,Z7369,Z1388,Z1388⟩,(R Z2610 u122 122),Z4929⟩,⟨⟨(R u76 Z574 76),Z6823,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1757,(R Z7591 u28 28),Z1757,Z1757⟩,(R u121 Z3048 121),(R (R (R Z5371 u26 26) u60 60) u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z6942 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1973,Z7786,Z1973,Z1973⟩,Z3446,(R (R Z5634 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z7236,Z1119,Z1119⟩,(R u126 Z2382 126),Z3886⟩,⟨⟨(R u71 Z361 71),Z6712,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1496,Z7428,Z1496,Z1496⟩,Z2666,(R Z4966 u96 96)⟩,⟨⟨Z609,(R Z6852 u108 108),Z609,Z609⟩,⟨Z1831,(R Z7674 u108 108),Z1831,Z1831⟩,(R u126 Z3201 126),(R (R (R Z5403 u26 26) u50 50) u90 90)⟩,⟨⟨Z799,(R (R Z6997 u28 28) u108 108),Z799,Z799⟩,⟨(R u71 Z2018 71),(R Z7838 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3572,(R (R Z5855 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6412 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z7278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2440 107),Z4316⟩,⟨⟨(R u65 Z418 65),Z6742,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7480,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u126 Z2818 126),(R (R (R Z5317 u26 26) u42 42) u90 90)⟩,⟨⟨Z652,Z6888,Z652,Z652⟩,⟨Z1863,(R (R Z7719 u24 24) u108 108),Z1863,Z1863⟩,Z3323,(R Z5435 u96 96)⟩,⟨⟨Z859,Z7052,Z859,Z859⟩,Z2067,Z3635,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6136,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R Z7128 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2183 u108 108) u122 122),Z3757⟩,⟨⟨Z293,(R Z6524 u24 24),Z293,Z293⟩,⟨Z1341,(R Z7339 u108 108),Z1341,Z1341⟩,(R u121 Z2541 121),(R Z4532 u50 50)⟩,⟨⟨(R Z514 u12 12),Z6780,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1740,(R Z7553 u108 108),Z1740,Z1740⟩,(R u121 Z2955 121),(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117)⟩,⟨⟨(R u7 Z710 7),Z6919,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R Z7760 u28 28),Z1928,Z1928⟩,Z3412,(R (R Z5545 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6244,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z7182,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2310,Z3832⟩,⟨⟨(R u71 Z326 71),Z6596,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,Z7383,Z1392,Z1392⟩,(R (R (R Z2634 u35 35) u49 49) u59 59),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z6833 u24 24),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1761,Z7624,Z1761,Z1761⟩,Z3102,(R (R (R Z5377 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6967 u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z7790,Z1977,Z1977⟩,Z3470,(R Z5683 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z7246 u24 24),Z1125,Z1125⟩,(R u126 Z2390 126),Z4096⟩,⟨⟨(R u71 Z365 71),Z6716,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1535 126),(R Z7443 u24 24),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2694,Z5029⟩,⟨⟨Z623,Z6861,Z623,Z623⟩,⟨Z1835,(R Z7683 u108 108),Z1835,Z1835⟩,(R u126 Z3208 126),(R (R (R Z5410 u26 26) u60 60) u90 90)⟩,⟨⟨(R u1 Z814 1),Z7007,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),Z7848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3591,(R u58 (R Z5910 u24 24) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6432,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7287 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2461,(R Z4348 u50 50)⟩,⟨⟨(R u65 Z427 65),Z6748,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z7490 u24 24),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R u56 Z2828 56),(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨⟨Z663,Z6892,Z663,Z663⟩,⟨Z1874,(R Z7725 u24 24),Z1874,Z1874⟩,Z3341,(R (R Z5441 u60 60) u96 96)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7062,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2078,Z3666,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6176,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z7139,Z1023,Z1023⟩,(R u107 (R u99 Z2226 99) 107),Z3784⟩,⟨⟨Z297,(R Z6532 u24 24),Z297,Z297⟩,⟨Z1368,(R Z7353 u28 28),Z1368,Z1368⟩,(R Z2556 u117 117),(R Z4628 u50 50)⟩,⟨⟨(R Z519 u43 43),Z6791,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1746,(R Z7579 u24 24),Z1746,Z1746⟩,(R u121 Z2959 121),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),Z6926,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,Z7770,Z1951,Z1951⟩,Z3424,(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R Z7198 u108 108),Z1104,Z1104⟩,Z2336,Z3868⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z6664,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1447,Z7389,Z1447,Z1447⟩,(R u99 Z2647 99),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u76 Z589 76),(R Z6839 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z7642 u24 24),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R (R Z3120 u108 108) u122 122),(R (R (R Z5391 u26 26) u50 50) u90 90)⟩,⟨⟨Z774,Z6980,Z774,Z774⟩,⟨(R u7 Z1992 7),Z7795,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3501,(R Z5698 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6348,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z7253 u28 28) u108 108),Z1129,Z1129⟩,Z2401,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z369 71),(R Z6727 u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1554,Z7456,Z1554,Z1554⟩,(R (R Z2715 u84 84) u120 120),(R (R (R Z5206 u26 26) u60 60) u90 90)⟩,⟨⟨Z632,Z6873,Z632,Z632⟩,⟨(R u99 Z1845 99),(R (R Z7696 u24 24) u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5421 u42 42)⟩,⟨⟨(R u65 Z843 65),Z7028,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2035,Z3614,Z5964⟩⟩,⟨⟨⟨Z247,(R Z6456 u28 28),Z247,Z247⟩,⟨(R u71 Z1175 71),Z7301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2484,Z4380⟩,⟨⟨Z440,Z6759,Z440,Z440⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7516 u24 24),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u63 Z2839 63),(R (R (R Z5330 u26 26) u42 42) u90 90)⟩,⟨⟨Z685,(R Z6897 u108 108),Z685,Z685⟩,⟨Z1893,(R Z7733 u28 28),Z1893,Z1893⟩,Z3355,(R Z5484 u117 117)⟩,⟨⟨(R u20 Z922 20),Z7073,(R u20 Z922 20),(R u20 Z922 20)⟩,(R Z2082 u120 120),Z3691,Z6044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 Z6081 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z7096 u24 24),Z958,Z958⟩,(R u121 (R u107 Z2121 107) 121),Z3730⟩,⟨⟨Z268,Z6492,Z268,Z268⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z7314,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R Z2501 u108 108),(R Z4416 u60 60)⟩,⟨⟨(R u76 Z470 76),(R Z6768 u24 24),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7522 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z5340 u26 26) u90 90) u96 96)⟩,⟨⟨Z700,Z6904,Z700,Z700⟩,⟨Z1902,(R Z7742 u28 28),Z1902,Z1902⟩,Z3376,(R (R Z5515 u50 50) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z7159 u108 108),Z1049,Z1049⟩,(R u107 Z2234 107),Z3823⟩,⟨⟨(R u7 Z317 7),(R Z6568 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,Z7364,Z1378,Z1378⟩,Z2605,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u107 Z535 107),Z6810,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1754,(R Z7586 u24 24),Z1754,Z1754⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z5361 u26 26) u60 60) u90 90)⟩,⟨⟨(R u71 Z733 71),Z6937,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1968,Z7782,Z1968,Z1968⟩,Z3441,(R (R (R Z5611 u42 42) u50 50) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6284,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z7216 u24 24),Z1114,Z1114⟩,Z2346,Z3883⟩,⟨⟨(R u7 Z339 7),(R Z6692 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R Z7412 u24 24),Z1487,Z1487⟩,(R u99 Z2658 99),Z4952⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z6848,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1818,(R Z7656 u108 108),Z1818,Z1818⟩,(R u126 Z3197 126),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z788,(R Z6993 u28 28),Z788,Z788⟩,⟨(R u71 Z2012 71),Z7815,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3521,(R (R Z5779 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6404,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1148 7),Z7263,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2432 107),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),Z6736,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7474,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z5314 u26 26) u90 90) u96 96)⟩,⟨⟨Z649,Z6885,Z649,Z649⟩,⟨(R u99 Z1854 99),(R Z7707 u24 24),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z5429 u60 60)⟩,⟨⟨(R u65 Z853 65),Z7044,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u56 Z2047 56),Z3619,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6108,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z7123 u24 24),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3750⟩,⟨⟨Z287,(R Z6512 u24 24),Z287,Z287⟩,⟨(R u121 Z1279 121),(R Z7328 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2505 u108 108),Z4487⟩,⟨⟨(R u76 Z481 76),Z6774,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1712,Z7533,Z1712,Z1712⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R (R Z5345 u26 26) u90 90) u96 96)⟩,⟨⟨Z704,Z6912,Z704,Z704⟩,⟨(R Z1923 u117 117),(R Z7757 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3385,Z5524⟩⟩,⟨⟨⟨Z35,Z6232,Z35,Z35⟩,⟨(R Z1072 u117 117),Z7173,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R (R (R Z2265 u12 12) u42 42) u43 43) u60 60),Z3829⟩,⟨⟨(R u71 Z322 71),Z6584,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,Z7371,Z1389,Z1389⟩,(R Z2611 u122 122),Z4930⟩,⟨⟨(R u76 Z575 76),(R (R Z6829 u24 24) u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1758,(R (R Z7593 u28 28) u108 108),Z1758,Z1758⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z5374 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6955 u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1974,(R Z7787 u108 108),Z1974,Z1974⟩,Z3452,Z5658⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6308 u24 24),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z7242 u24 24),Z1121,Z1121⟩,(R u126 Z2384 126),(R Z3958 u117 117)⟩,⟨⟨(R u71 Z362 71),Z6713,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1497,(R Z7430 u108 108),Z1497,Z1497⟩,(R u56 Z2672 56),Z4968⟩,⟨⟨Z615,Z6855,Z615,Z615⟩,⟨Z1832,Z7676,Z1832,Z1832⟩,(R u126 Z3202 126),(R (R (R (R Z5404 u26 26) u50 50) u90 90) u117 117)⟩,⟨⟨(R u76 Z802 76),Z7003,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u71 Z2019 71),(R Z7844 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3574,(R (R Z5864 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6416,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7279 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2451 u127 127),(R Z4320 u96 96)⟩,⟨⟨(R u65 Z421 65),Z6743,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1605 u127 127),Z7481,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2825,(R (R Z5319 u26 26) u90 90)⟩,⟨⟨Z653,Z6889,Z653,Z653⟩,⟨(R Z1870 u108 108),(R Z7722 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3326,(R (R Z5437 u50 50) u96 96)⟩,⟨⟨Z897,Z7055,Z897,Z897⟩,Z2069,Z3661,(R u58 Z6005 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z7131 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2185 u108 108) u122 122),Z3759⟩,⟨⟨Z294,(R u58 (R Z6525 u24 24) 58),Z294,Z294⟩,⟨Z1358,(R Z7347 u24 24),Z1358,Z1358⟩,(R u121 Z2542 121),(R Z4548 u60 60)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6782 u24 24),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1741,(R Z7561 u108 108),Z1741,Z1741⟩,(R u121 Z2956 121),(R (R (R (R Z5350 u26 26) u60 60) u90 90) u96 96)⟩,⟨⟨(R u7 Z713 7),Z6920,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z7761 u28 28),Z1931,Z1931⟩,Z3413,(R (R Z5547 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z7184 u108 108),Z1076,Z1076⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z3854⟩,⟨⟨(R u71 Z330 71),Z6600,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z7384 u108 108),Z1393,Z1393⟩,(R (R Z2635 u49 49) u59 59),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u76 Z583 76),(R (R Z6835 u24 24) u108 108),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1762,Z7632,Z1762,Z1762⟩,Z3115,(R (R (R (R Z5378 u26 26) u42 42) u90 90) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6969,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z7791 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3471,(R Z5685 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R Z7247 u24 24),Z1126,Z1126⟩,(R u126 Z2391 126),(R Z4100 u50 50)⟩,⟨⟨(R u71 Z366 71),(R Z6720 u24 24),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1536 126),(R Z7447 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2695,(R Z5032 u117 117)⟩,⟨⟨Z625,Z6869,Z625,Z625⟩,⟨Z1836,(R (R Z7692 u24 24) u28 28),Z1836,Z1836⟩,(R u126 Z3209 126),(R (R (R (R Z5413 u26 26) u60 60) u90 90) u117 117)⟩,⟨⟨(R u1 Z817 1),Z7022,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z7849 u108 108),Z2030,Z2030⟩,Z3595,(R u58 Z5918 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6440,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z7294,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2463,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z430 65),Z6752,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7500,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u63 (R u56 Z2830 56) 63),(R (R (R Z5325 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6893,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1879,(R Z7726 u24 24),Z1879,Z1879⟩,Z3351,Z5447⟩,⟨⟨(R Z913 u84 84),Z7063,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2079 u120 120),Z3677,Z6028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z7140,Z1032,Z1032⟩,(R u107 Z2228 107),Z3787⟩,⟨⟨Z298,(R Z6536 u28 28),Z298,Z298⟩,⟨Z1369,(R Z7356 u28 28),Z1369,Z1369⟩,Z2589,(R Z4636 u117 117)⟩,⟨⟨(R u76 Z522 76),(R Z6795 u24 24),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1749,(R Z7580 u24 24),Z1749,Z1749⟩,(R u121 Z2960 121),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1954,Z7771,Z1954,Z1954⟩,Z3425,(R (R Z5573 u50 50) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u58 Z6269 58),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z7199,Z1105,Z1105⟩,Z2339,Z3875⟩,⟨⟨Z334,Z6672,Z334,Z334⟩,⟨Z1461,Z7390,Z1461,Z1461⟩,(R u99 Z2649 99),(R (R (R Z4946 u26 26) u50 50) u90 90)⟩,⟨⟨(R u76 Z593 76),(R Z6840 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z7643 u28 28),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R (R Z3121 u108 108) u122 122),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z6987 u24 24),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1993 7),Z7803,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503,(R (R Z5703 u60 60) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z6360 u24 24),Z141,Z141⟩,⟨(R u7 Z1141 7),Z7259,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2403,(R Z4248 u60 60)⟩,⟨⟨(R u71 Z370 71),Z6729,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1557 63),(R Z7457 u108 108),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2717 u84 84) u120 120),Z5208⟩,⟨⟨Z635,Z6875,Z635,Z635⟩,⟨(R u99 Z1847 99),(R Z7700 u24 24),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5423⟩,⟨⟨(R u65 Z845 65),Z7029,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u56 Z2038 56),Z3615,Z5968⟩⟩,⟨⟨⟨Z259,Z6460,Z259,Z259⟩,⟨(R (R Z1229 u84 84) u96 96),Z7302,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2489,Z4392⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z6760 u108 108),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1692 65),(R Z7517 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z689,Z6898,Z689,Z689⟩,⟨Z1894,(R Z7735 u28 28),Z1894,Z1894⟩,Z3359,(R Z5486 u60 60)⟩,⟨⟨(R u20 Z924 20),Z7076,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u121 (R u107 Z2112 107) 121),Z3696,Z6056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z7098,Z961,Z961⟩,(R u121 (R u107 Z2123 107) 121),Z3732⟩,⟨⟨Z269,(R (R Z6496 u24 24) u28 28),Z269,Z269⟩,⟨(R u121 Z1274 121),(R Z7316 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2502 u108 108),(R Z4440 u96 96)⟩,⟨⟨Z473,Z6770,Z473,Z473⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7525 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u56 Z2884 56),(R (R (R Z5341 u26 26) u90 90) u96 96)⟩,⟨⟨Z701,(R Z6906 u24 24),Z701,Z701⟩,⟨Z1919,(R Z7743 u28 28),Z1919,Z1919⟩,Z3378,(R Z5516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,Z7162,Z1050,Z1050⟩,(R u107 (R u99 Z2235 99) 107),Z3826⟩,⟨⟨(R u71 Z318 71),Z6572,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,(R Z7366 u108 108),Z1384,Z1384⟩,(R Z2607 u122 122),(R Z4704 u60 60)⟩,⟨⟨(R u107 Z538 107),Z6817,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1755,(R Z7587 u24 24),Z1755,Z1755⟩,(R u121 Z3046 121),(R (R (R Z5363 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z736 71),Z6940,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1971,(R Z7783 u108 108),Z1971,Z1971⟩,Z3443,(R (R (R Z5615 u42 42) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,Z7232,Z1116,Z1116⟩,(R u126 Z2377 126),Z3884⟩,⟨⟨(R u7 Z341 7),(R Z6700 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,Z7414,Z1490,Z1490⟩,(R u99 Z2659 99),(R Z4953 u96 96)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z6850,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1829,Z7661,Z1829,Z1829⟩,(R u126 Z3198 126),(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨⟨(R u76 Z791 76),(R Z6995 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2013 71),Z7835,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3522,(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6408 u24 24),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),Z7266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2434 107),(R (R (R Z4308 u26 26) u60 60) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z6737 u24 24),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7477,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u126 Z2815 126),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨Z650,Z6886,Z650,Z650⟩,⟨Z1857,(R (R Z7708 u24 24) u108 108),Z1857,Z1857⟩,Z3319,(R Z5432 u96 96)⟩,⟨⟨(R u65 Z854 65),Z7047,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2052,Z3620,(R Z5988 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z7124 u24 24) u108 108),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2171,Z3754⟩,⟨⟨Z288,(R u58 (R Z6513 u24 24) 58),Z288,Z288⟩,⟨(R u121 Z1280 121),Z7334,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2506 u108 108),(R Z4508 u60 60)⟩,⟨⟨(R Z491 u90 90),(R Z6775 u108 108),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1734 u42 42),Z7534,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R (R (R Z5346 u26 26) u50 50) u90 90) u96 96)⟩,⟨⟨Z705,(R Z6913 u108 108),Z705,Z705⟩,⟨Z1924,(R Z7758 u28 28),Z1924,Z1924⟩,Z3386,(R Z5530 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R Z7177 u24 24),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R (R (R Z2266 u12 12) u42 42) u43 43) u60 60),Z3830⟩,⟨⟨(R u71 Z324 71),(R Z6588 u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,Z7372,Z1390,Z1390⟩,(R Z2612 u122 122),(R Z4933 u117 117)⟩,⟨⟨(R u76 Z577 76),(R Z6830 u24 24),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1759,Z7600,Z1759,Z1759⟩,(R u121 Z3059 121),(R (R (R Z5375 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6960 u24 24),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1975,Z7788,Z1975,Z1975⟩,Z3456,(R Z5661 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u58 Z6313 58),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R Z7243 u24 24),Z1123,Z1123⟩,(R u126 Z2386 126),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u71 Z363 71),Z6714,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1498,(R Z7439 u24 24),Z1498,Z1498⟩,(R u56 (R u20 Z2673 20) 56),Z4971⟩,⟨⟨Z620,Z6857,Z620,Z620⟩,⟨Z1833,Z7679,Z1833,Z1833⟩,(R u126 Z3203 126),(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90)⟩,⟨⟨(R Z808 u96 96),Z7004,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7846,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3575,(R u58 Z5878 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u58 Z6425 58),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z7282,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2454,Z4328⟩,⟨⟨(R u65 Z422 65),(R Z6744 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7484 u108 108),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u56 Z2826 56),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨Z654,(R Z6890 u24 24),Z654,Z654⟩,⟨Z1871,(R (R Z7723 u24 24) u108 108),Z1871,Z1871⟩,Z3333,(R Z5438 u96 96)⟩,⟨⟨Z909,Z7056,Z909,Z909⟩,Z2071,Z3663,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6168,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),(R Z7132 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2186 u108 108) u122 122),Z3762⟩,⟨⟨Z295,(R Z6528 u24 24),Z295,Z295⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z7348 u24 24),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u121 Z2547 121),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6784,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1743,Z7566,Z1743,Z1743⟩,(R u121 Z2957 121),(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z6921 u24 24),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R Z7762 u28 28),Z1937,Z1937⟩,Z3415,Z5559⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6252 u24 24),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z7185,Z1082,Z1082⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3861⟩,⟨⟨(R u71 Z331 71),Z6628,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),Z7386,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u99 Z2642 99),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u76 Z584 76),(R Z6837 u24 24),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1764,(R (R Z7639 u24 24) u108 108),Z1764,Z1764⟩,(R (R Z3118 u108 108) u122 122),(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90)⟩,⟨⟨(R u71 Z751 71),Z6976,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1986 7),(R Z7792 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3472,(R Z5691 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u58 Z6333 58) u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,(R Z7248 u28 28),Z1127,Z1127⟩,(R u126 Z2393 126),(R Z4108 u117 117)⟩,⟨⟨(R u71 Z367 71),Z6722,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R (R Z7449 u28 28) u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2700,Z5037⟩,⟨⟨Z628,Z6871,Z628,Z628⟩,⟨Z1837,(R (R (R Z7693 u24 24) u28 28) u108 108),Z1837,Z1837⟩,(R u126 (R Z3210 u122 122) 126),Z5419⟩,⟨⟨(R u1 Z823 1),Z7024,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2031,(R Z7851 u108 108),Z2031,Z2031⟩,Z3596,(R u58 Z5942 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6448,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z7295,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2472,(R Z4364 u60 60)⟩,⟨⟨(R u65 Z431 65),(R Z6753 u24 24),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,Z7506,Z1659,Z1659⟩,(R u63 (R u56 Z2833 56) 63),(R (R (R Z5327 u26 26) u90 90) u96 96)⟩,⟨⟨Z680,Z6895,Z680,Z680⟩,⟨Z1885,(R (R Z7727 u24 24) u108 108),Z1885,Z1885⟩,Z3352,(R Z5462 u60 60)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7064 u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2080 u120 120),Z3689,Z6032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z7141 u108 108),Z1044,Z1044⟩,(R u107 (R u99 Z2230 99) 107),Z3803⟩,⟨⟨(R u7 Z304 7),(R Z6548 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z7357 u28 28),Z1372,Z1372⟩,Z2596,(R Z4652 u50 50)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6805,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1750,(R Z7582 u24 24),Z1750,Z1750⟩,(R u121 Z2961 121),(R (R (R Z5357 u26 26) u50 50) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z6928 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,(R Z7772 u108 108),Z1957,Z1957⟩,Z3427,(R Z5577 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z7204 u24 24),Z1108,Z1108⟩,Z2342,Z3880⟩,⟨⟨(R u7 Z335 7),Z6680,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z7392 u108 108),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u99 Z2651 99),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z6842 u28 28),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z7646 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z6988 u24 24) u108 108),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1997 7),Z7806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3505,(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6368,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),Z7260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u63 Z2404 63),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z386,Z6731,Z386,Z386⟩,⟨(R u63 Z1560 63),Z7458,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2718 u84 84) u120 120),(R Z5209 u96 96)⟩,⟨⟨Z644,Z6881,Z644,Z644⟩,⟨(R u99 Z1848 99),(R (R Z7701 u24 24) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z5425 u50 50)⟩,⟨⟨(R u65 Z847 65),(R Z7032 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2041,Z3616,Z5972⟩⟩,⟨⟨⟨Z263,Z6472,Z263,Z263⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z7303 u108 108),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2490,(R Z4400 u50 50)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6763,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u65 Z1694 65),(R (R Z7518 u24 24) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z5334 u26 26) u50 50) u90 90)⟩,⟨⟨Z692,Z6899,Z692,Z692⟩,⟨Z1895,(R Z7736 u28 28),Z1895,Z1895⟩,Z3372,Z5489⟩,⟨⟨(R u20 Z926 20),Z7077,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u121 Z2115 121),Z3725,(R Z6060 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z7112,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3735⟩,⟨⟨Z270,(R Z6500 u24 24),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z7321 u24 24),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2503 u108 108),(R (R Z4464 u60 60) u96 96)⟩,⟨⟨(R u76 Z477 76),Z6771,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1703 65),(R Z7526 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R (R (R Z5342 u26 26) u42 42) u90 90) u96 96)⟩,⟨⟨Z702,Z6909,Z702,Z702⟩,⟨(R Z1920 u117 117),(R (R Z7744 u28 28) u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3382,(R (R Z5517 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z7166,Z1051,Z1051⟩,(R (R u107 Z2238 107) u108 108),Z3827⟩,⟨⟨(R u71 Z320 71),(R u58 Z6577 58),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1385,Z7367,Z1385,Z1385⟩,(R Z2608 u122 122),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u76 Z573 76),(R Z6818 u24 24),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1756,(R Z7588 u28 28),Z1756,Z1756⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u71 Z739 71),Z6941,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1972,Z7785,Z1972,Z1972⟩,Z3445,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6300,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R Z7234 u108 108),Z1118,Z1118⟩,(R u126 Z2380 126),Z3885⟩,⟨⟨(R u7 Z343 7),Z6708,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1495,(R Z7419 u108 108),Z1495,Z1495⟩,Z2661,(R Z4964 u60 60)⟩,⟨⟨Z599,Z6851,Z599,Z599⟩,⟨Z1830,Z7673,Z1830,Z1830⟩,(R u126 Z3199 126),(R (R (R Z5401 u26 26) u60 60) u90 90)⟩,⟨⟨(R u76 Z797 76),(R Z6996 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7836,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3524,(R (R Z5853 u50 50) u117 117)⟩⟩,⟨⟨⟨Z194,(R u58 (R Z6409 u28 28) 58),Z194,Z194⟩,⟨(R u71 Z1158 71),Z7267,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2438 107),Z4313⟩,⟨⟨(R u65 Z415 65),Z6740,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7478,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u126 Z2816 126),(R (R Z5316 u26 26) u90 90)⟩,⟨⟨Z651,Z6887,Z651,Z651⟩,⟨Z1860,(R Z7718 u24 24),Z1860,Z1860⟩,Z3322,(R (R Z5433 u42 42) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z7049 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2058,Z3633,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6128 u24 24),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R Z7126 u24 24),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2180,Z3756⟩,⟨⟨Z291,(R Z6516 u24 24),Z291,Z291⟩,⟨(R Z1282 u90 90),Z7337,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2535 121),Z4524⟩,⟨⟨Z493,Z6777,Z493,Z493⟩,⟨(R (R Z1736 u42 42) u50 50),Z7552,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u121 Z2954 121),(R (R (R Z5347 u26 26) u90 90) u96 96)⟩,⟨⟨(R u7 Z707 7),Z6915,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,(R (R Z7759 u28 28) u108 108),Z1925,Z1925⟩,Z3388,(R Z5538 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6240,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),Z7179,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2295,Z3831⟩,⟨⟨(R u71 Z325 71),Z6592,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,Z7375,Z1391,Z1391⟩,Z2613,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u76 Z578 76),(R Z6831 u24 24),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1760,(R Z7601 u108 108),Z1760,Z1760⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6962,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1976,Z7789,Z1976,Z1976⟩,Z3469,(R Z5667 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6316,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z7244 u24 24) u108 108),Z1124,Z1124⟩,(R u126 Z2388 126),Z4092⟩,⟨⟨(R u71 Z364 71),Z6715,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1499,(R Z7442 u24 24),Z1499,Z1499⟩,(R u56 (R u20 Z2685 20) 56),(R Z4975 u117 117)⟩,⟨⟨Z621,Z6860,Z621,Z621⟩,⟨Z1834,(R Z7682 u108 108),Z1834,Z1834⟩,(R u126 Z3207 126),(R (R (R Z5408 u26 26) u90 90) u117 117)⟩,⟨⟨Z811,(R Z7005 u108 108),Z811,Z811⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7847,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3589,(R u58 Z5898 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6428,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z7284,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2459,Z4340⟩,⟨⟨(R u65 Z424 65),Z6747,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7486,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 (R u56 Z2827 56) 63),(R (R (R Z5321 u26 26) u50 50) u90 90)⟩,⟨⟨Z657,(R Z6891 u28 28),Z657,Z657⟩,⟨Z1873,(R Z7724 u24 24),Z1873,Z1873⟩,Z3335,(R (R Z5439 u96 96) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7059,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2077 u120 120),Z3665,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z986 20),(R (R Z7133 u28 28) u108 108),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2187 u122 122),Z3763⟩,⟨⟨Z296,(R u58 (R Z6529 u24 24) 58),Z296,Z296⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z7349 u24 24) u108 108),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u121 Z2548 121),Z4624⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6787,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1744,(R (R Z7578 u24 24) u28 28),Z1744,Z1744⟩,(R u121 Z2958 121),(R (R (R Z5353 u26 26) u42 42) u90 90)⟩,⟨⟨(R u7 Z716 7),Z6923,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7768 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3422,(R Z5562 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6256 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z7196,Z1103,Z1103⟩,Z2325,Z3866⟩,⟨⟨(R u71 Z332 71),Z6656,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z7387,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R u99 Z2645 99),(R (R (R Z4942 u26 26) u42 42) u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z6838 u24 24),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z7641 u24 24),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R Z3119 u122 122),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z758,(R Z6978 u108 108),Z758,Z758⟩,⟨(R u7 Z1987 7),(R Z7793 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3500,(R (R Z5696 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6340,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R Z7251 u28 28),Z1128,Z1128⟩,(R u126 Z2394 126),(R Z4116 u60 60)⟩,⟨⟨(R u71 Z368 71),Z6725,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z7455,Z1553,Z1553⟩,Z2706,(R (R (R Z5198 u26 26) u42 42) u90 90)⟩,⟨⟨Z631,Z6872,Z631,Z631⟩,⟨Z1838,(R (R Z7695 u24 24) u28 28),Z1838,Z1838⟩,(R u63 Z3231 63),Z5420⟩,⟨⟨(R u65 Z840 65),Z7026,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2032,Z3613,Z5956⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6452 u24 24),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z7298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2478 u46 46) u64 64),(R Z4372 u96 96)⟩,⟨⟨Z436,Z6758,Z436,Z436⟩,⟨(R u1 Z1666 1),(R (R Z7512 u24 24) u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2836 63),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z683,Z6896,Z683,Z683⟩,⟨Z1888,(R Z7732 u24 24),Z1888,Z1888⟩,Z3353,(R (R Z5467 u42 42) u50 50)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7070,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2081 u120 120),Z3690,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6192 u24 24),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z7144,Z1046,Z1046⟩,(R u107 (R u99 Z2232 99) 107),Z3805⟩,⟨⟨(R u7 Z305 7),(R Z6552 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,(R (R Z7358 u28 28) u108 108),Z1373,Z1373⟩,Z2599,(R Z4660 u117 117)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z6807 u24 24),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1752,(R Z7583 u24 24),Z1752,Z1752⟩,(R u121 Z2962 121),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),Z6930,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1963,Z7774,Z1963,Z1963⟩,Z3428,(R (R Z5592 u50 50) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,Z7209,Z1110,Z1110⟩,Z2344,Z3881⟩,⟨⟨(R u7 Z336 7),(R u58 Z6685 58),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7393 u108 108),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R u99 Z2655 99),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z6843 u28 28),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z7650 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5395 u26 26) u60 60) u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z6990 u24 24),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2007 71),Z7809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3517,(R (R Z5741 u50 50) u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6392,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z7261 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2423 u43 43),(R (R Z4268 u26 26) u90 90)⟩,⟨⟨Z387,Z6732,Z387,Z387⟩,⟨(R u63 Z1566 63),Z7459,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2735,(R Z5222 u96 96)⟩,⟨⟨Z646,Z6883,Z646,Z646⟩,⟨(R u99 Z1850 99),(R Z7703 u24 24),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5426⟩,⟨⟨(R u65 Z849 65),Z7036,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u56 Z2042 56),Z3617,Z5976⟩⟩,⟨⟨⟨Z266,Z6476,Z266,Z266⟩,⟨(R (R Z1231 u84 84) u120 120),Z7304,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2495,(R Z4405 u117 117)⟩,⟨⟨(R (R (R Z463 u12 12) u26 26) u42 42),Z6764,(R (R (R Z463 u12 12) u26 26) u42 42),(R (R (R Z463 u12 12) u26 26) u42 42)⟩,⟨(R u65 Z1695 65),(R Z7520 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨⟨Z693,Z6900,Z693,Z693⟩,⟨Z1897,(R (R Z7737 u28 28) u108 108),Z1897,Z1897⟩,Z3373,(R (R Z5511 u42 42) u96 96)⟩,⟨⟨Z943,(R Z7078 u108 108),Z943,Z943⟩,(R u121 Z2117 121),Z3727,Z6068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21599 ok21599)
