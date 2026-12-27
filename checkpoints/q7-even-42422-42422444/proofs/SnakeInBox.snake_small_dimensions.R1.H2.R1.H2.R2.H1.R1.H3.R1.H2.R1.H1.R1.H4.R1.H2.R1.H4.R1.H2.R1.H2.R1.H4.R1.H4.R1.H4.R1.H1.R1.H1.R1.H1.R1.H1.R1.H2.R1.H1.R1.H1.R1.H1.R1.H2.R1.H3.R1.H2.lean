import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s18190 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 981894675970048072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12913153249393488019486) (lf 3473749)) (node (node (lf 1187979) (lf 15301640276) (lf 1187979) (lf 1187979)) (node (lf 855787295844221082) (lf 738671705165299720) (lf 855787295844221082) (lf 855787295844221082)) (lf 136904835899593) (lf 774704906874748956)) (node (node (lf 2214780937) (lf 94565114232876) (lf 2214780937) (lf 2214780937)) (node (lf 1026932878649893058) (lf 909828289194442764) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7986798647) (lf 112159246352436)) (node (node (lf 11476967587) (lf 918836583665713206) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 7010528444612839030810) (lf 7449862223) (lf 7449862223)) (lf 3260685) (lf 981896874993221643))) (node (node (node (lf 1335443) (lf 15033172020) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 1026932872340865100) (lf 16040583343) (lf 16040583343)) (lf 1859683) (lf 3375457)) (node (node (lf 2214731789) (lf 15033253984) (lf 2214731789) (lf 2214731789)) (node (lf 12819325103) (lf 765694402843820040) (lf 12819325103) (lf 12819325103)) (lf 892973) (lf 981870486713761803)) (node (node (lf 8043492070650799079562) (lf 125351036895284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259987013) (lf 101165002129428) (lf 57729259987013) (lf 57729259987013)) (lf 25502318700) (lf 136347495333899)) (node (node (lf 125905692565637) (lf 981896874993221686) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 118760543928352) (lf 6107619411) (lf 6107619411)) (lf 3473693) (lf 119852807929867))) (node (node (node (lf 73735) (lf 16643981366) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 1008926169741606998) (lf 12550824083) (lf 12550824083)) (lf 107598678058756990325784612) (lf 3285391)) (node (node (lf 10134659219) (lf 1035922479140732972) (lf 10134659219) (lf 10134659219)) (node (lf 6644342851) (lf 101166075904008) (lf 6644342851) (lf 6644342851)) (lf 892977) (lf 13690830855)) (node (node (lf 103914386137229) (lf 109958276907060) (lf 103914386137229) (lf 103914386137229)) (node (lf 99739700883462732043010058) (lf 828747003898052630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248805055) (lf 9328836662)) (node (node (lf 90067113590792198824411146) (lf 1117012562409111606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12618104419007622332438) (lf 3375413) (lf 1117015860944044039))) (node (node (node (lf 1663115) (lf 13422461000) (lf 1663115) (lf 1663115)) (node (lf 16644571321) (lf 134700106678280) (lf 16644571321) (lf 16644571321)) (lf 108203214782563847118798918) (lf 3539321)) (node (node (lf 46732801187861) (lf 8043681230626878980140) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042021443) (lf 1044943972181000200) (lf 55531042021443) (lf 55531042021443)) (lf 2023603) (lf 918828887084204043)) (node (node (lf 12819095707) (lf 123151745466420) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871693) (lf 999900282413105174) (lf 130305886871693) (lf 130305886871693)) (lf 3162371) (lf 102263641948218)) (node (node (lf 11068532857727317475340) (lf 1026926274868314176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122610245001371) (lf 3375425) (lf 9150359765465805717532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543429164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 9150593976835685220424) (lf 4228243499) (lf 4228243499)) (lf 14967070927) (lf 3408215)) (node (node (lf 1695889) (lf 14630469718) (lf 1695889) (lf 1695889)) (node (lf 12685107373) (lf 855765297221763080) (lf 12685107373) (lf 12685107373)) (lf 58830516477995) (lf 85771235524636)) (node (node (lf 153933775552520) (lf 9150566939844758159404) (lf 153933775552520) (lf 153933775552520)) (node (lf 1026932878649892996) (lf 6272568606372032331796) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2023655) (lf 9328820276)) (node (node (lf 12013854883) (lf 981890277923356726) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 8781415875692177211418) (lf 14966972615) (lf 14966972615)) (lf 3293455) (lf 9060401236))) (node (node (node (lf 872488965) (lf 16643981364) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 123151745466452) (lf 106114751783085) (lf 106114751783085)) (lf 7181459523) (lf 3539297)) (node (node (lf 139273) (lf 136354743648356) (lf 139273) (lf 139273)) (node (lf 35738356162593) (lf 891795194289242120) (lf 35738356162593) (lf 35738356162593)) (lf 15906676941) (lf 1035913685262712860)) (node (node (lf 18143888236565) (lf 1116994970222805044) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259986953) (lf 118757188173844) (lf 57729259986953) (lf 57729259986953)) (lf 2105533) (lf 105562176487478)) (node (node (lf 125355869642884) (lf 5772050486) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 999900284157935664) (lf 14698569923) (lf 14698569923)) (lf 3195173) (lf 123154631229526))) (node (node (node (lf 1237127) (lf 119859250413626) (lf 1237127) (lf 1237127)) (node (lf 1387172460461703188) (lf 1117015860944044118) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 128108474179749) (lf 3482023)) (node (node (lf 10403111059) (lf 900814488306368556) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 1044928579017981960) (lf 13356277955) (lf 13356277955)) (lf 958547) (lf 688139)) (node (node (lf 990895282651873428) (lf 981896874993221684) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8043708269824413548682) (lf 882787994900365334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040845503) (lf 126452897726518)) (node (node (lf 6862972516324592599178) (lf 1117018059967332406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16644776136) (lf 3506485) (lf 1117018060974129252))) (node (node (node (lf 80999653353768227677749252) (lf 136352864600136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 134702523645972) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 3391869)) (node (node (lf 10000416900) (lf 8265060173910305767468) (lf 10000416900) (lf 10000416900)) (node (lf 55531042086981) (lf 972858892767887372) (lf 55531042086981) (lf 55531042086981)) (lf 1108019663920054450) (lf 1008900883591462956)) (node (node (lf 14966841503) (lf 1008926169741606964) (lf 14966841503) (lf 14966841503)) (node (lf 990904631520952460) (lf 972885281718435862) (lf 990904631520952460) (lf 990904631520952460)) (lf 3260675) (lf 105558753935371)) (node (node (lf 103915460059277) (lf 1116998268757917760) (lf 103915460059277) (lf 103915460059277)) (lf 990912328639266970) (lf 3506497) (lf 85769020932124)))) (node (node (node (node (lf 1335429) (lf 442420) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1008918473160163404) (lf 11879702695) (lf 11879702695)) (lf 193520556818464) (lf 3359067)) (node (node (lf 1302663) (lf 868438) (lf 1302663) (lf 1302663)) (node (lf 12684992669) (lf 118757188075528) (lf 12684992669) (lf 12684992669)) (lf 13355929156955920744490) (lf 864776894657298443)) (node (node (lf 85232590831888008332066826) (lf 1116987273641803820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 972859992816402452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 206716307161204) (lf 119852807651335)) (node (node (lf 8338730055520019054755) (lf 1116998268757737526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510190665) (lf 101166210138144) (lf 6510190665) (lf 6510190665)) (lf 3490073) (lf 119852807913483))) (node (node (node (lf 2483200005) (lf 13690830902) (lf 2483200005) (lf 2483200005)) (node (lf 105564995960976) (lf 1008926169741606996) (lf 105564995960976) (lf 105564995960976)) (lf 15504007331) (lf 3457381)) (node (node (lf 11879456909) (lf 94561624293420) (lf 11879456909) (lf 11879456909)) (node (lf 175926222913568) (lf 101165404733448) (lf 175926222913568) (lf 175926222913568)) (lf 1957999) (lf 11543085067)) (node (node (lf 1279039888305635348) (lf 1008911876090232884) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119310502125765) (lf 972868788909555732) (lf 119310502125765) (lf 119310502125765)) (lf 1941725) (lf 112155286749191)) (node (node (lf 1035923583015338118) (lf 136347495596086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531287650685304852) (lf 972886384317087812) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227943) (lf 136348502523990))) (node (node (node (lf 1138699) (lf 12885590080) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 136347495776342) (lf 30239992635415) (lf 30239992635415)) (lf 9003074083391570215076) (lf 3473779)) (node (node (lf 14161240211) (lf 1008900880973873196) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 111063023042568) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 15435874315)) (node (node (lf 2214846491) (lf 5772050484) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 828752501456273430) (lf 1679437) (lf 1679437)) (lf 140753462083774) (lf 102263641767994)) (node (node (lf 837765199679471754) (lf 1116994970223034426) (lf 837765199679471754) (lf 837765199679471754)) (lf 1558297154224275530) (lf 3522871) (lf 10469408796))) (node (node (node (lf 112710479126669) (lf 123158993305676) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414164371814563866) (lf 16443179040) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8121032807) (lf 3506557)) (node (node (lf 84023517546408279781031942) (lf 94563772039212) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926681115941660810297348) (lf 6272586616372495335436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 958517) (lf 9060139060)) (node (node (lf 6510092321) (lf 123152416636980) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097415308) (lf 1044953870872936470) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3514795) (lf 105560230330379)) (node (node (lf 130304007577741) (lf 1116998268758081600) (lf 130304007577741) (lf 130304007577741)) (lf 15101305037) (lf 3162439) (lf 1116978477548355612)))) (node (node (node (node (lf 1597575) (lf 13690830900) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 1117004865827684428) (lf 12819226795) (lf 12819226795)) (lf 1153045214564942040) (lf 3490139)) (node (node (lf 1695903) (lf 126458467762266) (lf 1695903) (lf 1695903)) (node (lf 35738356211759) (lf 693636807732150280) (lf 35738356211759) (lf 35738356211759)) (lf 7315742797) (lf 85767544340491)) (node (node (lf 120407060603027) (lf 5637586996) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035941177416278150) (lf 972862191839690772) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136904835801273) (lf 123154631229492)) (node (node (lf 55528894341157) (lf 1008916274136809526) (lf 55528894341157) (lf 55528894341157)) (node (lf 598033) (lf 122058139484192) (lf 598033) (lf 598033)) (lf 3277083) (lf 126452897726548))) (node (node (node (lf 11074183301) (lf 15033172022) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 1117015860944044116) (lf 3959857203) (lf 3959857203)) (lf 55531981545509) (lf 3359083)) (node (node (lf 5570207763) (lf 94563637559340) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231151800) (lf 107756703186952) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407076245678) (lf 1105974)) (node (node (lf 86322065875085) (lf 109956800512052) (lf 86322065875085) (lf 86322065875085)) (node (lf 127557845983430) (lf 7305793440084505690132) (lf 127557845983430) (lf 127557845983430)) (lf 17249001711) (lf 5637586955)) (node (node (lf 1400875) (lf 7114244150) (lf 1400875) (lf 1400875)) (lf 52232641372183) (lf 3457325) (lf 1026940568519524363))) (node (node (node (lf 614411) (lf 125357211287616) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 1117012562409242714) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273252903) (lf 3408249)) (node (node (lf 3557007381) (lf 864785692227010604) (lf 3557007381) (lf 3557007381)) (node (lf 15235375299) (lf 118760409694216) (lf 15235375299) (lf 15235375299)) (lf 2007267) (lf 94567060111404)) (node (node (lf 2080595991) (lf 126450682986548) (lf 2080595991) (lf 2080595991)) (node (lf 5167947789) (lf 972870988067061782) (lf 5167947789) (lf 5167947789)) (lf 2105537) (lf 981886982408585274)) (node (node (lf 24741897609229) (lf 9150503900445091135552) (lf 24741897609229) (lf 24741897609229)) (lf 122610379350219) (lf 3473723) (lf 10469670940))) (node (node (node (lf 6346382602072256233604) (lf 136353133035596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015911276699) (lf 1044912086343319560) (lf 105015911276699) (lf 105015911276699)) (lf 8121032777) (lf 9060122635)) (node (node (lf 10604437638) (lf 1116987273641623596) (lf 10604437638) (lf 10604437638)) (node (lf 125907840344261) (lf 118756651302924) (lf 125907840344261) (lf 125907840344261)) (lf 8121147495) (lf 102258474123275)) (node (node (lf 3422871587) (lf 1117018059967332404) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 909811792090497050) (lf 5302214727) (lf 5302214727)) (lf 3260681) (lf 1117002667811340360)) (node (node (lf 8707709976289488486564) (lf 109956934828104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332690034775) (lf 3490125) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 548869) (lf 105564659515436) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 981894677043822664) (lf 3288719403) (lf 3288719403)) (lf 15101321435) (lf 3490133)) (node (node (lf 1187975) (lf 15435874388) (lf 1187975) (lf 1187975)) (node (lf 855787295844155546) (lf 747678904554258440) (lf 855787295844155546) (lf 855787295844155546)) (lf 128108541542600) (lf 774704900767711243)) (node (node (lf 2214764553) (lf 1116987273641639980) (lf 2214764553) (lf 2214764553)) (node (lf 918844288368394372) (lf 7453376395475658784780) (lf 918844288368394372) (lf 918844288368394372)) (lf 7986667575) (lf 112155286732811)) (node (node (lf 12013838499) (lf 1116994970222805046) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 7305676349792728727578) (lf 13893198023) (lf 13893198023)) (lf 3162383) (lf 1026932871938015243))) (node (node (node (lf 1597587) (lf 15301640244) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 9150611993433217990732) (lf 1450033) (lf 1450033)) (lf 6913040483) (lf 3408225)) (node (node (lf 3288473613) (lf 136354475212896) (lf 3288473613) (lf 3288473613)) (node (lf 12819325087) (lf 792716001010696200) (lf 12819325087) (lf 12819325087)) (lf 7315693645) (lf 1008892087498440732)) (node (node (lf 8043618172539944263818) (lf 136347495350324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 40136939708425) (lf 882786895388737556) (lf 40136939708425) (lf 40136939708425)) (lf 2105589) (lf 102263641554998)) (node (node (lf 94569074278532) (lf 1008918473160097846) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151171) (lf 1044943972181000224) (lf 5839151171) (lf 5839151171)) (lf 3490077) (lf 119856096297046))) (node (node (node (lf 188423) (lf 112162668904506) (lf 188423) (lf 188423)) (node (lf 102266595197074) (lf 1026940568519524438) (lf 102266595197074) (lf 102266595197074)) (lf 107598678076771388835266596) (lf 3375473)) (node (node (lf 10403094675) (lf 94565113954348) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 1044925280483049480) (lf 5033746499) (lf 5033746499)) (lf 860209) (lf 13690830859)) (node (node (lf 121506572181645) (lf 1117002666804314164) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455107) (lf 972862191973908502) (lf 113813212455107) (lf 113813212455107)) (lf 16577847519) (lf 119855827861558)) (node (node (lf 102816082665643) (lf 123152416636982) (lf 102816082665643) (lf 102816082665643)) (lf 136904298930377) (lf 3391797) (lf 1117015861950873696))) (node (node (node (lf 1155085) (lf 13422477384) (lf 1155085) (lf 1155085)) (node (lf 2031801) (lf 82471224000520) (lf 2031801) (lf 2031801)) (lf 131407277777095) (lf 3187075)) (node (node (lf 46732801122309) (lf 900814490588217388) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734412161093) (lf 118760812396552) (lf 46734412161093) (lf 46734412161093)) (lf 1859795) (lf 94567060389932)) (node (node (lf 14966579355) (lf 125351037157428) (lf 14966579355) (lf 14966579355)) (node (lf 121509793800333) (lf 1071957876451164182) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 1116994970222805003)) (node (node (lf 97318390292621) (lf 105560230494272) (lf 97318390292621) (lf 97318390292621)) (lf 999920078253867210) (lf 3408193) (lf 85765531271196)))) (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 9150611991234194735176) (lf 4228243495) (lf 4228243495)) (lf 14967070879) (lf 3424599)) (node (node (lf 1302667) (lf 15033172054) (lf 1302667) (lf 1302667)) (node (lf 12685107357) (lf 882786895388639240) (lf 12685107357) (lf 12685107357)) (lf 13355938164705535475786) (lf 85770967105564)) (node (node (lf 1269787) (lf 1008900881645305900) (lf 1269787) (lf 1269787)) (node (lf 47833655337027) (lf 6493929535256949604372) (lf 47833655337027) (lf 47833655337027)) (lf 2039929) (lf 9060401204)) (node (node (lf 15235080355) (lf 1008911876090232886) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 891813891624452122) (lf 16040714439) (lf 16040714439)) (lf 3326223) (lf 5772050443))) (node (node (node (lf 2483101701) (lf 12482723894) (lf 2483101701) (lf 2483101701)) (node (lf 106114751766673) (lf 125351037157460) (lf 106114751766673) (lf 106114751766673)) (lf 15504023779) (lf 3375461)) (node (node (lf 3288604689) (lf 15435907174) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028272) (lf 909809593067159560) (lf 175926223028272) (lf 175926223028272)) (lf 15906676909) (lf 85770967531548)) (node (node (lf 18143888236557) (lf 918839882200645684) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028805) (lf 1044916484389994516) (lf 7047028805) (lf 7047028805)) (lf 2007277) (lf 105557411676171)) (node (node (lf 10847144907794593103878) (lf 119852807913526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 891820490707484740) (lf 14698569875) (lf 14698569875)) (lf 3309861) (lf 125353386082390))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (node (lf 11363716796102272647188) (lf 125351439925334) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9003074085041039229124) (lf 3359091)) (node (node (lf 12013723795) (lf 918828887084285996) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 1044931877552914440) (lf 13624713411) (lf 13624713411)) (lf 974931) (lf 1106006)) (node (node (lf 990895282651873420) (lf 1008918473160097844) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 927853687049044106) (lf 891795194289324054) (lf 927853687049044106) (lf 927853687049044106)) (lf 140753999085790) (lf 9060565046)) (node (node (lf 783720904639398026) (lf 136347495776310) (lf 783720904639398026) (lf 783720904639398026)) (lf 136354476007624) (lf 3522869) (lf 1117018059967332363))) (node (node (node (lf 81000833945388945089052676) (lf 13690896460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 134702523662358) (lf 34638576050203) (lf 34638576050203)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 85771907383428) (lf 8412634126500250615852) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412128261) (lf 5682272791614206427148) (lf 46734412128261) (lf 46734412128261)) (lf 991349) (lf 1008900880973791243)) (node (node (lf 4362346525) (lf 1026940568519524404) (lf 4362346525) (lf 4362346525)) (node (lf 1062962225558880396) (lf 8560172038198548529174) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3318163) (lf 105562176667712)) (node (node (lf 130303739125901) (lf 8265123235300205346880) (lf 130303739125901) (lf 130303739125901)) (lf 15101305051) (lf 3522881) (lf 1116978477548339228)))) (node (node (node (node (lf 1597573) (lf 12482723892) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 112157300260940) (lf 12819243183) (lf 12819243183)) (lf 123710025212121) (lf 3391835)) (node (node (lf 1433735) (lf 16643981398) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 999880487445102600) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 918820094950866972)) (node (node (lf 102815008792731) (lf 105557411676212) (lf 102815008792731) (lf 102815008792731)) (node (lf 113812943986883) (lf 8559964871516177481748) (lf 113812943986883) (lf 113812943986883)) (lf 206716307144808) (lf 119855827861556)) (node (node (lf 1351717) (lf 918844280247222326) (lf 1351717) (lf 1351717)) (node (lf 630857) (lf 118758396182560) (lf 630857) (lf 630857)) (lf 3522841) (lf 123151745449991))) (node (node (node (lf 10000375941) (lf 688182) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944592) (lf 1117012562409111636) (lf 105564995944592) (lf 105564995944592)) (lf 1035953273856082082) (lf 3506533)) (node (node (lf 11812348044) (lf 837764092583641132) (lf 11812348044) (lf 11812348044)) (node (lf 106115691389105) (lf 91262015504392) (lf 106115691389105) (lf 106115691389105)) (lf 7449960551) (lf 1105972)) (node (node (lf 1279039888305635340) (lf 1035933474257109044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128107668906181) (lf 828759098391920660) (lf 128107668906181) (lf 128107668906181)) (lf 1941693) (lf 112159246352438)) (node (node (lf 126455045701766) (lf 119852807929910) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544308434414017740820) (lf 8560181070686570725444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3309863) (lf 136347495612427))) (node (node (node (lf 106507) (lf 12885606464) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150593986731289870426) (lf 34638307581975) (lf 34638307581975)) (lf 9003074085041038983332) (lf 3506547)) (node (node (lf 1220629) (lf 94565113970732) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 122058139484168) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 868363)) (node (node (lf 2214846487) (lf 119852807913524) (lf 2214846487) (lf 2214846487)) (node (lf 5167996997) (lf 972867689532129302) (lf 5167996997) (lf 5167996997)) (lf 135255903944894) (lf 102260219002891)) (node (node (lf 1417261) (lf 1116994970223198266) (lf 1417261) (lf 1417261)) (lf 1558297154224275482) (lf 3359035) (lf 10469425180))) (node (node (node (lf 95118293049477) (lf 125358016593996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414162721943142426) (lf 101166881873968) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7047274569) (lf 3539325)) (node (node (lf 86871553228934) (lf 981879282807242796) (lf 86871553228934) (lf 86871553228934)) (node (lf 112713432342723) (lf 7010456379322219577356) (lf 112713432342723) (lf 112713432342723)) (lf 2040053) (lf 3624304651)) (node (node (lf 87046201075363972919820304) (lf 1117015860944044084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 647243) (lf 1071975468637208598) (lf 647243) (lf 647243)) (lf 3547567) (lf 109960223178824)) (node (node (lf 103915460010125) (lf 8486421118188385828936) (lf 103915460010125) (lf 103915460010125)) (lf 15101304989) (lf 3227975) (lf 9150503880653881835548)))) (node (node (node (node (lf 1204363) (lf 688180) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 9150566957436944203852) (lf 16040452267) (lf 16040452267)) (lf 140752589668572) (lf 3539291)) (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (node (lf 12953575611) (lf 82465519747080) (lf 12953575611) (lf 12953575611)) (lf 7315742765) (lf 85771235786780)) (node (node (lf 120409073885339) (lf 5771804724) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177349128326) (lf 738671705165398036) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9445854497302812360920) (lf 125351036878859)) (node (node (lf 10773132750418740527108) (lf 109958276907062) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728595) (lf 118760006991904) (lf 1728595) (lf 1728595)) (lf 3375389) (lf 7114227723))) (node (node (node (lf 13221666949) (lf 15301640246) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 125351439925332) (lf 3959873587) (lf 3959873587)) (lf 59930162274341) (lf 3391851)) (node (node (lf 1812127763) (lf 94563771777068) (lf 1812127763) (lf 1812127763)) (node (lf 1153027620231151792) (lf 108856349032456) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449944113) (lf 12483387450)) (node (node (lf 121506572230805) (lf 109956934729780) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 8560172037099036901396) (lf 1663051) (lf 1663051)) (lf 17249001695) (lf 9328820278)) (node (node (lf 58827831877675) (lf 136347495612470) (lf 58827831877675) (lf 58827831877675)) (lf 65426780905495) (lf 3522861) (lf 119853881704459))) (node (node (node (lf 1155211) (lf 126456722931776) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 1117015860944126048) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 56631493189671) (lf 3424633)) (node (node (lf 5704491029) (lf 864785693569187884) (lf 5704491029) (lf 5704491029)) (node (lf 8338874188302428700867) (lf 1044942872669356040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007251) (lf 94561490010123)) (node (node (lf 6375596059) (lf 7114227764) (lf 6375596059) (lf 6375596059)) (node (lf 12249124496039062568972) (lf 972874286601994262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17249018081) (lf 981886979388424203)) (node (node (lf 26941055082509) (lf 105558888316992) (lf 26941055082509) (lf 26941055082509)) (lf 122610379350171) (lf 3506491) (lf 10469687324))) (node (node (node (lf 7526974222789667537028) (lf 704596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015911211163) (lf 675621309442588680) (lf 105015911211163) (lf 105015911211163)) (lf 136904835916005) (lf 9060401163)) (node (node (lf 86871553228934) (lf 981879282807259180) (lf 86871553228934) (lf 86871553228934)) (node (lf 112713432342661) (lf 7453232280287582666764) (lf 112713432342661) (lf 112713432342661)) (lf 8121147479) (lf 105562176487476)) (node (node (lf 6644097059) (lf 1117019159478976564) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 118757590827034) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 1117002666804314123)) (node (node (lf 8707655931444491223180) (lf 981894675970031688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332690034719) (lf 3375445) (lf 1116978477548781596))))) (node (node (node (node (node (lf 548883) (lf 112161729380396) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 9150566955237920948296) (lf 3288719399) (lf 3288719399)) (lf 15101321423) (lf 3539285)) (node (node (lf 1302673) (lf 868436) (lf 1302673) (lf 1302673)) (node (lf 846779546229620890) (lf 792714901499052040) (lf 846779546229620890) (lf 846779546229620890)) (lf 136355080093896) (lf 85770967089180)) (node (node (lf 153933775552532) (lf 8265123224305089069100) (lf 153933775552532) (lf 153933775552532)) (node (lf 1026930679425286276) (lf 8781559983183671934988) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2040055) (lf 9060384820)) (node (node (lf 15235063971) (lf 918839882200645686) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 7453250302382673575962) (lf 14966972619) (lf 14966972619)) (lf 3211535) (lf 112157300195339))) (node (node (node (lf 1597603) (lf 15435874356) (lf 1597603) (lf 1597603)) (node (lf 4362477613) (lf 9150621000632472748108) (lf 4362477613) (lf 4362477613)) (lf 7181475939) (lf 3490145)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (node (lf 864796144299262110) (lf 101165136265224) (lf 864796144299262110) (lf 864796144299262110)) (lf 7315693613) (lf 1008892084880637963)) (node (node (lf 8043618172539877081226) (lf 918836583665713204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7047028807) (lf 891794094777696276) (lf 7047028807) (lf 7047028807)) (lf 2105581) (lf 102258474139659)) (node (node (lf 125355869642914) (lf 112157300195382) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107586627) (lf 972870989006585892) (lf 6107586627) (lf 6107586627)) (lf 3522845) (lf 123154362794070))) (node (node (node (lf 319495) (lf 12482936890) (lf 319495) (lf 319495)) (node (lf 1387137825643986964) (lf 1117012562409111638) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 107598678076773038304034852) (lf 3408241)) (node (node (lf 12013707411) (lf 1116987273641361452) (lf 12013707411) (lf 12013707411)) (node (lf 5570617411) (lf 101166210138120) (lf 5570617411) (lf 5570617411)) (lf 1657385143260479536) (lf 13691347020)) (node (node (lf 846763051944411276) (lf 112155823800372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 120410416455883) (lf 792716001010778134) (lf 120410416455883) (lf 120410416455883)) (lf 16577847487) (lf 119852807667723)) (node (node (lf 102815948431523) (lf 1117015860944044086) (lf 102815948431523) (lf 102815948431523)) (lf 15034163400) (lf 3424565) (lf 1117015860944044043))) (node (node (node (lf 42333143965709) (lf 125357748158536) (lf 42333143965709) (lf 42333143965709)) (node (lf 16644571321) (lf 134700240912392) (lf 16644571321) (lf 16644571321)) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 85771907383428) (lf 9150485875051465343020) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505183301) (lf 1071978764487606280) (lf 55530505183301) (lf 55530505183301)) (lf 1859763) (lf 94563771711499)) (node (node (lf 12819095703) (lf 7114244148) (lf 12819095703) (lf 12819095703)) (node (lf 130305886822541) (lf 972881983183503382) (lf 130305886822541) (lf 130305886822541)) (lf 3195139) (lf 918839882200645643)) (node (node (lf 130304007577771) (lf 1116998268757901376) (lf 130304007577771) (lf 130304007577771)) (lf 999920078253867162) (lf 3440961) (lf 918820090991247388)))) (node (node (node (node (lf 1138821) (lf 11543593004) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 1117002666804592712) (lf 7449468967) (lf 7449468967)) (lf 1008928926708908190) (lf 3490135)) (node (node (lf 1433739) (lf 15301640278) (lf 1433739) (lf 1433739)) (node (lf 12953559213) (lf 891794094777597960) (lf 12953559213) (lf 12953559213)) (lf 13355938164705535475754) (lf 85765531074571)) (node (node (lf 50031738724379) (lf 9150593961442522431532) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 828744804740546580) (lf 56630687899719) (lf 56630687899719)) (lf 1693419988264583272) (lf 5771788299)) (node (node (lf 12013887651) (lf 1026926274868150326) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 999900282681540634) (lf 16040845519) (lf 16040845519)) (lf 3227927) (lf 9328836692))) (node (node (node (lf 1409392645) (lf 12885426230) (lf 1409392645) (lf 1409392645)) (node (lf 105564995961004) (lf 7114244180) (lf 105564995961004) (lf 105564995961004)) (lf 15369789635) (lf 3391845)) (node (node (lf 270353) (lf 136354877866086) (lf 270353) (lf 270353)) (node (lf 175926223028256) (lf 118757322309640) (lf 175926223028256) (lf 175926223028256)) (lf 15906480301) (lf 85769020735499)) (node (node (lf 15944730714125) (lf 105558753935412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512329) (lf 972867689397911572) (lf 4899512329) (lf 4899512329)) (lf 2007261) (lf 109955995058183)) (node (node (lf 88859811120685952352403462) (lf 123151745450038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860928987282) (lf 909834889216999492) (lf 119860928987282) (lf 119860928987282)) (lf 3162407) (lf 125351037157387))) (node (node (node (lf 1630343) (lf 136351925076026) (lf 1630343) (lf 1630343)) (node (lf 1387172460461588500) (lf 1117018059967332438) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9003074085041039229092) (lf 3391859)) (node (node (lf 14161207443) (lf 94563771793452) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 107764488110088) (lf 14161584323) (lf 14161584323)) (lf 974899) (lf 14630838362)) (node (node (lf 8117414155484147122316) (lf 112157300195380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981897982156300426) (lf 118757322391574) (lf 981897982156300426) (lf 981897982156300426)) (lf 140753999085758) (lf 136348502523958)) (node (node (lf 837765199746654346) (lf 918836584202731578) (lf 837765199746654346) (lf 837765199746654346)) (lf 1794139) (lf 3359031) (lf 1117019159478976519))) (node (node (node (lf 81000834017446539126980612) (lf 13690912844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814629418) (lf 765696606900404250) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1908841) (lf 3441021)) (node (node (lf 10470203524) (lf 918828889097732140) (lf 10470203524) (lf 10470203524)) (node (lf 55531042021381) (lf 972859992279531532) (lf 55531042021381) (lf 55531042021381)) (lf 958565) (lf 1026915279751708683)) (node (node (lf 6509830173) (lf 119853881704500) (lf 6509830173) (lf 6509830173)) (node (lf 1062970472097464460) (lf 972886381230080022) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3326211) (lf 1026926277217255488)) (node (node (lf 103915728511141) (lf 981890278997311552) (lf 103915728511141) (lf 103915728511141)) (lf 14832853197) (lf 3547567) (lf 85767544553500)))) (node (node (node (node (lf 1204359) (lf 12885426228) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 1117004865827668044) (lf 16040468655) (lf 16040468655)) (lf 1153045214564942040) (lf 3440987)) (node (node (lf 1695879) (lf 123159932829786) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 1044916484389896200) (lf 35738356244535) (lf 35738356244535)) (lf 893035) (lf 918820090991050763)) (node (node (lf 120407194837147) (lf 109955995058228) (lf 120407194837147) (lf 120407194837147)) (node (lf 927851487757353094) (lf 6125012668180596998164) (lf 927851487757353094) (lf 927851487757353094)) (lf 136905775456473) (lf 119852807651339)) (node (node (lf 29140078338083) (lf 109956800512054) (lf 29140078338083) (lf 29140078338083)) (node (lf 794701) (lf 107764488110112) (lf 794701) (lf 794701)) (lf 3162395) (lf 123151745449995))) (node (node (node (lf 11074117765) (lf 704566) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1035951066443415636) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3539301)) (node (node (lf 1812111379) (lf 900814488306352172) (lf 1812111379) (lf 1812111379)) (node (lf 106115557171377) (lf 96760244731912) (lf 106115557171377) (lf 106115557171377)) (lf 16040911055) (lf 425995)) (node (node (lf 1279038238836817932) (lf 105560230330420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 118760746303684) (lf 891813891221798932) (lf 118760746303684) (lf 118760746303684)) (lf 1810621) (lf 112155286749195)) (node (node (lf 126455515504774) (lf 123151745466422) (lf 126455515504774) (lf 126455515504774)) (lf 1531287650685190164) (lf 3195179) (lf 1008926172358901850))) (node (node (node (lf 221195) (lf 119859653066816) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 1026940568922259546) (lf 65424633159703) (lf 65424633159703)) (lf 57731273482279) (lf 3252619)) (node (node (lf 5704425491) (lf 1116987273641377836) (lf 5704425491) (lf 5704425491)) (node (lf 15235342531) (lf 118760006991880) (lf 15235342531) (lf 15235342531)) (lf 13651122103079349665842) (lf 16644104312)) (node (node (lf 4228128799) (lf 123151745450036) (lf 4228128799) (lf 4228128799)) (node (lf 5167996941) (lf 828753600967917590) (lf 5167996941) (lf 5167996941)) (lf 2105593) (lf 102263910203450)) (node (node (lf 26941055131685) (lf 900825484228100160) (lf 26941055131685) (lf 26941055131685)) (lf 1558297154224209946) (lf 3391803) (lf 102265050841116))) (node (node (node (lf 112710479093893) (lf 126457528238156) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916399583387) (lf 666609712007053320) (lf 103916399583387) (lf 103916399583387)) (lf 8121032805) (lf 3383707)) (node (node (lf 86871553228934) (lf 1008900880974118956) (lf 86871553228934) (lf 86871553228934)) (node (lf 125907571876035) (lf 7453178237092054122508) (lf 125907571876035) (lf 125907571876035)) (lf 2007269) (lf 9328574516)) (node (node (lf 2617548835) (lf 1035953265466703924) (lf 2617548835) (lf 2617548835)) (node (lf 647239) (lf 765696601867157530) (lf 647239) (lf 647239)) (lf 3178761) (lf 109960223342664)) (node (node (lf 130303739076749) (lf 918844282260521032) (lf 130303739076749) (lf 130303739076749)) (lf 14832738461) (lf 3293511) (lf 1035913683047972892)))) (node (node (node (node (lf 1335435) (lf 704564) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 1008918473831350348) (lf 12819226791) (lf 12819226791)) (lf 140752589668568) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 125359358771296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953575599) (lf 738672804676943880) (lf 12953575599) (lf 12953575599)) (lf 893029) (lf 85770967367708)) (node (node (lf 120409073901723) (lf 119852807667764) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 747678904554356756) (lf 1646665) (lf 1646665)) (lf 9445854497302812360888) (lf 126452897726516)) (node (node (lf 10773348923200854310916) (lf 1117002666804314166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839167571) (lf 891820483057057824) (lf 5839167571) (lf 5839167571)) (lf 3391773) (lf 136347495596043))) (node (node (node (lf 13221798021) (lf 15435874358) (lf 13221798021) (lf 13221798021)) (node (lf 3691405347) (lf 1117018059967332436) (lf 3691405347) (lf 3691405347)) (lf 107598678076773038304280644) (lf 3441003)) (node (node (lf 3422740499) (lf 1008900880973856812) (lf 3422740499) (lf 3422740499)) (node (lf 1153027620096901296) (lf 14495776776) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 909361) (lf 12885426187)) (node (node (lf 103914386186381) (lf 981894675969933364) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829979623499) (lf 972886381095862292) (lf 58829979623499) (lf 58829979623499)) (lf 17249001663) (lf 9060401206)) (node (node (lf 58827831894059) (lf 1008926169741606966) (lf 58827831894059) (lf 58827831894059)) (lf 12618104422856248672326) (lf 3178801) (lf 1026943867054456843))) (node (node (node (lf 1269899) (lf 136352327729216) (lf 1269899) (lf 1269899)) (node (lf 1573049) (lf 1117018059967381604) (lf 1573049) (lf 1573049)) (lf 61029808136231) (lf 3449251)) (node (node (lf 5704425477) (lf 9150449846254446313516) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 118760543928328) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 94567060127788)) (node (node (lf 6375596055) (lf 136347495596084) (lf 6375596055) (lf 6375596055)) (node (lf 121509793849541) (lf 882806692101259286) (lf 121509793849541) (lf 121509793849541)) (lf 17249018049) (lf 1026922976333217803)) (node (node (lf 11068532859376786292772) (lf 981890277923520576) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122610245066955) (lf 3522875) (lf 123155772080156))) (node (node (node (lf 7527046280383705464964) (lf 14630469716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816351084699) (lf 693635708220506120) (lf 102816351084699) (lf 102816351084699)) (lf 128108608659657) (lf 10469212171)) (node (node (lf 2214780949) (lf 1008900880974135340) (lf 2214780949) (lf 2214780949)) (node (lf 125907571875973) (lf 7453250294686092181516) (lf 125907571875973) (lf 125907571875973)) (lf 8121147447) (lf 105557411659787)) (node (node (lf 6644129827) (lf 136347495776308) (lf 6644129827) (lf 6644129827)) (node (lf 6375989319) (lf 6272640667264605274138) (lf 6375989319) (lf 6375989319)) (lf 3178765) (lf 112155823800331)) (node (node (lf 8707709976289488486540) (lf 109958277005384) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53332690001999) (lf 3391829) (lf 11543150636))))) (node (node (node (node (node (lf 548899) (lf 11543412780) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 8486511190180933402696) (lf 3154468903) (lf 3154468903)) (lf 15101321375) (lf 3359063)) (node (node (lf 1433745) (lf 16643981396) (lf 1433745) (lf 1433745)) (node (lf 12953559227) (lf 101165002031112) (lf 12953559227) (lf 12953559227)) (lf 136355080077512) (lf 85765396856843)) (node (node (lf 153933104447496) (lf 981879283881033772) (lf 153933104447496) (lf 153933104447496)) (node (lf 1026932878448541828) (lf 5682272796012252938260) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712130791) (lf 5637570571)) (node (node (lf 11476983971) (lf 105558753935414) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 8191120065332397817882) (lf 16040714443) (lf 16040714443)) (lf 3244303) (lf 1117004865827602439))) (node (node (node (lf 7158066364012550996100) (lf 868404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681342992) (lf 1117004865827848268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7181492323) (lf 3514795)) (node (node (lf 3288473609) (lf 15301689444) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 882787994900283400) (lf 1581121) (lf 1581121)) (lf 7315497005) (lf 1026906483658555403)) (node (node (lf 1286173) (lf 1026922976333217844) (lf 1286173) (lf 1286173)) (node (lf 4899528713) (lf 909808493555613716) (lf 4899528713) (lf 4899528713)) (lf 2105565) (lf 102263909990454)) (node (node (lf 125355399856260) (lf 1117004865827602486) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107586579) (lf 7453277332776530870314) (lf 6107586579) (lf 6107586579)) (lf 3277089) (lf 123151745466379))) (node (node (node (lf 581639) (lf 12482953274) (lf 581639) (lf 581639)) (node (lf 1387172460461703204) (lf 123152416637014) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 128108474425541) (lf 3457393)) (node (node (lf 14161191059) (lf 864785690750533676) (lf 14161191059) (lf 14161191059)) (node (lf 6644359235) (lf 118758396182536) (lf 6644359235) (lf 6644359235)) (lf 958563) (lf 1106004)) (node (node (lf 990878240020267148) (lf 112155958018100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 120410282221763) (lf 101165136347158) (lf 120410282221763) (lf 120410282221763)) (lf 16577716415) (lf 123151745204235)) (node (node (lf 102816082649251) (lf 125351439925302) (lf 102816082649251) (lf 102816082649251)) (lf 16644833497) (lf 3473717) (lf 125351439925259))) (node (node (node (lf 42333143932933) (lf 126457259802696) (lf 42333143932933) (lf 42333143932933)) (node (lf 16644571321) (lf 16443179016) (lf 16644571321) (lf 16644571321)) (lf 9076870068535266394278) (lf 3375485)) (node (node (lf 10470203538) (lf 918828887621337132) (lf 10470203538) (lf 10470203538)) (node (lf 55531042054213) (lf 666609712812425228) (lf 55531042054213) (lf 55531042054213)) (lf 1728691) (lf 981879282806915083)) (node (node (lf 14966579351) (lf 136347495612468) (lf 14966579351) (lf 14966579351)) (node (lf 1062970472097464516) (lf 7305793441184017317910) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3227907) (lf 105562176651328)) (node (node (lf 95119232770189) (lf 1026926274868330560) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253801626) (lf 3473729) (lf 1035913683047710748)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 112155958083660) (lf 11879702699) (lf 11879702699)) (lf 6510338081) (lf 3539287)) (node (node (lf 1695883) (lf 15435874390) (lf 1695883) (lf 1695883)) (node (lf 12953559197) (lf 909808493555515400) (lf 12953559197) (lf 12953559197)) (lf 13355938164705535279146) (lf 837755301658050588)) (node (node (lf 85231410240267290920763402) (lf 1026915280154820652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 7305586274501646270484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583272) (lf 9328836660)) (node (node (lf 15235113123) (lf 105560230330422) (lf 15235113123) (lf 15235113123)) (node (lf 1071978770998051014) (lf 101166075904032) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3408153) (lf 119855827861588))) (node (node (node (lf 2483134469) (lf 13422362678) (lf 2483134469) (lf 2483134469)) (node (lf 97318457409680) (lf 136347495612500) (lf 97318457409680) (lf 97318457409680)) (lf 15369789603) (lf 3424613)) (node (node (lf 401425) (lf 16643981418) (lf 401425) (lf 401425)) (node (lf 1441187619047604256) (lf 1044917583901540360) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 130307430383788) (lf 1116978477548142603)) (node (node (lf 18143888187405) (lf 981890277923356724) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028745) (lf 828753600833699860) (lf 7047028745) (lf 7047028745)) (lf 2007229) (lf 109955995058187)) (node (node (lf 95668720124038) (lf 7114227766) (lf 95668720124038) (lf 95668720124038)) (node (lf 1531287650685304900) (lf 909835988728627270) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211559) (lf 126452897726550))) (node (node (node (lf 9740205138888510980100) (lf 112163071557696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307680279) (lf 126450951569494) (lf 34638307680279) (lf 34638307680279)) (lf 9003056068993060733092) (lf 3424627)) (node (node (lf 12013756563) (lf 981879282806997036) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 108863999754248) (lf 15235326147) (lf 15235326147)) (lf 811091) (lf 15033491552)) (node (node (lf 990895282651824268) (lf 1117004865827602484) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 981897982089117834) (lf 1044917583901622294) (lf 981897982089117834) (lf 981897982089117834)) (lf 140753998954686) (lf 918836583665713163)) (node (node (lf 837764100167843978) (lf 918836584336949306) (lf 837764100167843978) (lf 837764100167843978)) (lf 52232909840411) (lf 3408183) (lf 136347495776267))) (node (node (node (lf 95118293082253) (lf 119860458373196) (lf 95118293082253) (lf 95118293082253)) (node (lf 1414164371814629402) (lf 909811794976522266) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7047274597) (lf 3473789)) (node (node (lf 5838921751) (lf 9150503889449974857772) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 6125012663782550487052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 958549) (lf 1116987273641295879)) (node (node (lf 53330676293661) (lf 1117012562409111604) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 972888580253368342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3482023) (lf 1026926274868150283)) (node (node (lf 97318390243469) (lf 9150593972437638709312) (lf 97318390243469) (lf 97318390243469)) (lf 14832853149) (lf 3178821) (lf 981870486713974812)))) (node (node (node (node (lf 1335431) (lf 13422362676) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1026932871938097228) (lf 11745452199) (lf 11745452199)) (lf 123709958095064) (lf 3473755)) (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (node (lf 35738356244527) (lf 1071938082556772360) (lf 35738356244527) (lf 35738356244527)) (lf 7315742821) (lf 85770967351324)) (node (node (lf 102814874558611) (lf 112155286749236) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035937878814244998) (lf 7453178241490100633620) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136905775325369) (lf 119856096297012)) (node (node (lf 29140078338053) (lf 981894675969933366) (lf 29140078338053) (lf 29140078338053)) (node (lf 794697) (lf 108863999754272) (lf 794697) (lf 794697)) (lf 3244315) (lf 125351037141003))) (node (node (node (lf 13221601413) (lf 14630469686) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 123152416637012) (lf 3691421747) (lf 3691421747)) (lf 59930162520101) (lf 3408231)) (node (node (lf 3422724115) (lf 918828887084269612) (lf 3422724115) (lf 3422724115)) (node (lf 141300197695665) (lf 12348293128) (lf 141300197695665) (lf 141300197695665)) (lf 16040911023) (lf 1138740)) (node (node (lf 1279039888305586188) (lf 1116998268757737524) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127556839325892) (lf 1071957876316946452) (lf 127556839325892) (lf 127556839325892)) (lf 1153055660864929980) (lf 9060384822)) (node (node (lf 1035923583015338118) (lf 125351037157430) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 47834326425623) (lf 3440941) (lf 1008926169741606923))) (node (node (node (lf 352267) (lf 123158187999296) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 9150621008329054142554) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029942616103) (lf 3375481)) (node (node (lf 46732801122323) (lf 864785692092792876) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161633475) (lf 891820483057057800) (lf 14161633475) (lf 14161633475)) (lf 2023669) (lf 16643981323)) (node (node (lf 6375612447) (lf 125351037141044) (lf 6375612447) (lf 6375612447)) (node (lf 42336231399437) (lf 972868789043773462) (lf 42336231399437) (lf 42336231399437)) (lf 2105569) (lf 102263641784378)) (node (node (lf 26941055131661) (lf 918839882871832640) (lf 26941055131661) (lf 26941055131661)) (lf 1558295504352788506) (lf 3440955) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 13691076684) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911276715) (lf 675616911396012040) (lf 105015911276715) (lf 105015911276715)) (lf 7047258185) (lf 1105931)) (node (node (lf 10134634630) (lf 94565114216492) (lf 10134634630) (lf 10134634630)) (node (lf 125907840311491) (lf 972862191302819852) (lf 125907840311491) (lf 125907840311491)) (lf 2023543) (lf 102263641554996)) (node (node (lf 2885984291) (lf 125351439925300) (lf 2885984291) (lf 2885984291)) (node (lf 778319) (lf 101165404782618) (lf 778319) (lf 778319)) (lf 3227913) (lf 1117002666804314119)) (node (node (lf 6936768500368374268044) (lf 9150503904843137646664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1826911) (lf 3342667) (lf 85769021194268)))) (node (node (node (node (lf 1597579) (lf 14630469684) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 9150593979034708475980) (lf 16040452263) (lf 16040452263)) (lf 140752589652184) (lf 3342687)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (node (lf 12953575583) (lf 747680004065902600) (lf 12953575583) (lf 12953575583)) (lf 893005) (lf 85767678558219)) (node (node (lf 6862900449933387776138) (lf 123151745204276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4899528773) (lf 792714901499150356) (lf 4899528773) (lf 4899528773)) (lf 9445854497302812229816) (lf 136348502523956)) (node (node (lf 125905692565667) (lf 112155823800374) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 1044942872669356064) (lf 6107603027) (lf 6107603027)) (lf 3440925) (lf 119855827861590))) (node (node (node (lf 1105927) (lf 868406) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 136347495776340) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304280612) (lf 3457387)) (node (node (lf 5570224147) (lf 1026915279751774252) (lf 5570224147) (lf 5570224147)) (node (lf 5033730115) (lf 127550328406024) (lf 5033730115) (lf 5033730115)) (lf 893033) (lf 13422878792)) (node (node (lf 121506572230797) (lf 1008916274136809524) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979639883) (lf 8560181044298291658772) (lf 58829979639883) (lf 58829979639883)) (lf 17248936159) (lf 5771804683)) (node (node (lf 58827831861283) (lf 119853881704502) (lf 58827831861283) (lf 58827831861283)) (lf 12618104422856248672278) (lf 3211569) (lf 123152416636939))) (node (node (node (lf 1400971) (lf 112163608428616) (lf 1400971) (lf 1400971)) (node (lf 16644571321) (lf 81371712356360) (lf 16644571321) (lf 16644571321)) (lf 65427854647335) (lf 3506553)) (node (node (lf 5704687637) (lf 900814489246040108) (lf 5704687637) (lf 5704687637)) (node (lf 46734412128323) (lf 999907975236206600) (lf 46734412128323) (lf 46734412128323)) (lf 2023635) (lf 900814492534374444)) (node (node (lf 10671579287) (lf 119852807929908) (lf 10671579287) (lf 10671579287)) (node (lf 112713566560397) (lf 891813891356016662) (lf 112713566560397) (lf 112713566560397)) (lf 17248821441) (lf 1035930177937129530)) (node (node (lf 11068532859376786292748) (lf 1008911876090396736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 122610245066907) (lf 3350935) (lf 136349911810076))) (node (node (node (lf 81605370723245044590002182) (lf 15033172052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855787295844221098) (lf 81366008102920) (lf 855787295844221098) (lf 855787295844221098)) (lf 136904835915977) (lf 10470121500)) (node (node (lf 1543675913) (lf 1026915279752052780) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311429) (lf 882806691430170636) (lf 125907840311429) (lf 125907840311429)) (lf 7986798679) (lf 109960223064116)) (node (node (lf 11208532131) (lf 864793387331960886) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 6494019610548032061466) (lf 7449731143) (lf 7449731143)) (lf 3195149) (lf 112155958018059)) (node (node (lf 8707709974640019669132) (lf 1117002666804412488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332690001951) (lf 3424597) (lf 11543167020))))))
set_option maxRecDepth 524288 in
private def p18190 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e4136466f860a12a45f2466b848e170c2f182aa8cd3118c18d466583ea07cc29b466385920c520fdc56d0b8107de0fd853303ed197617c836689b30be425484d908950b3e30684d482cb059407c42cd859e0b3427446558aaa2f82017c205014600bc0ed85b08c9f030407a4649873e0b8c1d7464198860c3a2d8c053188102860228c3280d713f42d84047814201aa001c047000518fe2798be88c7300e40d1404f8082013a220c4ed0881110e2768442821f0154087406d80a601b2088c05502210c3e023830e80d3014c0344311808e0c420d6c045035906ae02281aa868301641a0424b89e2092a124c4f104910936278824c876b13bc1da43b389de0eca1d8c4ef0761091e27882468a2713ac28943af89de0eba222c4ed088910f6276843c887f13b421f462f8cba193a305c65d0c15189e32e862e8bdb19ac334459d8cd616722b3c6550acd160e33185828ac3198c2b045eb8bda17aa2eec5ed0bb9172e2f685ca8b7717b42dd45a58bda16922c9c5ed0b25189631386248c33189c30c460d8c4e1832301c6270c0517e631385f88b47189c2d146318c9218fa30fc6490c6115b633a856c8c3b19d431c45df8bbe187a2d5c61d0b55169e32085a68acb19942b245a98cca16a2290c6730a4119b633885208cd319a429046538cde1482328c66d0a41135632984d48c97194426a456d8c961352004c56d001115a62b480088acf159c00445658aca00222b0c561001106be02581ae8b6713c42d94c0980be3022601c05f180530062798c00869301841a4407d80b601f2226c4f508990d2e030834a8367012c0d941b1809606c20e8c05f03a1072602f81c88397017c0e541cd80be07320e7c05f039d146e279851a80f7016c03d407980b601e207ac04901e9112e27a844a88a713d4229444f89ea113a228c4f508a11476279851c8a3f13cc28f412180ba048208fc05d023d0c5e02683168633013418c4bed85a22fb20dbc04b036d30fe2ab85368b7312a429b41478c9216e207cc04901f105160a38535028916d661f85b498bb12b41b3431b809a0c6a1e5c519079517de2ef85f68b2b198c2ca4c5b83fe31660588230985f012c617417f82fe087c61e4bcd80be2f3262bc40f02e50e3e1c7809c98ab0e742b545f18be215d21a6c06106990d3e030834e98a7022404d822e8b0f140c2b541b5809606d22bbc089046101fe03f85870aee013a2c5c58b00fd31460428097045d160e2c1807e986730cc0d5464d8cd6193426a4c4f85920c0a61dc00900fe30ec2b240fb809203ea079c0c101e503de02480f6989b0acc11845858b0a01fa3fbc7f70561312e1d083f907a5311e04b8c468383015c0e04c49842607e22eac66b0ba9311e0428230987300e407447f78bfa17923f4c7f712b6036c3f447f781b2037c3fb41af842206ba287c50f179f148432c866b0cd1196e02480c101ed1446275839f0a21184e33586128bfb197432d45898b1201fa2fac66b0bf9174e2788239049116ce11c82468b6313ac11c826f0ba619d432b850e8b5b0e7c2b540f380920594079458d8caa16c22bbc6550aed03c6021807f0b1a03c22bfc6750ba515f6332857e8ad713542908bcf0c95158e26a8c390c5501ae0a8812b00fe01ac2c186630af9000e2d685b30ac615ac2ba85f5000531162c3807e8007000c02745f38caa17ca621c5b30c3a17d2620c069044e15fc61fc6650b7d16362c686550b0d000e001830e987b012c0d745998c8216622f8c6630be130ee3328584824701740914c398cea192a0d4c05f03512fae0308bea986f15ac2d9463b8cd618ea61ac213016208ba619c5b300fe15ac2c441a9843207320d2c1a5002206a22dec22700fe16f433185829863012c10e8c2f82fe06ba323c4c50adf15bc3234c2d809a0b2418b4667802600940d145d18cce1482092c05d024915ce2b985d0984330842e9418b8312062c2744571851e302a122c0d303260912288c3b10c0614442b8865e985705b42084c29821a04c22e1c66b0b85309e277839d076130960b882ac8b9b19d42e64c2382de0ab2610c6750b812fbe12485c58a422fbc2e24c1f89d6144260ec0ef04b1193e32784d49837167c2ffc65d0bfd184630886750b353066282854c8b2315c42c84c178bf6305633a8610982717ec303c6750c0d30461408283047e072a607c59f181b19742e24c0b87ea301a604c18f0436072a603c07102952f6628180ef077d136626c8bd8980b0a3c29b4c03842e072a600c5550a392ffe277839d075d2ff6007802306052fee140828500be060410c81ca97f30a6c1404bdf85a22f7a5fbc28905092fd62ac8bf3851a14da18ac04d062903ee0b380fa811f023c04a802697e314843178bef8cba19b20c2c183030a13a25f6c04d07060c525f5c385069d2fa6026851b0a0e0c6a5f3c0c707592f961f8836c97c70fc41b84be189e6141428f4bdf80c20e0c1a44bdd8a420aac334866b0bc52f6e1fa82910a6d2f661478bd787ea14da5eac33d09322f4e1e88bd18a4218445e7c6750ccd2f3610d81cc9797126419e848e97931964316c66b0c592f1e29085b90c9219ba5e2c3f10a6d2f0e19e83d6978313ac27d8510977f13ac27e8510977b13ac28884cd048d2eee11d829504d906de0c38217036d2ee61fc8bb787420f42286c4eb0a192ed61c98397143d) (ReplayFast.packedGroup 6 0x1245878101164900161938a9300962a0c0248a7b150e025401f8a7f02a62a4459c85f106ea0c9418f80ad0a32001418683b7077603c40bc80bf00a6016402a8a75151e29f41f08cfe82f3012c54180930106082c1028a89189a2a1205fc1530b1230dc05f40f195222a1c28c804b1506297c0ba817b017a2a0431586570892110428687c8817f03bc0d640bd82f605e42b6400580962a0c0248a7b14be00fc33d87b1041a09441058253188a03c42f98005017a02fc188845f08b634ca128cd31152d083622e820d188a17cc1888005058e0b14078825504a234ce286856d0cad34c62a48a889a5f10ac2264d2d890e12142158450972b024c0418487095608ba023c055008d099e147826696bb2d740808b949a0f11246834b4b809a01245a580ff164934ae256807706e134a6048801502422f5c0924d278cb2170c1234d2597562b3a2f8c04d152a0c945464001800e00042f84d23809a01245578325155130062828c009a270a2c6894b39809a348c193832d1671348e0268a8d063e2a2a68bc0491a2d2eae193832d1755348625585369a3f037c1da4d1d88fe0ce2335c2370cd5346e0fd8246996332c438782469a0b34143654d17961a345c54380491a3303f45524d1780922adc586cd170202040c5864d17964203fc5a34d15802a002c0744b9982022e6265ac2911969344e1f7811b029134462e182489a1f024c04182308ea31d4406f86f69a1b0fbc29b4ce599ca174a5afc04d00922d7c5678101172d342e026804b1a1310ac2344d078016005c0d34d058d721acc3638c13873a340c6098bd89a07037c61340a1840a0282001c0030355340610681aa99ff0d7c165834899fb0f7c092418b831630f25ebc28b17ad33ee16c84e8860f00ec1834cf98072114267bc6530c62122a30bc6310c2d337e0868cde99eb18742e04cf3821609ba34bccf30d0a037c34b4cf381b6036438241338c2204ca678c2870a6d33be284854a97e7157c5f94ced85ce33a6212843c99c3132c2668ce8996f0fcc20d4c1d8a66149415d4ae788562b9a593c4b3084e122a58ac291095a01dc0fe42fd85ea0bf401346bb89e21aea584c5070aba1472583c651181a091a579c4eb18ed2bbe2fd8607077d19be030805b003e0034337836895d7036c6134ae788fa112a3d4c501084e15aa3d1c2930a991e3621184ed0ad51d56030805d07de0f9a2c1c2070b051d0665b84108e77180c1d7472787ea0db238cc2490b96198460f4717887e1c3e30f85c68e1308dc06c82488deb08dc12446c595d62bbc1298af28d7717142d9469b884a10fa00dcce300351a2619e848a8cff037c124839b99ca09ae1cf83b0803709ac00d87270dea1cec11c82490b92180c613874084d709ac06d80d90e1109ae34480df0d35006e1cd801b001a0394670805f00ba1d54384823b049217042e6878d0a0603bc1358258873719fc35d801b001a0394046801d187a33841cd823b00be017438782490b821b1413580ef04a61e8c0868b1484d72c241358b068e1f017438b870f021a03bc58346c5847617342bf826f021a1e8c35bc50318390e6e030805d0d8a0fa41cd823b19d21ada362c23b0036003407283eb07da1b1438c82490b92180c61387a88d8b08ec35b82490b92180c030805b02da0ed45738b2706ae1b12675c50301de036c1df8c13076133a61d88ce7849233962e5860499c7016c00d800d00ba03a40a24ce18116006c07a4cdf893606ec139848d0c621762323c6470ca53376329861f0879336e642848c99b313f412c8c1f0ae6198266bc23917dd335602d805d07e6052a648cc910ca12be665183ae8a1f13ac287412d825a2be2669c03700f93346440886b05ca2182667c49b037617442bf826c831b06340c784e8999b14a4291823f09d2063c1424ccb87160c62664c20f045d32c624e8cb0998f0e7c1e94443884a110a662c5b5013a01741424cc389d633065e78bbe997f08945ee451f84ba147a65ec32d16d132ee0ac80bb021d32e61cf8bd4996f189433645b580be086404e4233819e04920e0c203044e16d40e040c982be032407a422d8466021c1164cb587ea01dc0a74cb3905211d44114cb1884610fa657c3f3083103b62ae853681cf03b400780e6995b12742e84cab85260ae2654c6270c790c26278865286030c040098308994f00dc1af82cb0605329611b85cb048d328e301866c9943125c63d4c9f8936174430e848e993b194c31884908baf175c60685d299370fbc64cc11b07c9325e2178026992b180c32f8c1e9927015402c8c6b073e1854648c5ff0761323e24d8490991b196460f4c8b851214da644c22503bd321e0708134990b18c43294c8385260ab2640c57f0b3531fe2e882390afe09ca63ec23904e531ee02c805718d931e62fe863c98ef2f3c60f4c758a8e0a02639c05500a631c60b7813298df312c30a85fd183d31b6212849098d70e7c1eb4c698a6614d41b34c6787da0fa2198c2c906620c52632c03700f52f8e1a6834f05962f8a582c039034d17c618785f1009d2c0e1f9814e883b2c1422e8b02882f1074293841698c7084c1174c61806603a216ac3cd08190b3e16783c085a70b5416984e898bf19040d54c43859a0c0a15ac2b50a6d31060b482a4986703d4011831497d30e2418d4be187120c6233ac389062919ce01080e88ce3)) (q (ReplayFast.packedGroup 6 0x118618684608f6b060422847b181c2309a3d5c46b08ce11fc18a47a58126009a20ac3c308291e0e60682488edf13ac277895c8ecb303437a46ff800a1bfa38ec4ed0dcd19de23b86768ddb05bc09846eb8a0a153a373c4970dcd1ba61d884d304911b9e2128c9c8dc3127452e46a3979e144a33dc2e70dfd16c62378cb08147028c2d842b5892e0ad2337c3f10cdd19de24b8cec8acb0e7467541b387de15920c4c189036517c61fa8d2a8887125c22145bf892a2c9a2ddc28717f103460b180d082f715540bd45af8aaa30620e7c34d0696009416b8c99039d162e29885250a96154426f827b07c9162626783d68acb046c1f3445f8a6614c4220c11b07ca139c142441780aa015c63e4401871a086c04e43c987120cc2139cc0f0491077e35a86d3092609cc0ef84f10a4a016402b83c918f6123c593849109621b442678cef08020fdc5ea87b9072a100c3de44018a4a33bc1fb84ab17aa1b9c1ca84030dd50f26249837589e232120efc4f100b2015c64f805300ae2f1c25e81de84e713c4292849300b2014c02b8273095612a43c286e1190a123c593849109621b4426885090a9a0dd45e381de86eb0a4c1128765199e0dd2139c3c909e21494249805300ae1e0c25686ed0f8e2f1c0ef82250ede321402a805900ae123c593849109621b4426885d10a1215fc2a6827305361d721e4c3c90d6212b436143c98926015c029819903c216ec278852086eb0a6c3a7432385361532108c21103690c86010800f034d0c2e63c8c1e8007139423440018002000a15bc5570a9d0ad6174844284eb125424f849d144104b62c4812d16f507b623b81ec84cf0c9c188425188e2219a106c86503db11e445441e985d20b9c42f40d181a233f20edc4e9059a10c401341c9830e300a0d5c5590571054e01b80788213015405d8159187502fe251843c814308dc2b5407d88ba3402002c04900fa0c8400280a10173040c5a640a180922ab203ec049064202fc03e8327153501f605f8327064202fc18e8019001601f418183c880fb00141908049017229dc097807d0142034c13380f187ea053a05cc3210092298c53280a1088202fc18e83c9082e0c9469183970a320adc3e18aa30a26196426085ec80fb0c8405f807d05ba0c8c0f6407d8142012419080bf064e2a6c55383210092012c54f8441017e00141ba8d23072e02b46838a9d006205d405c8aa3040a03c453b820d00fa2a6414881290d4503c61cb8005025e076c0788266817314d42978533056901f605c8083009200fc005820d00fa2a641af80b515562a6c1618151187502e60498049002e015c0298055154229dc54c81e904ea0722050c3210b16012469180bf079202846838a9c81430124190858b063a110405f83c902a609446918519000a0adc55180af064a0dd40258a9f007e00c40ba86d50cee1b2c102830d061613ec05081ab0a1a16bc32b865f0aca181c2c880b90212055c1df43c9864e07b2190c0bf064e0f2422f8005088202fc07e84010a322afc1908ab88793117c22085bf0791177e1cf83ae87930c7422f8441017e00142ef80ff0032002c18285f11a16145c1e445f180962afc2f88459156517c63cc80df0e39177e07e80048b7f146420045a9834611422c5c327017d117e22f80ff00091626097812915ed117e00280fd1579110600280d31a2d105e00c800b06c60c0a200c31d07910f2e11282b086230cb41978bb2817f001418880d3169602fa1dbc49d0a410e6614581488623001408180be84cf0e5c351420d8122020c00a800b027a083403c41ad81fa2aa205fc04d000a012455480fd157500161cc80bf009a06b405f8399000a01341338ad706562b82133c32504ab0c7c56d40058622001418e83ca800b0e6405f804d000a06b656780eb863e2b32002c399009a001468a8a8c800b00141fb80bf04aa06b40754255802a002c1f980e5167107b6024831f154d03ae05f8399062207b400280eb187d07b600a800b01d229820d6c5250a62106a075c04903da06b453d8aaf01d6146413341ed8642345454541ad8772024c00b83b70802105c54a8a7901d607b412a828b159607240d644178a6a14bc299800b002e14640d18bf304bd1006005801703e6068a1dbc3b90a660c741db8533152a2b0c22982550dc61c2c0cc87aa876f14646964399865a013405f832700922d9c0808b9c858b10ac22540bf863a00640058303002a002c07480be856f2e5415acd0f02f30adc15a40bf800a02fc1be82c500920c9c53d83b902f2103c53f4179876e0e640bc43b780a6016453a835f151d05e60bc804914f6057401f83b70b1502fe68a80be877706ec5dd435d950e0c9c59a42c5800a2d7c1ae83f7064e2adc20782c50aae106a162c049058a2a921dbc5df08010d7618e8153000a013400c800b0a62149c18183f107da0d7469483b7064e2ebc5c583cf0f6a103c5cb43b78a62006400583030a4e054c1f68d2906ba0fc45688ab1079e1ed42078ab6862300141fb804d082e0c445d0840f0d9d0c461fb8417064e012455e8aad081e0b161dc87a484ab0054005829101c907b60f6863881d7005400580ea84a7155c20f42518032002c1f88302841b0a2408f41d78b5216fa0d6cac903ae1b8a0bdc5050a35054e00c800b09ea0c12002cd15000903c614886e8800b001405fc04d151a) (ReplayFast.packedGroup 6 0xbac17182df0c0618642e5872f0e5a266c46483b117862f5406b83fb021e165c5de8a65832a159a4c9c99311da348c4d049939326234e24988d309fa29924c9cd23072e264a4ccc2e309fa2662324cd3706be1922529ca53151e27fc1c88a14951f28745478d2307222652547cd23133d294e50e84f1147233044d64a05940a0e4450d48d394a6129c24c88d294cb0e7c2788237183e19642e185f50c9a091c2ef842114c9294e4d2849b1195266664a85de8b33043c2b4c5990ad11926278866d0c06348c4d189990c9226f250eca1d094e126447b4a1d9426126c47348e997a2331a3bcc34717f611443bac53102911dce5cb8d5911851b7e50f81c714a62f0c52d45a9873e2f0a266c011004a0c0a1c7c5210b96091c2668c7686bf0d7c24c849b11d10d7e50e84a712150d1e272842f19c10bfe0748398838f294c1cf8a38831f1f241fa84a90516063c08d81c70a820a0414184e709ca090402f83e9068e01d417f8cf90299071e254835f0365063e3e483f5095213d42d482f705f20bfc0e38be70ee61b7c6a78d53071e00840c781db09091dce02d806106d91b7e3ba86ff000a1dcc36f877909f6126c59341c7838e1f242ac825e8a730e7457c438f8516353c6a9827f0a7a2a3a0e3c5a91a2e0a2c17b82ff07ea35343e482f91a9e354c54785090a7614f429c83171aae09fc08981c701e201c4653838e951f00841d68d388323005c0c881c701391ed602e801d19c116a61fa84a9151e16a43e483f509520a2c1b88d2900b601d4270853d0f6a09fa694c3f509520dc4694805b00ea34e46a94a8f951e0d9a3dac7b50126071c6a94d298516138c27383ad08a2045c5fd45a9804a004c21685a88117141414d8d3b0b5e0e34206808b1a5135961a68d63870a0e1c5f84d61884e12cc246491b89fa13ec48d4d5f87f2259a6aec3f9128d356e23c88168d4713ac3514d59894e25326abc2810506017c6a74d5580ba017c1414d538516353c0138d51822e33826a7c23f0482009a6a6c05d00b605326a0c2830502017c2708d4097df13c45f74b35966a34ea6a5c29b0571352611289109a8f27044dd89a7139635161fc8bd49a53058c6944d438aaa147a4c5c8d1197e262a6a0c559053630441418ccd843615323d2c4fb09fa26d21a3c11b05161f241a3853b0a8233343d28c109a7f026c2064d3d84fe30242744d3b8ab20a6c2a74d3989ea08fc21784e89a6f287c1c98a089a6b1254250890699ff125467f4d319a62126424d88ee9a6324442538a2691db12544764d2d82162f0a59bcb37089d11a623484671a570e2c18a4d29812e05a46084a79895229e23e4c4f509522f5a2dbc7c90b6d301e603809c9a4f034c0a44d2389fa2c9a687c4b10989342e069810b0291341e0c9842b1a0311b42274cff89422442658ccb10291076e28481da99fb170c3044cfb8c2a182c5ec48ed893e12844764cf79766272a67ac60b0c292fc62aa8bf0921f128424e890e94ab13ec59349bf93da241c52a89bf044a06643354cef894619b25cac199172904c60b6813099db06644054ceb92122f3c4e04ce1850a0a0410c81ca8f0713ac3c14cdd846e1c6266bc28303723272139c23701b209cc09a4cb181a61bd23c1cb270ca213343c14ca589e22e523dac7b5039532661d088f0949f2ee4517473b874228ba27cc4f909f6293a319cce90e7618ca64bc39d1489200e0cc8802990b037c1d847b5885e1ed263dc2e915f131e624d866c98db0e7c57c4a77846e1934646458b81be29da22fc19915ed073e298845f039e0e1c2c54c4d83722a4a1dacce707692d2e5a58632823b047415183e509be153a280c2370a0215b261bc497093622fa610c453089a0bfc64b4c1b976626ba1afc28b07da046c1f284e309ce2fec228835f0295306627789b513860e7424d8c9095f313bc57c4c0389de300c3364c1783322b3e5678bbe89b70a2c08d84da9807180c6814bf999ce340a2c9c0ef0c0a164c0824bf18a0a152a5e7c199176708dc12346e785d21264277866d0ca21b9c2fc862706b6076415a444187de0a2c2204baf85ae33ea5cec28701d923ae24b88ea972f126c24c88b689b70f9426d8536972b32942904b8b870e0272510ca21094a128c4764a21921e129c51048eb893612644754b7b806a01ea5b3c70f049529de6708a769697180c1da4b3999ea124259bc193048d2cd627085ba964f13c463b4b2585a20e0c1a54b0f82160f5257bc425092e2fc421f4acf846e349a565c425092e33da564c0e119252b0e60d8c2695670fe43a04aab851a03b2554c4eb09da25e2552c5550dd51dd60028774954313ec63b4a9f841e0742530c49d14c12a76011801301d12a6e1ce862e9533037c1244a8f80322a3a54bc4f30ab614da3fbc7f7183d144606f85109527125c6364a8f812a0d3a544c2d9069d2a0e2ab8cee950330843384a7d89e2335a53dc6030c6516261c3821b14f5131e2c484c70992124430b83d68b13174464e8c150b11063e0c78181089929ee0e88025069d0c2e27c830b0b7d29e617c8ae694ef307c32c8a758b8617d43744a6583260b742284a639772305c6134a6188ea1a8a232c47b0856119252fc42308de127466e42c588f60b12433cca307651196283846490bf12f459b47c9981a09323e1c39f18d6305c1d747bd8026069a076c4f301d9))) (q (q (ReplayFast.packedGroup 6 0xa2c2cc862114761b7c27686070ba118863108741067a19fc39784f10ba217b43288c150c4630345dc85ef14562f3c4d4472f92ae254427683a11a8919fe3a089e1125a261c4ed84ed084a08dc1d085868c43251450988e70e5e13c43068c788b331d0427786210b3219fc636866d05d2180c6818a4a8cff1e4c4bb45998e8218841cf84ef079a1414279859902161dec11a867f18da0ba46a289628f270ba4636474191d62882310c39f09de18843368603076205c406f8d5d0e8118864eb8c03125517be478817107f210422d4c98713b60e843c14599867a16a42cc87c30c2a186431082e90c160e7c27785ef082231e41fc88fe8ef7338414280210ef51e0e1fc8cfb18951dee01283ad0319166660a861d0b3117be0b889e70bde2632289c0110042144a3bac0df19cd0fee0a48c6102950d1e225803d0345063e19e8a62821f0e74577408b831e022c4aa808b031e043c2aa87c90f05022e1fd828b01160fbc0c78971117a13bc08d8961073a31e4301834687f7043c3bd818f07f6043c3ba877b8aaa1f223bac08b031e1dd41ca88b68eeb13bc1f7811b051631e4301814901a6309c1ca8946816b12040bd408b81161f242aa80b48bcf15bc2f3408b831e0a2c476810f0ef625c44b4894b12aa0e7c277808b117a155449882250ee91e0e1ca89448ef70e5440c4779871a10323bac5ed17aa178c1fb82ab05261baa066c0cd01ed1dce284854c8e6b12c414985ae8c8f33d45dc4597844a191a2b3c34b0026144e0748148831f043c0c7828b032910a6145808a831f043c282856707de063c0bd83c506be326c21483f71a090d7e08d83ef0516144a0c7c18f021e15543e4835f072a213a1afc18f021e15543e4848108f611b447684f10b2e0d7a2b3c10f0aaa1f240c785670e610bc6178822511e51cc612e8c008e5f283c2fc899e8e5b00dc0a646df935e28b42fcc3a10bdf0fe45ec4599867a2f0c1ea84cf07ee122c2588bf08acf11b4240847b11da13c41af85ed0c8a16642b388548b3313c42e8861d0b2e213c19e85bf10b5165e2f686450acf0e544028225098a0e5c25989f286bf0e541cb89f4868f349c1d842ff8022008417f42df804200941d6418f821e0a2c0c781958722046c045418f821e15543e4835f051622840c783ef023606544d688d101be30620c7c4f10aaa1f241af866d0c3214842e5818f0516159c11b824703260b7c438889518da16a416e810b068e113a16fc4f10ba2187433686190a42172c47a8a1113be28c4112833d17ba16fc1498a35154a10ac1fb8b0f05bd159e4d689a3137a262c1cf829317aa0fdc552456181be2fe2289c4e70756338400882fe88530a2c671811b068e13d42748d3904820bf40a48c39089d063e2aa87c906be13c4236848108f62284438818f0bda191426283930966281a16fc237176609240c980d30eea11320c7c80b044a215a087c18f05be043c4a7839512e5043e0c782df0ede23b408783950ef50fee1ca894c821f063c16f876f021d0e4614d8d4085bf063c14580b502360b7c1c883ef072a34c40ca89a687230b7c0c78d3109e202d408d83ef051619446068cb113890bae1c2834a832b08dc0ca42df816a063c476811b07de0a2c6938782832b349c5f740b5831e02d43b78773032a264c4b74195816a06544ae818f129e25cc3b7839f12fa357c5ea4195831e02d43b7810f072a247a087c7731542258206bc0df04d502d60c782eb016a035c44d40e3846e2fba06bc195073e13c4698866d0c32180c63683b101a6035c07188af0852043c477833d1772240a087c4f11a6219b430c839f05ba0e443288c0d0516049c13485130f5215845e182df17aa042c02a83fb021e165c2b3877515cd159e3e685668ac32894215847d166d144e1cf8d46872308d411b83911a5a269a214c2dd073e13c46988651181a19b430c812704d2287c3e287c1121a1b7c16f8bd50216056c1c8810f046a091c5328596832b13c4698866d0c3228e451f8a15067a293a05ac18f016a23b46918b2709f626ca05ac18f05d602d41cf84f1063a0a2c469866d0ca2348c63686030c3230342fe82dd0762034c06b80e3032a10a40858347072208d4289872d048d13e60c9844e88530e7c5e18c1f0a262ef468384f885df10ac227419585ba0a2c21a88cb032a042c1a38bbd0e5a144a0cac7310e6a31ac15f82ef0bde15840ca8bbc87230a2c3bc435b87ee153a05aca1d016a21ac442833d09e219b430c8bb91a4626a2178c171056102d650e84f1063a049c21a82690f2a1e4c47a8a3714220cf433686510bf2186460689ad046e13f41248247032e065405a84cf074a0e9c64e856103b217bc178835a816b2f543178bc302b610a405a859885d7063c175872f127e253c1c88942927f0bac0c7893f0e5d264e660891c927f1dcc3b7891f0722330448a491f8ee61dee66089168eef2efc48c472f929624fc48f897312aa26644b442eb831e0baa324c3f707a10bae0938a530c920bac5028d3109e214842e5866d0c32180c093872f073e13c413483b118da035c07182e305be26743bd877711ca28345ea8bc307f6043c2cb85678ace06545d9472f976a27da396c1931a010bae278899305d623b42f68659177e13c44cb866d05c6180c1d784cb164d0bae4c988d3073e13c413485ed18da19b42908d230cb2) (ReplayFast.packedGroup 6 0x187426281d50b51002605b828b03b60e4408d800909da071c3d2823d148e25844da8a41092e109411b85ac847b076c004828b0722046c05b81c709da0e7411e82b505f6270a15ac4ed05c2109460b890a847b002441041c789da023c0458a5b149225cc0e389c5032a10943e640b78516076c1c8811b001213b40478a37147223d45148a31135a10943d283a106262552004c1db05160e4408d82b505b6002405b823d1202305c4dc423d89da125c212823d073e0b8446588cc85c313f453b423d9a4626ca05bc28b0722046c08584fb18de29542528497120d002614583910236042c14d855909da246c00488bb12ca257c2528425073e3234309863b0c9a0f4c11a83f704fe15440dc84b109190026637896d123a125c212839d053613b414587110e2a2efc32c85f50c76193461383af046a08f405b82e905c20bb413f8009037217dc246849106f60d0216dc2b503b60a2c1c8811b021613b4047808b0872065416d8903172a26ea16dc39d09da143c21282db14b1143e328866d0bde186462589c08873259c4b78923073a1e0a15ac1db05160e4408d810b09da23ac15a843911d613b455084ed11e22e544d4443992a6254462586150bfa1dda15ac28b0722023c4688a2e83b7076c15a84390b6e125c28745b79216305c4e1450f89da19445508c0d11fa2f3c4da443983b60ad4276897112c20bee24b8aa0856b023c45141dd873a109424b84ed0f99076e045819509da298445e81dd09da023c14582b50ca2303467581db18da109421c8cf683b713b43288c0d0cda180c675839f0762034c0ed8bb30bde066448141db83b6351c08583f502910ad627688c512ce25bc4be8c7907f216dc3018619198e253c613810b07ea349a0eec50f117a023c145811b10de0ad44e589111a9208dc0cc866b03ba091a15ac08f117a21bc27684250ca2303431382b50332240c2ef88d4856b023c45e82b517660bec4d3486f89da248c4b3897d0a060e742128af90ad60ba411a88d3129d143e0458195117a2414276886f0a1e236446d88c709f60e74212823708ea34ca287c4ed08ea143c22f84fd131d21be48d886e920b22f4276808f13d227c449b839d092e109432885ef132123ae252849711ed232e23a845e917b023c45e88cb11af13b453048d38236234a465c4ed051628bc47c895d094a0664468822511952346085811b05b628ca465c9b10cd62ecc0eec2930b8e0a0c0a381b903b922f64f289db125a235c4f184fb0332129423a850d17921a6a437c4ed18ed076e4e588d51376076c4e047178a0603bc43783d285e31c5c0bd408f85e2023c045889c8dcf092467e83be85e3023c17889711386242c0cc84a5046e13b4583463582261b9a316c6350c5a17ac322842985561cd42624313833208dc68d42f1862610a417848b7851600846a848a1863e0f020fdc50303f62eca315c56d0c561a6a373c5550dd61f0c20642f1811e13b424b842506261b9c17888bd120a234447e839f0f9b17bc32842f1811e0bc4387c46d0e610bc624b84ed08be0bc449846e789da28c44aa8a29135a1b9c1d08503046e07ea373c8f5179e26b2189c3ef09e6022c14585550a6e0c4c257460b846e2a622f7c2370a0618ba2efc2370a062a6a2b8c571045d16de19e86e68b5310942464591833216dc0f04195892a243a047c28b032a023a1afc9970b6227ea189c55509e62f5c1fa828b023623aa17fcbb30e1e1a6a178c225197e17b41498645049f343c2d7408f811e155428283c50a3d023e047835f0aaa13cc5eb84f109260bec450810b05e20bfc33686510a4216443018c0d0bd6035c06f8d0302e230940828249049e26ca17fc4f10bbe19b41cf860319090bc617f84f10cda148431285eb02e20ac417882250bdd0bfe2d489dc85f70a2c1fa811b05fd0bce2e1858e811f023c41342db97a2312a0edcc4b0c3231e2047c8cb0226046c02e835f0aaa0bcc0ed8279011e0b6a179c55501360c4a0edc8cb0236155427982fb01160d7c5eb849305e613bc08581db0f860a4c40f839f0c1620523e1c5550b5e0e34375460b8c1632fc45d460b87f2312c30a86190c1631e45ec88b085f7341438983f90e150bce4968171116d076e089811b0f86045c02e855509e6103448f86eb0f9a0bcc17d83ad03b51f3608983f505161f34662431385420b6e20686ea811f090411f8d6305b60bcc17d808e85b7025427284e707ea0da403a8d4f06260b6a48fc40d09722fc2475c8d309ce239e63383610295234e1fa834505161ed467082850502005c10c82a3180d0d16204834507cd232e450835e916f255c4a9895109da2aca450c28b07ea0bfe17f824107f50bfe14582ff19c119ce00886728f87141427987c290df33d41df47cd80e20da23e1c79517e21f061c2840c8f2b0e1c5d7834e8f2731ac30b848a87670ecc53d8ce88e5f06645834717848e11b438b46df8332306a33fc99b11c62e544a0462185ce31b22efc92f131216c606f80e28b330cf417485df0f8618040858631189a0a121afc28b032a0d7a2b3c2370b6114e62828d4286bf0d7c2cc808b0aaa0a2c27984af0a6e0fbc43e435f8b32022c1af84ef0e8214e4336886f0c06159c6018a428acf0ba468f453992d6257c4a4851385d214e21afc28b02360fbc1af851319360fa467084090482159a2ccc08b0e82)) (q (ReplayFast.packedGroup 6 0x83c0e64347837609b20c1c4e503060d1a1bdc16102490d7e1658026868702e45948a9102022c4205cc34301722ab21a1c0fd01fe2af2127c24f11890bfe278876e85e308740d842ed8a1e325c5194115822a0f9216dc239199d093e49481bb12f907ee00286be83c313c463f41dd84860b320e7c03b01d1031e1f98a96818b031406384e8838f097428e41b387de0f8a0d7c3ab07c906065f28be306862faa05bc3f3083d022e212848a802f235c00b406385d2060200bc01700c608d4273800903f6022c05b81af1532022c27685c4835f28bc47c8a3f136228cc1d081b2816f13b44b7897d12ce248c28784250b0d018e05b80628323066440340b7832200242ad828b07e62a5c2498241047e139427084e703f602dc14d81ae816f02dc0e381cf03ba0e7c0f041dd93da241c5018199044a0b9c23b862d0889073e4b2839d03c1071e4f189fd11ee256c4d7822508ee066436f866b0b8e0a4c2b7824e832300242ad828b048208fc27284e10322073c13c81af85720aec0d783f300ea156c2d787c3042a12e411780711606107c0748519002611a20c8c19100120a2c1f98a97092608d427381fb016e07741cf82db038e0e7c21284ed18da194417388df0bde23220e3c1c711690b6e16d839f084a13b4310893b0b0e24520eec42509da077447d88cf05e223820eec35f033207744cb82e701be0bb20eec1dd05fe11dc500435f884a13b44af891d127a0bc61ce85030ac619da0fdc40319350646004828b07e62a5c24984e1046a07ec0c8880683b712cc2304191884a156c27682f10322146c236834512a224b448c82250742140c2b685e10c8610a20c8c3c306be076c0c88199044a11dc316869a832310944fc819113290d7e21284ed12a224b448c8939044a0e84281847701de1354316860d114233a2178c4251356254c0cc82f105fe0f0c23b89fa868b06641784191874206420edc9db13aa261c1d0847703b507ee004828b07e62a5c273811b11cd07862768af905ce19fa0edc5030395073e004828b07e60fea0e5c42509da066411b862a83930e8438b41c785ce11dc31940758ab601d20d9c425032313b40fd418185ce27da05bc55707e601d61e1841e802f005c145807500c602dc47c89110b3223ba05bc075002e018c287874109da0a2c0c08425016e148432885cb032216640e341918a1e28bc2f789b0830328fc63d8a26816f01d400b8063051625742cc894e80eb005c3a081b300c628cc52285131435018e145800907e612bc54b4017836602dc00b850506f6143c282808b09ee13b4031891111aa1094050406389da06cc282808b0a42172c2e88c1506f600242ab828b0f6a0664031810b02260f4c1eb83f7067601d416e8181039e2f3c3a64181854209fc10d855080eb13b4329861f15f2110c51f40638012155c14582810a8e32da00bc1b30012155c45b828b0f6a060405b819100ea022c00b88f91806240a00bc08b09da174460a8653028e143c00485570332005c08583d307ee32da00bc1b30012155c145828119c20a14605877b0546005c0dc85b50a56078420280630a960e1c5f240758366002445b828b0f6a13b4279877b068a065427484210392076c03a86e30f9a1b7203ac28b001213cc0ca87b5116e06cc3bd834509d210840898557075e0a840e481db09b601d421980110395076e1cf8c988397042c2ab84ed07e6174460a83d307ae0fdc19d8415060a073a0e4c4ed0332194c30f870f087d064605b81b309da064404581da832306cc0048557116e0a2c3da84ed09e634d43bd8345075e13a41498421137e064446788f311f608dc2818c54832313b422f846d02f60f0c23b835e816f06cc0048557116e0a2c3da80b7073206061c8829b1a760aec089827f0a9a10140e4820f1812072c012818103220eb41a78071075e14ac5f240b78a0a14244be88c5016e25ea1ccc4390012155c14587b509da0fcc248808b12ba25f4462871f0a1e31e4301861918da0ec416e80d30732042c0898c6b07a60cec1fb81cf0542153a248c1b30012155c45b828b0f6a13cc3bd81950216044c1a283af09d20a842108491118622e436c839f09b601d4460846f096618cc2ef879289230a2c004855709e61ed445b81b30ef60d141d782a1052613a40ca84910b6d177e16e833b039d124600b8019009a1c1421984910cf631b22dbc113051600240ca84f303661ed427684db00ea32fc49a80b7126501d60048113051610c46a980750b5a101454480f10076073a2d6c557196d143e1cf873a89b70b3416c81ce89230f0c68e4439836600241f9896f12da30dc4af8953073a155c57c82e7083e0f0c49e43af9a7a15321bdc5050a1229644848a57016f11bc25980b6868b044c2ab828b09be0eb400c82cd05ae073c1a0c2a1199a09fa0e7c55707e60da40388cb7080a02720d9c0090aae0a2c3da83f30236100c1408ce1023a06cc26d82a1002e073c605834501390c4e30b8bc285f713ac55042ed83322d9c22142db89da1cba15ac48b0c2e0f520fdc199046e07ea047c17101de2d1a045c4a5092e2442004c08f0012022c15a84eb05b623fa15ac08f0116002427582b514960b6e0ca8aa0856b13ac24d8cc1124229544db408f8012022c04788a8847b0dcc61d41db8b8a33aa0e3c94f179e269a05bc4a509da17b42e88af70c8a) (ReplayFast.packedGroup 6 0x76e0e28bf683af12ac226419b88e6076a053c0a7040605dc01581d5044e075c0cd42078a6214cc0a541dd87d60fcc09041c18952114a0d9c4b9071a153a0d7c21b03a1065e2ac829f0a9d04ae5748b1902562ca20c3c187115211bc456418788ea11c4452417d830a2c120b3c28f029504be1938b3e80031164000411f82ce03e200cc01907c62a12088c05700aa2bc2084c17703aa070206ec0250046077206ac55b083d0256215847b0899024e0c38217187902461c182d10635023e16582ea8107037c688407f89c60f941f482d905d501360cb85b28083125424f8876807f070c0044031808201fa00cc10302022c2a002c6cb000a3414367840f0061001635c8503000a1b3c0498091007e0f1c682855507ee0ffc1fc854f052603bc00c86790e26345438284ef073a013415286f7023e08ec2e7864d0baa17d46138bff01ba036c06a82c104de09b4088817d0ad1013600286cf1a761bec0478d13009a020a00cc0ef0aaa001468283f70a9e0a4c36783f90a0608dc12c85cf0b8617542fa8d031a2a1e3c37a80050aaa34141fb854f0d2e0064689875080330fbc14980950126024400c826905c20a94085828f029a0f9c08480ec823f15642a78d3b05261bdc11d8258817b0a4c1ad40af8a322d3a036caa5078d013637f804d0bc617942fa85fd17821c7c28c8705066e2ffa018c04d00922d341dc8ba0805b138426f811b19360a2c63a40058a0a1b5401880050df613dc26e876b0e522b3c0c98c1f0cb217d4567876717fe0b7417d8493087611443b64005800a05c43674005800a13dc60f86610bd60ac42608b26800b00141fb86cf09ee137c01f86790de22efc32c86610b3a17542f5870b07fe0fe41fe8713017a0a4c14c82950dee326c342816f0fee02bc2c2857d023e042c63886ed005a04bc1a883cb00d904be1ca8700823f138426f83e50a6a0a0205ec08319360fbc37b83e5047633ca041cc230d090016285803104c2345c00284f701a61c2c66e873c800b02f4367803109ee142c60f86570c0e173432c85c3000a09842708049002a002c5af8d1701a6039404780830ba6150c2a3811f0e46046c1458280823f08dc0778bd904962d8c12d83a306fe05d4289408f80921bec04786f0817b00c4048850b012a10341308083809201ae5b08b9915a500c603586b30b52135c367809501221564018840d0a8e06cc097811f09c216ec27b8509183e197c31286590c76170c27584d709be020c005820718ce0fb419d8bf500f206bc20885ed017a1d2c24d86dc817b02f437a41af8d1e1aa435581af0d01081e60f865f0c4a020c005807b082217dc11b8719017a0e54349411f87b6047a097c4f7025e16a20d9c4d7051e15641f7853709ee04be60f8659092604a627585ec82130d841a5403189ee16a436786b30a12307c32c85d50ab201ac26f82c7006204241f781b307ca0cec08585df0aa20a4c170875f06161d82084c03109ee307c32c85f50212111439e4109846e1a5c38c40bd80960124094812f0d8900c627b8509183e197c31286570cb213ac2db82930a8a104405686cd0062184c2ea84f70e7a1c8c1d08bb9047219c432684890e9500c630385cd0c2617542e184eb007e08dc12b82590bc21ebc3af83a11772312c2e985b30ce20ef405e82c306f200c410381088bc304040268adf08ba2b922dbc5590aa214242ef42c78ab2142414d85df0aa101ae35986cf0b5201ac163451181c21bd2035c3f709ee307c32c85c30bea01ac28885b70c2e111634585e10889185e34b86f48b6f1cf434e82370889144627b84e10122005409085bb0b6e08e428884450d3914461fc80ef0e8501ae27b8c1f0cb217542ac83f700d6144439e83f90e8514461fb855909ee307c32c85d500d603bc3cf85110f1116de3ab83f90eb101ae28484df07de326c1f2810b0bbe1544149806b05c203bc39142e1847209ba035c7af0e7a1d5c238806a858f1b2c28486b30d9e16a427584f707fa0b843a482371782336432b85cd04b60b1c1ce8798858f082c3038005078202f42b682c718bd0b8636783f90b520fdc35984eb09ee16dc60f86570b9a181c1e08617046e096c22d82e08c4302a4027461789ee307c32b86590bea13ac3a185e10ada109c3a545f7872a1cca2f0c4df04721c8c64d868b0f621cda2efc095012612e22dbc39d0d8d16a628286d4823f024400a8cf10a6e0a3c08f459981fe03f455f4587847215b219bc2dd066d10fe2ac843e80eb0fc403a408b892e022a2b7c4970b51158e2af8cb68a53125c67442218aaa088208cc3ef02310ec625583b086d713c455440a189e202821b4c36b0a620da2289c45d0c8201f226dc22b04520272201c55707d6100a26ac03b188512be68182390ee90e4614d82bb04560e42110c5050a960884375449197fa073a230c509096e153222fc40708350d066148c0f0ba5033e2a6821b06820a0c0678120855f0894157444581b21c6214fc29f053a0272221c557053a153410a8c1c8807100c20d443f850e352a21cc16f082110ce24a849f144d10a610081ff0452074220ac453089a10b418143e3820603f455143d3851e2c0a1d8c42f033e11321d7c14f0296030c61c43ad804e045c6ab4399961a2adc68c8a86870f06e4338435f8a52053a107c06106bd06be21381bb191d046608c81ae839b)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc54f8200865301bc04e431389e2161a0abc29b0d7100563aa8014803b0fd42204011803a0042056c0ad02ad0b0621682c085e7015432e41c789460bca067c55b038d025e04b80ce82ff11ec0bf400186520002161c4990625004600882c28a0313c4280415782ae315a0cdc4ff0335123612886a288eb0b3418340f180e203c2238c2a305421232233c55905f70a6c0d9426d87e60f4c061816684a3119c128847108ea09b417d883488eb119c23a883a8a170a2c0a7446788ce11d42858cb30d8e348a233c25108e2330c136c495115629e4020418b89ce13840c5846684a309b4128444d889a07e236ec0e1076911e611b812c85b30b64192832b15ad09b636e842b04da11b46ad847903ae064c567882e84db09b423c8860871f13d425485a884db356c36e84790dbe11b41c7819304da0b7417740dd81ba0c0a36fc4950942238a36ec50b03d91b6604b8d3e85ef0a442c642c185ee0b0201cc0350072053a164c42b1a120b2423446d587e6157c60246cf89562fca128c47904a11b36293814a82570324095444d96f607f20c1c4e503061132365c0e10ad10fae1f585368c6707e431981fc896f12dc25a809c8257030409546c7892a229a362c2910d7f01dc1fa814a8afb2d9456a8101173504ce09983d68adf06ec2b7435982da15f20d9c1b30a990d5663182b8853f02cc14f435386b20d541a98afe86b32eb41ac8b008d73006c14f46b386f6049420382b68d57098c15e468f8a061a3a354cc5b03f11a7606481488d37090c16944018536156469d87790a99094e1f98252800b001420042c3800a0b0a0cbc005032d136e00284da853f001414f43ad800a0eb2107c005041d16d60028d4e8b3b00146ab42fd800a0bf2265c0050b6912360028cc4813b001404e4027800a009a220c59d002d0eae2568bf485570aac0dc8223162909b657c84cb15e508662568aaa835f07440d782190a9907ee1fb8bd281d312c41a5408b867a022a031c28b1a1901264ff8063141500560028441193607141d5400b8a12150c2a58293096209b4268848c800b00140248015001603a41a140058d3600140fd419b884e066a34dcd1504c6345a34bc2630d27157c14782bc8d131264344468f81de08dc373468b87ee2f62342c3cd06911a0611b85608cff12cc413467b852201dc25682008cf30a4425580c68cef126c3d4466b8aae1dca002c3c3000900ee01d872c84cf13b452f425584ce09545704661823e197e0b28aa485f30be416045c58b8a09242698866811714a4654808a84df03c41fa853306e10836137882083db07b423a820c83db07b4434465d80a6016457a4657851209fa321c49f17b91906320840c87570eac1d480268c83155c2a6463b901e089442e4633806a069a316c4a303c1100602f84008c570a6c312c28704fd18860a2814f07de0dea05fc2e9169602fa233c4e109ca119a30bc2910fbd184e24f85d088a714d429984528be7037c2f9443987ee10e223ec47d1a5d02f631185e302e202f461245fd8856107a05ec0bd082117de02d81f6809f0c7402745f399ca09aa2f7cb2b0b322d3a2f3c4ef09e2206a2f2c7650b3d17866aa8c1084ab0c9412a4017886a005a2a2c55f195d06761f8819c894b155c2a2411180a60442067c2a1019d072e25281ca875b0a2c1d64429851a10a21c7c4f1071d171627785c48bbf141c3d5459189e217ba225c4a50b210476205811c888b0f84225431f863e11145d8421d87e212a432e41b5843a06d22ddc39f0cda31b430c835307a1137e00484ad17ad0f7e27384df1a760f7c2dd43918ab20a1c1c8417f8a0e1194684817f1a5d16de23f8b088b5708ec35b40b78abe02da2d4c3f1187d16762568c8a8b1b13d4690458585e206dc13f4431886207422bec0ef020915ee5c88b5502022b12189c33d0626122a2b4c4ef192115162848405096a152a165c385059507a60f4854510e50b4e16983148aa3087462042c38042009426682c30609151666881e905c621920f4c1e919a10ee61dc80db01b225622a1c5090a9d144e5ef83348983052c0198148876706ec21d42f385d20eca082c0d9020a0bcc37a419d89ae0672244c4f117b911ae14d87c2817f0ba405f445386e20db4165c2cb069d0abe11282af0bce1312025c0610096087c5c5444b82c61f02222c31f065a2b7221dc4951ac1107e255845087ff13bc47443fd81ce0e621bfc28f05750d7e293835e861f02c40f18cc8833b12b45f9417582ea00ac310819d0b5615ea10bc215097106360c681d0806302a4018407d870a085a003c45d06fe17cc2c6830f000e01f21f1c5d705c10f76148806f029d0c7e18f832715b104561f78114878f0fd41b343bd96ba2b321dcc7f501be1f9a0b5c16b02e205b43eb416b90ae05ac3ee43a3902a200c42c4255864e09521c1c495025b03845f7412b825a04aa1bcc3f3187d0d6e61384ef19450d2e2768aca866f12b45ed4311894232fa185c2870035028e01480a285b311b419483108007138400142d180be01741448282858f0a1c14142c389523082121c0250046090a160c4a90895086e215821a815f2d340578b46856b02c403d429985322572158c47508e225d214cc2e9129d09be676889c84c31fe40708a3884af126419e82b4844f0d4c2df421b812611aa10bc2d707ba0d3a101c4b10f45) (ReplayFast.packedGroup 6 0x6fa15ac0df05c60ed205fc86d103a21ec06f855d1122109415a888f0a0e146c23680be856b037c35c41b7843e12a45ce8a910d460cb436e41b581ee16e400782b4831306dc0c481b50c4904e609c87ed01be1f8a108c1b504210e9e0dc862a8037355400d437381de0cae186831716da196c59e4321864230e215fc39510fd08f610a873282a311c432b40ff81d6087a05dc4811801010e5988103158d00c60a8805500862ab45b783730061010e0a880550086040405d8ae3057e08f207ec32f065603f4545409596922ae407f8b2280cf16cc4254011885611ec14e8095089e019c0088c3c870f13c424486bb0a42088c0c985dd070e07e21d2c43501b6037c3e842f787e60bda1cdc3c301690e4e1c9821e872f0e5c10f438187361bd2022c0450b050d0620186b28197032c07b42ef88561d32164c1610e7904c62508c8881b3036409842c188f60bba11fc4af043e0e5c43f421f90c6205c417868110c1025623d821f0582025433341bf89e219442e28c0d05ba13e412641bd847e18ca086c4270d11019e283847b0592113a032c33d093204341a083e30ba605542e385c10b9218c460a857f0b462f0c1ea8c7d026a133c1d283a7037a06fc033806509160e0461d4347894219b2101c56f04060d1a323c32d1675190646280df11f117e607189c48bef191c2fc41c188f6070228fc5570a0a0f0c28f45b982ca0aea2c2cc271a3e0b8c431442d885a1142253c4a70ca115ee40887ff033220ea21ec65b0d39043e0878d0285630cac545413981b6036448c40e589ea1b3a019c033018604e4072417f856210f204ac4ab058a02540bf803d189d0336064811f019a0f9228ec6a3049113665a88ac102022e3a191c55906450d56299852506aa17da217c23919bd0d3e1e6834e87732e445628103165e196c2bd43b189da32b21c1c4f30aaa137a1b1c4f50b710aae2ae848109b10a5614a82aa83ff10bc1d8848109990706283851a82eb12ac2e184f51a5e07040ba83b90fd20e0c29b836303fe06e424a843b0c62179c32944358fb2036440d43838b86075c26e828d05120e0a0bac1d709ba07042558d2f076213d40ba828d0a6e1d7c1b1822905f610a20bac5c301ce075c27284ab1a5e0ec40e984350a3a0a242c2873702d605d228ec1d70b8613741c1c25d094614744268829115e221c3ef8755070505d658d8b1d14fe2cac19781748bab0fc42ea44cb8996001432046ff884e1bfa3afc53706c6080235fc4a313e2272c14a89d28b8732d414886bf018601dc1fa84ab06e10aae65a80d30ba617042e1857f0bc60aac33845c589de1712384c3a10b2104de06c870902da04da3acc44906011d0e3a187f0862f0c746168317004603dc373443d887a25e2193c327064a0cbc55d4757801a007c1814755847208ec40847519902321a234c28f09ea15642dc44659502174a10fc42b08f6141c2348c2f0136087c18a8464817b037c53a80bc8bdb125466d41a189e217b20cfc1a1033e009a193c327157d0dfe2ae837e8e9b11ec0eb4441807a00dc22043cf95a22b4c1e78ab08e97157c39b45d5892a1754245474983261aea34dc69b06291cde27a87368e8703844d8407986d231a462e814900f11d062318cca8e7b09e4119458380ae160a0c2c2df030915de04d8576860b003c1824349975e0d221b6c4ed06d91cee41c80ef11151cde2548bc48e67084c2d7472f97c2332c2a542db89e20b6a396c0c9040d0b961728bf0885f12ac217819f08a11ca61f682188e4713cc2aa83368e3f109c66d45b987ea16e238cc4a1092a20321b6c4ef09e2255a107c20f06d904de60781368e2f038444345f78a4a14cc15e45d58676317221ec46f12f507f624e843c80bf017c02d81fc85c3017c2fb42858b861754170415d822e0a120adc85f166505660ac815d168105660ac815b16c11c4e06181ce86e3073c1b8471180ee12b42b1818107ea01dc0b384ad07c22f92387c0250f790b862e98d0b05c11c2e0b18cb688bf155c22f46a3846e08e4415465d85360a1c2ac82ba8a1b090c5d744eb851e3432246c2910d450c4e1ce831284a3094432e848c84a313f412884eb0a1a196402085ec8cbb125432e47058a6a0802157c4a1055d024e0498b56842308441bf44618376333c1018cda853b156414e84608587109c08682c2853f156414f82ba8e0308ec3c6447794720ba450f443d88ee10f22b6c4250ad9165e25085968dc3125437046ff892a12cc66d436f975e0dba37dcc15176d0b9611084b880930b9402446f7867a131a378cbcd035215322f7c165023e153a091c12302c2058c2a741158816045200cc019163e2ad407f8b4481fb03f4553412f825e2a5216cc5ef05b22a52172c2e5147a0b8c1738a2285cb0b941738a148b332ed42cc415d82ba2e32193c327174517be2f7810302022c4a182c02306091bb61cb839310e11bae5cf8adb02022daa373ccbd155916664fb839514110b662cc8aae84ab0b6412a40eb81d63492371cbe119962fc236fc879067a226a363c83301de21ea30fc47b161103ae5d580ea887b13bc329861f05ce10f42678af88d7311bc21180be8d470fbc2c6465d893e26922c5c05f00b607fa2c3c0fb0a9d0bf617e841e8947128c2c388270b1626ba2c3c4a3104e094427e850d0cb2170c30588850947094424a86a28883)) (q (ReplayFast.packedGroup 6 0x24a034c00501260a2c36480690dfa1b6c277805300ae04c42508bc680d3037c649807b08061d6a019c1470261001600286d70146001436b80750d6a00cc00083c30abe01a414680a701520292034c05500a61a0c03486e4815313cc0ef83eb00aa014c06f8c930b0a1a8430285a5190d029e1f88218814b0154029869500d21dfa03ac05500a601d4383403380aa014c0198707014601d634c82730e7100ce35a803300a6015c06f844b00ea18142e5860b0d1a028e147809383be031a03ac00101be324c1e184f30abe161461387a10f5a1a7c3bf84a909d500ce019859f181a17fc03a80e10dd101d6575870c8067015402980db02690016002803300ea024c02c878b0bee1ce2049c09300b21c342fb86f28127016402a8c6b0c2a17fc06b407580ea1e8203dc5d7082d01d638a87911a0618142e5860b0e89010e02a805918d62ee43c54033800a1f143db87a70742015402c83d71042186c2ee841710961d1c2828d3b07ee0722002c05500a6010c0198721000a1d8c20b85db0b4601d43578c870f3901d639080050ec6105c2ec863100ea1f2c65087ce80eb0a3c2ac84f5006100162ac828705360f7c3d980750d5e046c0168c9b022a0a0c2a68391000901d6390805500a61e74034c0e11586321a019c6b50a0a015402c803303be01a403a80e70e4a34ec5ce813907b60f6458b4075806619f402a84170bb6168c06c40698cfa014c09b404380aa014c3e2882100661a9443f80e1190e2b0c3d3403389e61564147803183be3432017c5f91041009e01385b503b500a667f863b17ba2172011c6e10866170c67f400f94d214da003c67507122fa423f863e8003000403a80e7074a001c3e987d10fb203bc6098b1107ee197a003c00700ea00041d280e7001e007415a8838803b0d64340887e801f0ad4410400780020e9407380750aba003c00e88110fa203bc2b28b1107ee03dc00380f8803b157403a8001001e0e9400e83f104321a043e98aeb095e181441585cb050e09343a5857a803b157403a8001001e0e940738d03095e17ec2e6801d0fa61f5407782370d6e0a1c58882930125007603a855d0002003c68186050b960e94073851d050e0d0c2ae80f7036a04aa007c3a501ce1f643638b1101ee03e408f800782561064007808507e201ea000c55d0002070400e80750052001c4088825103603bc108802f0902008c5b880b916ae2c4422c8457153a2db45b9838b0c7d008e07b80f90046026418d8338805f087c1718317061a2ec45b68bfd01ed001e2ae8001038201d4018802f000e220a017c55d0002070410880d3008600bc1f780cd017100be0188069108a20cc11b855d0002070444180750d8e179c017887d074200cc3308b71090202dc11f404380862e4a034c06905360a3c05c80938192032c14040698aba00040e08031110601d4003c6c70656001a019c45908aa0b3a018c0750aba00040e0802f051e0e7406f85611a061a8c11b85fb031220f4051860700620f045ab832b08b2087c2408b70806301d40148d030aba00042f38561046e17fc06f8031094e1ffa018c679091a1cec41b818f107d00be27f8503107900a62ae80010382007403a8819106221d443580df06e6001e05a821e8003007414780750052206400081650192032c1408843095e21aa000c0a9003a00a403a8033054e2d3413a802f03a6206411b88730d821b0c281886b073a037c0418b110b1e173c3048645153a041c35b825b077e0f0418380a502aa082c1be8b690b7a311400082e7000e1312017c87310320694402819916a500a633080a900660a3c093865500ea0a9c5a6802905260acc5ad80ab00d200c45a9802f06862ab405f814303d62d6408480a70b560a142e74031854e195401982b316b6074c0938c3116ae2ab405f820503ea00c2017caed16b6064c017809303ed01a60198068805300cc0148069834a2d4c05b8395041900a6019837f0052074c5a68b6502aa049c1538aad014a02fc0f88aed00d216042d3839502e502fe1a18033003a0a3c2ae84f301da13ac54e830702862da457681e906ae144c5b74029955a00ac0148b5303de2bb2054c01d10620e5412988388147059406480cb050220ac2578832806702dc03a80ef003a20c41ca873a8063028c576401d89e6157405f8337036e06941fa828f01da01d421e80b9065a00740d481bf01de2d4c5ac880702ee2d3432a81d503b22d6c57682b300660d941b0857d155a1b9c5a18b69041202a40158030837f069441f882b0ffe15ec0dd8ba4835306a40e6837e803b1574279801d110106de1fa828f00ea0e74277855d09e60cdc38c80bf087a06fc0db832d01be204441388231026140c1d887550ad90cb60d28b11165a03bc2bd41bf8aba13cc05f8075051e0fd421e801d09be208c41d854501720fdc34741b781a60d6a05fc28f0aba0d8a03ac55d017e01d414781b706c622320dbc87b017e01d44488495103a20d411b855d09e6007421288470be622243948345101101d605f81b707e201d444680e7103a21ec06f8219034a20240cc8b2c836f207443d87db01ce06da03ac0e70fb6207443d8075036f0cb4445407581ce1f6c05f881d10f6037c1f88075036d02fe40e887b106a157443680bf111a06fc448432d81be0ad60b68b28837f037c11b8499056a218c240851b09ba) (ReplayFast.packedGroup 6 0x224c698839d0d961f7c016884d0ba2029c21388ae805b1414698889309c209a4016828b11360fe4065825f0c7608b402185471751032e13485051a62224c270829b008502fe05f84ab0052031c2828509115a0bfc26e8893073a032a068c505115d033611b862f0c7a1b7c2df40cb886619442e88af9181a187416e845103262ecc4e58227134d00a606380bf0a0a142445682ff0196224c67f839d0d961f7c00484690052174435f84270a022102065c0bf0b86141445784950065031e2828886817f02fc28288a8817f14144208237093a141428488ad05fe224c443839d0f5222ba034c06904a902e6376821e816f039c1d2815a816b0b341b740ab89b608ac203819680ff01fc10f40a9951a0cbc59f40a789fe0c4a052c4f10dfd024e23d8507019d02465f784d30ad101fe16c8327065e0c940d68a8c80fb098c21f406584a21662002c00500c901ee20284ca80eb05840b18aa480d314640754067831a0b7c0e8406380c6225c0348505019e11ec4448055103e019c41b4069903e01a4031889680d3015418e8011106e01544448067846e140c077887d073a020c30483c1061a2262031c87d03fa015202cc0010a71015e24d823908c10156251889b103e087c02a82a70aaa141443e80bd0a3e225202ac21f00aa0f0c000885480ab141402a89eb10fe290425789bd1096140c0778d3b07ee043a02ac88910fa15542828d03095e17d4311885500aa0a7442485051a76100414d828707ee058c6098c2b072a17844d087230fdd01564248d3b0db20bea029c3fb01cd012e0eb82fd0909010e278866d0c32312c0858281109900ce42088290fbe11e4443403180ce2082010c717105100562998365040e1c4c0a74005800a005427e84fb0e7d00560028c1f0cb21b4c24a8129000b005400286bc802b0054358805300ae008401985a08043018c02a80530d92321c35a40158062008400a800500aa016402980430e2a1bf434388210e0e0e7c0b781328087012c0188021000a01a43c8887f0ed2010c3088c7280d301540298c871592167c3a28c0d0a21012e2788021002a015402c86a10d3231ac30a8619181a01d4336403180aa0164018859f0b36303460a80690042005435087150f22038437a87448063008400a805500a600c402586a10e2a321c3c84031802a001402a80530d2200c437e404b802a19f402a8059009601a663583d707421e2a025c6c90c36177460a81df0dae13cc02a805300ae13bc64386f317761be414485a90c261c0a010c0210dae005400284030d0e1bf44108c7302de168c2f48c8300d10086002805500a6018c03d80210ed2321c07085e48043018c01081df0dae155403d804b09e6015402c8c7302de167c2d18c0d0bd214441568293154a1d4c64583db07b22de2010c40300f6018c02a805300fa17242d1802080fb100c288887e80f7100c3a38063000a1cac39c8c7301c2167c2ff8c270e7d018e00a867c80970054025868709e2105c2ee80630a4101d63468bb30d3e064c2ff839d0b222ffc210843705ba107c3534063802a1254356404b8096015402984031042018c43f404b80961b5c02a805718e6166c2bf8271052601a663985a50c5210e4552404b802a001402a805300961a42031c751082d014627683b680971bf420b85db0b4600c664387688043321c43f40158dae00140348021002a0022010c01500aa015c2828555006200843788b8716ea103c43f88210e8e1a043d34021806200846b180150a0a13cc02a805700c601d42d78b810a1a12c402a805714da0444028807b08160bac0388b75013a12dc02582150da202445be8b7f17060aa422d85ed0ee101ee3ca824317d501d602a8057006200540108063022215245c481691ac61414028840d07de01d403f8071013a084c25e8b7e80eb01f427984e900ae01545c482430aa22df42ef86d1012211745c140638aaa1414378403180421114552822102c20a92010c0150aaa141402a805900ae00843788b8480430054010855509e604f409f807480431554282805900a6015c3788afc802b01640298057002a00c403d806301262bf41798aa5044200841bd40a389560b12010c02103a1024e6b18063006200542798093022214143918aa505920d22049c06300f600c42c48bf080c701ec018801500aa014c02b806302c605a41798af10b1216ba031c03100f600543e0850509e60bcc092823301a20084274840d00a6016402b8afd01360e341c4843100c61b4203dc3830062359400a80530062016402b8afd05e609ec31a4063883a06c457d4031852213cc2aa8030802b0a4427985550062005403b806300aa015c049807b0f021d6c316871480f7015402c807b18d5024e02a80570efa1d4c316870680f713b430c807b19de1c0a03dc61b0bba1864276841719de1d3a031c01500aa0164031875d0f721c6c20b85db0c3231ac3cb4063802a01ec03b81ff0aaa141402a805900ae35940d78b84802b155403d807709e6014402a805900ae00546b28b8514de079c03182ef0da21bfc3c283950f7d018e02884f300f6155400a807700aa016402b827501261ee426387c6802b01bc039829107de0474031801503d6102414182a10139024e03b84ed00aa016402b82750ba21c7460a879b18d61eea03dc555027e0a44279807583be14da034c0690522))) (q (q (ReplayFast.packedGroup 6 0x101410f84030ab601e403d836680f3021c10f85050a66025c091807b01ce087c03c8013062a01a203ac03d010e01641e1866f003e104c03a807f0952056a03fc07500b20f0c10f83c700f72fb4034407580b2007c20980cd002a04a403a81410cc209741cc407580b2007c20980150806060201ec059078619bc00f8413080a101c201809d007a01c403a8015030101d6038836904de2a745f5403d80b20f0c337801f080e101404e803d00b2146400f84050786087c033833117da1d041b480b1016d019e07383a506b900f602c80e7003e0f0c10f8067079200f2033c0e7074a057a01ac03500b2007c1e480e70786087c01ec3a5014100d602c86610259007e02c83c30ab600f400f830107e2106a00fc059007a19841e18067185a00d42b180e7003d00d602c8505007a0f0c3308bf1019e097422380350731019e02c83c300f500f602c8bf10786087c01e85190e8203aa01ec05917e214141e1821f019e34ec034838b027100d610f8a9d018a34ac0e78068801b0e8c4168859102a159c42d40078806141403a81dd0682142c0904003806a000c006817b007a1c3c00380cb17e1001e2ad8006807b156c0e0839b0dc500d60018035001a00f4001817b0892069c2018505027900d618f8335043d000e1e180030dc6129433180a3001a0f0c00186e3094a031a001c00d0ab6000c1f9829101f20eba001c00d0ab6019c0fa80f9006a07cc0f781e707e2104c22680890a0a0adc1e1821f001a01a43ac81071862000c172407b8022024a033c00d0806141409e83c3043e019c0348301007a0c141f884ad041d019e073800d0786087c03484490cc201fa006c40300ce003404480b100f60fc42568453022101ee02c83c300ce00341158089010a01ec18a8c33153a02ac1f983dc815704b4398407b80b20f0c10f800d010a156c034830117fa073c17b80f5003f04b403f400d80ce08f400680010461003603385050786087c00685310a6a0fc42098bf1003e0e2c2bb806908d603742668440803f14c429a858b047a14140cb8c4701390036006855b080a106a006c3c3043e08f403d800d003e0c54055830300d102ae08f823080f708f4282809d0156311a033c5050ab6019c0fb813f01aa106c201840700f50356059806780b203541f983f10a62019c1e1821f0a0a156c3978069006e31941808bfd082a02140aa406781aa104c1108505056e0f0c1f983f10a6214d40fc84030ab61294177830100ce0a8c08a415f82be0cbc158415f8c8e2a5206ac0d505c214140af8165023e033c2ad85190a0a05a62f783fc82cb0b8406a815f0786100c2ad845f0836101408a803706022ff4255841502ab03d4096c51907f9045610f850500d230cc08a81550271045610f80690dc6141408a8165025a02de28c80b682cb039c10f84b905de118c16c81e9074a03f4591415f8786156c17b806f0e460c040adc3c3043e14142ad845f02b6129425b809d0b5e0a74150825d027203aa0adc21f09061cbc12a41558512025a09fc5310e0902d62018054801f003c05a40dd801e0372033c00f00cd04f600781848273003c34d4137801e13aa09ac00f08e904ce00784d4825f003c1bc412d801e062a095c00f0da904a600785a8823f003c1d5411d801e137a08ac00f05a504460078c3e821f003c0be4109801e0cda083c00f1885031600780c48207003c0bc4101801e2fca07cc00f0cc903de0078bf481b3003c29b40d783222202068c3ed00a9033600780150da9018e239821e80ab128c44d8063112a0e5c18e805481970e2c33440c78e1e0c52060c8a9110e0ba443c4053994a2102007c4f304c6032c5338a710a5a14bc291852b018e040c0af800f0182014a065ca710196299a063c0c714d5032e296852f0a4614ac0818101001e193c53540c794ce040453840bf86221cd42cb40a9837212cc38f40a1825e0c940544043894622ba016c8210ce2212a014c5090a0a128c0638187017e00a420180a1005a14142518509115a031c02182ed09ee138406680df14a2293406581c7033a2862066c4a31a0612bc30085fb0c62140441f8983074e10ea065c9bb14a229340e5890281431414045c4a3105100b625180c70052100c28282ed0a1222b42ab82ff09ee135c37080a1124625e44b78827126e19fc0bf8597118a022c1f884ad191600b2045c2990116253a050c4a30dc222b402180cb01422722065c4a30dc222b402180cb046e1e32065c46f0806128c41f89c1132212cc2cb80cb04ce0ec446a89a705ba18742ea40c78a0a031c06680d110521254014838f0a0a100c1768509115a155c06b88d505ee0a243a18a7d1305035e21382ff09ee08dc280864d0c96170431b86310b7e0cec10e80d71206066c47240d78c2e0a24010851c819b031c0148505017e155c21980cd107e209c488823705ee04b43fd40cd8a0a00a420182ed0a1222b417f84f71052109c20180cd0806270406589a6818f141441480290806141428488ad05fe1374063883f138212cc06589a7071e035c4c8859708da11cc17c899c81af141428488ad084e11a414387f1085e260a065c4b3021a187430940c7846e141428488ad0052100c17682ff0cee22ba05fc505014f128c4434029894600a2021c423084e2972016c701125100a628288290a0a228c06385050a1222b417f8029017e) (ReplayFast.packedGroup 6 0x9c08d827b04f22c540078577069e1c9a013c6c5004700d414d8037004e0a8c15082930046010c045828b0072046c09e81490296016c1944037806a009c2a382a305420a6c01181190086125c045828b07e602d4202815b19aa027403783dd029609e409a826506a6033c2d880d4804f16b401a829b0526010c0458023051600e408d813d00aa055401b813f00c213040134039823201ec043833d092e13b4328834b0c4e0e5407e8489097614a201ac07d004604640218497009606e401c81e503c600d401d805307ee0174085811b07fe1bdc06a405d8516012c01c81e503c600d401181190086109424b84ed00ba055c66b405d827a052a01dc04b037200e40f281e3006a0a2c01181190086125c04584e10a120a04083811b00760172029c0530aa500d608486c5006a0d7a01cc04b00be19ec14583f500ee12b40e282d10d8a00e413e83ad0052003a02fc04b038606e416880430116008c08c828b00a6017408d813d0502139c11a84e100aa054c2a6814902a20cec292809d152601bc31e8201029a3034122405d8232109424b84ed005203e42a983f70ca22f540678709018d014e01181190086125c212804b037212c42768cda8097008c08c8043084a125c145828304fe042c08d84e100962c5402985250241014e2a7854d07ee12c412b83ff01a9012e145827f09c20a0c08d810b00460464021842500961494256854f0a9a0fdc258825700f5012e145812f04fe138427382830236044c08f80230096097c62c86a9021e0d7c2c383988097026c10a82d50aa500fe19e84f10ca219b42e88c0d0c3218742458bcb099e13440dc8bc3048e042c0c9828318921aa2011c4ab004603dc09e8029011e34ea01dc4b109e21c7c021402380a60a2c01d808f00ba12ac04580430046022404c857703f208040dc8073007e0294083403f8b8612ac28485fd096e11f4627821a8047014c14584ab007e008c100403f895600ec0478053007e170c145805d025e01cc037809d02260a8c2ce842d05ea0192011c28b0956014c01d808f007e1aa40e285c300ba04bc045802304460c3c02f808d05260a04040811709ba1424025408d89e204a42448087872a036a040c5c30956153c2a9835f042e17f423e813280bf0c3c0e28053051600ec047805d09ca090413b827d00961b342a1403f851604bc043803f054207e409b821509c2154a029c1930116008c029405d89560174040808d00be2cd4118408f851612ac04782dd07ee04bc04584f10086170c011810d18da0352086ccb9057d023e021815f0b860a2c255812f0116008c0328ae7021a041a01dc08b0086170c011828b023604f42c6803b029205442a0853f0a760b4414182810372070c273823509ca02740a9806f06762c94047814d0436107c06981070326092c2138b38807704f408d828b02aa00dc02a806109c60b5c01d410d89660dd4086415f8b8601ea01dc4ab004e067c01d845082ab046c09e815482af0cf403d4021804202ca095c3a50abe0fcc20d8003051e157c06983d3025602c4355412b82ae04aa0adc38502b5055e20281568257004c2af828f057608bc09580290885036615e80d9016207c41aa410582da04120aec3951041056e1e6834c824b0f34092405587ca01520aac3e700a9054e1f4805482a3102c02a4149881201520a0c3e100a9046e08d8054827f0ea402a413d87de015209bc28902a1006e185801a8247000c1c1411f8516048a017c02f023e2082096c0e3019d015e02b806682532f74062412384820572090c2890379047e25182608233128c45440538946014a019c4a3006500862518020805f128c017411589461902083c4a311590406251824e81fb128c23b40fb894618ea07cc4a30a1d03d625186ee81d7128c4dd40e58946274206ec4a312cd036e25189ee81ab128c50a40cf8946269a066c4a311dd032e251894e818f128c50c40c589462762060c4a3143d02de25187868167128c3ef40ab89461fca051c4a30fc102862518936812f128c4d840958946228a049c4a31219021625188dc80ff128c426407b894621e203cc4a3120501d6251889280d3128c46240678946203a02cc4a30fd50126251885c807b128c42040178946005c3e488a88047128c01140378232015201ac3f5022e0dc200fc13700a9004e1f980e5003e004c01286968027007c1f9810103e20094388872d006a0f4c13681cf00260ef201ac01f04c600961e18000803f000c00f826307e61a4c0f88100803f000c388828f07e6157c128830102961c2c13681ed090e012407a86ea80270944060401181b6164c575400789e21742001c0590786087c0038069000e00f402c801f080a101c1e1800317c219d4619802500262a7400881a30582087c16c81e901fa0252008c059003e0f0c33a8a9d080e10146198066800f000c01e800719a6021c0084007806a00f402c83c309222ff400381448023016401e83c3060200d43ab801f17fa03ec2488413080a101c00184030a0a156c04e8011045a02cc01b8107012614140d982c9029214cc0c180678a320e62008c059007a0f0c1808035092214142ad83d300220bec01b80dc807b016400f84050786000c337803d010e08f403a80790792054c03d8be50a660a7c10f825d00cd01ee03c801f08060b2a03cc075007a01641e1801f0826)) (q (ReplayFast.packedGroup 6 0x2c06f80090942003c3ff8005092600040038519001615741c0801f11da034400b400f800a124c555800b092a127c24e800f07020344020400f80162694068826b0c0a172c1268193138e001400380010a3215740ba40098122002a003c0050a0a001c2ae8168800f001400380010012004c1e24009800a001c00a855d051e0af462980090602003c283843f027203fa007c007002a0c040074009800a157414782b9057a00540038c3500222ff42488b0300121882008c0050c3e0014147855d057a314c0078007800a0044003828f0b6e009400a855d05720af41098293024e002c1538c5118a608bc04f80b102ce051409e80d3153a19cc07982d50d0a18e41788159079e0ee403584d906ee00ac02785750af2165402285a708ca02b45a38cbb16ed00460028007051e157400880d902cd0046002855d0002300428a843f0bde14c424083990ce6050c1908428800f10fc00280c90216009400a855d051e0ae415e8293001602ec003822b0162069400c8531029e034c1f1884b09b215ec4008011072a066450b4019800a0a3c064801901d9001e002800118020ccc2ae828f05720af41098ce302c20324085822f013a358c00380f7003304ec1cc4007800a00542ae828f05720a4c15e800b0a6207c40a7835301a60f8c4c089cd000e273a00ac0050aba0a3c15c82bd04260fd4010801b004a16dc08e801902c2314c117804b00e203b40618015024a0da40a082e480330014147855d05720af410980210ae100460d2800b000e03bc06b8b508017001440e800b002225141ce84ef0002157428285ef122e00645ec85650c1218343f285f5051e309c06980230356146416c84bf0cd9008e40e800b002225141ce891700322f64307857305260a6c2d589248033001400d881d0016004448b80ef0aba14142f78025104200041fb840f00da2d1c05782b309862d12008c005003600940ae400b800a000400c80050022209c01082ab001622fc212881d11720e742ae8025023a22cc0ca836d1162140c11d856a80170014012881d00220aac010819506da157408e88270046255c493839d03760d1c29085d10c1a177430e843b12ea002c345892080470014012855d002204744138813000a157402883b10bba1874282875504050086002855d0211004600d881b000a0094410881d0fa220440b68010803700140008019878a000e0018004802f040c00280e70002145c2ae85ef05b2130c00c400f863203fa003c0050a0603bc11b855d0106173c6558258800b022c007803309e2001c00280290ab211a408481190086109402b8005002e01fa003c01b000e02ca00dc08b014e003c0708090802f005c0114007803609a40118017000d006e024808b09e2003c03f85d10afe010c00d803d0776019a00dc08b000a0a5401e400f892a010a002c07b072a001404a8043001e04641b5807b016a0cf4309834b182a12c4029400f8aae001c01882f7001e032c01d8a7c801f155c17b8007008600c40078107011612ac3a4847d0725003e05a833d000e00c425985bf0c620c24329805909920b0a002c005012a001c018801b001e045453e400f803602d42ab8043000e06ec2788031061206840f082db0a42051c31885e30526172c0078bcb091e02dc062833f052e04c41e5804d008d006e05080b50086032c19e800704d20404034855705fe327c1888293001d00160028094801f12c425980350a99001602180050086022c00381bb025602d42e984650b8e0a4c31883b3020e19ac2588bcb00f5001609580b5000e00c403480cd01ea00dc2e9833d0b8e17040028631182a028c24584cf07a20fdc2b14007801e01fc03d807d003600c40108023004e149402180b5067a022c024807509e2001c5ee83a117aa187414983f70b7e150c0834021845a006c018825f14e614842e5808b004200f200dc2230cba03ea007c07f008600c404584f1005a1974114802f001e041c23384e1015218aa007c08b001e1974115829b003600c4284803906460c2425884b70c62058c0a882c703722f2c01d402f811613c4018866d01c6180c04b8c2701d500b6007808b006200b402a800f016a00ba016c02d001e022c0188055001e00be1ca802e805b003c04584f1008600c401684ab0232015419e803e80ab00c401d812c807f03a42ab80290a9603e40fd402d8512010c0188111005a0cf404584f1051219b430c8053096200fa029c5570052152c07c8648805b00b4067404b851e03c2016c3f1005900ee06a80e1015500e62ac854b096a065a01bc0b5096200e40958037020e2a0c33583f70526010c19e823908ca09240dd85c10df601e201cc0b506a212c42ab84f104d2010c19e84b3020e1424541866b0de2056c149822d01f6190c5d381bb010900de2598042806b1424083402d811600c401682ff0a42172c010c0210de900b601683f50063127c03d402d814e04f401882ff005a16ea018c3f500f500b61f9813d07ea00b406083f9018d00b624f852707ee00a42a7829305fe0fcc09e8531004614d4016803107f2036c4258387104100c629880230a6a0374072838710a500b629085cb0ba215fc01a83f901b600b4018809303aa2f7201ac0dd10a601e41128488802f14940078016804f003c0044023801e0a2c0978008801f00d414d8023095a01dc1fa81090a7a) (ReplayFast.packedGroup 4 0x3c001800700020e5c00b8020800300340018001000e0014005801b0012304c00a84af002200bc1ca801c800b000c00680050002001c0b884110c4617d40098811106a340c4194013804e05c420886290bd600c401983330796004c2f8839504ea20642d8886a8003000c000800790fe001c410400187ee00140068029003e00c40198023004a11b414984b1081e0e5400082af002600b443580bd1031004e40487fd100e06546014001800200b400c4005800602e4001800d072e2084278889f00c600b4002400d8006039c1d2802b16410016001880b000a004a000c0010019001605f8004806702ec0024031800a0004398402f82460012016c723000900ae000816a804f1954002402597e20012011caa5000900866008004803f1554002401d8002261200dc00110a10066000884e802f11fc00240158002244a009c00110ad0046000897e801f000412e400b8002214a004c81500030014000800b00121574147836310d6000c15f400b8002000c00588330fb2007443d40098002000c43f800f000a00441d2800111021274001800b0aba0474010884500121aea008c0050002220424e8833000621fc005855d14fa211436381050fb20474007c39510d5002606b800a800f20e4340888a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18190 : (runProg 6 (evenMask 217) (s18190,get4 s18190 0) p18190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h40 h44 h46 h56 h61 h64 h68 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18190 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5059 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,(R Z5672 u107 107),Z1128,Z1128⟩,(R Z2426 u63 63),Z3712⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1496 u125 125),(R Z6734 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2706,Z4054⟩,⟨⟨(R u12 Z551 12),(R (R Z5281 u107 107) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1759 u106 106),(R Z6995 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u57 Z3033 57),(R Z4270 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5420 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z7334,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376,Z4523⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z5739 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2507,Z3758⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u127 Z1594 127),(R Z6752 u68 68),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u62 (R u56 Z2787 56) 62),Z4091⟩,⟨⟨Z647,(R (R Z5321 u90 90) u91 91),Z647,Z647⟩,⟨Z1821,(R (R Z7072 u28 28) u80 80),Z1821,Z1821⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z4307 u90 90)⟩,⟨⟨Z909,(R Z5456 u91 91),Z909,Z909⟩,⟨(R u57 Z2095 57),(R (R Z7470 u44 44) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3455,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5789 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2584,Z3823⟩,⟨⟨(R u65 Z415 65),(R Z5203 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1669 1),(R (R Z6796 u28 28) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 (R u40 Z2894 40) 56),(R (R Z4145 u20 20) u84 84)⟩,⟨⟨Z695,(R (R Z5359 u90 90) u117 117),Z695,Z695⟩,⟨Z1893,(R Z7178 u28 28),Z1893,Z1893⟩,(R u127 Z3247 127),(R (R Z4336 u91 91) u107 107)⟩,⟨⟨Z1044,(R Z5486 u91 91),Z1044,Z1044⟩,(R Z2213 u44 44),Z3563,Z4665⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5958 u68 68),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2634,Z3864⟩,⟨⟨Z459,Z5250,Z459,Z459⟩,⟨Z1720,(R Z6867 u68 68),Z1720,Z1720⟩,(R u121 Z2957 121),Z4211⟩,⟨⟨(R u71 Z745 71),(R (R Z5383 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1960,(R Z7254 u28 28),Z1960,Z1960⟩,Z3317,(R Z4406 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z5611 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2336,Z3614,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),Z5691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u127 Z2441 127),Z3718⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1535 126),(R Z6739 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2738,(R Z4060 u90 90)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5290,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1764 u106 106),Z7041,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5435 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z7342,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,(R (R Z5754 u106 106) u107 107),Z1210,Z1210⟩,(R u57 Z2524 57),Z3764⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5181 u20 20) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1614,(R Z6757 u68 68),Z1614,Z1614⟩,(R u126 Z2815 126),Z4102⟩,⟨⟨Z653,(R Z5338 u90 90),Z653,Z653⟩,⟨Z1828,(R (R Z7078 u44 44) u80 80),Z1828,Z1828⟩,(R u126 Z3203 126),(R Z4318 u91 91)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z7694 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5107 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5800 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2602,Z3830⟩,⟨⟨(R u65 Z424 65),(R Z5210 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R Z6827 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2936 57),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z701 u80 80),(R Z5365 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1919,(R Z7194 u80 80),Z1919,Z1919⟩,(R u127 Z3257 127),(R Z4350 u91 91)⟩,⟨⟨Z1070,(R Z5497 u91 91),Z1070,Z1070⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3569,Z4686⟩⟩,⟨⟨⟨Z268,(R (R Z5136 u20 20) u84 84),Z268,Z268⟩,⟨Z1447,(R Z6130 u28 28),Z1447,Z1447⟩,Z2663,Z3874⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5261,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1729,(R Z6897 u44 44),Z1729,Z1729⟩,(R (R u121 Z2964 121) u125 125),Z4226⟩,⟨⟨(R u71 Z751 71),(R Z5390 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1972 u104 104),(R Z7268 u44 44),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3323,(R Z4431 u106 106)⟩,⟨⟨Z1110,(R Z5623 u107 107),Z1110,Z1110⟩,(R Z2346 u125 125),Z3618,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z5710 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3733⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1546 126),(R (R Z6744 u44 44) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2744 u61 61),Z4071⟩,⟨⟨Z621,(R Z5308 u117 117),Z621,Z621⟩,⟨Z1791,(R Z7049 u44 44),Z1791,Z1791⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4281 u90 90)⟩,⟨⟨Z859,(R Z5441 u91 91),Z859,Z859⟩,⟨(R u40 Z2041 40),(R (R Z7413 u28 28) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3437,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5761 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨(R u71 Z363 71),(R (R Z5193 u90 90) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6769 u28 28) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2825,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5345 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1846,(R Z7103 u44 44),Z1846,Z1846⟩,(R u126 Z3207 126),(R Z4325 u91 91)⟩,⟨⟨(R Z966 u84 84),(R (R Z5471 u91 91) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7799 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3501,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5117 u20 20) u84 84) u106 106),Z194,Z194⟩,⟨Z1355,(R (R Z5812 u107 107) u117 117),Z1355,Z1355⟩,Z2611,Z3839⟩,⟨⟨(R u65 Z431 65),(R Z5215 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R Z6842 u28 28) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2946 57),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,(R Z7205 u28 28),Z1924,Z1924⟩,(R u127 (R Z3261 u125 125) 127),(R Z4382 u106 106)⟩,⟨⟨(R Z1075 u117 117),(R Z5557 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R (R Z2316 u46 46) u61 61),Z3579,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z288,(R (R Z5141 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6310 u28 28) u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u56 Z2671 56),Z3878⟩,⟨⟨Z519,(R (R Z5268 u106 106) u107 107),Z519,Z519⟩,⟨Z1736,Z6920,Z1736,Z1736⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u12 Z777 12),(R (R Z5399 u90 90) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1976 u104 104),(R Z7288 u44 44),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3337,(R Z4455 u117 117)⟩,⟨⟨Z1118,(R Z5648 u117 117),Z1118,Z1118⟩,(R u126 Z2388 126),Z3642,(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),(R Z5723 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2503 u80 80),Z3739⟩,⟨⟨(R u71 Z331 71),(R (R Z5167 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1558,(R Z6748 u68 68),Z1558,Z1558⟩,(R u62 Z2780 62),(R Z4083 u106 106)⟩,⟨⟨Z632,(R (R (R Z5317 u90 90) u91 91) u106 106),Z632,Z632⟩,⟨(R Z1816 u107 107),(R Z7064 u44 44),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3117,(R Z4288 u90 90)⟩,⟨⟨Z882,(R Z5447 u91 91),Z882,Z882⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z7450 u28 28) u80 80),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3446,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),(R Z5772 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2570,Z3801⟩,⟨⟨(R u1 Z396 1),(R (R Z5198 u90 90) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1655 u80 80),(R (R Z6785 u68 68) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨Z683,(R (R Z5353 u90 90) u106 106),Z683,Z683⟩,⟨(R (R Z1869 u68 68) u104 104),Z7145,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u127 Z3242 127),(R (R Z4331 u91 91) u106 106)⟩,⟨⟨Z1023,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1023,Z1023⟩,Z2207,Z3531,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5121 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5833 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2623,Z3859⟩,⟨⟨(R u12 Z452 12),(R Z5238 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1704 65),(R (R Z6859 u44 44) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2951 121),(R Z4190 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5377 u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1937 40),(R Z7234 u44 44),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u127 (R u126 Z3294 126) 127),Z4390⟩,⟨⟨Z1082,Z5606,Z1082,Z1082⟩,Z2323,Z3594,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨Z294,(R (R Z5146 u20 20) u84 84),Z294,Z294⟩,⟨Z1485,(R Z6729 u68 68),Z1485,Z1485⟩,(R u56 Z2683 56),(R Z3911 u90 90)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5275 u106 106),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1750,(R (R Z6942 u44 44) u80 80),Z1750,Z1750⟩,(R u57 Z3020 57),(R Z4259 u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z5406 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),(R Z7301 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355,Z4506⟩,⟨⟨Z1124,(R (R Z5663 u106 106) u107 107),Z1124,Z1124⟩,Z2402,Z3677,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5060 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R Z5683 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u127 Z2430 127),Z3713⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1497 u125 125),(R Z6735 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2715 u84 84) u120 120),Z4055⟩,⟨⟨(R u12 Z557 12),(R Z5283 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1760 u106 106),Z7016,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z3034 57),(R Z4271 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5429 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),Z7336,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382,Z4531⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z5741,Z1182,Z1182⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u7 Z337 7),(R (R Z5176 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 Z1595 127),(R Z6753 u68 68),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u62 Z2789 62),Z4094⟩,⟨⟨Z649,(R (R Z5325 u90 90) u91 91),Z649,Z649⟩,⟨Z1822,(R Z7074 u80 80),Z1822,Z1822⟩,(R u126 Z3200 126),(R Z4314 u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5457 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R Z7472 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3456,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5104 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5790 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2585,Z3826⟩,⟨⟨(R u65 Z418 65),(R (R Z5204 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),(R Z6804 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 (R u40 Z2897 40) 56),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z696,(R Z5361 u90 90),Z696,Z696⟩,⟨Z1898,(R Z7184 u44 44),Z1898,Z1898⟩,(R u127 Z3254 127),(R Z4338 u91 91)⟩,⟨⟨Z1051,(R (R Z5490 u91 91) u117 117),Z1051,Z1051⟩,Z2285,Z3564,Z4666⟩⟩,⟨⟨⟨Z247,(R (R (R Z5129 u20 20) u84 84) u107 107),Z247,Z247⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5961 u68 68),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2645,Z3866⟩,⟨⟨Z460,(R Z5254 u117 117),Z460,Z460⟩,⟨Z1723,(R (R Z6870 u44 44) u68 68),Z1723,Z1723⟩,(R u121 Z2961 121),(R Z4218 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R Z5384 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1968,(R Z7256 u28 28),Z1968,Z1968⟩,Z3318,Z4415⟩,⟨⟨Z1105,(R (R Z5613 u106 106) u117 117),Z1105,Z1105⟩,(R Z2342 u125 125),Z3615,(R (R Z4937 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5066 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),Z5696,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u127 Z2443 127),Z3719⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1536 126),(R Z6740 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2740 u61 61),(R Z4062 u91 91)⟩,⟨⟨Z599,(R Z5294 u117 117),Z599,Z599⟩,⟨Z1767,Z7042,Z1767,Z1767⟩,Z3071,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5436 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R Z7355 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1222,(R (R Z5755 u106 106) u107 107),Z1222,Z1222⟩,(R u121 Z2535 121),Z3775⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6758 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2816 126),(R Z4106 u117 117)⟩,⟨⟨Z654,(R Z5341 u90 90),Z654,Z654⟩,⟨(R u40 Z1830 40),(R Z7080 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u126 Z3204 126),(R Z4319 u91 91)⟩,⟨⟨(R Z940 u20 20),(R (R Z5465 u91 91) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2128 121),(R Z7741 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3495,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5108 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z5803 u107 107) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2607,Z3833⟩,⟨⟨(R u65 Z427 65),(R Z5211 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),(R Z6837 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2940 57),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R Z702 u80 80),(R Z5366 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1920 u117 117),(R Z7195 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u127 (R Z3258 u125 125) 127),(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5504 u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R Z2293 u76 76) u107 107),Z3570,Z4687⟩⟩,⟨⟨⟨Z269,(R (R (R Z5138 u20 20) u84 84) u106 106),Z269,Z269⟩,⟨Z1461,(R Z6194 u28 28),Z1461,Z1461⟩,Z2665,Z3875⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5262,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1730,Z6901,Z1730,Z1730⟩,(R u62 (R u57 Z2966 57) 62),Z4227⟩,⟨⟨(R u12 Z770 12),(R Z5391 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1973 u104 104),Z7270,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3326,(R Z4434 u107 107)⟩,⟨⟨Z1112,Z5625,Z1112,Z1112⟩,(R u126 Z2377 126),Z3619,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R (R Z5713 u106 106) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2481,Z3735⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z6745 u68 68),Z1553,Z1553⟩,Z2772,Z4078⟩,⟨⟨Z628,(R (R Z5314 u90 90) u91 91),Z628,Z628⟩,⟨Z1792,Z7051,Z1792,Z1792⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4282 u90 90)⟩,⟨⟨Z864,(R Z5443 u91 91),Z864,Z864⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z7419 u44 44) u80 80),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3439,(R Z4561 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5766 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2556 u117 117),Z3782⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R Z5194 u90 90),(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨Z1637,(R (R Z6780 u68 68) u80 80),Z1637,Z1637⟩,(R u56 Z2826 56),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5347 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1858,(R Z7118 u28 28),Z1858,Z1858⟩,(R u126 Z3208 126),(R Z4326 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5473 u91 91) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2161 u46 46),Z7801,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3505,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5821,Z1358,Z1358⟩,Z2612,Z3840⟩,⟨⟨Z440,(R (R Z5218 u91 91) u117 117),Z440,Z440⟩,⟨(R u65 Z1700 65),(R (R Z6845 u28 28) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R Z5374 u90 90) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1925 40),(R Z7211 u44 44),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4383 u106 106)⟩,⟨⟨Z1076,(R Z5582 u117 117),Z1076,Z1076⟩,(R (R Z2318 u46 46) u61 61),Z3589,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z290,(R (R Z5142 u20 20) u84 84),Z290,Z290⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6493 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u56 Z2672 56),Z3879⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5269 u106 106),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1739,Z6923,Z1739,Z1739⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨Z782,(R Z5401 u90 90),Z782,Z782⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7289 u44 44),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3339,(R Z4478 u107 107)⟩,⟨⟨Z1119,Z5658,Z1119,Z1119⟩,(R u126 Z2390 126),Z3645,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),Z5730,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2504 u80 80) u104 104),Z3741⟩,⟨⟨(R u71 Z332 71),(R (R Z5170 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u127 Z1583 127),(R (R Z6749 u68 68) u80 80),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u62 Z2781 62),(R Z4084 u106 106)⟩,⟨⟨Z635,(R (R (R Z5318 u90 90) u91 91) u107 107),Z635,Z635⟩,⟨(R Z1817 u107 107),(R Z7068 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3118,(R Z4291 u90 90)⟩,⟨⟨(R Z885 u20 20),(R (R Z5450 u91 91) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2083,(R (R Z7457 u44 44) u80 80),Z2083,Z2083⟩,Z3451,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R (R Z5775 u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2579,Z3803⟩,⟨⟨(R u1 Z398 1),(R (R Z5199 u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1656 u80 80),(R (R Z6786 u68 68) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 Z2885 56),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z685,(R (R Z5354 u90 90) u107 107),Z685,Z685⟩,⟨Z1871,Z7150,Z1871,Z1871⟩,(R u127 Z3243 127),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨Z1032,(R (R Z5479 u91 91) u107 107),Z1032,Z1032⟩,Z2209,Z3534,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5122 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5848 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2629,Z3860⟩,⟨⟨(R u12 Z453 12),(R Z5243 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1706,(R Z6861 u68 68),Z1706,Z1706⟩,(R u121 Z2952 121),(R Z4191 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1949 u46 46),(R Z7244 u44 44),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z3302 126),Z4391⟩,⟨⟨Z1088,(R (R Z5608 u106 106) u107 107),Z1088,Z1088⟩,Z2325,Z3595,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z295,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z295,Z295⟩,⟨Z1487,(R Z6731 u68 68),Z1487,Z1487⟩,Z2694,(R Z3939 u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5277 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1751,Z6965,Z1751,Z1751⟩,(R u57 Z3021 57),(R Z4262 u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5410 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),(R (R Z7303 u44 44) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,Z4507⟩,⟨⟨Z1125,(R Z5664 u106 106),Z1125,Z1125⟩,Z2405,Z3707,(R Z5052 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5062 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z5685,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u127 Z2435 127),Z3715⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1498 u125 125),(R Z6737 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2717 u84 84) u120 120),(R Z4058 u90 90)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z5285,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1762 u106 106),Z7026,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u65 Z847 65),(R Z5432 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z7337,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1197 56),Z5745,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u57 Z2512 57),Z3762⟩,⟨⟨(R u7 Z339 7),(R (R Z5178 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1600 u91 91),(R (R Z6754 u28 28) u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u62 Z2790 62),Z4095⟩,⟨⟨Z651,(R Z5329 u90 90),Z651,Z651⟩,⟨(R u40 Z1824 40),(R Z7075 u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u126 Z3201 126),(R Z4315 u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5460 u91 91) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),(R Z7508 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3458,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5794 u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,Z2586,Z3827⟩,⟨⟨(R u65 Z421 65),(R Z5206 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1674 1),(R (R Z6808 u28 28) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R Z699 u80 80),(R (R Z5363 u90 90) u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1899,(R Z7191 u80 80),Z1899,Z1899⟩,(R u127 Z3255 127),(R Z4339 u91 91)⟩,⟨⟨Z1054,(R Z5492 u91 91),Z1054,Z1054⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3566,Z4667⟩⟩,⟨⟨⟨Z262,(R (R Z5132 u20 20) u84 84),Z262,Z262⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5962 u68 68),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2660,Z3868⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5256,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1724,(R Z6882 u68 68),Z1724,Z1724⟩,(R u121 Z2962 121),(R Z4219 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1969,(R Z7261 u44 44),Z1969,Z1969⟩,Z3319,Z4427⟩,⟨⟨Z1106,(R Z5615 u106 106),Z1106,Z1106⟩,(R Z2344 u125 125),Z3616,(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R Z5703 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2449 u107 107),Z3722⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1541 126),(R Z6741 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2741 u61 61),(R Z4063 u91 91)⟩,⟨⟨Z609,Z5296,Z609,Z609⟩,⟨Z1773,(R Z7043 u28 28),Z1773,Z1773⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5437 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),(R Z7359 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425,(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5185 u20 20) u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6760 u44 44) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2818 126),(R Z4107 u117 117)⟩,⟨⟨Z657,(R (R Z5342 u90 90) u106 106),Z657,Z657⟩,⟨(R u40 Z1831 40),(R Z7091 u44 44),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u126 Z3205 126),(R Z4321 u91 91)⟩,⟨⟨Z943,(R (R Z5466 u91 91) u106 106),Z943,Z943⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7742 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3498,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5113 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5805 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2608,Z3835⟩,⟨⟨(R u65 Z428 65),(R (R Z5213 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),(R (R Z6840 u28 28) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2941 57),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z703,(R (R Z5369 u90 90) u117 117),Z703,Z703⟩,⟨(R Z1921 u117 117),(R (R Z7198 u44 44) u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4362 u91 91)⟩,⟨⟨(R Z1073 u117 117),(R Z5532 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2295,Z3572,Z4701⟩⟩,⟨⟨⟨Z270,(R (R (R Z5139 u20 20) u84 84) u107 107),Z270,Z270⟩,⟨(R (R Z1469 u30 30) u61 61),Z6245,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2666,Z3876⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5264 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1732,(R Z6913 u44 44),Z1732,Z1732⟩,(R u62 (R u57 Z2970 57) 62),Z4231⟩,⟨⟨(R u12 Z771 12),(R (R Z5393 u90 90) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1974 u104 104),(R Z7274 u44 44),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3327,Z4446⟩,⟨⟨Z1113,(R Z5628 u117 117),Z1113,Z1113⟩,(R u126 Z2382 126),Z3620,(R (R Z4956 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),(R Z5715 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2501 u104 104),Z3737⟩,⟨⟨(R u71 Z329 71),(R (R Z5165 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,(R Z6746 u68 68),Z1554,Z1554⟩,(R u62 (R u56 Z2774 56) 62),Z4079⟩,⟨⟨Z629,(R (R Z5315 u90 90) u91 91),Z629,Z629⟩,⟨(R Z1813 u107 107),Z7055,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3105,(R Z4283 u90 90)⟩,⟨⟨Z869,(R (R Z5444 u91 91) u106 106),Z869,Z869⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z7445 u28 28) u80 80),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3441,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R Z5769 u106 106),Z1235,Z1235⟩,Z2560,Z3783⟩,⟨⟨(R u1 Z392 1),(R Z5196 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1643,(R (R Z6782 u68 68) u80 80),Z1643,Z1643⟩,(R u127 Z2868 127),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5348 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7130 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u126 Z3209 126),(R Z4327 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5474 u91 91) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R (R Z2162 u44 44) u46 46),Z3519,Z4622⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5119 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,(R Z5824 u117 117),Z1361,Z1361⟩,Z2617,Z3854⟩,⟨⟨(R u12 Z444 12),(R Z5220 u91 91),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u65 Z1701 65),(R (R Z6852 u44 44) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5375 u90 90) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 Z1928 40),(R Z7217 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4384 u106 106)⟩,⟨⟨Z1077,(R Z5588 u106 106),Z1077,Z1077⟩,(R (R Z2319 u46 46) u61 61),Z3591,(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5143 u20 20) u84 84),Z291,Z291⟩,⟨Z1481,(R Z6713 u68 68),Z1481,Z1481⟩,(R u56 Z2677 56),Z3881⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5270 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1741,Z6926,Z1741,Z1741⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5403 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7295 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3351,(R Z4498 u117 117)⟩,⟨⟨Z1121,(R Z5659 u117 117),Z1121,Z1121⟩,(R u126 Z2394 126),Z3649,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z5734 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2505 u80 80) u104 104),Z3756⟩,⟨⟨(R u71 Z333 71),(R (R Z5172 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u127 Z1588 127),(R Z6750 u68 68),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4086 u107 107)⟩,⟨⟨Z641,(R (R Z5319 u90 90) u91 91),Z641,Z641⟩,⟨Z1818,(R Z7069 u80 80),Z1818,Z1818⟩,Z3119,(R Z4294 u90 90)⟩,⟨⟨(R Z887 u20 20),(R Z5452 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2086 57),(R Z7461 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3452,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1250 57),(R Z5777 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2581,Z3805⟩,⟨⟨(R u1 Z401 1),(R Z5201 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1658 u80 80),(R (R (R Z6789 u44 44) u68 68) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 (R u40 Z2888 40) 56),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z686,(R Z5355 u90 90),Z686,Z686⟩,⟨Z1879,(R Z7154 u44 44),Z1879,Z1879⟩,(R u127 Z3244 127),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z1038,(R Z5481 u91 91),Z1038,Z1038⟩,(R Z2210 u44 44),Z3545,Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5125 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5858 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2632,Z3861⟩,⟨⟨(R u12 Z455 12),Z5245,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1712,(R (R Z6865 u44 44) u68 68),Z1712,Z1712⟩,(R u121 Z2955 121),(R Z4194 u91 91)⟩,⟨⟨(R u7 Z723 7),(R (R Z5380 u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1955,(R Z7249 u28 28),Z1955,Z1955⟩,(R u126 Z3303 126),Z4399⟩,⟨⟨(R Z1098 u30 30),(R Z5609 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2332,Z3596,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨Z296,(R (R (R Z5149 u20 20) u84 84) u106 106),Z296,Z296⟩,⟨Z1490,(R Z6732 u68 68),Z1490,Z1490⟩,Z2695,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u12 Z547 12),(R Z5278 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1754,Z6976,Z1754,Z1754⟩,(R u57 Z3022 57),(R Z4263 u90 90)⟩,⟨⟨(R u1 Z830 1),(R (R Z5413 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1995 7),Z7320,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372,(R Z4515 u106 106)⟩,⟨⟨Z1126,(R (R Z5668 u106 106) u117 117),Z1126,Z1126⟩,Z2406,Z3708,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),Z5688,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u127 Z2437 127),Z3716⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1530 126),(R (R Z6738 u28 28) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2718 u84 84) u120 120),(R Z4059 u90 90)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5288 u117 117),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1763 u106 106),Z7037,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z3046 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5433 u91 91) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z7340,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385,Z4545⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1203 u20 20),(R Z5748 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2518 57),Z3763⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,(R Z6756 u68 68),Z1606,Z1606⟩,(R u62 Z2792 62),Z4099⟩,⟨⟨Z652,(R Z5334 u90 90),Z652,Z652⟩,⟨(R u40 Z1825 40),(R Z7076 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 Z3202 126),(R Z4316 u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5462 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),Z7637,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3472,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5798 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2589,Z3829⟩,⟨⟨(R u65 Z422 65),(R Z5209 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1675 1),(R (R Z6814 u44 44) u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2935 57),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z700 u80 80),(R (R Z5364 u90 90) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1902,(R (R Z7192 u28 28) u80 80),Z1902,Z1902⟩,(R u127 Z3256 127),(R Z4343 u91 91)⟩,⟨⟨Z1060,(R (R Z5495 u91 91) u117 117),Z1060,Z1060⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3568,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z265,(R (R Z5133 u20 20) u84 84),Z265,Z265⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5990 u28 28) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2661,Z3873⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5258 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1726,(R Z6886 u80 80),Z1726,Z1726⟩,(R u121 Z2963 121),Z4223⟩,⟨⟨(R u71 Z749 71),(R (R Z5388 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1971 u104 104),Z7265,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3321,(R Z4430 u106 106)⟩,⟨⟨Z1108,(R Z5619 u107 107),Z1108,Z1108⟩,(R Z2345 u125 125),Z3617,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5071 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R (R Z5708 u106 106) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u40 Z2463 40),Z3724⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1542 126),(R Z6742 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2743 u61 61),Z4066⟩,⟨⟨Z620,(R Z5299 u117 117),Z620,Z620⟩,⟨Z1788,Z7046,Z1788,Z1788⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5439 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2024 u104 104),(R (R Z7401 u28 28) u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3433,(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5759 u106 106) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6762 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R Z2821 u117 117) u120 120),Z4115⟩,⟨⟨Z663,(R Z5344 u90 90),Z663,Z663⟩,⟨(R u40 Z1837 40),(R Z7097 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u126 Z3206 126),(R Z4323 u91 91)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5469 u91 91) u106 106) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7748 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3500,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5116 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1353,(R (R Z5807 u107 107) u117 117),Z1353,Z1353⟩,Z2610,Z3837⟩,⟨⟨(R u65 Z430 65),(R Z5214 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),(R (R Z6841 u28 28) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2945 57),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R Z704 u80 80),(R Z5371 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1923 u117 117),(R Z7200 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u127 (R Z3260 u125 125) 127),Z4379⟩,⟨⟨(R Z1074 u117 117),(R Z5533 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2310,Z3574,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5140 u20 20) u84 84),Z287,Z287⟩,⟨(R (R Z1470 u30 30) u61 61),Z6269,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u56 Z2667 56),Z3877⟩,⟨⟨(R u12 Z503 12),Z5266,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1735,Z6919,Z1735,Z1735⟩,(R u62 (R u57 Z2971 57) 62),Z4245⟩,⟨⟨Z774,(R Z5395 u90 90),Z774,Z774⟩,⟨Z1975,(R Z7279 u44 44),Z1975,Z1975⟩,Z3335,Z4447⟩,⟨⟨Z1114,Z5636,Z1114,Z1114⟩,(R u126 Z2384 126),Z3632,(R Z4958 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),(R Z5719 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2502 u80 80) u104 104),Z3738⟩,⟨⟨(R u71 Z330 71),(R (R Z5166 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1555,(R Z6747 u68 68),Z1555,Z1555⟩,(R u62 Z2777 62),(R Z4082 u106 106)⟩,⟨⟨Z631,(R (R Z5316 u90 90) u91 91),Z631,Z631⟩,⟨(R Z1815 u107 107),Z7062,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3107,(R Z4284 u90 90)⟩,⟨⟨Z881,(R Z5446 u91 91),Z881,Z881⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z7446 u28 28) u80 80),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3445,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),(R (R Z5770 u106 106) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2567,Z3786⟩,⟨⟨(R u1 Z395 1),(R Z5197 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1650,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1650,Z1650⟩,(R u127 Z2869 127),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5350 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7136 u28 28),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R Z969 u91 91),(R (R Z5475 u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2204,Z3530,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5120 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),Z5830,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2620,Z3858⟩,⟨⟨Z450,(R Z5237 u106 106),Z450,Z450⟩,⟨(R u65 Z1703 65),(R Z6856 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2949 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5376 u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1931,(R Z7223 u44 44),Z1931,Z1931⟩,(R u127 (R u126 Z3293 126) 127),(R Z4386 u107 107)⟩,⟨⟨Z1079,(R Z5599 u107 107),Z1079,Z1079⟩,(R (R Z2320 u46 46) u61 61),Z3593,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5144 u20 20) u84 84) u117 117),Z293,Z293⟩,⟨Z1484,(R Z6714 u68 68),Z1484,Z1484⟩,(R u56 Z2678 56),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5273 u106 106) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1744,(R Z6928 u44 44),Z1744,Z1744⟩,Z3018,(R Z4258 u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5404 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z7297 u28 28) u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3353,Z4505⟩,⟨⟨Z1123,Z5661,Z1123,Z1123⟩,Z2401,Z3670,(R (R Z5017 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),Z5736,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2506 u80 80) u104 104),Z3757⟩,⟨⟨Z334,(R (R Z5173 u20 20) u84 84),Z334,Z334⟩,⟨(R u127 Z1589 127),(R Z6751 u68 68),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4087 u107 107)⟩,⟨⟨Z646,(R (R Z5320 u90 90) u91 91),Z646,Z646⟩,⟨(R u40 Z1819 40),(R Z7071 u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3120,(R Z4306 u90 90)⟩,⟨⟨Z897,(R (R Z5454 u91 91) u106 106),Z897,Z897⟩,⟨(R u57 Z2089 57),(R Z7466 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454,(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z88,Z88⟩,⟨(R u121 Z1279 121),(R (R Z5784 u106 106) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2582,Z3806⟩,⟨⟨(R u1 Z402 1),(R Z5202 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1666 1),(R (R Z6791 u68 68) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 (R u40 Z2890 40) 56),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z687,(R Z5356 u90 90),Z687,Z687⟩,⟨Z1885,Z7156,Z1885,Z1885⟩,(R u127 Z3245 127),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨Z1041,(R (R Z5484 u91 91) u117 117),Z1041,Z1041⟩,(R Z2212 u44 44),Z3546,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5127 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5957 u68 68),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2633,Z3863⟩,⟨⟨(R u12 Z456 12),(R Z5249 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1717,(R Z6866 u68 68),Z1717,Z1717⟩,(R u121 Z2956 121),Z4206⟩,⟨⟨(R u71 Z742 71),(R (R Z5382 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1957,(R Z7250 u28 28),Z1957,Z1957⟩,(R u126 Z3306 126),Z4402⟩,⟨⟨(R Z1100 u30 30),(R Z5610 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2334,Z3613,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1495 u125 125),(R (R Z6733 u68 68) u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2700,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z5279 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1757,(R Z6993 u28 28),Z1757,Z1757⟩,(R u57 Z3032 57),(R Z4266 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5418 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7332,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373,(R Z4519 u107 107)⟩,⟨⟨Z1127,(R Z5670 u106 106),Z1127,Z1127⟩,Z2408,Z3710,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18190 ok18190)
