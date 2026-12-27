import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 1008900880973791256) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 981890278997311552) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 90169885884448) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 774704904928591900) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 7674611229068567592982) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 7113965575) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 8265060173910305767468) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913148743045081579550) (lf 855765302188163080) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 7114227723) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 125351037157428) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 8191327221019652587528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 1071957878195994672) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 102260353220632) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 112157300277324) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 936838892379308068) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 864776896133988380) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 134703731400778) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 7305766419586253045782) (lf 16040845503) (lf 16040845503))) (node (node (lf 5838725143) (lf 1008908580441292858) (lf 5838725143) (lf 5838725143)) (node (lf 12953559227) (lf 94565114232876) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457250336) (lf 747672307484590088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 1044936279626416164) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 126453166162006) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 126450951569460) (lf 56630687883331) (lf 56630687883331)) (node (lf 860261) (lf 1044916486806503436) (lf 860261) (lf 860261)) (node (lf 3359067) (lf 1071965575314260038) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 105557411430411) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1035940071326973976) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7114244180) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 855780696156258352) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 1116978477548617756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833497) (lf 101165137092630) (lf 16644833497) (lf 16644833497)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 981890281211904064) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 981886979388424244) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 6494001586253917896712) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 8781442903887011250214) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 1026943867054456843) (lf 2885984291) (lf 2885984291)) (node (lf 15638143175) (lf 102261695627322) (lf 15638143175) (lf 15638143175)) (node (lf 893035) (lf 7969732107153134878732) (lf 893035) (lf 893035)) (lf 3514795))) (node (node (node (lf 1237127) (lf 125353654517784) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 1026940568519524376) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 136347495776340) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 101165136347158) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473609) (lf 5637570571) (lf 3288473609) (lf 3288473609)) (node (lf 3422871575) (lf 1035922479140732972) (lf 3422871575) (lf 3422871575)) (node (lf 999920078253801626) (lf 936845487771353136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 936839987327189024) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 1035940071326973963) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933595545776) (lf 112155958018100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 7969786148149640167432) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 8191327237512327004198) (lf 3227973) (lf 3227973))) (node (node (lf 6778429477) (lf 126453166194790) (lf 6778429477) (lf 6778429477)) (node (lf 1044953874766020744) (lf 9150503900445091135552) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7449927727) (lf 82473304457238) (lf 7449927727) (lf 7449927727)) (lf 3506539)))) (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 102258474123288) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 1026926275271098432) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 12349243424) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 85767544340491) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 85767678754844) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1035947768177016922) (lf 6107586579) (lf 6107586579)) (node (lf 1941725) (lf 7453277321781414592534) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 136348502523956) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 9150503889449974857772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321423) (lf 6051207670890045292552) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 8191102056431446442020) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 136347495596043) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734412128261) (lf 1008926169741606964) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266394278) (lf 738671712144752652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 8560226095687728234544) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 136348770959367) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 102261695397912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 8412724216084984234060) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 765703206050545702) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 94561490010123) (lf 139275) (lf 139275)) (node (lf 35737416622125) (lf 918820093004709916) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348821) (lf 101164197568520) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753462083774) (lf 8560226081394077073430) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10134634630) (lf 1035930178205564986) (lf 10134634630) (lf 10134634630)) (node (lf 12953559197) (lf 981879283881033772) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191888) (lf 891787497707929608) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 7969930278730879074340) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 136347495612427) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 9150449853951027707962) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257893) (lf 6493929530858903093260) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 999917876880851032) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 9060384792) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 119852807913496) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1035947767908483156) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 114361558532176) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 94567328989228) (lf 1433735) (lf 1433735)) (node (lf 434227) (lf 9150593952646429409308) (lf 434227) (lf 434227)) (node (lf 12765696389844703002698) (lf 909811794976522266) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 7010555466210603302938) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 1035933476472012864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 102261695397940) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 909828290939273254) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 123152416636939) (lf 11476967587) (lf 11476967587)) (node (lf 15638077637) (lf 8412724206189379584058) (lf 15638077637) (lf 15638077637)) (node (lf 893029) (lf 828755799320117260) (lf 893029) (lf 893029)) (lf 3424613))) (node (node (node (lf 1677860873) (lf 9060565016) (lf 1677860873) (lf 1677860873)) (node (lf 103915728511117) (lf 1035951066443415576) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 119853881704534) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360920) (lf 6125057705276382412822) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731940489) (lf 9328836660) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759832051750) (lf 837764094328520748) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 14832853197) (lf 666609719791681544) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 1044931877552914464) (lf 3227927) (lf 3227927))) (node (node (lf 156132798865434) (lf 1117004867103031372) (lf 156132798865434) (lf 156132798865434)) (node (lf 1153027620096901296) (lf 1035940071326974004) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616103) (lf 936849886690279432) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7969786166841337839658) (lf 3260743) (lf 3260743))) (node (node (lf 94569074278532) (lf 136347495776267) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1026926274868314176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 792716007721795606) (lf 16040911023) (lf 16040911023)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 5771788312) (lf 7046750217) (lf 7046750217)) (node (lf 12249124496039062568972) (lf 1008918473160163404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007699) (lf 118757188632608) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017453136398098442) (lf 85771235803164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1035913683047710748) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 1026943867457142880) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001695) (lf 855785094336987158) (lf 17249001695) (lf 17249001695))) (node (node (lf 85771907383428) (lf 918836583665713163) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 1026915279752036396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 7010438362724686807048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 828759099465662500) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 119856096297046) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1117012562409111604) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 101165003014156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 936853188446388286) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 94560952975371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 981890277923356696) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 1026932872340865100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 909818394126663718) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647199) (lf 918828887084204043) (lf 647199) (lf 647199)) (node (lf 401453) (lf 1026906483659014172) (lf 401453) (lf 401453)) (node (lf 53332287348761) (lf 693631316683603980) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105537) (lf 828753601236353050) (lf 2105537) (lf 2105537))) (node (node (lf 48930482233367) (lf 1116994971498381370) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244527) (lf 1008900881645305900) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564909264) (lf 6272631650169745866760) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 828755801064947750) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 1008926172627337306) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 9150503897146556252218) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 6125012663782550487052) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 8560226106682844512324) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 9328836632) (lf 13221798021) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 7114227736) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 1035951066443415636) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 972885281584382020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 102263641554996) (lf 1695919) (lf 1695919)) (node (lf 417827) (lf 837764092583641132) (lf 417827) (lf 417827)) (node (lf 122610379350219) (lf 16443179040) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 999900282681540634) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 1116998268757737483) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 105558888153140) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304280612) (lf 8781397851398063046664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 1044936279760633894) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 1117015862219309152) (lf 12013854883) (lf 12013854883)) (node (lf 15637979273) (lf 8486529196882861523002) (lf 15637979273) (lf 15637979273)) (node (lf 7315693613) (lf 7969786150348663422988) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 106507) (lf 136348502523928) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 125351439925272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 123152416637014) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 7969732112650693017622) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 123154362794036) (lf 14026940553) (lf 14026940553)) (node (lf 1573049) (lf 864785692092792876) (lf 1573049) (lf 1573049)) (node (lf 14832738461) (lf 7010393326728413020168) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 114361557975072) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 119855827861588) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 119852807913524) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 7674728333653995716650) (lf 3244363) (lf 3244363))) (node (node (lf 1026915284114751620) (lf 1026906483658555416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 981890277923536960) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449747505) (lf 1044917586855002134) (lf 7449747505) (lf 7449747505)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 7046832137) (lf 126450682724376) (lf 7046832137) (lf 7046832137)) (node (lf 130306155323595) (lf 1117004865827668044) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 792723704303190052) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 1026906483658555403) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 837755298369716252) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1117015860944126048) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248805055) (lf 936849887629803542) (lf 17248805055) (lf 17248805055))) (node (node (lf 10470203524) (lf 102263910203450) (lf 10470203524) (lf 10470203524)) (node (lf 855787295844221082) (lf 981879282807259180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332689952801) (lf 828747002958528520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 8560081973902582349860) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 125353386082390) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 1117015860944044084) (lf 15369543813) (lf 15369543813)) (node (lf 8121032807) (lf 909808497985142796) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 936856486981271620) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 102263641554968) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 112155958018072) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898083468) (lf 119852807929940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958549) (lf 101166479474730) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 981879282806915083) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 981870486714236956) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 16443179156) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 6494019610548032061466) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275853262856) (lf 105562445086784) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575611) (lf 1116987273641803820) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 7674584199774221926408) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7453277330577507614758) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 1117012563415990362) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 1116994970223018042) (lf 13356277897) (lf 13356277897)) (node (lf 109412288176133265261609002) (lf 8559982881516640485388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408225))) (node (node (node (lf 188423) (lf 123154362794008) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 125351037157400) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 125351439925332) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 1044953870738718808) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731789) (lf 105557411659787) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703204) (lf 94563771777068) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 101166479269930) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 972867685371379744) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 1035933474257109044) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474179749) (lf 7305676339897124077576) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 7969885243834116915238) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 125351439925259) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143113) (lf 918839882737614912) (lf 15638143113) (lf 15638143113)) (node (lf 15906480301) (lf 7453376395475658784780) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 1155211) (lf 85770967089180) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 136347495776280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 1117018059967332438) (lf 123709085556881) (lf 123709085556881)) (node (lf 208915397509228) (lf 7969741119849947774998) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1812127763) (lf 125353654517812) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 9150449846254446313516) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001951) (lf 738671711876317192) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 1044949469739221024) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 125353386082388) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 7114227764) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 8560172030501967134728) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 909828291610361904) (lf 3457357) (lf 3457357))) (node (node (lf 843815) (lf 94561490010136) (lf 843815) (lf 843815)) (node (lf 981897982156300426) (lf 1116998268757917760) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13577299093589848621104) (lf 765696608980779034) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 126455515504774) (lf 1026915279751708696) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 91269397528608) (lf 958547) (lf 958547))) (node (node (lf 24740957921293) (lf 864776894657298443) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 7969759134248457289750) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 9060565044) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 8412634126500250615852) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 936830095480979464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 9329000532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8338874188302428700867) (lf 126450683002932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 675621317361451020) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7453340386469849055280) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 981886979388424216) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1117004865827684428) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 972867689398337572) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 1116978477548142603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 864776897476165660) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 747672312786239496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999085790) (lf 7674728322658879438870) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 1116987273641639980) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 792708304429383688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 7969849213937586257956) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 7114244107) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 1117019159478976564) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032805) (lf 1071938084570775564) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 936859785516154954) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 105562444922904) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 112157300195352) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 136347495612500) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 909823891684802608) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 8412724189696705167388) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 765696606900404250) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7674611231267590848538) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 1008911878707740736) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299262110) (lf 1008908577555300404) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035))) (node (node (lf 3422855203) (lf 1035951068658057312) (lf 3422855203) (lf 3422855203)) (node (lf 14564253833) (lf 1116994970223034426) (lf 14564253833) (lf 14564253833)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821)) (lf 3539297))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 119853881704472) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1008926169741606998) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 891795194289324054) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957257) (lf 9328820276) (lf 5435957257) (lf 5435957257)) (node (lf 4228177943) (lf 94565113954348) (lf 4228177943) (lf 4228177943)) (node (lf 990912328639266970) (lf 118759604838488) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 972868784883023904) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 112157300195339) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231151800) (lf 981896874993221684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162439) (lf 8560262118987189125158) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 1117019160485757030) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766004360) (lf 105558888316992) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61030076833839) (lf 738672812193251350) (lf 61030076833839) (lf 61030076833839)) (lf 3539307)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 105557411659800) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162573) (lf 1116998268758081600) (lf 59928820162573) (lf 59928820162573)) (node (lf 974931) (lf 104463537258528) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 85771235786780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 981870486713958428) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 7969786155846221561878) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 136347495333899) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 94563772039212) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 8560036937906308562980) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 136348770959444) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 1026940568519524404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8781695141208057757862) (lf 747678911399510028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 8191327243009885143088) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 85770966892568) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1116994970222805016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 8486511192379956658252) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 792724803814817830) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 94567328546860) (lf 253963) (lf 253963)) (node (lf 401455) (lf 9150503880653881835548) (lf 401455) (lf 401455)) (node (lf 66526426882133) (lf 891787500862357512) (lf 66526426882133) (lf 66526426882133)) (node (lf 135255903944894) (lf 8560289131788860375062) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10604437638) (lf 102261695397899) (lf 10604437638) (lf 10604437638)) (node (lf 12684992669) (lf 9150566939844758159404) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 999873890375434248) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522861) (lf 8560226089090658467876) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293663) (lf 136348770959446) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 918836584202731578) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 828744804203675660) (lf 16712016103) (lf 16712016103)) (node (lf 3539291) (lf 1071984267011932264) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 5637341195) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 123151745450008) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 119853881704532) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 118759605043288) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 1116987273641295879) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 9150611967044938924060) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002650) (lf 909811795379175450) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 855785094605422618) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1035933474257109003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1116994970222805044) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 7969741112153366380552) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 936849888703545382) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 123154631311456) (lf 12013838499) (lf 12013838499)) (node (lf 14027366537) (lf 8486511182484352008250) (lf 14027366537) (lf 14027366537)) (node (lf 893005) (lf 7453250294686092181516) (lf 893005) (lf 893005)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 7113736203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 123152416636952) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 1117012562409111638) (lf 6510223377) (lf 6510223377)) (node (lf 9445854497302812360888) (lf 6272631657866327261206) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456909) (lf 119855827861556) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759832051734) (lf 8412553061706957799468) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 14832853149) (lf 6051162634893771505672) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 107764488110112) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635340) (lf 9060401236) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 112157300195380) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 972878683709308936) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 909828291207708714) (lf 3342663) (lf 3342663))) (node (node (lf 125355869642914) (lf 136348770959466) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1035933474257272896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 101165137297430) (lf 131407076245678) (lf 131407076245678)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 119852807651352) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531337228) (lf 1026932871938080844) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007667) (lf 127553281785888) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 85769020932124) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650886656082) (lf 9150612004428334268512) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17249001663) (lf 882806692101259286) (lf 17249001663) (lf 17249001663))) (node (node (lf 10470203538) (lf 918836587893719098) (lf 10470203538) (lf 10470203538)) (node (lf 105015911211163) (lf 1035922479140995116) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7305703376888051138596) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 123154362794070) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 1026943867054456884) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 855765302456598540) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 972881985465417790) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 94567328481304) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 1035933474257109016) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 9150611993433217990732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 972868788909965350) (lf 2007157) (lf 2007157))) (node (node (lf 647215) (lf 918828891312324652) (lf 647215) (lf 647215)) (node (lf 4362477613) (lf 1035913683047972892) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882073) (lf 84672328458266) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018081) (lf 7010510430214329516058) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 918839882200645639) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341807) (lf 9150593961442522431532) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214430691536) (lf 6493992579054663139336) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473717) (lf 828759099599880230) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 1026940568519524363) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027382981) (lf 1026922976333430842) (lf 14027382981) (lf 14027382981)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292748) (lf 136347495596056) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 123152416637012) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 972886381096009798) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581133446) (lf 102258474123275) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 864785690750517292) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 101166210785318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 747687700647411744) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 1116998270033264704) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 981890277923356724) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076771388835266596) (lf 6494019600652427411464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 1071957877524906022) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 1035953267681312868) (lf 15235080355) (lf 15235080355)) (node (lf 15638143185) (lf 1026922976736215098) (lf 15638143185) (lf 15638143185)) (node (lf 7315497005) (lf 882806691430170636) (lf 7315497005) (lf 7315497005)) (lf 3408231))) (node (node (node (lf 221195) (lf 136347495104523) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 1117018059967332376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 1117015860944044118) (lf 15101206735) (lf 15101206735)) (node (lf 1007707) (lf 8560027923010472411158) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 123151745187851) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 864785692227010604) (lf 16644571321) (lf 16644571321)) (node (lf 1008927827197264028) (lf 675621317093015560) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490073) (lf 118759604551712) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 119852807913483) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 123151745450036) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7305766411889671651336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 855785096081817648) (lf 3342667) (lf 3342667))) (node (node (lf 125355869642884) (lf 1035913683047514136) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416439491) (lf 1026926274868330560) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047094321) (lf 84672327712794) (lf 7047094321) (lf 7047094321)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 1333122667527847972) (lf 7113965592) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082829) (lf 981896874993303628) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 101166076821540) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479093893) (lf 1026906486276390940) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 8043618171436002656284) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 9150621013826612281444) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577847519) (lf 972878684648833046) (lf 16577847519) (lf 16577847519))) (node (node (lf 5838675991) (lf 102263641784378) (lf 5838675991) (lf 5838675991)) (node (lf 855787295844155546) (lf 1008900880974135340) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 7010456377123196321800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 882806693040783396) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 125353654517846) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1035953265466703924) (lf 125907840311429) (lf 125907840311429)) (node (lf 860263) (lf 936830095749414924) (lf 860263) (lf 860263)) (node (lf 3490135) (lf 936857586492899398) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 102258473893899) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 981896874993221656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 123151745466452) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 909820593149919274) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 981879286095626284) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1008892084881113116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 12349243515) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 828755800259641370) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454856) (lf 105562176667712) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575599) (lf 918836583665713204) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7969732104954111623176) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 7674638259462424887334) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820304) (lf 1117012562409111563) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335815) (lf 981886979388653626) (lf 14564335815) (lf 14564335815)) (node (lf 109412288176133265261412394) (lf 8781343810401557757964) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440993))) (node (node (node (lf 319495) (lf 123151744958475) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 126450683002904) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1117018059967332436) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 738672804677025814) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 105562444922932) (lf 3288473613) (lf 3288473613)) (node (lf 169332575739954) (lf 981879282806980652) (lf 169332575739954) (lf 169332575739954)) (node (lf 120410684874907) (lf 101166881923120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 1044925280483049504) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1008918476045942860) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 105560230330420) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041039229124) (lf 828759097586614280) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 8560181054193896308774) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1117018059967332363) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 8043699256020504772672) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 130307430383788) (lf 8781559983183671934988) (lf 130307430383788) (lf 130307430383788)) (lf 3391851))) (node (node (node (lf 1269899) (lf 85765396856843) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 774704901304713244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 126450951569494) (lf 15101206673) (lf 15101206673)) (node (lf 2105589) (lf 8560036930209727168534) (lf 2105589) (lf 2105589))) (node (node (lf 10134659219) (lf 126452897726516) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 918828887621337132) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 747678911131074568) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 6272640672762163413028) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 125351037141003) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 136347495596084) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 936849889374634032) (lf 3490125) (lf 3490125))) (node (node (lf 127005338427555) (lf 918828887084204056) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 8265123235300205346880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657385143260282928) (lf 792718206745051162) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 94565113888792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1008911876761583680) (lf 42336231399437) (lf 42336231399437)) (node (lf 958515) (lf 93468420816928) (lf 958515) (lf 958515))) (node (node (lf 42333143965709) (lf 918820095219302428) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 837755296490618908) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 828759098526138390) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 7113965579) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 8486421102795223040044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321435) (lf 972858892500008968) (lf 15101321435) (lf 15101321435)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873420) (lf 136347495596039) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 7114244148) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 693635715870965772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 8191246178216592326704) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 1008908577555300376) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 981896876067078220) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 999889287162609700) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 747672313188892680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999085758) (lf 8560172038198548529174) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 86871553228934) (lf 1026922978950807610) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107357) (lf 8265123224305089069100) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212113) (lf 101164196823048) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391789) (lf 7969885242734605287460) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 9329000534) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 136347495776308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 991337) (lf 6051207673089068548108) (lf 991337) (lf 991337)) (node (lf 3440987) (lf 1044946176573243466) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 112159246352408) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1117004865827602456) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1008926169741606996) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 972874286468104240) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 1035922479140667403) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 8486511165991677591580) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 765696607303057434) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 8191120065332397817882) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1026926277217255488) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1026922976333217844) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7010510420318724866056) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 882806693175001126) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 1035951066443415563) (lf 2886000675) (lf 2886000675)) (node (lf 15637995657) (lf 8486484160886587736122) (lf 15637995657) (lf 15637995657)) (node (lf 7315742797) (lf 7010510422517748121612) (lf 7315742797) (lf 7315742797)) (lf 3375461))) (node (node (node (lf 1630343) (lf 126450682494987) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1117012562409111576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1026940568519524438) (lf 1712209) (lf 1712209)) (node (lf 141303956185273) (lf 972859988789952534) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288604689) (lf 9060401204) (lf 3288604689) (lf 3288604689)) (node (lf 7986274327) (lf 1116987273641361452) (lf 7986274327) (lf 7986274327)) (node (lf 999919527894007962) (lf 936859781019861066) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 1044926379994693664) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 112159515033676) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 1008918473160097844) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7010555475006696325162) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565667) (lf 1117019159478976523) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 747680011448008726) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 112155286732824) (lf 3288653833) (lf 3288653833)) (node (lf 12249124497688531386436) (lf 112155958083660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974899) (lf 111060607123488) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 85770967367708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1008892084880834588) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1117012562409242714) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 8191147084731138834454) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 136348770959412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 981879282807242796) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 6493929528659879837704) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 119855827861590) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 1035947767908483124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 765693309909024780) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 85763786211339) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 105558753935384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1008918473831350348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 101166211039270) (lf 1859763) (lf 1859763))) (node (node (lf 647179) (lf 837764098019508268) (lf 647179) (lf 647179)) (node (lf 4362477615) (lf 85767679016988) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603545) (lf 134700107661324) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105593) (lf 765696601867157530) (lf 2105593) (lf 2105593))) (node (node (lf 86871553228934) (lf 102263910383674) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1044909887320227848) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375413) (lf 8191327236412815376420) (lf 3375413) (lf 3375413))) (node (node (lf 35736342732825) (lf 1008926172358901850) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893165251) (lf 918836584336949306) (lf 13893165251) (lf 13893165251)) (node (lf 16712016101) (lf 7231799293808627335180) (lf 16712016101) (lf 16712016101)) (node (lf 3162463) (lf 8560226103384309628990) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074183301) (lf 9328820248) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 125351037141016) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1117012562409111636) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 909834886801080388) (lf 974935) (lf 974935))) (node (node (lf 1433759) (lf 1116987273641295883) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 9150620974244193681436) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844702937114) (lf 936833393143447578) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 909828290133966874) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 105560230330379) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 918839882200645684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 8191102041038283653128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1117015861950873696) (lf 15235063971) (lf 15235063971)) (node (lf 15638143173) (lf 1008908578226700346) (lf 15638143173) (lf 15638143173)) (node (lf 892973) (lf 7969759128750899150860) (lf 892973) (lf 892973)) (lf 3506533))) (node (node (node (lf 79174032212100) (lf 9329000472) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 1117015860944044056) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292496) (lf 1026943867054456918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812229816) (lf 6493992586751244533782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14026940557) (lf 119852807651339) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759026647062) (lf 9150422824656682041388) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 15101305037) (lf 6272523563778688778248) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 108863999754272) (lf 3326231) (lf 3326231))) (node (node (lf 156132597514252) (lf 5772050443) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033730115) (lf 1117004865827602484) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 999900281473581064) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 936849888971980842) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 85765396856856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 105560230494272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944145) (lf 936831195797913622) (lf 7449944145) (lf 7449944145)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 123151745187864) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082885) (lf 1035940071327039564) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 130851816718368) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 981870490002604060) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 1116978477548339228) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304900) (lf 1035951066711900256) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248936159) (lf 891813891356016662) (lf 17248936159) (lf 17248936159))) (node (node (lf 10000416900) (lf 102263641767994) (lf 10000416900) (lf 10000416900)) (node (lf 102816351084699) (lf 94565114216492) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 7969669054559328321544) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408169) (lf 7969786163542802956324) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 123151745466379) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 1035951066443415604) (lf 15369609413) (lf 15369609413)) (node (lf 7047274597) (lf 882786900220870668) (lf 7047274597) (lf 7047274597)) (node (lf 3359063) (lf 1044939579503476798) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 9060122648) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1116998268757737496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 1035940071595622476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 1044926382948024358) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 94567328809004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532529) (lf 85769021194268) (lf 532529) (lf 532529)) (node (lf 66526963769429) (lf 9933119520) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 7969741122048971030554) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233353) (lf 918839882200645643) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341791) (lf 1026915280154820652) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7010555472807673069606) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293649) (lf 1035947767908483083) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253893) (lf 1035930175722389562) (lf 14564253893) (lf 14564253893)) (node (lf 58830516477995) (lf 7305604284502109274124) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342687) (lf 8191291228506517274698) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 119852807421963) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 119852807929880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 1117015860944044116) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 936859783100235850) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 102263909990452) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 918828887084269612) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 792723697592205344) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 112155823800331) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 1008911876090232884) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304034852) (lf 828755799051681800) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473729) (lf 7674728331454972461094) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 1035953265466703883) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 9150611983537613340730) (lf 14564335753) (lf 14564335753)) (node (lf 15906676941) (lf 909828289194442764) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 352267) (lf 136348770959384) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 126450951569432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 1035953265466703958) (lf 15101206733) (lf 15101206733)) (node (lf 1007675) (lf 6494001593950499291158) (lf 1007675) (lf 1007675))) (node (node (lf 936845489248239752) (lf 123154631229492) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16644571321) (lf 8412580083304722071596) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 693635715602530312) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 972886377069330464) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 123154362794068) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 125351037141044) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118569510) (lf 7453340364479616499720) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375437) (lf 882806693846089776) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 85769020735512) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1035933474257289280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385143260479568) (lf 738675011216506906) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1333122666856742920) (lf 136347495333912) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 130305886871749) (lf 1026932871938097228) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 891802896105521188) (lf 2023669) (lf 2023669))) (node (node (lf 112711552966797) (lf 1035913683047514123) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 8412553052910864777244) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1117018059967381604) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577847487) (lf 999900282413105174) (lf 16577847487) (lf 16577847487))) (node (node (lf 47830836371475) (lf 102263910219834) (lf 47830836371475) (lf 47830836371475)) (node (lf 846779546229620890) (lf 1026915279752052780) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315920) (lf 7305604282303086018568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 909828290805055524) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 126452897726550) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 125351439925300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 972858892768444428) (lf 8121032807) (lf 8121032807)) (node (lf 3539287) (lf 972886383511928902) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630814725) (lf 102263909990424) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1008918473160097816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 125351037157460) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 936842190914191402) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 1026906483659030556) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691900407449987498008) (lf 127553281941608) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323049480) (lf 105562445103168) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12953575583) (lf 102260219002932) (lf 12953575583) (lf 12953575583)) (node (lf 6913024035) (lf 8191093033839028895752) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 7969786164642314584102) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 1117012563684425818) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638077639) (lf 1008908577555529786) (lf 15638077639) (lf 15638077639)) (node (lf 109412288167125515646877738) (lf 828752500785184780) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473761))) (node (node (node (lf 581639) (lf 123154631229464) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 136347495612440) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 126450951569492) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988130267224) (lf 747680004065984534) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5435957261) (lf 112155286732811) (lf 5435957261) (lf 5435957261)) (node (lf 169332575739940) (lf 1008900880973856812) (lf 169332575739940) (lf 169332575739940)) (node (lf 999920078253867210) (lf 855780694075883568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 792724797103849504) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 1026932871938015243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197695665) (lf 1116998268757737524) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 7010555456314998652936) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 7969930279830390702118) (lf 3178821) (lf 3178821))) (node (node (lf 3557138469) (lf 1117018061242564708) (lf 3557138469) (lf 3557138469)) (node (lf 1044949476048404616) (lf 8412634137495366893632) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1957999) (lf 7969930265536739541004) (lf 1957999) (lf 1957999)) (lf 3441003))) (node (node (node (lf 1400971) (lf 85771235524636) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 774704903586414620) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 1117019159478976598) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105581) (lf 6494019608349008805910) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 126450682724363) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 918828887755554860) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 792714907404861448) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 6494001601647080685604) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 126452897726548) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 119852807929908) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 7969930263337716285448) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 972878686393663536) (lf 3539277) (lf 3539277))) (node (node (lf 95668720124038) (lf 94563637493784) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 8412697187890150195264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385142991847472) (lf 972862191840198682) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 1116987273641295896) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162629) (lf 9150593972437638709312) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007735) (lf 96766955749408) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932933) (lf 85770967351324) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 85767544537116) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1026940568922259546) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 7010555464011580047382) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 9329000500) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 918828889097732140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195679) (lf 1044916486538067976) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7969741127546529169444) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 136348502523988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 136347495612468) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 81373255958540) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 7969930285327948841008) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 9060122635) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 1026922976333217816) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301325) (lf 9150566957436944203852) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 1044925283436396580) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 94567060111404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 918820091528314908) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 134702523547656) (lf 1777753) (lf 1777753)) (node (lf 140753998954686) (lf 7969930271034297679894) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 86871553228934) (lf 1035930175722176523) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 855758700152094728) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 8560181053094384680996) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 136348502523990) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 8265006138411358617658) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 999913478834339920) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 112159514787864) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 5772050456) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 1026940568519524436) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 1044931880506163248) (lf 991351) (lf 991351))) (node (node (lf 1302663) (lf 94565113888779) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1008892085552283676) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 101165405528090) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 8781415875692177211418) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1026926274868150283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1035930175722176564) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 7305658325498614562824) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 891813892429758502) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 123154362876000) (lf 11208532131) (lf 11208532131)) (node (lf 14564335813) (lf 981886980462428218) (lf 14564335813) (lf 14564335813)) (node (lf 7315742765) (lf 7453232280287582666764) (lf 7315742765) (lf 7315742765)) (lf 3391845))) (node (node (node (lf 1122313) (lf 126453166161944) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1026943867054456856) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223439) (lf 1035947767908483158) (lf 6510223439) (lf 6510223439)) (node (lf 136904835801273) (lf 1044917583901622294) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5436088337) (lf 5771788299) (lf 5436088337) (lf 5436088337)) (node (lf 1396149972701069334) (lf 7527109346167288709164) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 15101305051) (lf 972891876976427088) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 101166881308704) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1117004865827602443) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119024) (lf 1026932871938015284) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 909828288926007304) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 7453277332776530870314) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 1117019160754192486) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1008911876090396736) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 765694409957523478) (lf 16040911055) (lf 16040911055)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 5637570584) (lf 7046832167) (lf 7046832167)) (node (lf 12249124497688531386380) (lf 981896874993287244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007715) (lf 114359142055968) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 85767678558219) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1026906483658752028) (lf 7449468967) (lf 7449468967)) (node (lf 119860928987282) (lf 8486529217773582450784) (lf 119860928987282) (lf 119860928987282)) (node (lf 1153055660864929980) (lf 8560081966206000955414) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85771907383428) (lf 864793392365174842) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 1008900880974118956) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070879) (lf 828744803935240200) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 119852807929867) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 119853881704500) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266164902) (lf 792714907673296908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 909831590682116158) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 85771235328024) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 105558888153112) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 9150593979034708475980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 891803995617148966) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 864785695783780396) (lf 385055) (lf 385055)) (node (lf 4362477613) (lf 981870486714220572) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769431) (lf 81373256704012) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105569) (lf 6272640667264605274138) (lf 2105569) (lf 2105569))) (node (node (lf 18143619768329) (lf 1116994970222805003) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592315) (lf 8486511174787770613804) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 6494019617145101828134) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777241) (lf 1008926169741606923) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 8412634134196832010298) (lf 15503843527) (lf 15503843527)) (node (lf 136355080093924) (lf 7674521151578461880332) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244383) (lf 7969930296323065118788) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221666949) (lf 9060401176) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 126450682986520) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 1026943867054456916) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 936856484565352516) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 483379) (lf 1116978477548781596) (lf 483379) (lf 483379)) (node (lf 12765696388194831515674) (lf 1103500666297057306) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 936849887898239002) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1116998269764829248) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047604256) (lf 105558753935412) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076773038304280644) (lf 8560036922513145774088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 999900283486847014) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 1117015860944044043) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 9150593969139103825978) (lf 14564237449) (lf 14564237449)) (node (lf 7315693645) (lf 828759097855049740) (lf 7315693645) (lf 7315693645)) (lf 3539301))) (node (node (node (lf 1138699) (lf 136347495104519) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1035953265466703896) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 1035951066443415638) (lf 14027448525) (lf 14027448525)) (node (lf 9187586568371679461560) (lf 828752501456273430) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879456905) (lf 119856096297012) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759831953430) (lf 7527136367765052981292) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 111063023042592) (lf 3408153) (lf 3408153))) (node (node (lf 156132798865420) (lf 9328836692) (lf 156132798865420) (lf 156132798865420)) (node (lf 5033746499) (lf 5772050484) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1044936277747367944) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 1044936280029069354) (lf 3195211) (lf 3195211))) (node (node (lf 125355399856260) (lf 85767544340504) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 1116998268757901376) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944113) (lf 972859992816943126) (lf 7449944113) (lf 7449944113)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 125351036878872) (lf 7046733833) (lf 7046733833)) (node (lf 121510062301387) (lf 112157300260940) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 747687708029403172) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1008892084880637963) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 837755298235498524) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650886656068) (lf 9150621011627589025888) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 17248936127) (lf 909828289865531414) (lf 17248936127) (lf 17248936127))) (node (node (lf 85771907383428) (lf 102260219002891) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221098) (lf 1116987273641623596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018337) (lf 8559964864919107715080) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 8191147092427720228900) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 123154631229526) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 123152416636980) (lf 13758931077) (lf 13758931077)) (node (lf 7047274597) (lf 891794099475628044) (lf 7047274597) (lf 7047274597)) (node (lf 3408215) (lf 909834889216999492) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 9328558104) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 112155823800344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1117004865827848268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 792727002838073386) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 94567328825388) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 1116978477548601372) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 134701181468708) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 8560036932408750424090) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323049494) (lf 105562176651328) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115691405471) (lf 9150611975841031946284) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7305703377987562766374) (lf 3522869) (lf 3522869))) (node (node (lf 87045020344130017658339344) (lf 119853881704459) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15637995717) (lf 102261695610938) (lf 15637995717) (lf 15637995717)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375457))) (node (node (node (lf 73735) (lf 119856096296984) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 123151745466392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1035953265466703956) (lf 16040730831) (lf 16040730831)) (node (lf 13872496543863466164312) (lf 999917874464931928) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1140957193) (lf 105562176487476) (lf 1140957193) (lf 1140957193)) (node (lf 102266595197074) (lf 94563637559340) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245066907) (lf 101166210834470) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 101166075904032) (lf 3260685) (lf 3260685))) (node (node (lf 120409073885339) (lf 112159514869836) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 1026926274868150324) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425509) (lf 7010528434717234380808) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 8560172046994641551398) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 125353386131556) (lf 15235113123) (lf 15235113123)) (node (lf 15638077577) (lf 1116994970223198266) (lf 15638077577) (lf 15638077577)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1117019159478976536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 125351439925334) (lf 14027432081) (lf 14027432081)) (node (lf 1007725) (lf 828753600967917590) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 125351036878859) (lf 1204243) (lf 1204243)) (node (lf 2031801) (lf 864785693569187884) (lf 2031801) (lf 2031801)) (node (lf 53332690034775) (lf 81372987523080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 972891874627551264) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 123154631229524) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 126450682986548) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 7969849198544423469064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440973) (lf 891813893100847152) (lf 3440973) (lf 3440973))) (node (node (lf 319523) (lf 1116978477548142616) (lf 319523) (lf 319523)) (node (lf 927853687049044106) (lf 105560230510656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385143260479536) (lf 747682210471264282) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 102260219002904) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1035940071327055948) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 909817294615035940) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 85769020735499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 9150422815860589019164) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 1117019159479009382) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577716415) (lf 1044936278686892054) (lf 16577716415) (lf 16577716415))) (node (node (lf 5838659603) (lf 981886979388424203) (lf 5838659603) (lf 5838659603)) (node (lf 855786745484361882) (lf 1035922479141011500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315872) (lf 738665108095631368) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260715) (lf 936849888569327652) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 126450683002891) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1117018059967332404) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 999880490532716556) (lf 8121032805) (lf 8121032805)) (node (lf 3342681) (lf 1044943977549987910) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9463472261) (lf 105562176487448) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1026932871938015256) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 126450683002964) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 101166882127920) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1035913683047989276) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950553) (lf 134702523662358) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 981890280943468608) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 102260353220660) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8560027915313891016712) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 8560081975002093977638) (lf 3473719) (lf 3473719))) (node (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 1035930175722405946) (lf 14027382921) (lf 14027382921)) (node (lf 1941613) (lf 7231862344203410636812) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1008926169741606936) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1117019159478976596) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 792716001010778134) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214731785) (lf 9060384820) (lf 2214731785) (lf 2214731785)) (node (lf 4228276247) (lf 1026915279751774252) (lf 4228276247) (lf 4228276247)) (node (lf 999920078253867162) (lf 909823889604427824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 1026932874555457612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194305118384) (lf 112155823800372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003056068993060733092) (lf 7305703361494888349704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 8560226090190170095654) (lf 3195205) (lf 3195205))) (node (node (lf 6778363941) (lf 126450951569419) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874094915720) (lf 918839884214009920) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449960551) (lf 693636815919464470) (lf 7449960551) (lf 7449960551)) (lf 3457387))) (node (node (node (lf 1663115) (lf 837755296490422283) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 8412490002516081475612) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 136347495776342) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 828755799991205910) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 126453166161972) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 8043699245025388494892) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 101165002981384) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 846763051944411276) (lf 126450682986507) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 123151745466420) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8560226073697495678984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 1044936280431722544) (lf 3178833) (lf 3178833))) (node (node (lf 1035923583015338118) (lf 981879282806915096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 8486484164185122619456) (lf 1679437) (lf 1679437)) (node (lf 1657384043480219696) (lf 1071941383642529818) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p33226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec84750af8ce642ba817c07d205d409e03e9026a05301f481450218c7a40821fac07f07e9029e03c80a6814701e4051455d8c7e15721fbc07f07ed0fee03f83fa8403018c10041ff80c607fa11ec07d047908d603e8234846f01f411b423980fa08e27eac07d1fa908ee03e823a8cd318f433440a180f2028204fc079013d029603c80a4824f0184093455b8c7e156a2b1c63f0ac5157e31f855e8ac318fc2b0466b8c7a19aa336c63d0cd93efe03d8fbe82bf01ec0af415d80f60572102c06304094416357868ea20717543475101826a06e2834c06120d13a2639987298fe61ca20c0c5d9064e09ca0bfc1810d1a05fa38fc5d904e51bf679c82e31d1108b6039822c8763011c087436780ca0ec2116c14b045a1c7c37e435f86ce1a041af47738e9a1dca87fc04320311bde40986f683fb018c01581fca1fb09e407582c2a1f700b41ce50f980f6068c87650f783c23f42830c06320c143d60e382a320e93f5e03e8fd68dc3131c7ec40b58dc202d2835c03f00be41aa879c0f308a6034a878c4851fb943be2408fd8a1db03cc22a80d2a107420c04750eb85320b0a874c7630d8d439e02b80770d7a4332872c75b0eb20d42871c6f90ec943161b790c4a1c303cc86e50df8eca1dbe40a876ea1bb01f414980d287f301fc1fc5079816a41e409150db81d643621fec07f07f94366031829501a5435e05f90d581a20afa869c64d1fb1080e0318202a1a300cc04750cf817e0b0a866c43d00ae0dbc1d250cb80ae0e92372c6e50169432602b812f0245431e05d80cd057d43162d983eca1871b2c3c150c1819a031c0fe46db8db602d23fcc81b0ff2186a85fc057006e01aa85ec0cd018e4182832c0b520ca06f285dc23f057542e637486faa0df004405a906f0d751c863d98720900703ec096c06102591d864018760a16f03ec092412980c204a23b5c74d0ed542d61ab82c2a16703ec08a5083a10602d236ec6dd016942c636586d484530bfc11450af890a13dc265509580c64252854c0cd215142b603a8228a1570abc1a8471f8fca1c7a854c0bb0585429e33382fa8db31e1c3a686d8a14b013408a50a3852a0b0a850c8090ea5427e14a81fca13b196484dc679100e206c40c50998e661c5e3f98716a12f018407d81288d871b0c3c85095852a41823d1c81b0f45424e15a83489013202c40446e38dc602d23c5c81b0f15424631d82cb05b5423e16582d8a11b120c7ec508b88ae034a840c0e92101049603081a502491c6e409871aa113069409550878e1e1b2e40186ca825701840954743904a1d0a369c8150da53f6630d86791fb21fda833c61b20ce1f1238ec8150e3942160c68167016a0234841c6db10261b42840c079007e027a35ec76b016a1af437246df8dbe02d283fc0b5074a1b7c3b3c8030ecd41f61b784a1075501b6020806ca0f701fc22880d28dd3200c37450798dd2200c36f46e790261b9a83bc2a120eb018c0fe50738fca1bf2838c1e118d91be640a86f88ec7204c3b1506f902a1b72836c70b03714196832870a82c301ec0b0506b81d201b2834c0fb0249419e41287f683e701f40f9500180fe40023edc81b0fb507ce14e823883d707ac00c81f282c701ec0818162a0cb204c36d506380c60a84830c1c703f91fc62fb86c18d821fc240bc8170cf1417e232842e8e8301ec0b146c58d8a1d02822d0450e85074e0e881d30c614176194902ca0b7046c0fc8e788d871b0c4075059835e147a82bc095087141560a28168a0a7201c397c81b0e5d1afe40486bf0ea60d22824c6790a42412440c5051a00600c2827c1b306951d3e3a78739904a1ce2826c2b51fd5412e3c5904990361ee2823c1b106954116412872ca00b0b6c398c679200a1cc232dc6350cb5410e274868ea083046c17547fb8ff6186a81fc7030f1b202c3c6503d8c9e1a92379c6c30de540ee3d487c10e9140e63c487a1904a1e8281bc7890f2b20943ca503586320c6c1698236a0671c0c818c80b0e6140b6278902ca05f075c14f8236a05b02540c24fe18c9a12c408d84a48c3f187c7f0502b86521a3a814c29d0469409e14d8236a04b1474811c80910161eea810c6ad0cd5407e0e581c90639407618c831d00fa072414e8236a0370ce418c501980be03bc0364fed86f23fb280bc07f08b20de41fe5015821e00ac0f7501386460c72808c0bb017e1442337c64f0cdd403e358900d864e1a3a375c7e50dd504b60d3812ca01703140658030a01318dc2aa90078cf21f24802c80b1039400e0e581cd0c61400622d83fc9fff0194334865107613ff623180d29ff713b421a4ff9805a045a7fbc05f00d91eb640987ac9feb03ec0884ff389da10e27f8c63d0c9e19b27f7c46d0ec6204c3bf4fed80fe11641fa45278a4e14943474feb8cf20d2440c881b0ea13fa632384bb0cb53f9e2ec86211fcb13c4195868e9fc718847f0c3291fbf13c43474fdd8ce60f9c2e284c91fb719e43d08fd9904a205a7ebc29f04713f560e782349fa719cc2e283e70b753f4631a86590aa23f3e40387c790361f1a7e6c24f1f9719e439487f3103d3f2631085d91f8f13b43474fc58ce60f9c2674fc388e611ec0694fc18c6a1914259865a9f7f042c0af4fbd8c6a191c32d4fbb8b9a0acc2ff4205839e0a6c1024fb98ce613dc24284c8881b172c2064fb783f2086a32bc6350cad) (ReplayFast.packedGroup 6 0x46cc33a807300ea470a650c07300ea3284493867511fa18ec8e051c391fa470640b82cb0e860c22650c7e1236a46e44da919500ee0c8419c868f0d4e18cc31e86230c7e25fc4f2901b13aa267c25a84d90c8a167c65091bba136195a8dcd1b50fc246e444e867300e601dc8dd868f0c66205c4bf87a1230d46ee339807300ee47048dd84ce860f01cc03a832d060e0ce449351c180e601d43018619102e19e43a187090612465c4938321129546e633991b50fc201cc03b91b9237b461c4bf51b980e601d43d587a10e96205c302863306121a3c1928926a36f18cc40e51b5a36a46e444e51b5a36a252c0398077232e1c1438087090ef21e848db89b50ce6133c3018678a36b46540398077236a249c19c86a709ea46f44da84e909a613444b08ccb199246fe80a919ea37b01cc03b8673099a46ee3d491b3103946e6039807709d613c44bf89b512c2461c8cf87790f4d46d633a919500e601dc03a91b5060e0c2419686050d4e200440b84f50ef21e8426689b5236f467c2748960a36b1d2c33c91b38c7225fa8d8c321235f249c47e91ad85960c228d5c1c9046d1f862df87e12356467c4b085d513be46844ea519f80ee01c48cf51ab8b7e01dc03a877913be19c42de86011001468603b807523151f862df807700e21f843ef877b234246a62df85d513be275433891a78c6e20028d2c8090fb9468e84d865aa34325848cfc469081d46761538364a3371a7c18c519780e601c48cb519980e601c4192889d232f06c40b55195933e193c4f284af0c8246528c7d0af231e1e928cac99f12fe120432d9193900e1e2c24951918e8a463e404865aa31b01cc03a8308a31714e42de518988ba17aa8c3c483099d46163bc8704a30701dc22486daa303005c0f4517f89e2417419480d300f206128bec68b0d1a10ba8bdc4e909c51fde2b987d70fed44ce0db9133011545e602580a0a2ef0fe41fe83731fe545d602681eea2e7100c86687e70da61d928b8c63f03dd45be2778188a2db00dc1d28ddba1d201aa6eccddb0ae237628b5c29908ae17aa7dfc5d9086d14c626b8fbe8a5714c433f852aa2d30a5c15f5167811644cc0dc516581ba00ec204808ea2c705740b0810b09b945860238114a2bf03cc15f515d898614422c1c5810b0618c2134c2690d1d456e0668126a2b312fc17d437b86fa0dec3185157852e0d5c8aa510984d644228aac0f30585454e22086daa197013486587e4a2a30d6c347514f806610248a6c06b229742c40465149809a3fd28a3c03300d5451607d83b08d8b1b14175474f8e9e0d228a1c0ef2109450609280171fed0aee14c82baa27f00d4035513d83520d0a89dc357052e0b0a89cc297035243b27fec1a91ff944de28d846ca26b0dac1d151338da61c32898c45f06cd3ff61528ffca187430c236512fa10e06e2896c02b022944ae1658302a2531024046512785b21cbc3a88348a24b146c0dc51238af60d9a136c26f04da1a3a890c0ed02fa109c050435986b21a3a88fc2cf060a44763a18816a2371d7c1ff838ca0db1b6c836501fa03e07a285cc1232172051a88cc37106cd445e01081e8a22b0bf41a151138d761cb2888c0431fed443e2b5910d86d60e92885c45306cd442621480a284eb1d6433c427184ea1a2c13850f38efe11b230fc3950baa187c2ad50e7836e434638786cb00d51ff63cd87fca19700ac08b437781da1094051437586ee0dd431850c9832e1b6a862c6ad1fe142160208ff6a107207483ec7bf0a3940563bd881c9fff011c8594ff980363fe2412c0712105208e06c908490431114873422980ea08a240fc0e308d9206e03b90c49033113c2804815888e41f2409c63d1ffd19be31e866e9017013480a47fb80ca43ca3f9c18f21911fa621f90ca8fcf01c486847e5809a07a2035c05700d516ee33885ba8b7b19c42de45b98ce216e22dbc6710b6d133633984cc899319cc26445538c6e154a047c071011d08ae03a822a828f01cc0a3414b80e6052a1d3c05d074d0e9602e83a4811701c404543eb80ee0faa1d1c05d07450eae02e83aa875301741d4414980e60522091c05902450fa603b83e8811b01c4046409180e20242206c46908190b6e31d82da85bb18ec16e44978c72125a24ac6390929124e31c849285b318ec16c43ed80ee0fb232cc6350cb10c0e33a8302899f19cc26744cb8ce6132a184c67506110c1e33a8306860b19d4182465d8c6a1972248c6390921155631b85548a9f18dc2a745518c6e1542036c06100d91f5640587fa8f93202c3ea479990161e6239ec80b0e791bc640586f08f83202c3e4476d90362062392c81b0e491b6e40986da8d73204c35c475b90261db23acc75b0eb11d2e3ad874a8e6f1d6c39b472b8eb61caa38cc75b0e311c263ad87088deb1d6c37a47bf8f821efa3d4c7c10f511e6e3e0879a8f231f043c8477b8f821dea383c7c10e0d1f7e3f987de8faf1fcc3eb47798fe61de23e5c7f30f951aee41286ba8fb320943ec47d1904a1f423a6c74d0fd11ed63a687b48f3f1d343cf47878e9a1e1a3d9c7b30fcd1ec63f287b08e231f943884011902a00423afc8150ebd19e64118678903b208433c4819903219e2400c81f0cf11ffe40e86788c37200430d47fd8ffe186a3fbc7fd0c351aee3fb861a80231aec00846b98d720042883c04d021d427e031909ea11f)) (q (ReplayFast.packedGroup 6 0x37da92ecde705fe377a92dc07b11de23a40a2811b1bbd496616787390e860c140a28991208319348205255859e01ec41b885705b605143968ddf1bee1d0c1718304a4a7030c013907500fe01ec92984e109c613d423f8505059e009400a810f24b2495416d87350f22473c2498851896e214292cc85d24a2265a929c2cf004a005408784e724a6217447a82db0e6a1e444cb9257890212b42495253859e030c013907524aa0b6c39a86f30f22473c42884b7035e384409e92531c05495605b80151fee20dc25b81af1c22380c67b92538cce084470952518c9a046c25684a5206e124a927c493249b0b6c925c7370f25492603c8025002a01ec08a817ea48f12147e25245818200940934ecb828a3b2a921c8010d8217d288ec67500fa01ec1848cc3223949062e38223061216e43ef87468fe31fc44004df980fa01ec6fc523f818602dc161523d802a009c0f751cb8b52472a91dc7e10b7148e640086c10bf548de33a876ca46b17042e688c8a44b19d491252338b962072858c2cb20091f9e019806b21621f9a918c2a70bf548be06180b7057d48b6360880092ff25fc3ff522ba3661242914c6350cae201c3e3876d0c1e1542913c63b0e5e1db412682dca44b171c11188170e860c0a911c1d503ae18c2910c6810cf60b4c31881d70639487e03a827f0dc548760e381fea1bf46e419580a087db02ec23e43ab888a0dbc1d590df07d9486e079847ca43311241b785710755485e2b883a8a42b03e483c521380ee111c36d521184323d42907c28d033a1b7a906c51509fd096e075825b0145482e0d0831302b948262e491d0a40f120c26552058a72154a901d1ed01a601ec18e5201880610046ca51ffa1363ef28fec2b31fd547ee2fb91f98d8220326edcddb07450bbe6ce81331b050b9e173860d05dd47de0198403011947d626283e8a3e741cc36b808ca3e3120c7ee51ef8f7e20728f6c07d053a034a8f5c0f91b0910a6214847ca3d304243a0507980b241e28f3c0510ab315640f751e58d5e1a8a8f1c44d0ace0e928f0c19f23bf040c09351dd83420c4c14e8342858b03ac05142bd858a02f415e51dba0621d4a8ecc4f1013a06228e9d1d306d1475e2cd85f6a3ab0cb41b151d3a27214ca8e8c5370aa1473e24084a90925473635a868e823303f40ae41138232005c08951cb872a156a8e4c5c9102d471e31c8800a38b1c240b651c38f821f728dec8010d8217fa8dcc0ed014546de33486250ab946d6164873705b146ce3c8881ca3631de420851af8b8646828d4c78b0f8e153c30a8490a32b172c3ff51918b96467a8c6c5c7102e1f642dd4ccf90021f7c2de47458e8a40c484849e58f1a1d124efc4eb138927563dc851c938b055c26f49b5858e0b6a4cfc07300ee461c24187a512ff1e342494961900e196a4a5c469124f172c20748658a861504018430d896a124a183c9df060e170433886ad13ca18d435789c500ee01d440b876d0fb2201c2de86090cb6267c254897e860f0c1c4e2830d0f4e1eac3d487290e9621944da84e7124e277c338894a924f277c18687a70fbe16fc18389c510ca26d4273850500ee01d42dd85dd124e1a8c462c62709b921964b0830d0f561d2c3d387df0e521ea44ef85c12342275466785d710ca2312667c67312952586339830d0f520c1c4e284ed12c225fc2e586391039252e4a585cd0b9223144ea8ccf0c7e1a3a4a5c07300e201d48db868f199e231412982b32362252a667c07300ea0c8c8d74865861a1e9c394807100ea0ac4129470586461a3a319c2b304a50c3618389c50c6601dc03a8705136a141418689610b96249c26e8627133e1a9c35182a50bba277c2f585bb08ae1f742948809097e27947e08864924f0c344b0897f060e271428285cb00ee01d44ef89270bba11742dd85eb0fba0a9440486a70c82193c4cf89e50956196a493c6710b9618e435186410c9e267c4f2889d8956468a186c97f060e2714282889d124e137c66786a30c3a1904327899f13ca12ac8c8830c999f0c1c4e28505124e13744ef83ef09be227403b80750bba17ac2dd82a50fc61a9c3a5861d0c9e0c344f24927860e271428286270d4e1a8c152892707de17aa493c307138a141431386a70d460a942ee847f113a25fc03b807513be17ac2dd84570fba1f7c294878d094e12441c291a9085d22762e089de861b18d418389c50a0a277c338830d0fc31f7c400430d80ee01d42dd85bd2342177430b89d50d521754347918d061a249a382c07300ee46f2319c07300ee139c667430780e601dc3198705060e1d243d49194860f1c143198307113a13c43f043078e0a18cc0398077060e252c8cb87010f4246562e5896109d2333e8de89b499430cb41a543078e0a18cc8ca807300ee0c1c35384f511fa1c043d084cd136a13a43f048fd80e601c40b647e18b962582382c633199e1c144938ca1113a1f8403980750c7e46cc462900f11fa252c165919706121d0c38051b38b9a18ca382c6330fc246cc4ea863f0d1e0c8c38251b38b9218ca650c6331942333e2e489d4994318cc3f0863f0d1e0cac382c5cd118918ce3f0851300e646d48dc89b51942252c8d989270e0a1a3c319863d12fe279425a91c3232e22740ab84c1199d470e38187091012466633c86070cb51c16038807523320c8c38288c511fa1ca40ee8254a367) (ReplayFast.packedGroup 6 0x104e31b841320121db412487ed0bfd257e3458689030a060c02380a2924b14fc4c8441390021de420948b3a02a1032433c5df0a7616da430c32b0bb2027413b484d87220e640184717802e43ea2fcc04b014d10d631d927080d301fc9228e0b016e005421a8ff710ce22cc2fc86b5124a020c11f80c500f200a41b389a1023636ac6878e9f1d2a01a48b98e990c9e0f4c33644359c1617e421a87170b5a235221ace0b010624942fc80c3004e41d492284350e2f193c2fc4435818a030c2f581f90d6a01fc03e88d50cda0f341e984bf07b21c5c2ec8435109a22cc7988e771ea616cc937484d908e21744268469070e3d5238bc1f9064e01fc03c807d04ee09e421982a703b610d490487170f9d10d603f807910c2257c4cd843511651c5e38c821a8bf3249406185f901060c9c70580c500f201f44b785af0bae17ac13b8279054e076c061802720ea1c5c4f389eb03f223fe2ef8f528e2f191c32c8807101a1cbc38b908f1f6e23fa4b7c9251c160314061807f00fa25bc7b78fa50bd627842d98faa92df249470580c3004e41d44b74cc78f821fba4b7c1f91ea124967058593124a25bc46a85a51983166c4f3496f8b4a24942cd864f13cd249632985a51c16164c46a85f90cea020c193807900fa0b3c2d089dd0bae27ac13c890d0b82076c31d88ac9227194446ac6b50cd522ce74b8d67025e3bba2fcc083064e382c03f807900fa2354459827104f20a9c2df85d90bae244c49689250b4214e40f085511e3a36f478687c7080616cc3f685f8916724b433885c1116649ac49848b39c1622cc49286b50b5a24a6327866a91670054013854903dd22b63ff903105b108b63b686110925020e04188b31262382c323924512520cb493186470c6a22b493a807d00f6201c40287390eda19cc309867119b2330466382e9050e07140ca80f9045924a60418e0b115a491406180b7004e0ac483a82bf1d0a3ccc1718f729167020c70586b51c72193c33585ab125222b406280c3016e01fc03e82bf056207e479c8f2f125a17ac2d98f4090a31e243ca84a483db13dc459408383da020c70586b7097e3fc221ac11b1b59020e0f692610106382c46788a5086a13b442892671379214646785cd24c222941678145223a27aa21ac969011210d411189ea886b01e403e8dc883db020c0f688cf059e19d44c58639086a21442e688010fbe27ac1119225065a1ac44b789e70ca61a942ee85b90a6a14e44ee85d5239526462d4855a92df192c29d8fd890a301fc03d847f090645ec4de4435818a02dc23e8e0b010607b446789d112d201f423489eb04463db20f6c6b5086a07b4194863d0cea22dc4cb896f1fd2214403c807b1da2120c4c884eb03093fa62df8fdf06653b4631c897e9d771e4424941ed886a382c32781ed116d3a8e0fc87f69cff14dc31b8fd89b5f01fc03d84eb09c136b673f8daf080236b273fc403080a3a8a21ac4351c161ad406280c10c9e19ac73f85110d4603140618e9d8b5617aa73fc32900f2009400a807b09d6091a21ac64f086922ce08d8e9c886b382c21a81ed116538e60618965804e41d2459c0c50182144403d88bf10ee22ec0a284f71da110d635a86751c1601fc03d864f0cd619b4253843509c213d44b281ed117e22d4459863924fa2696234908283db1ad43358025002a009c2d681ed022249b470d496580fe01e41e983cd086110d6705868d0d6a030c05b843490db47bc28f4435857e0da2041d2530106382c21a886d0446009400a807d022238e2436c9830cea191c31a92350eda201c32d84b910d9256e23a8532886b498403f807d086a13c4275895b1362272c11183e71ed514863c88490886b0ca419ac079004a005403d8247822a061a041d25301064924123424d89e210d2123ce0b0c8e18d433a807900fa222c25a887d0cb6201c397876d211e09341238dc88667174c4b24083a4a6382c92286470c6a19d403f807900de01f403d85cd103a1db43df88071fd2196c25789a5059e088c9128ebb1cfe37247b583350666020c0b39215087a111c2905283896a191c32d88070b9a1db2929d24524a54a062739266a4a722ac41982cf004a005403e807b022a0b6c396873924a622da93fc2db0e6e204432d527d8b8a232293dc07900fa09dc13885d7247949e63e58732a4ef0b2416d5261865201e403d9260a4eb171c49652739c02059c6c451c5a38a19e2938c731211d49be08d89a4a4db07740ef88f8a23b088c88e4e0b9c160bda935c64724c949a629c8550a4cf01fc03d850509c137e603e8df924ce059c702526780f201f46c652658c6a426c931c5a50cb14986277818492cb171c4b24e0ba492382a92fc3e70b6d49762d08550a4b30b6c9259258a4b70f9c2645259896e49562418492a4a70b3c9294e0b9c16009400a810f248a01f403d884d1232238c16782db0e5a1ce44b792538c9a046c92e82ea9c17009400a810f0186009c83a80b71fee491403e807b24a62204417887d059e0b6c39687350e721e44705925519e6046c4485255859e04bc09a925d05d6182c2494e0b9c0633dc6f082e3041a382c1ab8e06a4a7009400a810f248a494c41e807900f6377c08d891ca4a7009400a810f0186009c83a924524a649526efcddf1b06059c6f05255a4aa0b3c03e807b24b60b6c396925924ba046c1718991028a))) (q (q (ReplayFast.packedGroup 6 0x25f600f8013022a017c010897d24da07bc68382091c4d25f608d8ef289a725f44ce84810236134a945c1ef1aef175c3474937a2da1ad493789370b5a16ac6bb84d1250d35de6bb8937002600840f7928b04124a3a93ec5ab09a145b617890c49aef24dc06480b900c6017c00980211a96431432786ad0cd235dc2d6916c9aef018c02f8d4b00c2345400980210b5a07bc69d82071ac20d5c1718d76a3b31204248516d83de34ec10392909f5b16ac1f049d380c6018409981351cb924de49b835508ca019402f89d30ca20f8433091d91ad613424e9c6b50cd23eb48ec493786aa1194032805f0026008449b83e10b5a274a893c2c9224d40de15a83509f0f1274734497986d645b24a1c8d703c2251249bc35508ca032405c806500be004c01083e10b5a07bc16182f124f9245678082131e6d0d561aa864f122a1ab43348f87206e250c32786ad0cd216b4009802103de032405c8063058624dc46f8979056a078477e49438c9e1ab433490370b5a032405c82c3253a0ad44a184a912754a76009802103de019403180611e6e39d477e849d11ca07844cc529ba2260b6281bc5ad002600844e9c1ef019202e403280610586274c104820d1e2639b424e903693a702e406482c300be004c01081ef13a634cc2d581f9056a25224e9c5ab252e07840fc89d2a52f07e447d4f878c9e0d543568669122a032405c805f002600842d682c303de4a5c7c39299840e08246b05209a41241f693c82d88feb41f43fa5297802600840f7929581720324161806300be4a266a592891e0d3e1e02f8d3b1e52083494a4d7d9afa3d741068f86a52b0324009802122aa16b40f78f14a5271a842c7529185863582947c06100be4a367388d3b025e3b62945c06300c2017c6a58ee39dc639e248ac64f06aa018c030805f0d6a19a448a91d91a9639e42d692871dc704bc771528984263cf2943c83500c6004c01081ef10be0784783525380c601846f2806300be04cc67d51d980ca018c0308013004216b40f791d924a620d442f81e11cd212747805253802600840f7806300c212c447889bf0236078473451d9802600840f7806300c2017c42788e51332078469781331cd1245635a83550c9e19a448a8fad8b5647647794ef783f225f248acfad0d6a0d5402f801300423bdc6be864f122a19a46b082071a7616b40f74ef786aa494c0308ea70d6a004c010864f041219a479481ef1dee169c09784d0a4a73eb41aa9252a50b083474552538d6a494c937c64f0cd1494e00980210b5a07bc48a820d04123c528ecc4d10962410e0fc89c29a57017c0d98d2aa06f16ac7794fad86aa4312779c1f9133935ae0308d6b1de604cc09a8e609de735ac0308e9b025e3bca6b5cfad00c2017c6b581311a1d37ae6f58cfe9f5b017c6924deb9c1204bc6f54f9b803e004c08a4f91840e358a7c4c32b23b13db6275815703053cee39782da8f6f1edc7f04ded825e37b2795d0310f753c164c981b3127513460fc886286ab0d5433384a709a125c6690820f1a451e7606480b905851b1610882191db9134626882f1122a3c7c3ce86ad0d8a221e19c883986420d923cec01f00260454030805f1326216408d8de919e608646f846c58d5a1e7428e87b90e5e20e40d786c5110e423c91a891a907320d484788388f3b007c009811503b6018c02f8f050412082c68346c591ca237c468887902360b3c326848106523f841b2879d065a1b1248ac6ad0c9e032c063904306ae144435348878d5a21244b58915035e193408d82cf211e221c39683290e721e541758fe1065a12141b2904312e13c7e00f8013022a3522782ce351c2e08547154d7b89d61a3a6a4c06300be384c701821119ed34e67238cfd042238aa689d24b2121134e25290370921134606480b900c6018402f84d109a635fc7af8ea9041a3e24161835705c63eb2269c64f24da0194031806100be134c6bd8d131a9215ac4ce811b10c5134e327926d0d5a032c06480b900c608641088f3b058617ac8e544d1a4a6018c02f84d109a63c141088d3889a7018c02f820b042e3522268c06300be35fc7af82091e550d56356864f0c7a032c06480c701720194031805f00aa40841e683d324de3e647d38f9b1e9635a4288820d041200dc7bd8f1f057e099412c835504ce375c7b6868f00e20a1c26884d31f463b3c7788405088a208a1aac0631e96018474c835505c63e4293ec06300be350c79982131dfd49d610682091e2149be02f8d6900c63d2c06480b9058608347bd526d80ca018c933c53f0b19494e009802103dd1ede3ca87b6a46b120490ed1cf206e3f82821c6b50c7a032c06480b9057e486c19385d92085472e81e864f06ae40828bdc6cd0ed20e8c004806aa2e718ac31781d8a23b15fc90e4ee99dd20834772510b86e60fd287dc4d70e8140560e990749fbf0c947ef500d898a052a804c3810c613fc626c8fec9fd3013c1ce4fa5820e049a08cc17102313dce02685609edf11e42974f55865606148b780fd0e813d0622e838107ed3ce640087df0b6d3cbe3ef87a69e3b1f643964e1d9c3a388c24e8de29d2f018c0ff802701a53726190868e9b5b194c3514dab8c86195a66cc6b7201927861ef910b07c5268630b82d8933714e42a7460b8c161834927499189de14ba4b7c5c903c20b6439987350f961e442a886150925) (ReplayFast.packedGroup 6 0x24ac4638339233a094a458c5bb0b7e1c9445848b984a221ae344867d0a5a1b0e2dd8981097e27a443589a324ae1b0c7e048b18bae27623bac5990cb116ee2df854f0eea18ec33e807700ea22c48d085bb10ce16f42ee83070c2a36b445c84f50ce220047ee87791366467c28289c0917319f46d684f50ce216fc2eb88011fba1de445c919f0a0a22f2479c5a70cd216242c382a1076a41842af48b18b7e19c43f0c63b0fc11dd6338863b00ee01d48c6807700e201d47e582530be220043bc840e8a9f18ec33e85bf00ee01c403a87750bae17544b188b10ce21f842dd88670b7a177418386170ca61a942a788c19f96094a2a7c32d056624d4912854e8eeb1dd431d867d0b7e01c403a895d0bb223044ec867111e6094c15989470fc219c4039807700ea16ec43385bd0bba0c1c30b88170ca61d0c35283090672248a479c6711f951dd62df90fb11e617643ba8962a1f716fc03a807103c6095439390310e5618ec16c86130cf123ce2df88c70eeb468429c87dd0f821c960f0925c8a9f0ce4488425184a2153c46e85d925cd153e39292e911ee16fc03b8071081e1dd43ec854e8e4b4ba447b85bf00ee01c497588dd08d223cc392877921f54bae12885f10c6e01dc03a85d9115224148ebc67123191c9640682510be6119439286890cfa475a974c2510bae4b9e15888a8a3af141429484a7097e242c47386450cad43ee97384108e4b23b447085bf00e601dc8c387a70fbe1c940398077230e1e9c3ef877904a216fc0388075081e17c47e989048e4b23742ea88f70a9f46844824251920a4ba43f1872b0a9e0944183454fa5d21f6c3f685bf0bbe475a128d2e90fba1f042df82511152175c2ec88f711ba14e42d092e70a9d0946392890b0b7e01c403a90fb04a221640ef85a711ed4ba6392890b0b7e01dc43391a1060e23dc2d385d710b243ec45452e7870e2382392c9050e4a1f7440492630c8a239a392c5bf00ee01c403a91a10b7a23dc30485d724c61c9445450fb8b7e01dc038807521f6242c12987270e4620243ec92630c1216f2392c8070e4a094a8e5c3390d4943ee11f85bf00e201d417890fb0fc61cac12950fb8d0619f42df807300ee01d42dd8867234216f42ee830711ee14d42d386511b5a472c352858903520ce419d8e9320ea074c75c802b21f54b962cb81df0ba24742971c29504051c562cb81df0ba2087610e91d10f8e1c52970c02b002e07ba96fc319063e0c8c81752dd838e08028d2d1a50cb54b6e316858ca3f317fc8fc865ca5b303b405252d788ba0a7c2f552d58d5e1a9a902c38724094b4e2e085cb0b9230c2968c5cd16294b3e07782c2a59b0c7412c901c998f331c2fb52cb821643ea964c0411fe94b1e31883750a8a00c2914c4b52451409e1b6840107d13a4e0e79026922b24541068e92a58b15f41014a7fa58a29ec0f08a7ea58b07740ef8a8ea5874b0c5f384ab180d4b0e25484af17dd4b0625684b10966315235ec07300ba12640cb86bd22694afe2e7854e9327264c4ba84af12d5264e25a84ab13254af61648fd8a57713c40c452b9840e342a95bc48309214ad63c587b90a454ace15a81bca3df47bc29152b189b2057a957c18f01ca41e2956c1e90ac1487e8568721243d44ce06c9132a5571efc3ab52a98336445e250812284c7098c0099116a54f01d40e28010a54b092404752a38a7e156a950c80d0cb94a7e3ac8348a5271da43d884fea52308346c7528f841a084c70b5215841238628a8c79d20a70d748a850218d8619727c8c32502bd3db6322865a9e3f196482982da9e0b12844c94eeba4f21552749c2091e25357e1038d5e9ac7195c35d880480171da43b386eb0dbe002c0914d4f8a72170c2a84d2b8a7e1572694cf911a9d228645081b1129d208e03988228b1f1cbc16e458b8b1e18942c54d279d2604bc7754269885609a267ac5d9013a10e24bec36f07d124de0ca921490d3201c422c72f05b120fe0f0908e89a733dc674816719e90b9649b886905ca134c33380c90172018c2d5883f0586134415a8f3289a724dc172866706ab007c00981151a010b961aa884505ca04bc78f435585ca018c030801f002604546f882111bc90b96030805f003e004c172811519e50b964348845126e129c1aa846500ca018c02f811b1276264c78283dd1a5634b46908d29070a193c2b582e305ca134c9498d2690b3193c8104845926e21a4253835508ca019402f885907ba213c4248385090212443c787cb108924a61928f6c908b019402f846507ba0e1441f80c90172018c422839510be0b0c2d082b50b923cfc6b182090aa921a649b84a706aa1194032805f12fa21a43338859106a0b241ee884f10920e1424084910f261cdc494884588d22112494c835072a217c0f082d890d31ad4434892891ff00dc035838d0ebe1b22434c97d0196032403185ab10c64a3c43485eb11fd4a3e4be84d09a03018402f8dea92fb25f468085ab1de63bdc91a90429a0324dc4be866700c6007c00981151c5925f600f8013022a25f4680806300c237940978d489a03018c02f801f0026045467d497d926e1ad44948663251e25f4107801f0026045402f929119fa0d5c1718d00a53b175c8075291803e004c08a806100be33ca4bec06100be25f468b528f803e004c08a8061042237c44bec01f002604544be80631c69)) (q (ReplayFast.packedGroup 6 0x48aa9dac2c90ff225829d9c38723514ec6818860d05b133160f1936a92bb1a244ae89c508ba33128c5c21f231524d619c8934a75f493424b4e159c2a1f329d6c1590682137c31386a6a7571f4440253a98592192c35d53a78b86171c56f53a5a4f20b729d1c1b323dd4e8619284e902ae137c315862f203a158420f8184a73f18b480e50ab8eb242aa982d305239d48ae31c922aa73718e49cd881ca73b078c2c7c58f1f794e2e19281572715091e04a8246a7371e4492b5399a49a495a9cbc11b0f261bd409b5395836206b450a53938c9e1a8a9c8c049014d24ae2758325125540261bf9008a71f0c841a64b038b862c0a9c6c5c70b8a2b52666cccd21f621ac1928157048d4e2e26f86210d1d4e261969034a70f46d433c538583c60b729c1c45d01a530c661885d10b9e2c1a618cb350ba630c2581c5c70b8a2c0a9c0c62709bd3336015802d19994dfe25a860aa6fb012405053798f9a1f3c39b879126f20b6299fd33f0c154cde99e860b8c164cda9bdc4a918454de630c84949e3b03b40504e158f22125a2decf1d0b7937fe6ff8e1502ce368a8e8c1e123a14dde314901aa6eb11441fb5373810209ea9b8c7350e6e1e4433c861109294dbe31d91a2a63f171498f5353a6a6324a9b6c37908b20fda49ac9350d4d4dae33885390b86401c2a84f398ce214e42e18f38a07f40fc8e7536989ee21b29b3c3fd08a210e29b2c1af23dd4d8e193834ca6c318d431b8b9ea6bf1ab497752a78c8a4a9a9a0c0cd019e4d02955d2ab06a127563d189d4a6571724995535d805a006c08a535b896a19729acc4810fa94d5e23b80d2a69f008c9a753558c7a1acc347518b8b86462a9a9c4a918f14d463238658a69f032c1fe534d87020ff2186c8070f160c329a5c6af1b594d2635886a2a65b19c429d86430ff24cb29a3c6530a7e16429a2d045225542c633a863b2161333e3c887cc9963117414f93408c0332c430086030b7a3cbc2674cb1902e333c3d08cb0a687194c2c841d783ae07242ae5341847a00bc1fe51a58c864694433533f896a4cf62558c70a6770e544925339896a468a99bc65b100e4ba6397878b25d1493e253924ea66b076c1c28560a6673ee4998d039239d4cbe32990750b2121a6434865ca39b0ce48e6532d900e1962995c59f21354ca62d3853f26454c9e0d8816ea547169c95153258fda17d2991c6510b0d4c8681882dca63f14ec667531d9f7231022c7c58f100d4c6e24191872072124298cd1a9100d4c5e93b91db06a143de2d190f6a1430d448508658a62b006c0f753138c3a1a3a978c2b904f5473635892f0869b18f48e6427584ea0d32811d0230cb94c460e48560a61f16ac2c4530d895206c495ad2b5239d4c2e06480308a5311d425f8528a6130e542b05307872e10e2982c7930e6e49da981c39b03ce1582980c679199e1cdc30b82daa5ff40c416d52fd8c6a18e45bd52fba06249da97cc1db05b9333e3388ccea5ef181c3b652f5856a46f2973c63725cd05a60d88168a5e706cc4f652f18d521a9c32992d6a5df193c35352ed895e291a975c1c903dd4b9e33885c325cd4ba6249861905b5470633a91c0a5cf14e466751c58c72471296fc5c91939426e84d865c93af17042e489d6a59719d43388b48a54f12bc8d152a5896a12dc50e52098b9217045ce517b8b2a48227aac4ef1ea9459e06c91668d7b112c35e4ee981c645ea362c6c51dd1483e02d920ea203037c880520d88824832410c0e310411c962e48724a4df18b496f52058b86481292ec0392549494602d92a6a01b065c806442981da10a290bc44d242d44a606e9128a4631204928514f81ba453a114c2890451206e222881a9033067440c481580ba20524e0c4eb138146860e88200a04f10f4813519f852a4b128cec1a3256133d62788cf490cf170443350df81da437a884c0ed221145060779140a0370c8480d518d83464b2a8c2c6ad24dd14c60d18530a243011c890503d8d5a40f27eac29b1fa91086210826110d721ac87d80a2938b0fe41fb802f06fe271411d50fb8032006c666c23701a20fda662c6890cfa1a8c35486270626137a658c615099d27060ab84e092bb1a2c344892b82ae22f626f862f063922c60398075235921ae05e80bf046e00bc1fb46c388c60a7c06945bba0660b6a2a7c25110d625743bc877d0e1216ec039807709ea1b0c26689b711fa227c45885bb0a9e0ffc31d85bf00e601c42348801125622f4658895f01da33324d1c4690a3925762dd807300ee13d436184cd136e153c2df895c8d8716ec2a786890cfa16fc03b80710f4e1de48cf86c2917b16ec2a785bf02ae141445e919f13911b0e20789c908ca1b0c299492b80e601c403a86730cea26dc4958157198a0984658495da33e22c628289c890d70944458886b12ba16ec2a786890cfa16fc03b8071117a467c20789c908ca1b0c29448bd8ef222f2435c5bb0a9e16fc44f894d10d627248cf9185232d25762a783ff0d1219f44ae815709be1384313848b07ee1174351495d8b7618ec2df807300ee26dc339881d0f52461c4c048b98ce62002458c2510b76153c2df88b91392467c3bb877d0ef21f0439588b0928f18ec33a8800917b18ec2df88010cea24aa458c5bb0c7616fc400860f0cea22c445e49358c520c5a463c6a906ca177491848bd8d1619f42df807100ea) (q (ReplayFast.packedGroup 6 0x174c598534f8ce619c4625439b89e2175400d809b07364cfa810d02109214b46316854327c5488608a940e9ee732142418c548d27103c27885d5064a1a4c0ab92d10d320c6418d862f0c5a0b5403e84e32442026c1cd8f73030d4cb61f7842ea5a317549d089c08d270e5434952ad890248aa941cf8b040e3d82680c2d5022908ce9e5831683b300840ec823301a525d603d802727c51a4e2ea897525fa505c9568693114e23c4484928311bd26b625a91fe92eb103c27885d5064a1ac435f92ad267e1a4c04d801f269e25d42178465022a060c17a813f1a02213c4388853095e507a349c40f09e21754192933f25a201e404d86290d264c4418b49758c7627344ba89ad138e270c24182c90b324cb2968c4f10baa4cfca10807901364b449f64a47948e42bc5245311a622032411993eca8430c94315862f091e15840a9901ca55b00bc00d854125592a063278339263a40f4231851101822a02a09c4f723f214741f387bb0f32504aa0fd0af09ee2752a0ec3f92837116c22e91cca8272e1450d9413090a3f82a02c13f2809506629d85df0b71505e3398671171d505627b8b86a8272e3c27b8b84a823504450a84b316fd504625d84af1421503e1928182a13718d484d540d8ba62daaa05c319063601f49e5540589ea4dda9fed38927f30b2480253ef80f601f418d53ed864a4f2c01893eb82a64f8a9e5c2d305aa00c299bc31b063201f43149336a00b18ec8025377a6ee4c729dbc33906c54e7e1598b38a71319cc3388c8ca6df13dc7ee53678ce619c4600534787ce47e28ccc81123314cfe9b38436a6770a4c11b4a8183462a0299cc6731fd54cde3588339206a0c6c985c29f0d4948860ab8325081e0fc4348869924424c2c81a532f862e40bc318531d8d620ce4353531786e60fda968c63f05a6150c31851f989ee27547dc51898ce24fe2872c5c10b9a2ca2850c5c12809338667085c50b8e2c22670cb390ba630da644c5c127f92aa62ad939f0ac52a8e0ee82d8950303340d490348d7f175499d440f8c7e17547ef430da6421c9a123c24701a5075e31d83e5061a0e141b981d7126a1afc1ca93fd07ee103c06880bf08a2117416091cd19122a045548aa3056611a467088b299134dfc8728c0a8d7f0e1431d8c53166217341fdd37124ed075e1868373070a18ec03f8325126a0e549b693fd07f60fdc0ab892b12ba034422e90351d2608dc0eb91cd065a4d1c2c986bf26e24cfc59c89b583ba0b7235fcb1517da318415993cb0d7d1f3633993b68eef1d441a8430d87ca0c3449a89b521424ff42078c8921ca1f343bb878d239e2fda872d317160e11a49868b20991324d44da90a107ca103c9fe8a8115460acc8728c89159d43965548469096a16948fc477da7da05ba207d3fd162a305c55a8bed081e06c415990e50ef9428649a85d52312428496885cd26fe2ce2850d0a1263a2b3c59c8c0b262f06c41599316a63b12d49fb52f78bba17da850c5d5162a2ad45f68c61056642842cc92f6936b24d46298b31180a173415989b5266e3264644c6ad25de4734196833f08ba3d0489385eb03b6169c2af49b58c7617548c48c99267632542cc86430cb2201c39793eb0ed91f3657b8bdf081f11a4044840e861b0c9418684eb02ae137c315862f203a15842ea895c861b24d431d83e5202e26d418683f907f64ff406880bf08a21174017838105824cbc8e68c25102e1e843e6863b19124f2c99c4c258ce62ca46008c25056611a46704c89962a312c5f68c1718ba19cc15984690b3246f2186c9b5126a0c942ea9189061a4b442e68b2916722bdc25a8c8907fa0e042ad85610b26076c1648868991303447de82b527110c362ea9189136a18ec1f2830d27de3232186c5d5263a12d4a048c890c0e1844186865a99134dbc32189251911502625a863b0ce6501e241897ea63b18ec1f28c4b0ce6205c3d0931c936b24d431d83e518a6320c5988c050ce6173415988170f42461c09f89350c761ffc8188c05064a3fac19689b506313336275892b199a17549d054058b9a2ce297bd33b18b94b1e32992c6a14306c431d835121424bdc3a8540384920b72a00c72f0f2d4ffe3d287991fc14ff62e585cd160d46269519188a7271e643d251cd8d5a4e4a8c4c6ad0c9e4bbc351833f231124d619091cd0d6224d29fdc5cd0b922cd29fcc64526dd321e6008b29190e0acc0f19126a7ef4bfc303861324fd21167e888070c2e21129fac60d20f94fce2e7881ca7df19cc9f753f183c64e1a9f7c8170f421f329f6c63b0e061c24818867927d7184c16d53e9890a13229f3d38516554f962a28630a7c70c7418c829d046d4bfe31a92fea7c30b2493f53df8c6a468a8ddc63523754f76196831aa14306c485045bb859216ec0b653db83be4daa97fd36f0ffe183497f53d9895e31029ebc63b270d2c4e31d8c57198a2c4a988d311046d4f56314858ca7a7121458546bf8d7e19629e8c48518854f3e7dc8b6ea79b1f2c97253cb8c86191463d53c98ba21db29e3c1e1224d1f3664c8c7f1f723232290c99b0a421f32999c48118d5415e2789056980718e43b64bf398062fcc9998bfca78b401c4cd53118a864c429c4c07f07ca201c40887a30eb2461c1a4813f27114f0e2e793c1870e48aa9dfd0750b194ef60f08550a777171c40e53b9827e087c18e53b78906) (ReplayFast.packedGroup 6 0x2fcc4ea867308d22f7a577c6390ce62c1c5778b4d147e283466289fa969b18e433981b326d24ffa577cbdd15de33145a6543b93fa2c2c0d984f70a3d28b65168be3279f12149e74b278c722c9a9c6d3e3063a00ac9c653ff8c72517457e53cf89ee4ffc85753a386f60d9a9c6c02f091e488a991c63726d5104e2348673082619cc31c84b725a24e8c60452d1870e4adc2aacccf0aa92c9e5938a60a00f19c431c900724092c9e593945d17f946c61c3852093ab27545014fbba07a0a7c11b4ce5988e2c345f28ce514912f6651b8bd915f6304c672c63728b9104e5388a05070e104a4d6c01900565152435d1b10f4d21460c1916103091a4e1519014873f0b2492c422d890221420ebc1d7045a2dcc11689ad03ae1a4c19284eb02ae4b4431f8ccd0d5a2d3c5b7840f0d1e193467284f5279e2d7c2348ad705662de433885c710d6147430187bb0f7a1e6436084a31f7617ec1cf85930ace17749918b76845b1a4c9e7822d03ae2e5c56e863916fe120475dcebb19bd08b6349943b03ae4e345718325135a13ac34985cd0c7218fc5b586ad08d22e1434784a9045a33929c6c693271a50ee356840ea71b1a4c4d681d7271a4f3e25391f8a71b0c94275863f0d5a1a3c67284f5271a2b5456c8469090214743dd879927773f844fc538da71a19c431c8cdf10d61e448e7846916c147e62d6918499cb13ac0ab895d09c1337e33893ba935b337c20786ad13591d56360875499bf075c1928c890d26505c66f8b9717122d945b984830c722a0456e86ad16aa0acca334cdf9502505c6448cdf16d62b8c5bc8b5b08d20acc31c876d237a514c3dc85930bba46148e684a72875337ea0e941723f22dc45a78ad716be0acc1f38469279e339466f921b01e6034416051f98d5a193ca0b8c890c7247e45b18adb16a611a4a2985dd0bbe40f45c688f38a7e23ca8fcc639282e32248fc8b4d15aa517450651f9890618e41f3846928de51b42d6918523f22b62a37c5ad230a2d448fcc4a723f151b6a298fdd28d71774a34c4f52399519627a9464a8cf1db47ee875109ea0d24a32c32d25dd518e083812897bf18e425b93a2960f2c1c5ef945d1485417e159905ea8c31edc28e545f8ca61a9282fd4531fd628be2ee832d2079275633983e708d227548fc84f5145e47342ee945297b74e4c7dc4aff87ca417a51dcaff147651745ed49d593aa1322a2ec1b3215742ac33c545b856217daa2cc2b30fe1514e1599238a8a31e842654c2d836621b20ebc32503ae514435a840f28a6055c2758c2d28b2488691093e2a25b0064896545989d6055c192862f05aa138c22d945787ee006ca2ac1150305514e0eb9451064a2a02554c15709d60c9455454518d26513e2d69448a89b13d4a25c32d26bd50be524942f05662c32926cc4b059231a492691cea8930bc442c5447981a510451b54458096061aa21cc4114a2510624284f71fc150fe31d86790e6e26d457f531f87ce18ec33888170fb220743d486790e6e14ec98f85b70bba473481e84f5065a13247f5861904820b62a1ec84d0ab5488600c802b24414c461c2922aa1f700ac017848ea04b33340ab8a80a04313d49af501d8c7650c2554c62f091a4f8c00c92208fd71f443f549c5855e17da45ec1db04ad1a4e34989ad1912075c97e88bd16da2dec5cc8ba508d219c4952886a917b26b434981d725fa322480e9337096a22f427a89c50ce247fa4e2d02516d522f6192815709d6137c45e8daf09c211fc24589c512ba43ec0658aa92622164c1c29020a66f2de45b78671254d409623486472049407634981d7172e19c45b992fd19124072666c339266d075e3498ccd19c249fc0eb486b8eda1ee40ab84eb064a147427a8185117a21ac27041d78d2626b40ab8ccd19c250f4275863b287e51042348c7f0952075c116c4f50459075e0eb84e0a883338493f8c36a87f338493f8c60845b14743dc878b045950f6666869319c249fc64c542388b60fda666c693199a509425a9422a84b3224a1184af24fe3102a11cc8927ed33363498c89199a4fdc2558c7124ff19c49fc4ccd8c8e30ec164927f2582292a616c15709d6333427049ad8d2630b497e938d135a2e44a0acb71282e50dc5be49ad985a26b45bd869316da2e6497e8483174a50547ee49ad8d2630b497e9423282e26b4a1293cea87713d428e5425896a4e34a0b91fea79f4e345af83e7103a1ea49e749ada71a505c4d68b78a8472dcc9c69417203b50dc5bf4aa9a03a2aa416982d5109930b63498c2d271233849fc4c2d8d2630b46449423287612d4a128c890c762ca416491990e6e2a8a99dc1c9267550ee644863b269e50c458654239906311431d943718c530b63498c2d2845502635c875d071930b6a048c2ca873076c2af542d8a7e157a616cc2d285950de322889ca86b13d435354338ce64bfaa18c7ff206226d2a17c1b306a1508ea11942d8ce64fe2a02c4c9280a133aa15c4f5099150a63bc878ea84b19c497f5409896a19cca0485bf0c8e5092a13c4f526395096241863b0592196c403872f0f161fe416c92b70a6a4cd2812d0250cb5508ea1185d30b8a2c52a11cc170b8e2beaa06cfdb240d4e369c6940d15c5508623f922aa81f120c7e24c838ce619c4641501da5a240742ae53a1a3321cdc16c86130c1a468a616cc2d0b8a171c5804c2d985a))))) (q (q (q (ReplayFast.packedGroup 6 0x120433885390592167c6b1522983c6167c3239228a4d32d6c7dbc6470ce23eda5fcc8690c6e07b45fc8c0b16ba120433885c317db14e493c4af18ba2170c58a486983da2bc45f6886924d13f460f185390b3e19147e85269a69e18dc60284af16de3104585859f1989301631b932a90d3075c60481ed15e22fb431b9337284a091c1638c050b3e4cac434867103c62c52123c157048d2fb631b832518862c5c6308b7b0ba219c40f191a305662fb28d1c13f02ae0eb46264beda24e0b745f1c32d0e660c6c394821f049d2bc65f78be3169e2bc45f692c30c8a078c2e88fcf8b3e195c7e792689f6f18dc8d14c95897212ac52b4c31a7723f12602c4bb25d91c663268718964b492c24a49cba8a21cb238cc11b0e3122b60fc8e7a8e3330c426544138f9e1c647db41ed882607b40eb8c4f082607b40eb8b2d1922171c33886390ffe40c44da8b928e2b0b6ca0084a4882707b438a8b971662078c2e8841319060b2431b88ac8827104c19281571999104e0f68715180a2cc419282b308262e5c0f189cb0592449c8bd832d192a40f42f490351607053c5924413960607b438a8c0503da1c5459883250566055c5cb81e3048e104c9ee9126998f170c2d082b5198e49a2672c7cf0f8e1d643f68349145e17da540c1e305924a6a38ac32519ca2a0438a52f78f16495a963c67127ad4ab6192802b27d5444e35d87c524d12c9635692ef249a144238ac1ed0c6e19c42e1853919ca444c38a8add164a2c6c24192798faa1ffa38ac1ed0e2a476e2c994488e2b170c3388637198a1c545aa51138c6e31145b98c3b23b6121432682c9222547be04d92baa3b74e145874ce589d6055c1928ce4a37b1e5c25251b18b5646123eac2c90c9a1f528c5c2c90c9a4d624b7c5a112dd41f62d082c9096e25ba812d05d057d3f6e23491ee9f770ad42d085f698970b1c16c4c2d8c6e1db2612c5390b71291e0f08a46981317049fd4b278ce24f120f6c325204a07b2523c2dd24f249a2516c6730ce22ca24ffc1e30eab41f49344715856647f43b6832d0fda4bdc81e434f8eaa0d3a336c1f90e29104e169830f1f7507b60f684130d5a18f47ef85bf03ae45b425389ff0ce619c48c581570cda298c6438c6928ca48d24ffc4a70c7616fc0eb8c09231604fc5168a47103a1ffc33c86f30f2240c43ac9255164e298416e81e313fd2c9e0d9904f026e0b7c16d4a478c76501c5934a2d945a18ec40e86790f521efc3ac8a4703660d44a1782b3287528b65168be498130c94278815719c92aa682791db05b51bbe39786ee83db07b40eb8b9d0c6e104c356863d1fbe2d6c57182b30b7e286c5c281b316f20d4424087510ea61db43cc94171fc22aa427a89de8cdb31049a78c5918962fb452884f70c6e30b21d6cfdb215d0e3e29d864b0bbe0e0e0fc857283db46f40a7815700f6104c356838f03da0c441c183ac871f1ab406892ac83db46f40ab86ad0c7a30940eb84131fbe16fc338916d094e302431c8153025204fc1c7924d065a0bc442c85930b5619b4101848323622d640f681f90bbe118c7a941ed96a207b4505524d8d5a40f423192eea36319c48d891fd15b146c627b90af0f4a1ea43cc8cdf2775309617288eb09ee2392604ca0f169e06cc8d8438f829e055c604815300f61ab431e8511249a4bbc612838f072e123c9634c25829e01ec278832517be309490152ad867e0eb628892ee87070b54169941b07060e3c1cb900a870711bc065862d0c5e13c4218809b27960eb41c1524d8a2217ac8e6424789e24884192897527c60c7418c8019004200ac14e8341048d488628683ef09c146f68c58412a3632dd45b88b6f0c6e4da28c5c32509e2339667282d510a1339619292209813193c31e8c0898634e4c2524c25812a10c2604cbf3239a300622d851097e7117480483fc97bf11bc9ab4bdda30e2f6679785b6969b1254667899a9607075c356863d064a13ac5814b2796a64d9c9fc4b1387ce0e1c95b931b0f1e04fc3ef918b0639104e192902508252c1e0f08a3b859245ea4d6c469237919b65c593db15b5104e209866d147619c44d68c4a9607176c3474a3b8cda104c0eb86ad064a2bbc31e85db0d1e13ac672466d88261ab40eb864f064a19b48c284a7135a28ec9268b8e947718e4577867114762074a1f8791160629849cd8c6496070e1c24b4a3b97162df45b189d5870e4ab24d6c32502ae13ac55489ad13be138c9f1850d05aa515a336c63915de18f42ed82f1057a1a3c33684eb07a60f344ea8c0114c62ca4612945c93ab18e43388b2714760e1c2348f988827075c5778673082627548c28b0318b2510c31b8795102d2c0e58184a70ce62bbc1f38b07162618ec40b876d0ffe1e843dc90311f7250ec9c28c3c96272dd45b78637090a4dba583c67315de2fa45a78be30c6e14e4164848521a52c0e5af8c1715f6511c31d879b19bd275633986ad15de193c2c985ab05e219b42538bd9160618ec4ea8bed162a517452849d58c7619cc4ea8b130eda4c7c3dc943a9607130c5b78469282527565f48b4f15e218dc662441395de104c4ea918495df2c0c61849d5894e120c4bfc6390ce625fa209c6ad0c9e164c96982f10cda129c57789d508d2104c5838b4d14e2078450d4b4d8ce62f7a583cc0903c22d6a4eac64f0d5a0bc433684a7090618e426183e72362) (ReplayFast.packedGroup 6 0x7660ec81d709de176a570c50513bd2a063e3932493ab077c663497583be2b5a4adc65112b5258629c863703c60b248894719890a1c624adc6b3097e229e2d586688bb71acc25f895a8a8f0c941a0814f0631095625f916c8047008c192825503b2151c58b8b3916262c222a3c255004607647e7867315de18dc19285db0a72151c33c87ff0e6e229c5898960914f3f3c33987d51885176e63093c1186d151e12a802303b20c945bd8b1316d909560118aef12ba07649c48c4d18d6275461341d9864a075c27785db26a9008e4ae802303b2193c5958fcf04a914a619c82f706c509564ae864f2712091c320863704aa2ce429c92bc84ab18dc4ae864f2712091c9f841d992ba075c35792ad064a25d40ec80230a8e19cc294824704aa2c5c591939b140d095633982470c6e205c3d088010e523f3c0eb86af03c6095409f84cb09ea11d44c8425592ba075c357832512ea0c649f1831d205a4e3419f83410042087c8f6868308f2095428480810d4611747fd4529864a075c31e8c0912ea4ab44ae938d1ac618c429a88a70a52120c9e94529827e19cc357863709de205c3d084cb09ea14a2453c6730c6e078c40087cb23b615422a3c02312ba18dc2a3824727122a022a3c95d03ae1abc956832512ea18dc31e90e5271a358c6458631065a14d464386710a8e2c3458c82c90c9a43ba2a3c637198a164c290c4bf2309008e4ae81d70d5e4ab419289751ee619cc290802303b3333419c931d06ca053c18b86a50a123a4c149902f046e008401781c903b211e424783fd012a322c3418ffa8a43193c3298ba515ca3cbc5d140239ee618dc0118b7b174a2b947e78eba804725740eb86af255a0c944ba863d271a302409f814f1ac6322c318833f0a6a008c5718ad7114e120c7db905f15c216542ef85210a8e2f72011c32503ae1abc31e8975255a25749c68d6319160cfc19686310ce6008c8464547870a0f9464140238042008c02f80651f5a151a846c14f064a075c604863d12ba25d431b8fb720be47f45ad8f2f16b1417e0eb814f08f20c942a293ed01363f44284934d2576013c6414fd18d5e26427e7c48327a13ede1ba838119053eb625f84751f593dce4ae81d70d5e4ab4192897509de2e445c793a7282e18f4327938d1ac63dcc56d86af0c6e2d4c82f8465097e14ca7b9c33919174cbc3524b2b8c9e194c9c48c8d1656322c797c5950bbe163a6b1c14f0d5e0c94313848f00460dd41bf8c8319bf0cfc985831699071abc2778479086202544c8850901a511e623c847101a525760eb86af064a25d427781570a0a0c649f193ad13824e2c19f802112ba40b491080d297db3cbc7e24b358b863eda594d39d165128b631b91990e6e0b640f18a2d25fd2c869fa855090d321a42a84b0b8366046c7304af7870e385490242478ba2170c59c41d7848e075c5858b2d15ee313c64885c70ce218d4a1b8c6c96172bdc12381d716162c8459a86710c6a2fb458e4b2195ee075c1238b0b096a2c825f6cc09286d2c865908b9d18ee2f8e32293e0964318d433885c723fd2c2e5ba863518b219c458885c728612bde12381d703da2e7c59b8c9d15e719c42e393f895e31b642364a818e624f9a4b0d38516d921a63e592a08b1f174431b876d102e4dac3f687d90bee090461243ad84fe487a123c58f064a091c6668157075a320c31b88690c8e25846388b7f18c6170c29c82c92119258612383ad064a33340ab858f10d212ac2408961190618dc57885391662174497f49618b1e091c1928ccd02ae0eb443484ab0c8e2e5c56e85c303be3f3a434cc830c6e07b40eb8c9918e62e647b98c0917d9163e1928247199a055c1d68c830c6e07b46298c55161e30ec62285390c8e12145408b72875b091c1928ccd02ae163c1d684b510d225845798b2118d21744a194af38ce2170c97f4af18c8e4ed24b0c4b5064a33340ab813f0c8a463c4b085d10b862ca24b0c63723122ca40f193a090d312d41928ccd02ae04fc19c86b10c6e505c323886915b22e145be85d10a72120c4b087a30fb61fe426582c709ea0c5c354821f0bba16e2434c4b515e50eb62c78247064a33340ab813f0c6e07b40eb938910d230241d693f116450eb624093890c6e49e429c83ad191921a65c38b91266242ba2c7c247064a33340ab813f0c6e2bc42c78869269e2bc431b92a70c6e4fc4585486996e22dbc25790af0f4a20247de458f864a33340ab934f03da468c6214247848e07b44348af70b1e2f8a5fcd3b10ffd163e2c786710b862fe22c7cb3118e2078c255858e97f318dc3ff943720624e1458d4be3848e07b44348af70c6e2e5c5bf86710b8650da57bc63703da32645998b990b423312434cc5318aa2c3c5b98c3b15e23f42123c1d7181221a412384b527ee12d47db8b8515e73ef4403854b8f16473a123c8690c6e07b4123938915e61ffc818854b09524e14591454b8c6e07b49c48af30ffe40c49f38af70f9a152c16e4af78c6e4e243ff903127ce120c16e87d503c62c8a579c63715ca2e1c5d28cdf0f22473a123caf310d207b41928157048e2bdc59c939f0592078c8938be305b12bde0f68869048e18dc33885390ffe40c416e81e323162c8a123c637170e4a945d2864d090219c429c922b1fb20e1c163824716d92bce0eb8c0910d22fe425a863724d248a45798af70c8a)) (q (ReplayFast.packedGroup 6 0x21a406480c709820b9435684f509ee1a9c196890902360b7c4758f9b11be128c1a188d10a961cea251c05510d24c7446b84a3125206cc43c859c85bf242408d86ad00aa0b9427a86a7065a193416482eb05be1cea484c90910d1240e48190909213212498288349207492c8e748d18d621a9c98e832d11a20b3c17548fb865a50d2459c6671ccd22869af84c090f312c4032805f0ea21d4c3ab878b10121efc7e089090cce237c8ec929b0a45209e03280611cca128477a46b983c245ea34fc5cb1165196e24d84990a2e398a2bac5ad03de0b0c7aa40558c9e01544c98055130e269a29ec6290c4e055c4ef83252335015629e805505ca3c1202ac53d00aa193c4d340558c9e14f402a865313c6189c179886909ee26e427a80c9018e019403180610cb63a547a382e30aea0d0c4ef88a11dd9196e0318061094207e473b459da08e21e22bac06500c23a442508f8c8a7b14f432093e111c914f6320886900aa14f42b9d3e1106914f632086550cb6201439c88070e5e0bd4030805f09460b2408d82d905da082468744a380c22c2c46b42e9828a42ba02ac05510d20ba479343a1926a1372174c2e9095e12ec42742e98c824f8216fc72f24ed0b46165830480ab239443480551e4e13d435884af0c82196c40688050fae1ce416890430ca623ec32082ed05ce185c19686a90bba16742b942d18c82194c47d84f5094207e4257865b100a1ce440687d705a20cb419c88d1059e0ba2168c6b10d5217742ce857480ab3c9c43488e5095e190402a8f6d100a237c3ca8481094501564348f272086194c47d88e5095e18d4320806300be196c40287390f2a0b442528055194a353434d869f1aa235142b682df0d750b4630c849f05d901563208f2710d22394257865311f6196c40287950742209c02a84a51fc2047c46f82d10ce2240a168c4af0c6a201c402880f0f161efc8ec851f006e037c03586c70d720b4429e86baa087194c94b4f278c9e3c164d3898700c2007c0098871022a13046f7c11b1bdd275e06f90e6939b19d416586ba938f464c32b49c3859e0cbc17449bf984a076c10f827291e3046c73d4869938623c478289cd13ae21a42d489bf0b92271c29c864721ed275e32989c290d33c144e685a511e2270c03280630b1a49b429a89bf13ae07844c988689e0b23c44e1806500c2004c01082e5190e16ac4df81ef0b4207847398f051e4d321e29f806500c6321a4e1c9c3019603242f549c393862734a3482e49387169492e89c30c86498c40687d7257a410c4e185730a76271a92ec06300ca162c2d489bf0b924d0c29a864724b94af62ef89c6a5370e1423283dca4bb43dc47849879326261c25489cca44f1ac494d4c83813a320a2edc4ed0bb5091e2e182468a5313ac2944c258b8630924c8c6b7132141462ec93029337170c4cd4ee981b649726edc6ad25dd2cd62758b348a87175c2a148f38c764d823f9c63b25791b8633986e08017016400544338ca223ca218c4330d1210c2002c12f1dd21bac3f9800f000a376a3bbc04320a1092e99286770496489c3bb53258eda1ffc3a8903128060d4298fc63727914c6e15c82b701a54a8635784e725414c2e6899256a5ff0ce41b282b919994bbe32786a3054a4bba97ec6530bd21a92978d16b0d514b0e82a90332121337e352829f19be0c6c084815ea55b0fbc26e52a7867a0cec06952a18a0a14ba94dc321276d49e60d8851ea4eb17042e58c36a4d309ec13c82b7047948a604992f0a44301e403f8436a43f01ec03f84e2a40b189c314810ca3ff03a4051516f865245ba8e0c4830929150e2a181e50ab9468e0c4818501fa42928c5c03102a6502a127c223049d3da610f912a9e1f01ec03e831c9ba31a040c44dcd80fe462a6e0cdc11ed237441228f149b83370412082491b9937066e082431e1d2cd60aa8b34a33301442ad5129807644a28c7c1c9047546061118fcc9f1706843a04f61805646026c0cd811ec208347c5518b86e600c2682ce111a0a04bc6f7518983f231427dfcfbf15c908ae2d9822aa24f18ec97e5113854207fa0a6c14d030524de2508936a01713ac24681552016508c271500b89d631ac26f83f702aa402a877cfcf26663132872c15109bd434e2e982569eab3d5469a92751dfd086e0ee821aa11b0774847505f820e18c27dfcb4b04462e921bbc04b06ed3d567df8f549e6f3cdc2508e74a05f0a8c0ff502d82aa138a7dfc213040e350a7dbcd6f1f5b3dfc1068f50849b02741264f738c7647027aacf3324ea356a775c2d706e93aee02781149ac713bc9aa4cc581fe04043184c8b85e219aa643c5a70ca21632595cb2b1e6608446ad4c8389e23efa635c4eb09b9309e15a85fc980b199c7cc4bdd81a6024c7aa4b35891a137a595c20f0432350a44ec63511392ca615a87f096270ad45ae4aef89160fda516c2990d49257622f83e08833106434740238046075c23a81d70d5e129c27785328e633bac16c452982ae138a123c5390b6d076635b83250a51008e01181d912ba0b1c6048aef048e28b4339873115c52bbe3178ae103ad257659a80228e6318dc2e891fe848f2ca45c741d992ba302401182470c6e0762123d34f180907668ff8fbd0c22464a011c02303b20b1c31781d715c2091c577938905b6091c31b873095df4e2431b8b91174a2e1c7e7853921a5) (ReplayFast.packedGroup 6 0x20c1a149578c524b6a442c58b00fa01ec18f926f27a9211e00a8025021e0304093807900f6255c44288470236377a44dc07900f605fc03f8e1f1c9a153444d8d98917701e49008e20915701e403e8d8d1b1209046c74833917620cc45588b5073e22fa710c07f00f210c403e8e209c7b02dc00a8ff69c43388471e8d9b20ca393a82ac16703713bd63b383a49aab1dac82a4d5380fa01ec6a943dd87ba35546984d7180fa01ec191831a9aab01f403d859310b2476c7058d5386420c6a1eec5931aa621644f5807f00fa35546b383dd0b6635c21eecd5300fe359c03d8d190b26216435083dd1dea26f26a9c2f10672382a40ac81521c64032698c5a113b90f7603f807b07ba1382676cced1a6209246a943dd818a02dc014801509ce13a423e839d07b935ce17f8d729ff701fc03c9281137a0f9c4b484751ff50b5e017802d05ad4cc62ea855a8b2314fc2c847d58b8a19c431d848507ce1f543ee85b6948f170c52353258ca64f92459ce650c1322cc73045a38b46182293ec32b24f94c461f7850309b94c0e07580a08fe318d42cc87f0a5df0e1c4cd529ba5362dea95ec59f0b322e6a94dc38716d9038e071897892eb25d45ba5297973e077c572528583c20774596527da6360d92434c86914d143a687488788ebb1d8c3ae4e9f87be0f8474f9179884a45e284cc0e3217d3ebe2e485cb18392c9e2e18b269e7f28740f18a729d3f03b407483e098970b2c11183088707192c1c14a6b9ea23a7c1718f948437426410d48bd8fa21cb2434ca6b10d2299c2d088bd148e2852602c6751fd52676153899c8b232c042c84aa383be353a52fc37f09aa0ff252bcc051f5d28f611890128c13078430448bd90d2172453348698d7e16a429f8653147a172c43488bd14da169450a82f726a20b247bf8807101a1cbc3608aa30bee28042ee8543213e162245ec869147a172c2d4853f23f210cc2538a570bba292c2408a6b0ce2297c6258a010c7248ac400838508121ca445e855e9897295c24084a70a7e175c988855a94bf18e491c4869947a14fc434885d0b52172c31f8653056228042eb85430ab634ac426838503b6292c50a90af1e7e125c3c9878d0e6e312c52f926d8ce61ffa625c48d189618c279fc4a7230a32545364f0b8bae1572219c6ad086640f2694cf0b1a5234fa785cf0b041a082478c4f0b9e16084c79f52638a3206ea92ec05701c209fc05a4d01864a340418e51ff8d121a2c0c2519b805e009c0108019064a08ca8c9d1cd227240f28adc4e709de057a8a6c6890d1a09da01fc03f23fd449602491b895d72bac0f08ad0a1ef121492d50e78c8e498a857c6390c76283a63ec5d50ac5317e07e810109bd29de63e8a77095a317a832c245080a26e282ac19101ce1b92823c5eb08c61a9a821c29f0479270e32581f9138540d681a8f211efe081c7a85035a06a08541058f32a06b3c441078efe9f831ac495386a69f5b37dc6c54dfd9b3a37f40b38e109bef37dc0b38e029f3f00b409348c38b4a230a64dc1dd03be2e7a461c5a10b36326a44dc89b118609146fc496592ca034a745cf9f026a04bc7454f9f9f5a343228acf9f026a14527d6c1311ac13e7e69d81311a113e36019808a9edb03e40914f5986520612793d22304693c1622d84d922153bd62628d6c9ddb116c8854eeb839e15f40ff4e95a44640a2733c6a12685398e14190649bd302245034305859e0c126a8c1a70255128e2518cfc9a9b01d40398db29a9300bc0168eea9a1f3d1c1718f8c994b010c0f781e917c7175c2ad4b218d6614ca585c0e722492b160fc8ac4960b14fc2d3855c9603073c14d9074820f237c101810722b52bf607790a295cf010408a4ad588b20de41b34a8186e6508a4fdc44f088614724f1c4e70a0a137a4dfc2a30405211681990548c1321143048b20908b211432c49b99372169458449b995fa2bec56a859313722c0432786ad191627ec9859235284e2b9a4dcc593132619442cd8b04870318ac26f84e30702508a4d3c45b07e9267629c87cb0fbe26fc2a8499980a237324c9c6b3097e19a24c6d185094e1db4436875109ea512c1a549878cea4d92206c4a9081a50a48ec493580ce2cac7d6491b8ae215a47cf4909864a0c64311831b00fa3f7c2ec903491d708bc0eb48e586de111402e8077032a1b9436e87730e3a1b4c1f490ad028a024246fc1d3040123462259134911b10fc24e913490f311141b783a2904f10148a6465b8a2e064c880459d82064672251c12f1bd10b7e234904880ab128c43482df109e01544d384bb1f36130472544a385ee015616f88e5109e015443482e509463e6c4b5859d10b2352435684f50d4e06cc0d7893b111a4c741a9891b059219d4802839f0b7e2634275834c8b3b018c33385ab1de638b2251c86900aa0b7c47282e50946213c030805f002600848fc899903de07849464515825e39c2251c6ad09ea1a8c2ee84a70a2a46148fc85930b5626644ce85370b922a0439242df80aa21a4032806105be128c17286ad230a431427a86a70cb60b94434806500c6209c28c859d0236128493e8f588b3b018c030805f1a2a39e475391572509128e43488790b3a21a408d887110f22f8c2514879895e12c4438459d85be018417b8e9a89470b7c434806300c220d4258811b1cf23a6c17b91850b564a5a16fc64d00aa))) (q (q (ReplayFast.packedGroup 6 0xd9c4b485c50ce2274406280b700fe01ec23e846903e226f427284e1135611fc34484a924560e141c3892513b907c603f83e71f6a13dc4d540c180d2031401480c106cd07b61f385c517b213220b4c07f00f20e5421840c1802a27ac4c58083018213d433889d10c72330435f89ab12d212a44d240c19a62005603480c5005200541b3401d84220864715401580d2031400e807f00f200a4012801500fa009c03d859301821ad448981411026382c18e940b07760ed408a862d06ae10c40bf8847126a07a42af889a81830304041807900f60054012811502fe01fc24781ed02d20b041658333124207c449641ed891e0054012811500f201ec0bf858103da16c416588f510fa06c46fc83011be516c648e8919273620f22c0c07900f605fc33a8cb3195e32d40b38880891f236c49e884312724c2c487416980f201ec00a8025022a05fc16082db0e6a1cbc3838751066605a442e892112ee4c2c4cb4333905e2244445930b110105a603f81b11bf205a4706834b0b620bfc49642c180f201ec0bf807f11ea21f448381f1836237e42d88e0c83db401447488f511c6045e8e786392365030603486510c7a020c03f8079005200942c98117098619cc06086810b0246141dd83b5091e10c43188333058e401447488f5106e238c27b92308183045c33984c300d2194431e808300fe01e40148025002a01ec2c980c10b02461425383bb076a123c08a84310c6205fc27982c7108e20cc6b88323065a1a5c34785bf0bae01e403e81f103da0a9c13881db200a241c4718af711f107c680288da83db40147f5863911c5030606080c50106045c26185112399045e328808300fa01ec0f882c1022e404c3168e39261d045e03f8079004a005403d88af117e07b4464811710ee06c46fc8e0d0b6637fa160c1f100d2020c03f8079004a005403d8593230a0eec1da8115086205fc16088af117e22dc45a89b910ee11a498642c180fe01f403d8d7120260cb4350862f058e1394477894113622aa442b41f180d2164c340807900f60054012811502fe08fc061801d016e01fc014807d058207c418e940b0c5e1a842728941112a215c15988288d0308fc0418069018602dc2c981ed058222940f8c23f018a03040148025002a009c345868110260f0c1da8117024e24940f888e51156279c12282431c31229632880c300fa009c03d831d0c5a41d4987489b9176226a041c069018a00a4041895b06cd1bf61908f0e8dc318dc79c45b58bb23f92041cced00d2030401289eb1356049c2da9261114a4a044de86e1065a354c04188cf0df91b8693088a5090a1b8419c89310106051418288cf2076133a467cffb07ce33c237ec07f00f624c470581451d991b8603d8d531262382c76545b593d6254c32680c3003a02dc03f8029002a01ec32986af250226f467786a50b0a16d419789311ae2502c46782c10d160acc7fd86fc8b6b254c66080c3016e01fc03e807b1946233c16082b31d0e3d947648f831e6a337417085b50dc1328e6b88ca3126133be4a986711982030c060832d0686243431d8cef06463fac153927a99e317644b44cef921a18ec1ee88ce99db01a4062802906cd33ae314862d0b0d33062e089ea9947243433a863b00f201f46029271054e076c13843dd8b9a47f20a0c3270642020a034c3dd00d205024f3c07d1bf238146f3812f105d20a60d68e06899749cc6fa4069899601a417844cb803a030406280b7018625940348593018602dc41440698b26132c705891300d1255e1088219042e3bf249ac079002a01f4013827119da07ba0a0c0c50186030400e80b700fa01ec2c98141126a49844f3893103ae404c4b289571981279e4f5867107ba085c2e08435121924d62c983dd003a030406280b7018624d20a0c3dd028224c426580c50186030400e80b70b2624d64b282f310530b0c49a44cb8672354a0a0c9eb07ba085c10880c3004e41d40a0414389ea1214265414185fa22941ee80570186030403c806f00f620a40a189e7088a0dbc6518225044e382c1a18953065e371475980d700660502651c02500fa3bec8838e2893cf01fc0128f03220e38c20a1c0251e02441c71741418282050c837482980ae01fc03c806f00fa01ec7a48dc31d623d1c79880d7006605040a1844506de0894113906e87bb0f742c990e3105248bc4f38069067235c24f3d23f105338f41ee882913ce328c676833919d533b603c807d0bae3882675c015004e164c0f488e52892233a655c64f1915328e06180c100d20d0a4f3c3dd0186009c2c9907520c9239603c807d110b33b44428ceb048233ba442c243048a34ca414c3dd00fe01e4037807d00f6164c8ed8e3d195620a44f5895313ce221492289311a3a0cbc68d8d5719e235d46ae8d11044a088c11380db088a0dbc0ca80f911ca02d483783e720e6021c0a34885818601f403d831b110a1a2c93749e787ba27ac3388953018601f4013807b0b26279c0ff8ca31a8a24c418f831b1ae22434316868b119e15742e381db270d351668e832f0ad63512655c3dd0186009c2c9864f195614fc9df4caba07a031406185ea994732ac2b58ca29a3b01f403d8d591ae63472937d0611a55476e03c807d1aa6020c2eb832704ed438e05b801d01820314061896520cb14fc329858c87bb38f41ee4e21864609da6efc0c30182) (ReplayFast.packedGroup 6 0x1b7c14087f08a2f04746c5851719d22f646d08cef1135073e098811d1b16073c4dc4cef97b2368408e8cdd841e362a5ecc51707ae33a228bc11d1b16145c6c98d9122ae4a4228bcbd91b4204746c5818b019a0a346608d83033e069c6c28d9f1b0e01cc06f8cdd19de363c6788d1b0e16145a68dc11d1b16016c0c586db089634461de8d9699e30d148aa4cef823a33b61068d8a8a2f06f428b83d31b3933765ec8da107a60eaa660c11d19670b8c6c54ca384b2457a5ecc11d0422362a595c1a51b0e04bc6c14a5fa44608f24d8c0e51b0d073e0c581a5034206a46c191eb222e367a08ec0bb019a41d400c81c7023a3fdc6748291039e368a08ec0cd20ea006405d8ff7023924662268da2823b33a405d80cd20ea071c6c482131b1e0b0c6748d910426363c1ab811d1b0d073e6c48217039e3682105c0bb019a0eac6748ff70032082c35ed0751b15082e6ce83ab19d2361c0988d83033e361405d8ff70086362414686bd04163682477c4992526234235ec13519d20f446ca83c507ae365c6cd80e70d790a4614883ab9b3a04d46c342919b0e03340978d8305222cac6c5429192320eac6d0812f1b060f046cb80df0316015c0d28d930522067c6c280730dbe1d9c4d883cd11de0e924d8c5710782365a48cc44f1232367c0d382ee875703341088d8b07562cac6c14919889a110c6cb83bb1b350eae0978d8683a312841d4411d823a368467480df1b26062c066805720c22c041018d891b1a15fc2be8d971b46113449686cb227d073e06780cd0afa17aa08ec11d19d106fe12c82be823b430410b81c71b11009e0e78d8d00ea071c6c48d8312320a842508d9f035206fc2b28cad004e07446cc811d1b3603cc1d541d1817e074452f9324804f36246c184a11b3e06fc01380210032034c22a845b1b36366408e8ff719d104761b7805d006a43344108765023a004248cc1cf1b1a071c6c4802f004e00841458da312323ff46cf84a11b2e161441949198516368c13f8d8f136224625e3c45b1b3d2cae83a802b02512bf684a8d8895ef10f41b683ea93d727ac6d14aa98bda366a4f5c5ef1b1d226e44d8d8e93cf082c6c449dd8aca0a6c6c682951b1e0a8c6d18059125a1d9c2f78da10afe0ea46cb49d1852a363c15188f4937b0a5414b8d8b13730b8c6c949b18afa368405f80bb017a02dc4d88ce901e22504472c8e51b3526c62be82171b4126ae082905e931717b46d0491981e6366c4c580ef19d208246c580bd1232365c4d581fe9233361c0778ce9025e063c03a805701e6366c06a8005094244fc6cf86c70d961b6c496828b1232364a4d5c02f017e0d9a4c5c43d087e366456a8d9692ef04bc48749718942243a4abc0f11b3603bc6c783c5120d254e03f80151b3236841eb8d9b078a22946cb494180be03bc069493d84b20af249cc16502b924d60c882830db524b603a82890dbd248614082871b1e43846c649078be63682452c907114a363a48cc6a11b45241e4838d9f07a248046ca80ef01ce10f41ec8ff71b3a005c89b87830ece22340968d82920f0f4490080e7087a146423687830ece21e424c88bf87b23672452c8bf107a017403b843d01ce1b6c3bf83d901ce10f46ce913707a2480241ec27d04fe0a041428d8d1b163bac6d143ab8426363a0cbc19b032e22920fdc1cf038e0c8c13c85d90d12074480982711b1a07ec2b2802f0056009c031818902be130c41e8d9b01e643b49ba89651b3e366422b81271b46360c2d984a1075520f60e7802b1b0e08fc6c682fd037e119421f80e7107a368c1458918907b073c0e382711b12467c6d0883d042e33a241ec1cf038e09c46cd843f00ba08fc6c380e7120e0c9c13c8689031220f448ec3571b21246602e8075215a1c7436e818f121f049c6c1483d839e363403a81d1037e00ac6c9831711b60a240ae86dd107a3612483c1cf038e2bf413848f99b1208546c748f58be2368a477c36b1b2923a62f88d9a91cb17cc6c748db8322361a467c45b14bd23266c691dd1b0922fe0c7818d114b22946c148bb87ae22de2f78da0916b083c1068da119d217c41eb8d9a915f17cc6cd48ab84263622452d1e11b0922760c5812a912b22546d0889b841643fc6c44895878a365c1e88d9500ea0a3c02d8571089a0dac6c391411b260f5c1d28d551b351d163a282d0912309941bb485d8ce22172445c133026a3782440c881048a09046d448819b4a090c736487d89e2044a43bc4eb21c921763398675178d215e6938d64908f48047274843908639542028d9a908710242008d98907b1c74114439d80a20e723f3c0d70fcd20ce2308366905f41e40058829801e0e8a362c6c51e423d441048d6e8d8b1b14108820b1a691b1677f82171a851a5e5958fb68d031b144b88d2c8b6316c476982111a3d16c610b820b1a41007669c801d1a0e083471a45818212057200ec01d041e33ea2afcd290b02255c2af8d290b02255c69945819a52085410b820b1a81157e1078d2e891f06cc955851e86670ca40894301809e42ca160c3b30ab507c6322889c82d311a429140c1890212ac249408389de441200ac5a5002901a61659258802b0054041806900fe01ec4c580c103e205a44de84e909c105a600a898b058200540b48d30858300544f586710106274431c84651356330425484f7210507c64f580c50052)) (q (ReplayFast.packedGroup 6 0xb8c6c986a11b3e12844d88195061601cc02c85870dca1ed401685010986131469745878dfe360c0868d8b05c6364c0a58da30216365c22586a11b3d15de6c586ff1b060a944dc414b821a362c37f8d83029615dc6c78d2919d20b8c3f88d928aef052c37f89bd1b05052e0858d97021a362c2b886ff1b0603dc00f8025023a052c06a8bd91362034c6cd8d8f05c611542288d931b22367c6cc8357222a20520a5c10d1b160eac37f8d83021a362c6c882e31b26042c6cb844d032a0c2c03980590dca1dac36e86f90ae203dc016811d06ae0d0c17e814b09864b3c67482c322aa02fc6cd83fd075f43346cc410d821a0bbe0158200821b00ac83b85651b2604346d0857d0216365c6d1844d0dfe360c0ca807300b20c2c07b802d005634c46c789b120ea2c0436e86e301a2363437c87b305fe052c26183fd1b32062e2d985e4821b1bfc085813f0b26043415181fc821b481467585870c560432085c6ff1b06062c6c58d9105c6364c1d78ce905de00b400b801f004a047465687f112ae363c1ab83430ca64f2c10882091b4236242bb863102160af419192cc92af0ebc68e47f1852e4a420c5c2ef005616142bf909f03150ebe37f8d8300560ebc6c982e31b1641d41df89d11b350ebe177801f004a04741d783c512ae368406982a5052e27aa27fc6ff1b06007c012811d09fd0bbe01682ef06cd13fe89c80f31b26436465942ef8dfe360c18580f70056034421d845f08b2114c0ff8d9f1b32366c6c5819b00ee2f6469990791b0613fc67487f105dd34ce2298d9b17b21bfc6c180590876117c6cf819b061611646cc80770db61b1c08d849b1b3a0ed41e18d95217e33a227fc3c309fe361a698c29503f934be1fe8d989a5317c445d8d9a9a4f047410782111b1e25046744d1d841a33a2651c01f004a047406a8bd901a6115c6cd46ff823a04aa185c27d005641d413e802d002e007c012811d1b160a3414082871b26363c6c686ff128233a465193cb06260c2c9668d1b84123622651cd8b0502363c08e802504fa1bfc1468d93003e034c1438d8d005640a415c83428dff362c1478da308ba36642318d9f003e24846cd82871b1a0a346c980b3015e09f407b802b047a0bf41898d85098a403437f87b509fa14646c34921851e368c08e845712411fee221844d0892366c6cb8d9900fe1fea49ccbd900d5016e02d8d8d00ea1b1c36d88db91b6364a38dc6c70ec61b248ab83bd07920f4c6c98d971b2a3674146836b194636340e2925101ee1c6c14c8da3089a15c41d2471b994636348ab8d930d9a1c44363871b023a45548af8345047e361c8568229026a064417e8d85127206da651c293194523be28c81931b2e10fc2f68da107b223bc6ce41cf9b2a365c1b5843f00ba01fc5ec811d08b6346c6d18d87039e017c077894121b2437414b8d8b1b1a364c2b881911dea24b20e7c07f1a36368c6c38d971b2a33a468e8565039d347621f8bd91a39346e6cb8d951b0e047422d8299128233a421f8bd91a36159468ec979025e35446c14d1b806e0dac21f805d17b24b5c3508d8d1b2601d40c882890dbe1b7436590bf025e360c971812d1b1603dc9284cf18af62b52677c461023a0a644a08015078a3682660c2a5165703bc85a46ed8532422a28bc20f07ae36821d5c8b51b1d0a4606f828b826a01aa115c197089a0a2c03a82910456073e2b881ce845701d4145844d00ba2f64372876b023a08aa148c05d17b21b943b5811d0aca08ae0e8812b1b05082e145822a839f4b8c6c541a5853217aa0c5cd8f1b4217bc6d1400b80160e8a08ec5171b3604746c5818b0882367c0d381a9195d062e28b8d9b0316361c1488ce90416364c0d281a10352360c8f58d9f0756073c6ce849b02461bb43da920c839f0a4467481cf0786365a1d5c1cf1b2e04c41e18d9c8417145c6cd8bd9052233a41d58d87039e365c08e8d8b00b6062c14680b50e2233046c181a71b3e146459581bd0786082a595c0bb019a0d141a382c31b1d082e0d3820b1b3d13fe0988d9c875704741d58d8a852304746c58291075701cc6c2819f034232ba148c11d1b1613fc6c385171b362f640e78d97023a362c1488da30af60edc6ca83ab051a0a1c6c98d8d03522cac96b8d9f217e210c28c90c28757073c6cb83b71b2a145c6cd8bd9023a362c02d818b0dbe1b2c85f83c107550a4628b8d9b17b2073c6cb811d1b16016c0c58291051e1b7c36590bf076e3652657c9b91b052f660738d86913707e46c547f1878213fe1088da0839f145c6cd811d1b16016c0c5843f039e360c0d2819f034e364c6c28d9f1b0e0a3403980e70dbe1d9c3f88ce909fe12646ce81f9074a08441b58da1079a365227fc11d1b16073c6c181a51b260a340c5819f1b0a01cc28b8d9b1b0e039c0d38d9f00b610fc05a87b10a3213fa3f8c5171b3610fc0e78d83033e3614039818b023a362c02d8d8701ce06946c9828d016a1ec436f8767034e367c3cf8d9d093248320e7c11d1b16073c2508d9f035226e23cfc3d9079e36848878d94839f073c28b8d9b1b0e33046c981a91b3e146421f818b25260ea20e7c5171b36361c21f80e7000a33a40e78d9d023a362c2b584bd87b236820e7cd87093a145c6cd843f023a362c02d818b195e039c28d8131039e1bb4374876b0f0e1e7c1d183a9242e11b425e800d0b96) (q (ReplayFast.packedGroup 6 0x1aa062cd9701a207ec16190d508760114006800b19d2083c6c58d8701be03146cd822b1b46118c22e82291b3e36643b38077241e097648e8d928457002c674828f041236246c8825906ae363446d822b10420df2062c00b19d2361c06f843b01a2032c0628057004a047413190ed08a224846d18d9f1b32064c03b86df0ece25c490c4229801633a4131845d075e366a107d0d50d1a1a24580909504f107ee6cb80d1057e10ec068800b19d2015c012811d047e083c34582c304ba099c6c68d8900ea07041048d8b1b220d5c6c381891b26037c0c882890dc64b8c84f872103f608a41d5420f81a20b0c65690531b21073e1488d86808b226c2b292e2801b002c6748211042e2bf46c5400b841e15942c3800b008a363a005c587001a368c0058da1002a017c08e84bd1b36115c0e744bd8016241a107c00b1b4215dc2b38d97001636842808d8b0ad601141078d8e808b159c6cb800d1b46002c6d080151b0e017c08e814b053212f46cd80d31b322f6421f846306de367c1d285190ece1e0c2369201008a3fda2c3c00b1b4215de07780f111c9159e0058da1001a368c6778d8f0ace03c44574567801a368c6778d8f08c2002c6d0801500be04740e7c0d305463372006c00b1b4200342b38d97077e2aa2006c00b1b4200346c589e7039e366c0068d8b01e222ec6c781bf1b1a22546c88d8305c6364c14b8b2a8a2f363c6c481bf852606fa006c00d0a03002c6d092e325ba23e2006c00d1b2e113400581cf1b360f2c6ca836b074a1d9c02e85dd1b0e009408e858b0a02049c6c190951602418c0c78d8f1b1a364c4d8892c8a031774005800d0b162c040058da1039e366c1e58d89001a365c2268d9506d60e943b2871d01e2005408e8d8d11f2070486c829508a2366427fc2bf047e082a1becbc71b31003600684531b36073e005898a801b002c6d0801500be00940068d8f041e08546c58d890086071c018837106fa3292006c00b1b42005402f811d01de43744a090d91b1a0a5c6c58895195d002e00583c51b2d002e0e78d8f107a0f5c6cd8bd91b0e1bfc6c188bf087e063c098849d00160034417400b8262002a0e7cd8712a613fc0e78da289ff0f5c6cd8d87023a33bc25e8d97114a36620e7c3d11b2a0f5c6cd8d87078a365c47788a51b3e073c6cc44bd88ba0a644a043ab82ba3612005c18f093a002a185c43f22190bbe971845f1b1e0d9c017902f11e9098e17780f119d2098c6c78da119da02f496242ef84c6363c1778da082b706440ad42ef88ae04741778d8b041a145c67442ef854615f474b42639b4245ac2be8d8b07ae33a41e983c91b3a365401b8d911b0e037c148871b1a3507f60c9921282b70d1c0de414b81e61bb2085cce90216052c6c780651b2e11146cc80631b16364406480b9087632b41048d89057e098c13391510a4e105c23e410b82b60474085829921d9056e03f80151b3236842228d108297018c676410b99d2363c1068d8b19d2042c086d0611155042e1518cec804b00b40858d97021a3614012843b089611142d98d9e804b04346c286ff1b060c2c07b801f004a047425e8d9f02960bbc1d58da302b6118c06981fd1b3643e40788d871b1e33a409792ae83fb361c17783ab1b46056c25e8d9f0b0e052c0fe8d8b0216365c37f8d8300b20c2c07b818f000a41e436f8ce902621d9c28043ab897a367c1778587029604346c2810b1b2e1bfc6c18017003e0eac6c790f91b36361c002901919d10eae0fe88b51b150bbe0fe8d8b0dfe360c1778da305c6364c14b83aa85df07f42bb414b897a367c0a58bd91362161c6cd8d8f01a213fa0a5c6ff1b06052c0fbc18f1b0d052e0fe8d8b0bca364c0a58297054a363c45a8da282970bbc37f8d8303fa362c6c885e51b26042c6cb849d1b3a04346c280590616047436e871d03ee052c6c7835723ba0d0c6c682fd215a08fc15e414b841a083c0a545e58dfe360c0fe8cb285df12f46cf810d1b0a00b403b8d9908b60bba2d9cd9905df13641fe41fd9b0e07f417784bd1b3e0a6c6c682a31b4601d418582951b1e26c437f8d8300b20a846c981990dca1dcc2d986db0e16034408e834713ba06642888513023606f22d9c10d1b0a042c6cb84c309b2206c6cc4587803e009408e80d517b2034c22a8d9a897b00ac25e8d8b20ee364c25e8d8b1a62363c4d886ff1b06066c0858d97094200ac10089dd20e912f637f8d8305c6364c25e8d8f0b0e13d46c88357239a0be22c3c4bd1b1e0a640ad85871b0d056e0868d85005a00ac03a80771b1a056c6cc4587897a363c14c8ca30dfe360c0cd810b1b2e128418580f720f204bc6c882e319d233046c944bd8dfe360c0cd810b1b2e128402c830b01ee26c41068ce91b0e22d46d184bd20f21b94098876b0a031e7c6ce44bd805601d46c69043021a361437f8d83062626e20adc45d047a056c1fe410d821a14020a5c4bd19d104360a58da3021a362c37f8d8300e6042c6cb830b003e009408e82991946161c069894101e633a46c38d9b025e10fc49b8d9f05c61a846c945878296368c37f8d83032a01cc0858d9700b20c2c21d845d08c61b946cc8d9f0ed616ca280c14b1b461bfc6c1819500e6042c6cb80590616363c4d885870dca1dac280845d08c636646cf85b386de12841d145018216365c37f8d830296368c6c7810d1b16) (ReplayFast.packedGroup 6 0x239627485d50d7e0e542f5846f2659236e90485cb11931afc5b548bf8a562e5c25b87970f321eec82c8a9319ea22fc57192cb263d1e7e9048b9d0a5611941c2816519ea22fc8948ae32596077c158879e917f33d40eb43e187c644641f048bb8b56244a45bcef90cce3bc245ac4810a562e5c25885bf1da10a6e2e5829a915f06cc25b851e8a5714ac5c248ab973a4824616452b8a5613d450d923116f104360868b78914b16b4645489d859e41020fdc6b709de0ca48e981fa913713b48824659a3f61962295c6af0a5522562d28ba491030e14492483d89de14b2417c1f70b3e1afc5ce481b854e0ac440ac365064e2b8a3fdc5d90e090e0e29b83828fe317343ff45578c7e35da295c52b0aae12fc5d24557970a14ac2538fbd100e1e2c0608b788a5714b427684e716f22daca0b86390b9614ac2ab8ba50ffe202487345579bb647348c284571d3910de2408b84839b07342ab917487e313a42ea83f1072610da3d9c0890f3f3f2c12b45458a8a08f228bc5171102369a3b9c2d706f51d3608d82ec826f046c09b438f8b360e3a398cedf1cee04bc6a1472187ce2fb42db471d8a6e0a0238dc6470dff18d484e46f9865a1aaa377c1e10c351bb633a82cf0ff11b8e3f787c907051af60f093a50e49186e31d88010cf21f2c39b89a10aa11796254818a800b10fc00245b3831e06e22d1c5370c92186a2c5c2cb0e61161e2be89be8b0b194c28485e70d4515de1ca8c7c8acf1ac41b145178102220473582491cf91406150913c89ff194c35344bd8cb6421c1484447888e47d21f6c0cf07d912ee0c28047030511660268049030d110e11181ce88770e1c5a643c981fa057a1d7c0471e390eae02380a0826f04dc3779276874b141c43b40c58c3a03121bec37d074a348c1048edc874b084c1038d2086fb3b5468f820d1da50bbe01d80d902ce47cc0a342a38cea4f7a14dc4690be90a3e31d8fea850f0ce49264281870e4afa131c5c90b4509762e59242849b3e4418b4229a58208a425c84bb187508ae03f806305464e0a114d2c118e64b0425b8c428417082c5368a5309522972107c1a31801082e1058c951495082e25a92ec83f71adc194836283ef16645d041cf8b8250620e2c5d70ac106fe0f08b4283330ad494f419781f242e20c5c481070e124208ec5d903ad043633986392819042e2ec824c8167044c6f5405b86520d92022c67f1ba1009e20d91b900364dd2012c0e722a500360258dcc801700340058ce9004a362c140828d050e08246c78d931b1a36246c883571279009600680b3004a364c14180451b1d009600680b3004d00360068d8f001633a41068d8b001a363c012800b19d2016c455400d804a042c6cb800d017e02f405b811d01e61fec6cd8da3087a04346cc8d8b06f2349c8918da0821b042c6cb84410886367c6d1858505dd042e005843f089a112c6cd8da30216367a02dc1c7001a02f40058ce903fe016c6c782191b4244742be89191b2d016e00680bd023a03cc3fd8d9b1b4610fc2c28d96804b009402d8d8b004f1bfc6c1800d01aa02f40058ce920ea080c8318d890426085c6c78da101e615fc6cd8d871b2e009c002405b804a1bfc6c1800d01aa02fc05e80b7001633a402b820d1a4e363c6d08d9101e60d5c6cd8d87025e063c08686db0dbe1b1c3b390bf00b6365400481f90fd20edc6cb410d80ea01cc464405b801a0354005806b19d1009637f8d831b2632cc0128d8f1b2601160058ce9212a362401a800d0dfe360c6c3812f01e6366c0cc80d500ae2c046c6892d0d9624e2012c00b19d2084c10680251b12071c6c54025801a02f40058ce9041a1af2006c00d004a362c0058d1c804b003402282a31b4623a402282a31b46003445b8d11001633a4012800d25ba22aa012c0450546368c14d8d8d00ea0a846c9827d001a0f246ca836b0aca11344d8800b19d2015c012811d074a1d9c09386df0332360a022c00d00160434674400d9b1e00346d0805b008a362c2bf92e2808b06fc6cd8d8f00b6019408e8197008a110c21e8da31b320a6403f80d2808b065c6c88d8f00b6019408e80451b460a6487580d31c160d5c6a940459b1e065c02d8065004a04740228d9900fe083c06940459b1e01140e78d8d050e06fc6cd8bd9001633a402b81c500ea1b943a6818a838b36446c7913b11b5065e0e78d8d038a0a1c0058ce9037e366c5ec8d8f00b6015c068843b08be11642308d9f1b32368c0cb80750dc61c8427f41cf801633a41048516837f363c0068da1077a016e022800d1b42365c02d82631b460f246ca836b001633a41e48d95006e0f4c6ce844d074a1dac36781ce818b176466c405b818a365c022811d1b36016c6cc81bf1b1a01f486e90d91b1607ec0308d83001633a40fb8821051a09720dfcd97008a002c6748d9b00b6366410582291b160a1c0df8821113a360a114c0c5023a018c14a89648417016c6cc8d971b36082c8518d8a841701140058ce9219a1d9438e81c5050e20848758da311b6082c14b90ba80b7366c0628025023a01fc86c8d8b00b60b0c107c2971b260b8c48741fb823a1e7486e405b818a047403f90d91b16365c02d8da30532034c0308d83037f36441ab89b880b710fc0058ce917b2011402b8025023a0a3c1048d891b220d5c6c38d93032206fc6c6805b125a1d9c1d2800912ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc2408a9506462a7c16586750c76270c56585c9138a3f624e1c32b15822adc2408a9506462a7c16586750c7627744e18fd893bb0cac4e88aab0d7e2b3429d8ace93a30cac54a8323153e272e16586750b9640122c5c1e10b42162a4e3c5cb102d27161958539159d1bbe2d086ee9387170456749bda49649524dcc5c91cfd26c6339867516811d3e197874f1385268631b8b2693170ad49e3497d88d217fa3bac6430ee925de2d48d2a8a3f1ee43a881b3209e23ec28f493981ba24e24b8c88b12cb04c467949618b8203024abc6471e3d254e2a1943c85830ef4160493d828a272c84846558caa0bca49cc403087a2092422d091035a211249bcd1324a924861978304923b384c67b82191c0d2466165875583c21d52487c5c1182d24261ea8438920f3cac848428d8b9228fa144c28d05123cc2482d24b05b1240631486230c5e297a092c10502490a7e0c6829e91f317344e244bd806e12f20e8c44b03a1093e2e3824e91eb01d492e46078056181a477c3292451008e2a4802291d3083490848e5888a25f246dc40115ed20f635b883c818b13b406248d1887e44d215dc0f3057523262739310916b01e486d48ab81ae451a44ac49911a110de27684368b0b1abc2c2482f80e235320b1c19f02c5206e076917890330cfc66f477780be1dda2e8c5d112c118063398600902b0c948c5480f864e49a23aac5c30ea9163e338858e8fe3173c803479f8b9a514a36ec63926e11836328930e8c0f005c80545fd8b8e27fa295c6711e5d12be2e792d089230c84666446b8a1e4eb221bc6b71edd0d2e0f581ef039245321a4c6350c762e42107c4d9041d0a7e06c9054844306547b641f784863e320dac1a123d906ae14f91aa821b0a8410140c1836a07dc0868221018104362958b97021a2d6c0d585fd0dba181a0fbc34b03ee2e942958b9716f212d40868b5b08ce1b744fd879f101a1b0461341b583ee2e942958b9716f212d40868b5b08d606d436e85228443123c0fb8ba50a562e5c5bc84b50c6a0d240868b5b0a562e5c5bc86dd0c0e06c45498221086e07dc5d2852b172e2de425a834b095e2e8432e88070f16175c44084908443123c1a581f7174a14ac5cb8b79096a18d40868b5b15c6075c2e691bb0cf22d24306874b0662088418146dd869607dc5d2852b172e2de425a902281830d2c0fb8ba50a562e5c5bc84b51202241436e80b50da61ec406085fd2046181e2578ba103ee2e942958b9716f212d40b488c88bfb123c0fb8ba50a562e5c5bc84b50c6a0d269958b9c8183181c1a581f7174a14ac5cb8b79096a04345ad879f100e203440788110f161b043df87590a3a0ad406092550bfa20641a4479f869607dc5d2852b172e4d6c5bc4607821a2d6c2958b9703622a4c2578ba1069607dc5d28b79096a18d42348b6b0d7e236c5ce879f26321972257c52b172e07dc5d28b79096a0d2c6d588070f1603045c2448f83ee2e941a586110a562e5c5bc84b50c0e271a1a5c89503ef1ab42958b9703ee2dac2348b790a562e5c257810d16b6286c5c281b3256907de5bc81f7091e48243cc8ae30a5618f408e92cb173a18dc1a58801279a2e823ccc63d0b69047608e81d6891f07dc31e852b172e04345ad85d5081e4b2c2d68b790c723f945718a1b036617344c641f7943614ac5cb84af021a2d6c5c281f716f219dc47482b5091d07de295810d16b62e5c54981b1095e2e145bc8113090232d4768411d8bb23f7a086cb850a562e5c35881f7174a18f432784af021a1844a0b92cb263a13d450d88151fc22dac3cc84e90f76372482c811d152504365bc810d16d6172c40a84f51436300c3f84815943614ac5cb8469095e14743dd8799170a3f842408b7890130cb482044af970a14ac5cb84b1143504360fb8ba5170a14ac5cb810d09d2286c258880909ea12bc3dc905915260ca41a688b516f112be257876d0c722de2404c1f7174a043450d91cd1bb61fc447288aa8fe307dc5d2864f263a2d249af873b103504360fb8ba5171e0434549832909e20d342ea88ab0f2e286c2958b9728822e12086c7f1169214ac5cb8b85171e13dc257814502191fc62958b97170a2e3c27b848503ee2e9432786b1050e0ce498e8511143603340d184b11fc224243cc8a930f764162257c1f7174a18f45c2852b172e20542748b8f16f213dc9188a1a854718bc313931d09ae406a0fbc1f7170a19142958b97095e18d435882a316d6172c23485a50cae201c40787bf0a3a13d43548339246e2d22151cb850c8a14ac5cb84af105e20220fbcb850c8a14ac5cb84af0fe20a8c2f381f710132de424089c68fe32e142958b97095e0cec2f48299174207dc6d5880911de4b2c35887f0902b16fc2e6900f15c51fc631a87f1102923be35888388547177415185ea90372e14196889c8547236c5c286450a562e5c25786b105462d242d283391036196245fc6b106424bfa1a5c34b14351d4e328932924ce43d4695434b970a1d4c27a935f065a16ac328863906962d6c98e92cb16920b3c820873d0ffd0d2e31c834a8ea712042958b97096e1d4c5ce86bf16d611a4a304753890214ac5cb84b70b423f843cb8799276646a43dd8b6b070a147423288be86974d7c196852b172e06cc4c6834b0c261d4c39e904091d314ac5cb84f7171e13d48e68ddb11ca482424084b71da1) (ReplayFast.packedGroup 6 0x3f0a018c0130061253e3ed87d2927f06c481b492b8362235e2e58fda918b1abc29948858a0a278c57784e090e3231406448638a72419c6a7485fa2c61382429d41b07ed213e2ec900e8df3177437c48358026194c2c28fc0905717649b14775870e17248d487b90fda268ca35829a853b08f4821829d0d4919962d08a468cab051492a89e5060915ce2b98d4e8c2f176404e82788b731b042e4899d0bed15ce59587ce89a3177437043a187ce266a170c4691f45062e1928d7a821f0b5408740c98a0a4792063c281199e062a05cd31d0c4e139c1d040658dc60a6a031c50515250186009892b13be08c4554405f8ca613fc351832d0bba0c0c30b85b880ab0c4c0b0402181e6436200fc9ab024d004e02a802105c2018c030805f002620d4427895b09a2007c032849d1cd2342c0f0821710be16b473d406585c2004c02a895b09a202e4010806300be352c9438f07042e16b47b1401f80420b84032806300be3c046a381e1042e217c2d68f5a8027031c05c82e1003e004c08a80c924a615cc25685ab0ca915ce02a82e112b63bca064c013003e045405c8852818f02e406482e10d6a007c00986690ca2045432a80c71de61992063c0b9003e004c256811510a502e63ba82e08043008400982e103de321c05c8f9b018e218c3ba8852818f0b84010801303de3e6c05c806500c61dd42d68e531c6615ac72c40b980aa032417086b5018e02e4031801f002600840f481ef0ae6321c5c784ed22b6043c050800b10e220ac2688df690e30b8464392531dee12b4779438b86d60e2a429c06100be3412424c4811da1201617b86b706520da23cec5c524bd1aee4d1829b0d0313d42ee93488aeb34946b685191ad115ce009802103d203241938013004245c494543559c56485467e42e185ee0d5417088710c8e129c2b942e18f3a35ac87388050c8e18d4032806300c2213c42486810902338c74d8f4d1f3a0b842ba84d109421aec7d485351ccd1e766b588708e2b046c16487148d0324fc42784ab1091195677b865512d5199603192531c6519560318061023639e4031806100be046c4e98d0a8b6313d47f042e5835e07e470140c991ae0324853865505ca017c2d88d3b17421e746b045b18cca08343ce85b08ccb0b9494a46558042004c61381ee85cb032417288d700c2017c01086650caa25c45e346658f3a0b94031806100be0df61be8e8b026a04c495c85148cab45d42d682fa8b630b9403185b102663c541048f3c8b63018c0308e6d0a2f082473a44a3910a37040998516819716c476d8d2d04123b92064c06300be032405c82c305ca032c03082b50d023e6c25142e5929e195419682e510a619944c942e5a0420b92332c8d7184e253c32a832d10be032c2c986650b56218c2e482b50a6e1a942ee85f70fda1f1c39288348cab01544a7884f01960194031806112b619543ce82b509a23cda429c64f129d19564a784bf109e032c03280610f3a0ad4429865515c63a32429c0cb056a309c42f85c90c6e141499c8852984f015446b8c2723f20bea613d15911ad23e62ef88f88cb3166432c4bed89860fd25ecc11b1cc92f1e030805f111633da5d2c2c927312e86031805f0426081c6a546598c8619625cec5df018119662e085df0cb1255e1648956972f0cac04e85d904f52e3e19585d71ac52e16357945e929f0bcc46bc3551092235c1aa88349293064c0dc494581be43440dc48d786aa235c00f8013128a252442781150956392a4a4c8d706aa21c24a2c4a70c1621c249fc4b9096625aa2bac57500ca018c68782e3093a3d322bac0610aea3a4424e8f928aeb019403180610ae9235e8628775897e01522bacd0f1d41032e06580c90172018c02f801300421dd44a7857510b11dd649f89490196032405c806300be0b0c3ba8f55100e076c39782dd11ad24fe49f80cb019202e4031805f05861a5a49fc0c90172004c01085a9058607bc065806300be3d5249dc5c10bbe17d2065c0cb17091956031805f1b01032e49d80cb05ca12fc8fc894512b6252406480b905861954282893f0ce6121446b89438a6e18dc39293a90f89195617284bf23f2018c02f8013004207bc4a18f171a7a083478440cb819219544a784f5239a032c2f58655129e256c02a4b858caa253a5bcc04f28892dae31883151e4d1a4e95385668b1b18b4314862f0b1a1a4c6754901853a24025adcd51169b42249af4b49872a4cc209cc13905da082416c47eb871e1fac2fb4407880e17d24cdc99b048f470c1234439a57613c4345843896571cac1274b278112002a57ed34906851d76204803b06d60c2c3ae838c95ef01c403b8db6849b09343a041fd8a3207f21d4c44d07512b3e19183168db310f4201846d0db2023a114c36b159d082e114820a95c7127424d8f84959f0174226907e959b1abc97e4acb8c622aa6246848b00612a7e2e584690bfe17ec2c985dd230a473425384f5134507b629d85df03d92a4e357852c863f173c7b9424d849a0c7a22ec45d07ed1b0e03e86c2943701cc86441fd887a039c0fe90f293ff06841888580880f101c20085b693f70ce44f5c321062d279e0bf818909d63e2a36fc07504fe1b7a36ec6dd05b52776358833900b527461c38e150501270e19589d115560c8c54f8675152a2b044e18649159a1afc56589c58b921bba4e1c32b1582)) (q (ReplayFast.packedGroup 6 0x2056671881499bf13bc1948cde9527389c72382131a0d20562778d2d15250e661cc8391102937de2eb8976964b2c9493b497d8b9625f26fac5a928592a6e33a8a9a9be7142c06946f18d6e21b209dc6f10275042e8aa84db021537b687d81d29bcf41ac1eb843092130f3c346868b20d624226f0d06b21fe09da6e2ca6507ce29126afc45708aa1aa26a3c9151abe351a6a7c2b51b8930966128d4e9bbf2f3c5dc84a91785325e2cd8c969baf4b8c02d47fd8c9a1ff26eac7b90fda1aea162c049058930a62e58c289ba71ac419d92fc9ba30b3c7514dcd87ce253a6e2c2b115f12f160fc8bc495732ae45568485155d1c8629d81450e41253e433894f071d36de87393ab071d36be15b896b0a6536ae9bd8c2e9b534d4c62d4ab98906120455c4da78f121ce417647fd8ffa51026d2d33d18a5368e63f8c990952318269fcedb1ce604bc69f4da1867a05726cfc2cf1cfd36762e69458944719cc33a8a229b37170496f4d998b82177c53b4d978f424fa26cac2a726e525764ae83e09b27376c2f54d9187ce18025eacbd51939340e6f68d029ad719d43388bd683e73f5c0f986a495ff42246a886a682c305840d081a30d4d21de2878876875f0eac1d780bf1b192b263e88816927724ec57f91a4885f35ac2174aa59b222a940d98ac8954b28d46c88aa49183022446043a5874a034a6c7cd8f13ed211e4238d0697ab2f541118b368b7316542dc401b803600bc03f8acb07f136460d781ad180d30ce2e585c91865363e53681b114690a362e5828c9b1b0d9c1ed4d8b94be09c2269c08921a5132e26584d29b134a341048ee2908f384c0978df09087210c4238e4c93cf33e41038cfa808b01144f3836488c311849a44acd95de2b32265c4cb04123eb26c3c1f91f59361684f907706c934ee94492991a76083478a42459dfe370c1228f309b07096499d4247848e353a0dec0df0379244e22a852c910b139c44247f58b4e244a2ffc7f50bfd15ae7d08f530ad63eaa4e8c5950a6e27426c0c4eb0aad35de016815c9aeb0ac41274d738c2a12526b8c07d00f209e26b7c32f212535ae56a83da9ad314149a54d658b821db26b0c84d0389357633886fe9ab30e1c1d04d458ce2170c38d49578bae020a464c5a51a8a255c4644d459a8a16943238657100e1cbc93b80c09aaf078416e4d458b4a17046a240e387b20f041e68d5b1eee038c7ba4d5594d211a45204d4d982611a46274d4b83f22d62571ccf515c6042a376c53b0dd93516338909a95a707840ef8ad29a674e54699414d82520534095482781ae209a283c4e70a0d273631d89cc985b0ce461640619b5e01820fbc0d703ed34f60738d3c9a73039c69c400581be001202ac1a100a9123e338848e8c0f00b43034d1d8a82347257bc07315ed24061878900849718ec1254a778ce248ea21dc5cf087520660668818904f00ec41345d18ce217423a9c5a70ea51c862e287208b4718dc2d1493581ca24d2012c193004912ce2598a769a8318ec9d44d3d887e44da69cc19324c510d633a843484674fbc1194d33a5e62a321bac3751fd1014e04d80529a63025495d499d86820cfc4ce4d2f8672328a696c4ef22de03f47ac42c584ca0b12694c991078e20f2693c6b1067213fa566d2f106c911ce239847b15de20d42858acd12d512d625a93d88b1b188c2c64d25859e4902691c48324b5013602680308dbb0b241c386dc89734b6425c4411a8521042298c3210d6e194c19c849101724c7435281a30a61348631f85d51135002e089800a9a3f0cac2ab4833906644c43514d1d87264cc268dcb2b064e0d92487c5cb121d344e024804d0311344627786b72055343e2eb8cd899e7040475d49538bae254a677c0bd01a211f21acc35306b114be90d83688a0f141c2974ced817e0f82675c0150b262134432855a99d32b5421844b98bf200fc1f144b3897230fc2598a4e897312e42558a5a90db139c34742758cea21b447d827499c7005c0514cc18cea330266fc4bb01463d6266ec38523b1333e74c812f1ad123264648a0f09662dba464c4ab097228423d9c5d30f65018e27380628a07172c93643f38a061374464899107e64dd25e3c463178d33362f485e701a533063388bd2920b1204482849299670a9c1968ca4995f13b42994cad813a13c40c24ca58d6e016a0fdd26103f620f211dd2230475104e20992e4826f06bc25881369947411c3524c258f8a1f6461245158a2a328c76c81331cb5328e28a8d1e992b45a41b14c8788ae10c263ecc7d190e100c2008dd2990f3e5c2048dd498fb375c7d184051f3130b66ef8aee984f0bdc1b44a938e823d62284c5090a160cec54947158c9a1c525efcfd703e61aaa30bc32b0c2d25c687e82728a6314c40af82d5265d2316164896e8d8720f4361850b12e102e628280b88d8713bc462401380261b0a349c0130d252b2e0098aca9553004c55449538026254a0dac013036907ee00981fa97bb004c83d400d802600324ccc0131331052e009814a978f004c93e4865802621925d0c0131f812e3e00991928467004c1194b2b80264c6a577c013254d2056009881495c7004c6e64479802611e2549c01317b9291e0098bde93cb004c9e549d38026502a426c013109926ae00990dc933b004c901499b802645fa4c9c013227125c600990ec81a7004c069496b8026) (ReplayFast.packedGroup 6 0xcc1454ae380b239da2cece2d01e309747a440ed81163d2c05f83ff08064c5c7a4408b81aa03b40788dc31a8600cc2ce808b00d509760b281671d6203f4958408b81e63ccc0768dc301e2350c0458f530b3a1b243698ae319a6335c34b84650b260972571c7e71dd208fc1218eff03563cc2401c6a11e85167607884798176297a224c731100638b2045c0f11a8603cc799808b1e9a08641e98f508207350c047ca5f1155022e0798f33050a03c46a1805701da370c01980711dbe035414886c701163d3c22781930db5022e06a80f301e203b46e18edf1a8600cc1488f550d921b4c79980bd011e3ac40b381f701163cc411f91aa811f1b2436986c715c63d140798f33050a03c46a1805701da370c01980711dbe035422489350db63d0c0c78e770206023c2028f4909b216740b1816503ee0c4c798408f811e0234121816524163cc2224c0bb017a02dc22684491e8e3d247f884d908f24042571c0f31e660a140788d4300ae03b46e1803300e23b7c06a83b31e8e11341e38f4d05221b1c36d818f1cee02ec0954aa9a3c239da52fc73110cb41a471648618c6e4722070c70b01c2146c959477d8c7a1ab408e461f8c7e3952209c2b103be104a2b9c2b103be16842b943f18d6a16b430f439b955240b401843938b5a150a197c5df065d08be29d8d9882173e241958cad01fa042c8528616821708bc7c4832b195a03f403d809d0c7e042c0f3839307e2320c8048315268247a2085cf89065632b407e807b0efa2e5c085839b10ca07141c9803104622182085cb9705260cac656822f0efa18fc0ab810b14bd08be312822f072a0712430d0a90e8108be4308f89065632b407e807b013a079c1c983f1190608bc9a08740845f3e241958cad01fa01ec0f28861045e053c6d248618c4a41443148f89065632b407e807b0efa027430b886103ca079c8548ae307e2455474c8740865f2324605832f17ad1df6278863f109d092e0d887590e120d446ca9326835b06b4125877c9c0b0cb435386a509ea177482483470bf5327e2e68e6c87f718e41fd4ba3993e2e8c1648e052009327e3388c9e9b4b17645238da515c538162e08c9e82df49dc0d7816e9ae71734702455385b24de439a85530f2235ca702c9b503ba1ccc3948e048ba7174c31d87fe84db09b40f545178a2e34ea310cb6d03ba2c22152c50509da1abc310861d09be032435381a1054a11e495049a789b2269a717ca170b2a2862689c4ad0952285264dc6371ca52fe67178b9e96b32d6450c81b31729178e699898c8a4706bc29143eb8bc60faa0f4cd1303d12cde5fc8c9b166d2fe60f092968c6b18d45fc92649dab0ca431f86b11ca93b4e2e6945a9d9b4d148484ecb8c9e0a1c35685d71d663b269518753876a1d4a759c33906421a940d283649d1312dc974851e8437166c15881f9043626d2157c2af1d113a8e2e08a769d4318ec91b4e9785623a260ee824f1d12423257ac2b505622bd20f3c1e703ca00c24ccc631200604244cc4b579d2e0622569cad316ae077457a4e97830a03f45734d6d8b4e3c2a6b3cb1103ba2dd268ccd671ada131468c4e8d83ae463a361c5050d8539b60ee84348b73177c2dc4d478baa4c22684c6b71a1134de0ed84349a1711d49504d098c7e3a5a682ca07044628aa45ec38f117a49da137c04921be44941378526905310247f7830a903f10f4200881e86230c448f4444b8dce1d8c250844b10524aa24b2c03700d6426406f8ee0922b43ec8014419825204ac00b80bb1fed105e20b84188a2f145c48a8965040e351c24e8d0a92cb34dc24e8d08922b2454109820d1f0d222e682888b12ca33da686d2831e590dee1bd88328a2f3a3424e8e6d0a2e34321bec37d1a753a7606890ce84e32c0497182709d3740241fa4e99852e2b3a74bc5d51f8d3a4614b903c9d1b351c7894e8b821a26fc81e4e8783f2046c6f24e7f81e6415a2d1c7370b4539ee79f8a069cf33d1c2258f4e9ceb47848ff4d939b264732735c4e9105539a631e86ad0b692c9e5038a450226029459389f69ccf19cc27b89a492771734572480d8cae2034360893a9ccb1db48de4e5b8b9a48b4a2d4e5589e2440a729c6390c762dd2727c8c30b5e3c620b7d03302dd39360ef81e113f1392e0a28b9085a305141684e3d94a631540d78ab69c7319f434583689c6319d43388a289c5f16545d14d8d97324a945bd461b8c36030223bc0bf08ee363203ec07d00f209da715c6230b693696278809b260d12d625a8da49c5311dc82b4bc78a1a4ab22a3c6b10672151c98e8bc70d49388628685e71b59337e07e8eba93bb4d7475d933e8d87498435b8329132210dc41a84711599142628482b70d8500be01793148a13498441e8ca500c62774284426d84da468a40accdf102a1d0270ac1c9053935162cf8d4494f72a141118a7a9a8b351470a4a9b8ce62a6a70ac263018138360fc8b9a892b0e1c24a4c698ce619c463446dd8b9e1b721c1c5970705141e35b8506934b172c4d24d1b816e346a361d2610d85162e2e4858a85df06341774d779aee4dd2703d38126911ece66086fe87e70ac43d943a5a4c213bc1f983a49c0b0ac412b4dff86520bdc1b04df985ae40226c0c3291af5341e1958d808db3037436c4913922614ca671c6750ce22eda5e0c6750ce22f02610c5c10b9630824e6c4811399))) (q (q (ReplayFast.packedGroup 6 0x15c0c8893501c1040e0458f4b016a370c0268f4d0012350c76f81350a3603ac799801b01aa1b3438886a102b63d0a07bc0f71e8a02d46e1808b05163d2a07bc04d1e9a00246a180b51b863b7c09a808b1e96146c0758f3300360e1402a89650d9e1e1c2f8881f1ea63d241bc91310af60f8a05ac0b51dbd03c621e8f48816b00246a18033009a3d3400d808b1e96146c14881350d921b3436786d30e221e1c14f8eb1016a3d1407883ff0806047a078c08b1e96035405d808d08da38b421e80f0816b00246a1804d1e9a00cc14886cf0f0e1b24369808b1e96146c00d80bb2252207c2ce40af84ba38b2004c08b1e9600247a380ef1e6617cc1e28f50801303a46e180711dbe03bc799804d1e9a006c0458f4b01aa040c7a2800907fe100c7a483731dda269c2618eb102ce0634057814701ee03e40968e76815f10fc02e851b20e61bdc05a870b055a06ea004c08b1e9610fc76f804d1e9a006c05d8d3d0f061e043b3876f0da638b40578009074612748348e76815f03a46e18edf1c5a035405d808d015e05940b384c302230f2475841039dbe03a46e1808b1e960354204803b1a7a1e0c3c087670da622340468e771c5a0594964404d809a03bc799808b1e9617cc1ec8f5080b30104088404d80b201347a3801b1dbe01ae6e18d430066022c7a5843f094e035466b808f01ea112436a86fb0e1e1dc43c182a711561b1c0358f45020611b414f83ff08060526758811f9e0a3d22081c07101163d2c21f805d01aa334c2899011098602bc201840b1e9213647588167031a06dc0a486db06623012057c0d501760234472859c80d722ac364875f0d8e1d8c019840922ca23441c585cd10910166026801b01d203ac6a18f33089201547a28219079a3d4202ac0eb1e6603a46a1808b1e963d1c21f80d5017e02f44bc85650be217ac7a9404d81163d2c1e08f51009a370c07585f31e65013666a80bf00360f047a883b501163d2c0268f3301de3b7c6a180550bda3d4c02c869b274501667a2808b1e9610240408f510036035405d8cd50b06233c7a48431087a11b4289901110b2130c26b85a51d62308c7d282ef023e39da02ac08f0f05006e0458f4b1e9e006c28c8ede809b0f040458f4b0be63d4200dcf4f009a3d1c02a8dc31dbe01c402e808b1e96110406a80bf003600943bf846d07fe100c204806b1e91006e02c808b1e9611040818d4301de3ccc141827f1e863cc400d87830f021d9c3b786d3015e3d241b7840310f2111c1f484a11d62130c73b831302c502be0458f4b01aa02f40578ee91dfe07248d59043047e0c4c3b08090815f0ffc20480ae8037022c7a580d5017e335423685f307fe100c7a8801b1e91040e02c808b1e96110406a808f0f0611b41ff840308123d24057cf4506e61172047c0670176023a02cc05d01163d2c22080d51ea63b7c02c8f4906de100c23681fd0f061e04081876f07d501667a980591e6603bc02e819b015d023e365808e83373b7c0c9808b1e96110406a80bf0bc220a47a281030f061ebc23684fd07fe130c885410381761d9c0e888651ced02be76f807101163d2c05d80250d8e040a02cc08b0be23d2a02ac04d1e8e3d3c0458f4b01d63ccc02a8059012f17c47a940599e9e3d2476f819301d63ccc0748d4301163d2c05f80bd00b23cc413f88210aca17aa02cc0eb01d202f47aa825f2355015676f819301d63ccc02e808b1e96110406a80bf19aa015423685f30be20ffc7a88f5300363cc436f80970ece016200dcf4108ba4b5c2bc801a812f02fc1b5806ba62e3d1202cc08b1e9603ac79985f11ea6110406a846d07fe3b7c0c980e91a8602fc05d83a30fd212842b28e7725ae3cc447a87b109fa130c7cf83f480ab3b7c0748d4300ba022c7a5844101aa1dfc03580eb1e6602fc66a8283050a3d0c7a9805507ee3d0434e801a80ab03ac799827f1e620a147a980e9012d01367a7805900aa3d240268dc301d6066c7994097812e06ac7aa404d9e9e016402a8f49009a1b54365819b1e6603bc6a1838d1c5901367a7805900aa3d241bc80b7015e350c0778f33050a09fc7a98f3108ba0ffc80b8ee909d23bfc7168c5f03920132057c0af1c59236e89788aa815f01547a480af01163d2c22080d5071a1b1c36787ad0f0e11b41ff8fed098613f23b0c1671d610e3603380bb071a22aa02ac08b1e96110405d86e50f061e0436587610ede1b4c02a8f3301d603bc0818dc2871b41a4398405581163d2c141828504fe3d0c798838d1b8601547a283b711d210061dc8d4280ab409c89484c3098a059402a8eb0871b0a9c0748d430d2e022c7a58593076e3d1401b840106da236c1c6821318491b960458f4b01aa11b420184011b863d14145c0eb195a3cca02cc08b1e963d3c02c8dc301d203ac6a18f33051617cc0cd8f511e920edc40f8f448517350c02b8edf01163d2c22080d50efe01ae0358a1b1b2a1cc2035c0570f061dfc3658025000601aa0cdc08b1e9617c42f98f5319e23d4202cc08b1e963d3c22080d500e20a2c73b805903361b6c372877f0f6a11b41ff840908063d147a48fed098613ec24d8da5876a3d32145c28b1dbd366650d8d95a3c23ac2656c5f3076e3d425ebc3b71e890a2e038808b1e963d3c220828b004a015c20c8d428517022c7a580d50d8e1dfc23684091e8a0ed47a683b91a86) (ReplayFast.packedGroup 6 0x82a007c7630dce0e8c00781228067039c001803311561b2436686d30e2202348fb829f07fe052201cc0391a8501067a580010082044c00180b51e8a019c76f8165229e370c0b88eb100e6063402a405990b2130202ac0e7000600046a18057006e42644eb86c70d9a0d1438881b908ce1b6c13e82ad05863cca028c003084a10546e180071e9101068428d42807300048424025877e350a00fc00108a211f2004c2211d61001e87488aa800700040018d43210a38b2002c0011fed000e0338e2d212e1cc2000c0bb0002370c0748a5f0002370c0748d4301d63ccc0028f4f1dbe022c7a580d5000e3cc4001825f1ea9001e0c98519088223d438892b2800700046e180e91a86015c0758f33000a3d3c76f819301163d2c28c8441000618b4314862f01aa02f466a81d5046a2dac1878eb11e8601cc1a38e62800300147a78edf01163d2c28c844101aa01c4004846d0f021dfc3c286d30e22001c69c808d000200e401980251dfe350c87f8f3305520242003ce2d1dbe001c05d816502ce0442004c08b1e9610240768f44800f130c00380091d62007c6e181671dbd007e00184c3000e059471680ff07610026003816501163d2c0028f4f0882000c05d810913fe05747a18315033a3cc40048dc301d203ac6a18f331dbe23d428c83470e22297c0de40098006001c0b289ff1e86042405d815d062a3cc40028f4f033a022c7a5844101aa002479980ef1a86015c047892c8013000c0038165021202ec0ae83151e6227fc7a18289000a3d3c0ce82a7048600246a18e2d0082043a004c08b1e9600147a78441000618b4314862f01aa33540338057006624e44128f551e9210244cc8f44800f3b7c0038dc301163d2c0028f4f0882000c06a85190326007c7a181251cee01347a2805109f61ed438981b90e6204c40044051800a3d3c250849b1b4a3d1a026c40915e244a200fc0051e9e064c0458f4b0a32000c06a80bb003e06e469c83471e6603bc0708730803f00147a7819301163d2c28c84410e161eb427e400781163d2c0028f4f0882000c06a80e901d6350c7998edf00ae001c0928f43068e0a0c69c8d990e15006e38981b8800f022c7a580051e9e3b7c28c80e91a86035473b87310b661c3c38586cb0896259400d8bd71e8d0016001808b1e96035476f80f7000a3d1400f8d4308f2259401b86c70d921b3437b86d30e22014475880072252275c0dc8dc30a2603ac8088f3309860d1c0a38f4301f201aa003c04d1b8638b400180ff000e0ec2028c0051e8a022c00f84791a862594363875b000e000c7a580bb0212057c8ce8096809b00147a2808b003e11e46a189650d8e1d6c0038edf00063d2c05d8167015e3ac47a4810902be130c813401f800e3b7c00180e91b86007c0b38eb11c5a042402c401f81163d2c0778f330be23d4c350808b1e9603a46e180051e8a44a436b871101de3ccc00380031dbe03dc316862901aa02ec66a8f4306be0d1c55081b7003e046c73b4007800a3d140018edf01ee022c7a580d502ca001c758804d01de03a47998dc323fe00ec204912920ae1b5c38885f11ea61a847a1835f068e0a0c49981bb1046146c21f8f4d07863d1a026c0071d6205940028f4500063b7c07b808b1e9603546a1847912ca00dc8a786c70d9a275c6e186f70e2203ac0dc8f330a260d1c8088f43098604940a3800d81f239da003c165000a3d140018edf01ee18b4314862f01163d2c06a80bd19aa001c6a1847900ae25948a786cb1b8603ac02a8093012a3ccc5b58ff11e623d2421e86de800f05940028f4500063b7c07b862d0c52022c7a580d50176335407780e91e66370c01d84092252013436b87110be23d4c3508f43068e0a0c0dd8467003e2b8c4124005800a350c0038009879e3d32003c0051a8603a46e180ef1e66000c76f80f701163d2c06a80bb0a3600240b28167015e3ac47a4804d0b0210f436c82fd062a000400383ad1e61002600480051a8603a46e180031dbe03dc0458f4b16161c4c3c38051001a0dc41b98f471e92100c69e405181163d2c0048edf000603dc585870d0da6146c0028d4301d2370c0778f3301aa459c046805108060dcc7a440f78322063c7a1806b824a39da006c0e91b86000c314862f016e335401c8eff1c5a03fc3bb40099dbe000c316862901763354098801f1ced001676f808b1e9602ec033847901ee39dc0c7800d1e9a146c0028f47076e006c36686cf0e221e1c880806b1e9202bc004406b81163d2c21e86e4800b1274002400d9dbe03dc73b818f00ce11e402b800301163d2c06a83b51e8e10fc03580eb00963ccc08f86cb0dbe3cc40ea810300ee01cc7a48eb102120032081c00300ce3b7c1da8f4700d603ac799805701ee39dc0c7808b1e9610fc06a84790096047c36586df1e62040c4808f42823f019c0018f550036072c2ac410380ce3b7c1da8f4700d603ac799808b1e9610fc23c8057126a1b1c1e6801a81ef000c05d80e1820a049a05ac4c1079a2162028c003017a02dc11f824904863bfc79881cb00a2279411a40978986025a026c0030c5a18a431780bd19aa08fc121804c812f409c7a4404d96d63cc200dcd43115600266e180eb0d2d000e05a8dc301163d2c0758f33012e022c7a580f71e8e10fc05a8dc3009a3d340048d431dbe03ac799801b02060a440018803026a)) (q (ReplayFast.packedGroup 6 0x1a0c361811d066a3b540f5862703e618bc3158e8b22e62b2c04d84bb0c4e135c26d9349190e364a00ac11909b610c2007ced50bb21a0c00a80bd002207ac00740118406194c80a400f8d621a0c00785d9002a02f411c905d012a13c490f8877178e00940798941086213640088d9326be0d5c45d401188620f942ec85bf1daa1ac400883570d8a164c2d78dad0bba15ec1ed84a7006500de7378d35025e3b5a019c033006e2cdc6a286450f6500de01b8cc121362f5478640379a8a091c6b5861a80672f0401980371a8a091c63f403798f218d45c040338e362cda008c6b109fe0042012c01520ba05541948095257621dc2788ae7017a487c52380f4802b1ac4278921f10ee2f1c57780d325fa005481e81a500b5007e61e8a59096e31b200ac4f1178e21dc90f8aef0d62034c97e8ed50b5e230c6ff90d905ee04ac53540118d621aa40d28dfe801f2b8408e400d8d62185c5cb85d9190633d44778fe7052621dc5ee40099daa0ca435884f103d602742ec8c831fce38ac98983ef10ee151c5958e1504ed001e35891ca800b1a2c33e8c951c71000e000891b0ad500067168113000e144c00181650012370c02381711dbe3ac40c6800f1e8a00047a580e703721c3c3659099000a350a000c00f1e8a00246e18edf02e23ac40c6800702ca144c00180011a8600dc4a24001877e001c7a38475001e3d141b583d51e9a01740048dc31dbe05c4758818d00e605ec0238165000e000466a80a3002a4424132825b0a4e3bfc7988f4f007a070444a8765002201b400640158a26000c66a8f3301ca06e43878767112a3d3c13783d72069003e0048dc31dbe05c4758818d02ca001c00783b3002a0f2c6a140158a26000c06f81b90e1e1c443658015227e3bfa00ac377084a3354448825f04de3ccc7988e7911e9003e0048dc31dbe05c4758818d00e60594003851300063d2c07381b90e1e1c4c3658787003e3d1c02e843f20da003c6a1913f002a0aac77f82c51e65003e7a5801f1e8e10fc76f80070a26000c0b280e700020f3c0078f4c803f10040048dc31dbe05c4758818d000e144c00181651e96039c0dc87130f0e1c3c3658067227e3bfc00a82c5076e1a5a00ac3ff083e03c42364009800e059428980091e8a007c6a18edf002a3d2c06b8003115600cc3668f4f0e22252200ac0151d623b7c00f8d4300123d140038025078e3d32012c07b01ae05942898003000222ac36486cd0da61c440dc865b03223d3c7a18455036a264c79881f71e65005676f801f1a86001c2898003002a0a7a00fcedf004a3d2c00380091e8a007c00083cf1e9a0594289800307723d1c21f800f801e01b473b400f831e16cc24e800f0e15009600483cb1e89007e06e83cb1e95002602a8165000e144c0048f4d003e39dc01283d507863d2c7a3843f009900960b285130006350c76f80150b65007e00381650a26000c00080fb025a3d3c0368d431dbe064c46d40158e1e1b2c45540098002002473b8015003e3ac40038513000622ac3668711053e3b7a00fc06d1a8500565548009894e002424e8f470076059400385130006007c1ff8014803f001c01d81650a26000c00f8015811a005436b401f880a3d240318fec8013001c25381fb00760594001801f0ed21b5c0049129011a3d1c7a583ff080a3d247f684c3004a3ac40ca8196804b05947f88f4f1dbe12f4012401f82ca001c2898003002b1c442d98ede80130dac01d8513000622341d383a310f23d2c2b280b1089a3d247a98edf22ce08fc15d8f3304864b5c79840078006000466a804100123d14003801502ca007c1ff841b1b8600ec0288d4307aa0f5c1df806d1e9a3d447a38e7706d6127402b808d0daa1b443b386e90896478c1108f4f1ea63ac40b98695082d015e020801f000e106c6e1805581b23b7a028c8ab01ae452a00fc041003e001a01cd4111b19005600380410002005420d83aa802b00e46e18041000e114400a80030082001c228800108fa0ffc3f3823f219500566e1800311561b2436980011dfe11f41ff87e71dd208fc1228f33218e26aa003c051000e3d347a4804107763d1c22283d31ea200040368d4300123d140018edf01be166c4bc400780123d14000805100da350c01b805500b2370c000805100da350c0048f451e920db436386cd0eb61c4400381a7033e3d3c76f8eb10cb6111c0b283ff0755001e36380591b8601448a280071ea20054000804100a201b400484a707be114c069827d00b2370c21491211a86015c7a48f4519aa05940bd81711dbe1a3c75880df097a06348c18f4f0d2a3d4a02cc0071ea20004028806d0012350c7a28f4906da000c41380d7080a059447f854d22923bfa003c00100a201b46a180091e8a3d241b6804100060ef47a3844500b2370c4558405000e1b1c24c875b1e9e0fa422a81a722b901667a48041077a3d1c22280091e8a0004028806d1a8600dc02b807700f201640b281711dbe3ac406f8291097a06343638f4f0db611540d3827d01a501660238ff500a33d240048f45008239dc02883d3077a0f5c7a68f471a86127401b88790ed61b3c02ac2911dbd014602c8f4d094e19bc10540098082000c1e383cb07663d346a18f47060239dc24e80511e92001c43c8dc30ed2206c3758171001101466a18f471e9a39dc24e8051003d01060208f4d218a) (q (ReplayFast.packedGroup 6 0x368435340f7864e141435784e713c61384703848b1f921172078c6af194a357c59540ef88e614ca071cb91170e038c5b640e597b65102070c1e114e501b622f846080bb01740368a1680bb015c6a2805d143901b603683ff01ca129c07091f91439039603686bf00da039450e83ff01c10396072805700da3b544f686b10c9e0ac44fc8e6b142603bc5048161028a03c2072ca19215e2e7402b80e51432166c03680ef141219d407b8e5b1cd627e207bc05700da3b544f680e501de282450981450c9e1ac40b080f181e203d62d6885881e328642cd8e8b03f23ad43338eb681df193c02b86b101d30a1c75940e5943a286402cc6590181015e0368057143a0ffc6a280e1142d015e505805700b2285a02bc6ad141601b48fc85ad097e030424785c101d2103c02b406d80da285c6a28a1d00ba282c02cc0e500b238ba036c0f501de28740789185094e2164356864f141a42bc507806d1432148450a859b08d2284432484811d163d7c67782f11a5e375406086ed141101b6077806d143903d60778a1d00da07e450c40f181de16b450e40ef941a283c2e5848f03e22842076c6b1110d03a685785e3142903966a28a1d00ba351450e8a0b00b2286406085df0a5603a44fc405d8c6e152402e8a190b2e03942e48a0d01da17741c187d30fae1f1c97289f91cd622e450940ed80ba286481e83390c96282433a82cf1422283c24089b880bb152402e8a0d0b42039202eca11141e12042d59185094e172402e89f91cd625fc509405d8b4201742ee858f018103a6060932303b626841c2848f0c6e17043b687ed10c21f6429c924314ee1b8420385f708ca087c1f28a0d054e45f438f40e789da1fea072ca1701ce283c32780e51432256c50a8a111a261dd2073ca171a8a2872072c5370b9e1ac414087c50f961f440728a0906721a942ee838281cb19d48d340e3a1ee0302070ca0d0baa038435f83951432190c07180e5101a0302072ca0d01c21afc50c864301c6195c403878b09d2284c92a8a0e81c7129c1ca86bf0baa504427684751fe641ac21740e18b32167c50c86bf142d037e0f084ae81bb42241b240d99aee458a06bcdc514f103568cc855c816b1a3418b831b05aa456a058c5410ac102be5228de913ed028e19b883880673934019409ba12e053204bc22d24ad024657e8815011f189c1d2408d9ce6084c747408b8c7e343a03cc1f900010166036895b0b56482402c40579416015c504405980b22842036c5ab230a256c50a90af08661afc2ee8a0d12c211a4247806b0bae27e4158923880d714fc3a9855a80bb40f419c8a09065a18dc16792250181016631e8a15215e1ab402c848f1319016602b8a09215e283c41b8d3300ba0c945098d7b1252055c275935d10a212ec0c2802b1a0210841cd4057942a42bc50786750eda1ffc403878d00ae01b40358a0d1422179450b85ad23f201644c6406d941e344c508406b941e285433a90af0eda201c02b875100d627e47348d33206d01ae5078a150cea42bc3b6880700ae193c35687ff0f820d14159827500b219a48fc85ab142e4b945ac405d8ce6344ca034057a54a015a02cc1b3141e129c33a88491421015e7de8a1c80ab12dc3ba4015a1ae0052029d2bd17f101462769354809b12d46d140478b420142020cb7318a6292c61d804118a20b24325918902360bb439f87d7071d0106020804d16e60b2431d8047161e30ec32680530d7e39ac6278c450b420784339848510c6314a029cc531822172c33893f916e501060298c4f008e2c3c2eb804d0082314c2e08b730c761db43ff87d320620e3c16e8c5103b62c12029cbe7009a16845b980518b920ad44e28ce50c1e1c92026c04d18aa191c62985a51ab901362e08c52808f314c5798b72808b173480e40418ce2314a01dc1e10dde184c8bd40358bbe0ad43f54025a3c23544a3184de804300946a282bd15ea008417d8ee68067280c0ee8a16804300cc2d7802115ea009415e803b05e615940f58f111ab600d414882090d8e00043b1857d0afe3e047bb8041075100ee01985af0aca2bd40f582bd07a20f5c1e282f31e223dd47bd8f77007a1d74185836b1b9e1d9488d803e80672bd401982bd007501062558d6680432bd401982bd004216bc01dc2f31efd008657a802500661974408875900422b4c1a882bd0aca0bec7bf8f7d079a0f041e983d91eea3ddc7bd8d5b0eba10fc6e780e3025e38fc7ff8e8480432bd40f582bd004100ce2d28025857a353c0f58b3700430bcc788400f980e32645998bcf055e2e62006c8c91a9d0026358800f09e24884004800d1fc62f1c194802106ca38a4616402189e2488419486b1262639fc00ac6b1057e2bbc516400f9daa0ca435884f10d061764361800f023a189c315862f03e607ac0128033218e435c917802122e62b2c25d91ef05ee0054079869280430a540104033804a1ac41948c26804b003c35886830d860474246832909e20cd40128dd31c4200cc83a801900760d94020809515dd01061948115008900ee01986b1004a38846e9832909e2003c2ec86830d86047419a90c70043008445a899b002a10e2019c6b1004a38846e9832909e2003c2ec86830d86047419a8ed503d6189c0f9862f0c5645cc3068acb01362d5c0298033218e052c00a899a806716ac2af4025865213c400785d90d62) (ReplayFast.packedGroup 6 0x380471181311bc508960f085cf070e154a110d0c70145007e00f86b5044206545c14221803e08848c285930b5a16ac63a8a5b1cd2142460f8c6f00aa30fa110d185003e164c2d685ab18ea2c7c16485fd18f506ee0f081ba83e304346eb401f83e2007c8c285ad0427086c0fecb071639048e9f78e0a803f43148c285930b5a19840f883290d6a18f40fe8d81160e31947348083183a007c61e8c6d024637520fec5d903e22c1c63b8c1d0a1214ec2ef806518d907ee835911104f507de13d8043069507c68c285ad170201742c9841315b21ad431e85b516c2142402c805516dd07563e4838f0181074697090a483970ac426941c1870e155424a41bf80f206f608692e306c106ee0ee8b1c8373000c1054127a79e03942638126836f0d5494789e6836b0a6474841ab933a2b3a078c67501e1069e57f88f0833b29bc6c389f08337172c3089082833312c4a3041979a3a00ba0cac651114d045e0c881170192057c51380031446271402e41179442287c51485c11c62045a0c9c2b512f906464648a2a831f19c46b240358b82166c01a418d8c760a3c21a8679054e076c3a58f6904e50616564838e82e31f3c0b3c7371aad058e2778d1e82bf12fc8fc415b8c4a2d220aac9bd24ed054696e8270829b0f446f341098d6e0422082c1050251052629f8d6c828f0684188413586ba36ba093c6730ff9047e0338d8880cb166c032410f8b9a18ca084c0bb1a35040e2418145127a23ec3a240ff8b4e50b207cc63b0ffe0fec818838528720b72063c53b0f390166060867100b22e642e0926a80b304240638b930bae016435a80ff01f2194495187530cd103e65ca80ff018e2e4c08480f907262d9402c86b5129e07e42cd820107ce2e2468381131c6903fe06385ad172503e6020863900b2031c5c98671021239ac5c4848301fe164c2d380f9172a1f4c29d85df0c9637443ed87f90192073c163821f13f503fe020810900b239ac5c484830d6a031c5c986390bae19c407f92a30ab62e5429a86250bbe192c2cd86691ba23b2c06440ff818e0e545c940f9818e2e4c2d3810e818f35145cc85a116fe031c5b28b7f0082120432680590d6a04247358b8900ba344c08d80f90f2e129427a8e690c9e1a9c546931d065a195406440f9a5ee0102063c0410a72344c063405980b22e5432980f90d5a040c5c980f90182047c5b285cb16aa0ad42d08ce501fd048e3c59254823f047c02c8b950b421afc5c9411f82462e4c08f8d451731047e0918b930b9201645ca86ad018214e408f91b08247016435f8b9480b3166c02c40f991922e6202cc0f917322d5415a805881f303e4a278b9281f32d5415a80f902120c8c15a85c90c6e3394020871d16ca1764060848f0b72200207cc0f916a9047e02e863d16aa04242538b7f0082031c5b285b51a66044c65a939a8223431c095410982222e640918b550212164c093865111aa01745bf811b0d6a2b7415880c116b6047c3538d2717be0d5c06482231cf9047e0888b990212048c5aa81270ca2164c35a866916fe0104240863900ba046c32684a715ba03042e3867109ea3992084c11f15ba0ac406085c70ce20422093cb950b36047c0608add071e1f243f78ed28247047c56e80c102462e5429d859b0dc623e2091c11117321ab40608add023e27545c981111732169c32883451915047e060811117322b742ee85df172a194c35684330d4a2e4c19685730b42032455183390f9e06645aa411985e601e2088cadd0b4a03042e38671022104561c8892482231bfc3228b7e821f0e3c5ca41098bee1fb460180408207169c64540ffa5de010207cc74f0191021e2e48c28810b0f9c2e2814525861d1484881910e661cb439a87df0f421d0c3838fc5099a46b40b68615090e12241128227010e02142db844f20dd03c62e6881c81b318fc94e40c996860b24078409181922f2407c8091179d03265a188c9179e032406c40f984c62d0a07bc6bd0c1e2712079d3990c264e6a06ccbcb01e62892048c0d9012103ce0fc864b05922ef408d82ed1e761cea078cbbd00824e6451240d981922f245d380f10bba40f419680d881e303245e48ba7179a06fc66340d993162d0a064c5a7289102465e58b071685023e3978d5680c70bcc00040039a161414357800309fe35a42f48585250222140d0896b2541000e0018505254202446c9400380c626fc0014063a542018c1e980032542024404780b9819a17aa047c00325424a040a5808f05ea4a8403183d50d2d000e28291cd011e0bd435786a90192189c4f181a109ce137456a92a100c64a044648ba312d60f4c150800281231414273845108ae21c2047c09101e2141405c86af09ce4a8404780f31c0e1aa419e8c2d086e0362079c08f2542024405c850509ce03cc05d843701b22212079c08f2542024428280b92502139c5d0862713c603cc066847501b103ce2828091250220d42f5408fa542141435780f7194a4b54354829901e6023a07bd2a101e2024423d8c2c812303c428280b90d5e139c06880bf019e4a8422884711abe115c048885e81e3141405c86af09ce03dc07880f909ba03fc22892a081ff03c4940810301fd03c69408505132203dc0a880f1067625aa081c4e7054a213a07fc4e70a0a1abc05c80f701f2137419383f7005a057405d8507106a2b3207cc627091a))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc1bd806d005200b43b982c7263a206419c850b01a60d948ad80eb0996067435c89f2804b43148fc86b5003e193c57f801509de044c4ad8e8b0d1a145c1ab812326be493427a850b16560092024c95b0a4a25742d6802f073a06ec1ed40158d6a14cc489847b02be00540f5923d064e4d8c1338aef06c9005602780490d6a007c862809f12b646143308e8b0a2e0d6c1ab81230029013e35a853300670f5c8c240259c3a00cc05c8024802b1ad4299847b0a5a431428581350029012635a8533077a4612004c5db001100969188974801300240128113065206da012c00920d6007c0128d510092017402c84b10d6a013c02880bb03463fdc6fe8019032a080482d8a9080a30094004804f20d6007c6a8804900ba016425880510c7a4614327814d041e116c6fe851109aa046c0608491047629ec741404f801241ac012832909e2061c107814d230900260128d5100920174445887d003e4314024805d00b212c401280510d6a18f400490110c9e013c0f58105023a382c00a8d3b032a3a2a082c1eb1aa20582004c009009f0fc408940098d6a18f4089811d0092431402c801f004a35443278e0b00a207ac02e84b10d6a18f46c080091a92013c679841d0736074c0884025803e4314028810509d200940cb818107e207ac8c2864f00124d7c9a483b706ae161c28b4181832e04142748025009206020cbc105009201640cb811309d2007c012804900ba12c46f74197a0d60ca40e44105820a0ca40cb906b03934aec0dbc4f10265065e028801f0092017402c84b1020a0fc40f584f10652026c35a8111032a07c2082c11302090586258851514fe06bc5ec4105803e012402e805909621ad4082906b1cae13dc327931d151605846fe41058092065a028c049105613c40288105032f2d340c0c11311160172082c051218a20ac2ec832720d607dc13d835726bd0146862882b09e2044c0288e6b0bb20c9c024805d1aa24044445906b222207ec113827880a317641938050819f044c70e40b983c200cc9188d66813f354429640498bb61ad402480b9013e07aa05cc6b5032a01240fe8197019e43149718357003e02e4863812b020a3c8c78382e31ce1033e35a8197032a01240fe8181003e02e40678105840a041416e84a90e6629344fe93cd149d065e2ea821c819f007c7118e45042a081c72c8e330b5a08d408f40b994fe00cc09b92848093176441581b703ee39ac862863d019e19842d685ab122a00bc91e81ef23ce012423b819707b611bc5d08aef0a2202e481e4197877a33a2067c1810bb220ac0db81f71cd60c9c0fe90c50d6a19a40cb86290c4a19445a492dd13c248f4970838508560e5c211812900620d2c1f081c906ae033c119824d1116045c2c5819c83ef0c9c83590ff23f207da0dbc5d9064e43140db906b04f209ec113c357230a40f40a685ab25ad06de19385d91ae239ac0c086b50c7a06dc6a8864f20220894113801f0d6a0d9428b806d15dd089e8c285ab0d6a43143278357056e328a112cded1b0908762d691b684272c049718272836f193c86286b50cd24d7c8e683570b0e06da102c4ad096201020fec1811f120fc4278801f0652026c31e86b5023a06040f5863d023e388c70e8de3093638940dd864f0ee506ee22f91310b56204a0c0c11307e24d7431e86b502b60ccc278811d18120d3419a81bb03023aec027841d00560e6a0ddc85d27f10606004811282b71ad43cc4133822604c68358b56823f07740f0928515d6240c58841118236047c68a410594d2086c50040dd826e012e5d28040808702240b7401f803e1ad40ca401f81ba007c02191f9009607e408292e102524b744058cfb1c6637940998244820b076c03392d303f204c45c088bd18ed03768fc80431706307c63a82c9044a30fa025c01f022647e41228b5b00962e0c63a81e1044d012e025804323f209145ad888b00ce04445b08b81020a07e40a88b6f13a2037470141318b2e0872088c04b23f209145ad8227037605440fc8e031c6603760988de480871ad4021809f8b5a056c3344043803e027c40581eb25c20c9c2ec8129048a222c02192eb1bc1027e00f8113013e0374033810503761064109822714b504165c18ad90cda2e0204fc0dd0832012c04f801f064e1764735824504f6450c2ed810502222e0c17280588223089c0f09071187a0e7c632410595122aec556907d15790376862804b013e007c08883270bb239ac13d835701ba478484b810509960c645448abf157a2ae454d89428223012c04f81810222090a0c0c04b013e037484b81b681bb012c121809f840a080496e820325c6054400c802b017a09140948ff709462c7c0fe8ad88097007c35a906b01ba012c102820125ba080c9718019017a02840c0809e81bb16b43348e9f0c4a2d2425c85d71e160b04676937c809741ac00f804b10164b840948248809741ac00f804b01ba090e00f81131116017452d8a5903f2078470b40dda0d61ad431e81290256005c01680bb019e027c1b383270bb220ac06e8269084e0f6a025c01f0d6a012c0948247002e0c9c053404ba0d6007c121804b26060df41224243a0d6007c121824991160912123c12901ba005c981424580ba296c5838a5884873fe41d7423980ba078451f4235840a468408689ea845b0cf44b5412586420c74092831a844f) (ReplayFast.packedGroup 6 0x1ab4327807700e201d40f98dca805701dc0388075007e015c05c8061019e372c57b935f1bb63e2c015823c819f506c0308057007e18f4067882f0c9e39a49af81471d35033e03080b900ae32c48e640618172015c01f807300e201d403081a303522bdc6d98cb12079018602b80b9007e3004327863d15ee1d048f4918d005618c4288807100ee01d46e580d108c6117c2a28061060d02e63be8057283a00fc038805700ee01d46e58af706262c0a030cdd903fe371a02bc32b0c7a1ab405c403f865618f435680b900ae027401f807300ea033c0308959123e0c7c476406180e601dc3398061230d033e039807512aa245c18f88e080c318dc3d4806127e62372030c7ab0e961ea431b88b127e6244201fc05700e601dc01f8923136623dc45887490f52461c4bd403f80ae00fc04e83930d5a193c039807700ea507414e8ec080af1ab401f809d0c7a01bc039807700ea0184a0e8ec11992332c12f805702920c1c11789631392033c8c8405780de18f401f86ad00c20274039807700ea4b4c02b89b30c022762030c09301320cac275846b03160184130850d06360cfc0694057813a18dc039807700ea4b4ca0e8ccb102e4b9c3d08981230e26da01fc6ad02f20cac31e80338a9e1a3a00bc0170656041a00bc0130a9e176c25f84ef0d66358c192811f0a5a005c0b981a323be00cc02b401789de1acc25f852d064a256c090817b007e46e400b812d00af222c088805682430c1c039807100ea36cc57b8fd525ae36c46dd85710ad236d41de8db8823f13bc590410f80e201d4087411180e201d44208831107622c43a380e58e52043a009c013020a0392083c54f1ac5041625f800881cb039445189e913121704338807300e24712072c90b002601cc03b80031376039449788b10e921ea4080d1871311039600984ef06521adc03780711ae6153c46693130106188c2a340138026040407288730202004c07289bb131212dc4cf40e5820a041c425810700ee03944b641078012129c4cf4105931e21544768ba512e5040600989cf135e26542428009094e01cc03b84cf00b21eac3a588b10192193c98e84f50e32216a067c77b2465004e0398071019e04044858013125e22c43a48707020a05b445141059216004c49788b10e8e1f7c08289db235e27a2082c3290d6218fc05c40138d620c8419c82a31352041445181570a7a277c43b831b0d4a22fc009410580e601c44c4903f02d904060808107115239ac46e811111a6041402e411180e601dc0388075059e0c243a387791295041e31e86b104a2360443d807300e201d402e81af02d61c043838743020a234c184860501e10416327931d09ea238491888e68203153c31e86b11b02036c444882d020221fc93b904511610406327931d09ea48d444740db80e601c42dd40cf80e601c44e78059019e16ec44b40cf8c7a1ac419480b98a9e35ea04fc1eb1c4d021e23a8cae80db13a442740518c764d92027c05d2122045a018cd031c1d00be7258b4a805b00c44f28a3c80532a946c740259b3649d408590a0803f32e434740098d6a065400a8009003e1ad431e802920d610640178205230a193c7458593078a013c199811315ce42148a18cc50266040405e805b01da47e40e684eb1b1600b48088e951a1a00946e084f7023e2b6a027c01f005200540178205083237ba017c02f230901262cd85a114dd00be857805d003e00a420c906b002a00242c983d107ae0f142d6802d059200bc02484a9149a2c1c52740498c9a0a342c98ce71d4e377452b8fb3024201c424f84a10a3a17fc3dc87bd0556036c3fc86c10bea15b4114402f9aaa2c1c2348a3e805346142d690c5230a19842c980150012007c31e8029005a00bc02e820500a201245cd804f16cd014602e8b77009e2d7a024c02f00ba007c0048015230a164c016804900aa2da2024c01f005e017408d80490f12495a024c1f90e721f441738a2f070500be0178b07005e007c0048015230a164c0168029009228fc52681f908d212a47458f5c809300bc862801f001200548c28593005a00a4330863d040a0124609804f823607e42348ea7020e3d72024c01f002a495c3c587b90f1e1b048628009230a164c016930b040a198402486bb175d012600f8015218a00248c28593005a48d427a8661263900be862801f001200548c28593005a19840178c5714de48d498584f5263a2f42017c009005e293c36e8a40805f007c0048015230a164c01685c903c210d40148205118a30545da811b08d208d47538d7d1e524784095812504b2431a016c0590082021c240802d191e30ac0f081c0805b021c324802d14ce495c164811b03f2369a016c17123a100a6004801507da04ac01481db25c24294016921b11160174146843501da045a016c45708aa4732014c01f218a002400a83ed025633bc1019185077a145c1ab924d243500966868e7109423c9200ac009003e1ad44ad80150d1213bc2738113004a41ac20c8029043a461474583c507ae0f44067802d005e3a1c11c8843283645da017ca6f18ae2e945cd402d8226078402e8e8716d22ddc25683871ca100a601280150d1207dc0af81ea804b00544ad80090d6a193c8fc8025009200bc91e839d26be376c419822d07b5009635a864f15fe256c74591f9002a13bc08984e70d1a18f4445805d004a)) (q (ReplayFast.packedGroup 6 0x193408d8138815b00242d586671d16489c5e280008157292455780dd1871029e745807881432144089409d9192002a00cc32700e10046329864f1746166c312861d0c52189c1798079021a2c040a892dd002226fc1008acf017a0064050809d1f2a0cbc7d5409d9a8e16ba02bc64f0ca6015a03bc21b164501c632782f700e101ce2ef80c104362ce2038c6b10ca6193c0de807900df23245d1403d81ee311a015c6751389002e02e8a790ce218ec0058a730b86059c33c400b80160ffc0158a5314f219c402e886f0a92170400983fb27ae40141b6803d03860b34a04400b80ba002c5298a6d14f219c431d8a450b8a1ffc3c6806e809f10d475092430fda08542fd402b8056087c53c867100ba18ec2e093008057017401580e1001629b40278a3500e200ac0ed8a790b820c9c52986710bae09e40408073021629144a58779238d01ce5298a790ce201744fb9005238a42c4163813f20260642015ca790ce201742e093d6801701cc04e80a90006035c0158a07015e044c593800b017a02fc05380eb07f200647218e1f046e090471d402b8026000c532809d148a02a44fb8a7900ba21bc0158a73010a064497d80768057294c04e8a4514f200ac02e40a9813a29140278a350d6e13bc05480ab1a0e181c503805d009e28d41948a790b8a19c45298851006604fc0ab874b1896045a055c0a9013a29140398a79009e28d453280d714a602ac0568df5174502b6241886703da1f7427a878d107a129c92a40ab94ca294c241809d009e28d42778a450d6e29e443a83851a5213d469181ed0f4a2e8c3c692b7094e03ba054ca73009e28d4277809d148a29e45298387015202047ac813f000629948e09039281d02a6054809d26ba3fa45398a4514a60e1c039805d0156181c8b081e11b7d02ae5228a790b8a299406b8411238102a653c8a73009e28d42778329013a29148b78183010204fc529800314ca035c2e2838710d6503a04ec09d009e28d405483290d6e187a04ec05d009e28d403980a9013a281c53c8a731cf6008c16e81171a0a1ccc39682cb0e521d0c1278cb30605027619484ed0d6e2e5c2ec8fc9013a23bc7c482b71a5a0e944ee40a989da01cc0278a350d6e017405581910642342453980ad0ff6044c05440ad94f202ac0c8804f146a0c846848a730b8601743388e7b27ad02ae0558a0714f2171c858805c815713b42ec8113009e28d4039805d0116336453980a983c232da039ca7900e629cc2e181db0ce202269eb805c80e7076c02e9321009e28d403983270bae01dc08b8d090026017431f804f146a1adc4368a6514f221bc5228085010627da03bc04f146a0c9c31f86b70bae21b453287a51a12035c5298483280901ce3d2863f03b629e40278a35140e01cc0c883211a12291403b8d11011202048ff813f02ae29949238a5c8113013c51a872714f2170403a825680ef29145038727009e28d44fb84d300eb0a9c0764073940e1c9c53c81db1ae901be8e78a5c80af086c5d1404f809e015c539404f94f217040378a650ce6017431d87ff2062013c0378a650ce601740388073021627dc53c85c127ae076c31d86790bae18fc191824b113629b2039c0710bae29e40378a650ce6017431d8a4501ae140c4e390310fb2219c5d192f912ed01c65038a790b8201bc532867300ba4f5c0ee805c80df06e4529805d14f219c42e08061a00a1864768405794f2017431d86710b8619e439b927700b900fe17c811300523822019c6390cf100ae0f087f080372db454a808915c9005e345842d23fe337c0c44013919201cc03b80170e061c0481887a10066004c93b88ec802f004c00b807300e2006c0b688928037153c00d801700e601dc03a88fd10f6222431d91870f4a40c416e8d5703b62264582802b113d00ce8c384cf090a25b2015c22f060d004e019801b002e004c001887b11b201648cb81b10e0e23843ab8ca1005500ce06d8013002e220c001889700361ab432788891d1220b2015d1970e121f0c9af84f511ce12a493c401b93d2006c0098951002e228c33885c10056207438391970006273a015c63b1215006e4dd8017114601cc038816d00e601dc38087a10201005e00b807700e600ac39187a1003604044dd401b8006006a015c01700562334009810f12a100ae00d8003002e26ec01587a70fbe27a400b81651386006c8d789db0c7e255a015c01700e601dc080401b802e242c00b89cf0036233400b863b00ee01d44f4867125ce276c08589670b8a46fa00dc017002625440388075136a039439940178026005c00d40279f1e3bbc1a38f78803700ac0eb802b0c7a059405480ad015601cc03a864f0d5a00cca0d803f00ae07cc4178ec51bf23ab401383fd1d86130c28c84fd008201644ca87b5174a006a02bc03f0066506c015864f0c7a01cc03a805700c240f475e8df90bba01cc03a8cc3105e01bc05c850f2846025475680d3199a08ac14c830715aa3abc75c8ebf068e15bc751894c81732fcc16b900080c301cc03a803f005600cc02b882f004e3b0c3508ec70352506c037851109d601841c0809501a60a5c2f88eb880c301d40398ec70a023abc306830715aa15c475f40578d5a193c0f9403f8066083c9af8ddb03420d0a019c02b0d5a193c039807700ea00cc0f98ec0806700ac01f86ad0c7a05dc0bc8032807f) (q (ReplayFast.packedGroup 6 0x31e42e88b22809b193c46480c100222e7c3298ba30032000c5c8802f0b2a177c02b80c508262b92017c8c900220064001864f271243bc3298ba30d5e449c320861d1b3600bc5cf8b9101822d745ce80531b3a2b9402b84ed0bb21c140264057a5360e845b6402f9192366c5d1806d00064e243f940118032000c32793890ca62e8c0178057002201dc57280c5006a2d7203bc0190c9e000c8778653174614ec893864102410046357864f1672058c062801080af0064001864f271249d402b93f90181015e3278019000643bc3298ba3224e190402b8b911b9a2db202bc53b00064e24090402f8032000c32793890ca62e8c893805717222e74060802f00ee2db2017c53b0006348401a8b5d1daa0c8454a802f1a4a2d2a03bc0c70fb2271a039c64f0ca601cc4648ba316f6086c58b40739192006403980030ca6193c5d18c4d00ee021460c8dcd18c101de00c86af00e6058c00840738032000c327865311922e8c8778b7b020e316a00cc8c9003101b629b853b193901366cf8b4a8033193c3298ba3009a166c00c8ae512760ac403687ef00e617da036c1d517450066026864f0ca62e8c060803500322d72026c64f0ca62e8c026810100da01dc639821b1666042461781190192043c64c853d0bbe14ec3ea8c848213193c30e810b0212044208cc64f18e6194c5d1821b1666175c2408625185e172c33a8435266a48aa03bc06d0c9e194c5d1804d0232047c092807719c22122092c10f0202047c08c806d0c9e194c5d1804d224e1904092812d0bbe14ec0328c231762166c2408dd0825b059411f864f0ca62e8c313812d1a0e1a4463583e50b3630dc2e5846918fe235c4d29233135a103407984f90ef60ad41c49133124d04b63278c370c9e31fc7338014824b047c08c864f0ca62e8c02691270c8218a429e927521de049463f8c37191a166c23484f7283e17fc09f82b52036302a092c53b02430b243fc87d3071d047e036864f0ce24c1463f411980da040432786531746046498280768233042c087406d8c9e194c5d191270c821874020859b059207e410d8b1718c219c42ef853b006a01943fb80cf183201b4877411182aa3212087c0190021042603680108203193c0808c5b0c9e31e49828c92820f250c33b803a8203193c3298b0717450136329864f007223245d1804d160e36a2026c64f007223243298ba3009a01dc10d8b3309522c5a026c0190c9e23243298ba3009a04040f282010231040602685d70c9e23243298ba305e6004403c832b0425013632788c90ca62e8c893804d214219c40c24047859e011a07cc5cb05bd03be0898cfe81cb1a9c23186a480b71ac419e90c700b503862c28dd30672349c6a981091be5036e59582b90a162e8206bc50f02b24dda05fc6491399024602c908f0121009e1f38026808f495c24080bf0f1100ce0378c3f01b6307c2e580330ce231ea019c04703b62e0c8da8032808f036c60f8c3f1706035c0238c750bae03842b1838518f617141fd40e1808e16b463a40db970630fc06d80e10c161ab45d140e1987e038463784b714b5038606d86b30965036e0238c7501ae30fc06d8bf50c7e038463784ed0ff62efc848872f0ea235ba070c04718ea036c9bf8ba30b5a2d243128c8a808f036c5fa8b831a8a011c5d140db80de002425f8c6f0012129c5c18c3f05924ebc0048c3f1706296c253863d0d6203842df92e902aa1ee46338d81157e17240b7852318ea102406d8c1e81c32e0c93f8c7a81b718fc03680d7963e31ec2e38b830ce24072068c63b045d033e06788c9289e2fba067cbe9019e35145f740cf819e2fac2d59448819f2fa45838b4e817f193408d87390f2a4104a2684a481730b2493b87150e5a13d439c880925a902b627b8198815707e45c1408589da022a009c0130109013e2e5863b08d2013a04bc1dd039501ae0a58b8e807b00248b64015919200f400a806a80eb1fb403a85fa80d732342e093fc80ab25dc0ed93d6807b00545c88349007a2d8c2e59414807b2e446a28b8b0d7e2e346db80c0802b18f432786ad002a2dc431c803d16a6002425384bf00ba2df402c84810156235402a8b8b012e2d8c2e58469033213d49af931d168202b41a989870b360894545806b171902b6253854b1ba9025e5be86ad0c9e2bfc02e83f10d7e044c5c68e8b1d0d015601e8b53001212fc02c84a700ba2df408d8b71090217242d0805516c6025c4d88ed0815716ac33380a71719025e00486ad0c9e2bfc25f863d05fa047405681131be100f6356864f068a322c2d58b8d006a030200ac6ad0c9e00541a28047007a2294623403d808e00f41a286ad0c9e3a2404b82551901025e356864f068a229201ec3450d5a193c02388a514c1005600a803d0012129c5248a550902298c33885c11da101ae327863d24ce01ac1da86890bae37d448a81e8807b28c400ac03d12b612fc00a815f17fe2c1c5fe403d8c9e00f45fd80410012129c631930b0192193408d931d09ea025a01ec03d18722fc425b82c912de31942d680ab0a7e1afc6108c6901f102ae0048e8b18ce166c10d81f9163238d406c8ecb022613c45dd89cb183500f6356864f01722f940558aff007a00241f8811b0b5a303c2e580bf1d1631242cd88ac817f16b49a7806b0bae407458640b9896202be92b87890f261ce437a87370592) (ReplayFast.packedGroup 6 0x91e00181c312c2091c0cd92370ea2016449f81c8848f000c0e18675033625840b58171028a072412386788467130c279421d89860fe20d5c4c30e81005626f801482af138400a414d89c600520a3c4e5002905062868014826b136400a412382ae005207cc48d00290396275801481c70c8c0d5405b8116016a06bc5c91f7502d6070814c80eb050409140718dfa151a01ac675223d000e1918003028e0704247896103f600e4424400380e207ec0018059006a05dc0f481c104661032038c1e900060164234803511e6123c005820f07ca0f9c00a803900e20724495819b0a52270423f84f503f6066404e4053836203e2001c03502ee07a40058003002a01d403780530bbe35640e0407583d2002c001801507ce00d40bb84d1001600d40f48003002a23cc9a581fb09ea43c201ac1e9001600d403780750bba035c02c8003016a4d2c00a87a103f613d487b40d7806a01bc03a85dd03d2144c2eb824f0ca6001c0e4853f0bae083c3a887ed0492064c2c985431a562f8c2c49063073101d60f480750fb202d62479127138d01d601a806f0bae07a4247800b0646258403a8059000604d40708585002a0fe40e4821d224e0f9c7e982f3209a087c7bc832d215202d203ac03500de194c0f48961041e11a412886b106724c7407680e509ea2cac03a80d70f46038a128c1e908d2144c01a806f0bae258410e85fb0fda093e3c581588493072449f819a82b307ec0e08039049100d60f4800b0bbe14ec2eb8323006a373403281c9002a056402c424d9f7207ea125c5232096125a124c88123b1091e3a58920848b11a40f442438072268a038c3210d62035c19c807106c901a65e98a7100d2324200fc64f003e214a11fc48103f5051e2ec8146847b3fac0ea40a9919202a20bbc8c902ed041e464810681132324044403f919200fa00dc8c90035038e46480e280532324014400f9192003a11dc8c90c4108de4648fbe846b232471e423391924a6a117c8c9192d08b64648dde845723246d54229919235aa113c8c9186508964648fce843b2324589421b91924282109c8c912d1083e464890c840f232446542059192310a0ffc8c9178507f64648c7283f723245c341f791922ea20f8c8c9180d07be4648c1883db232458441e991922db20f2c8c9184507564648be083a7232461741cd91922aaa0e5c8c9150507264648b5c838723245a541c191922dea0dfc8c9162d06f64648b328377232457c41b991922ec20dbc8c915d906a64648bb8834f2324498419f91922c8a0cec8c915c9066e4648a94832f2324560419591922ada0c8c8c91309063e464927480472324011840f02ed062e17b922683133814849400b919203041648c7f18c24e640054025919200920a1c8c925aa050c63f41878d62328a0c2cb35002906065808201021a466a0afc32508b2407a092c15f002903ee26e8014815333846b58ae51f7e2a545b682b11181022e277808b015241ac6968ae722dd02a60548105100902a6277812504d6099c08280fb1cea06148b78d2d1d76232405480370302215a0c2c10505ed060e2d285a102ed0606464817703c24a6a0bdd257095a4e5a0bbcc9d0ce2366c9fc8b9e82e718ec40b40718d622cac03880e482e317642768124807b12fc01e416f8c762ca20b6c04d0d72293a0b3cb5117ee19c40b393f882d7000c00a41678b822fda00fc01f1bf1058600f826c82bf007c6c04159803e1bc20a8c01f06e9020e00f8082829b007c298414b803e0d620a3c01f113504e600f884e823b007c08e4135803e4412099c01f0b6904c600f88de825b007c8294125803e3362090c01f1b91047e00f90148233007c8074111803e1a3a087c01f0c610426326874c820f016454a8b4b05d22e1a080c4e9002903ee00f86b70b69039e2538060818b007c07340a19d920022044c2bd1a9e0bcc6e7408591922cda00fc6850d0e007c098863d05ee18f404e80850111007e08986850d0e19ec31e868305ee007a042c6850d0e19ec3418085033e007c07d80a0811333440448ca6810b021465f40898d0a1a1c33d8683025e007c8348cbe810b329c0978cd080ef15940df407383f201e43338e3480db168448c40578652187a026c04d1192316c02b80cf12b601cc62b4057809a23240828c5a809b013462b81f91192316c74580770d5a00442cd8a4d05e2002433381a71879013602088c918b61ab431e8b75193600442d581951956129c61e804d1562015c0228b110b6a304c2e5806d1766013c75080850bde3752036c8c918b61ab42d58cab032a004498e84f500d902162e5923310021efc3608a9e80ef232462d88590b56232462d80a718ad01ce01a8c5880db232462d8b750082326c2538a4d00da2ecc33a89a5182601cc5888e691562241c82c4073993e2dd2036cc3d149a232462d86ad0c7a2dd40208c9b009a2ac408e8d4d1826066c0cc40578ce2015c0178c5880af338c00486711d9603040eb8ab5188218ec06e8a510ce217040c78089008a1f4c0ed89fd071e0524527404d81ba2932017c5a10b92030431b802f0e661cdc3e586790c1e4ef2017cd570181006602c912b01910046329864f1192004446180730032000c026802f0c9e23243298ba3002201b4877864100ee31fc63c8057087603146114077800623249c4800b24ae35043c4405798fe)))) (q (q (ReplayFast.packedGroup 6 0x1cb400987df0f42072c2db832909de185426484cf09ea04fc031400d83620162003c05303d1000e0018055001a001c0f4804503d90036338800a800f062c006818f0036009c0388325001605ac010912700e205ac0fd84850392002c3388fdd09ea001a010c6710c76174c0ee881d20620b647e687a90c320b1c618401b801a0af41798cdb031e0084042808927f2006a042d081014a17e49c880bd1bea080c7aa400d854e03b400640558006063c114805480c33d6469681aa80ab06dc80e81c28007063c0058671000606e40e1863b00c207dc02a80c9246620043c886c1138a064c0bb859b0bae01bc0d4892503fe08b466e4055838618ec338816b07ce271c3ec886700de070c4e281770bae0152030c003034e1ac41938061010a194c2c280db184d01860c7800b0006070c33881a9045a018205bc62b01f2254a058c5df00dd000e00180ad801619c40c793f881471abc00886a3044a50aa04fc1010271024e1948d3081231704005407d82d6177404f806f26962e1427a832d00160f9c1658ecd05b6088c3968d97033d00e6329806e805b07048938961103a1efc1ff80110486026401c93c302ee00b40ce83dd0df21e7a016c3ff0132258489387ff0f1a175c0ac811125e9001e4b083ff041e449c33c875900220244003802d03ae01f496a8fd1067e25aa048cd6f0385014e0e4819b020e13d4029401989de039433991270cf21d6440086c10cfe00440498019019e0624020401981ca19cc0489127102e1e8400c8186812713bc0728673224e205c3d080190122061c0494099848a0162049c469008102460728673224e19e439b8689005a13c4346867f03d206e40ea843503b60044048818d065a1a942ee883f02de05dc2cd897700dd024627881e90d1200b40dc823b0869006627780e509e200640e984f703c900662e5867f09ea0044353832d224e13bc07286730d1200b43468019012213dc0f880c9031a0162048c0e50ce61a24016868d03f607fc0c68166803319cc33c8737102e1d0c04984f703e2006404881bd04823faa049c1fb02ce067c159828e810707b40f48e97037101f605d814f12bd018e25d84ef1eb246e44c84027800e009c0f6832500e201f46908020804f018c03783ff000e01f40dd807109de0ad42e582bd033a00841798cdb010604fc0918173051e1e8419685850ca6050c10e802681070c940af809305a6020c74990770635024e18e8b01010716a481a40638aca01f40fc818100c501f60ec807080f712140564071800e075a016c007064a020c0eb4015903a1ea412640078016000c003866502ed001e2eb8015023203940088007263900561798071064a175c001800b002a3a74139821f1bee0344037401580e20c942eb801500fa09ea00ac5d7002a001c038807b064a00b404c809301a6053c1a089d3072202c203fc1831f4501f619285d700e20054003807b12e208c4085821d005a020c001800b004a0a9c90d807d01460cb418c807f02a618946b040a38c7619c411e828f07ce0b840f8407f8bae1aac4bb81a480fb08c40388325002a001c016862d05aa358203dc325010602f4475833f04e6038c14c86290d5501c6001800b004a076c963402d8bae01ec05b80c300fa4ddc1614007864a175c003838509ea020c001863b0016042c012802d03de08ac3e6402d8ce20f9c8f8869f0081001e00580070bae000c012892500e201ba003c3250bae020c00580070bbe249403740158006002c0858025064a048c0728557002a1a6434a869106360c6410f862f058e18b40a683e526da2a042c881c500de076c16c853b0b7900560728123064a055c0c2801500fe18ac1bf802c80e3177c33887e1018d001e0858003004a19c4003806f0b3605bc0ea86b1067203b412480110532328a003c0070a7e042c10980030c76175c2c9854301aa045467589e502a6068a003c6530a7e042c1098003004a0c94338816f03aa1ac400380710bce0b54169915d014635820d1c025064a19c418c81a30ca6043a0d1c32d0216189c03881d5056a08f2016c5d7005a079c5bc856082af048c072815681470cdc0d180a31b060c6a0b8c2091c35038600881b102d6022c35b81cd03de038408181b8810b01bc0d888bd001500ee01d8171010900ee0bb8227010a01bc01d81b0813f177c005408582ee01bc04285af03d6027c51d819d0562393c8a18246813f16bc4618085013d092600886a4848f041446190c7013a021471390691a7d06c604591270069061e691800a81c3004407080ed06720adc0c341118b3601ba002c369022203ac135800483073e9c2628ece820f00d40ce810703060f74083832d00224b520c1c67302d5041e2478035033a066c02c81b112c242aa01ac19b12c2000c0e1803503d2041c0e492370ea2060c33a89c70e8605ac0a28920830724fc02c4107806a07a400181c30cea25840839195100248dc3c687c90d821ee40f4816b00b2004412193490bba0a6c0608247030605ac2eb8158848f0e3c037424382d6016427a8242820f00d40f480030386066c0a281070382004406083270d62000c0e1820f07ce503c3d387ab0fbe1d2c433806f0b0a036c1b2832d0609041e00181c30cea258440b87a1020d00d600181c30cea066c4b088170f42091c3588139020207040088145240e13d4353832d0069) (ReplayFast.packedGroup 6 0x2d841c38b81091e030408285cb0c72249407f85d703b62b6415883f31512075c8c08b3e802b000c082805900322d8423485cb16de017400484a7006a00541ea83bb078e0fb401d812b170216848d48d791d4a1ee40978168802b000c004805d020a016400c8b6108d200d401488bb0ca200e41e783b50b1a00ec38b8151170204a468185a1002900ee0018009020a016400c8b6108d200d4014858d0ca22dbc25385cb0a7e043c24794208073000c004805d020a016400c8b6108d200d40148b6f094e092c5448fb10b422e0449280ff0bae3a3406081d715b23dc41118b3e806b000c25383cd07a6295a014c0030066166c082805900322d84234800901563a2c7af83c71ead009e01e80028033000c00c80c1004a0fc40148adf0a72009c56b84810d6a041408e8ad11812326c338864d059e3f62014c003020a0164013801907e200946048c9b00ba1ad408e80c10ce200a45ba8b450902088c0788679102e1e6c3a587d9039e2e6c2d8805e8053000c082802700ba1ad400c811d07e2009406084f1065214ac2b98b470b5607ac0ef85a10136046c73940278006006435a8105023a0fc401280c117022cfc2b98ad8804b056c00140198006002400c8113004e00942d6857725ba03040148033005b166c039402980060174082805900522a1c5bb81af0b3607e47724029800619c400484a70b822122012c00300ba04140128058804f000c02e810500b2006435f802597022dd40128a8e8033000c02e8113020a016400c8027035e3822013c0031176029c5484025835e05ea00cc0030012199c0828059022601742a485a100322a2408d80251aa237c2012c00300ba2a2408d80090cce044c0828059004a009c75588470a320f54754402796b6000a012c0030012199c3318025025204aca31841925c2033408f80ca804b000c02e8a89023618240044023800622ec0538b768043000c45b8ccf0cce35fc0978ea8803b000c00483d91bd5006e00180090cce33dc48e8211212a380a00cc0030226002433385a101ee01740d78e12802b000c00486671c25004e001814b025a4e3c9b18113002600540648117035e247200ac0750226007400a80191526086410a8cf880334b740f58f61038e21344924015803a2c047238cfd1c8238dc10b82ff1c3237ec7b090bd02b9004e0018009094e004c02e8a87150a011c544401382260b2493b872d0e72004c55689ef021207d400e4013800649dc39a87910226002433184a7092611fc00e811f1ba604c2007c0030c9a046c16486b51e761cec8ea82ea801b2b14000400b83ba0c3404b40038122002c3388003038207ec9cd809c800f0b2c24085a32121000e009800d0006003c0b586af000e00440ff80190409000e009800d02d619cc3578007013a000c00a80c5032e059c0cf821b03590056009800d02d6001c04e8011002a07fc0b586af0033040c0cb40158352033c42281948027003400380030d5e04cc0118012801b001c00680710027009485881fe801b001c0fe809d001a12dc009818b022600a42608e108027003404e84b7000e07fc0068003126e42c410d809f007d00361028007813a18ec001800d000e009c020801300e2042c76a81a9037e033c33a85cd28b9004e00680270082027409b8194800f02740bb80070b9203ca003c00d0982001c0098113046a3842009c5c900e242c40d4400f800613b43578121016a175401d400d800e02740b58225002202e2003c4a70416000c3578086800702b40019127000e0bf401a80a8800f063c89380030cea1db43dc87ff0e7a200436080070652003c04e80ad001a07a2007c003031e42c40fd400d801a12c400386b10a26000c0c78099134613d41679041065a231a003c18f000642c40018675001a144c0f481c90382001c11f802c800f001c0018675001a449c0c78014800f07a41f2800707ce002a003c18f000619d40068513224e001c00c81c903d220743df8243005a11fc07d400d8016003c00d800d00420384008808b02d6000c01c81950322004a01cc16b00061ac4081808b032e009e5d2809c8043006c00780030016008403781fd0a76010400680bf0e5a4242010c00f0042006c2eb800d008207f42408925070a2c92010c003001e006c006800b00da05da00dc00f0036002c010817711e6000c013816b07ce19d44e386e10f4217740514027800601b40f440218006063c01090b103d1008635781630006002c0c7802100de449c01a85d71a6e25da010c16b07ce000c33a818f0bbe219c3ef89471002066c30187208037000c007818f00b210d40ed801b0b2600840bb85d71a5608ba010c0590056000a00dc059031e000c21a867503e2003c00589c503b619d40bb85d702de25dc058400f80060bf400d800f0006063c85881c902d6002c0f483e700060bf411b819d0d5e19d489391d707ba0cb4010401b8016000c00d80591d2e06f2010c5dd0bbe00e4352401b8006002c0c7816b0036088c01081e9004e066c0a28d90804f002c001822302d60bf40c784ef00b60ac401387e30e56094c0408060804f05ac005802103d20f9c00182230d620bf42218fd300de17743298585170a07cc10e8f6b06ae3d9a010c003044605ac17e90911d9a1ccc19687df088601bc5c285dd1fa6020a00dc16b0006063c0ce81ed040e01f484883e70e66)) (q (ReplayFast.packedGroup 6 0x9c00581d70bae001c33180e88017000c00980210d6a0ca430f800b001a009c020801519c6003c5d58bb7008a11a45748d1f0bae0394003807b1b9a00ca007c003002a003400980210d6a0ca430f890f086a076c4a387d719c601140078c1715f60e3c0a48c14801f000c0068ce3004e003c0204013800600541648017000a002c010800d004e010400486670c76006455385d5002604045a48aad0a6a049a00cc003002e0014089800b0042003401380410012199c00a84a7035e037493b87350de604f40338c0d0aee006c70940178b96005400b927f001600340138041002a2c540218ab4802f0ffc01085d7000e005c0018027064e002400286670d6a00842ab82330bae001c089800d1306317405b8018802f000c0068027008211a42e5800b002a0024253867100a200a4559400b8042003400a8017146e172c00f800b27f1007e001800d002e28dc01080150d6a007c0ed81dd13fa294468f814901ca3734527401f8006003400b8a370b96009c02080150012129c21a811700461cd43df801f1345008e16e8014802f000c01086b500ae00842ea800d004e005431d8013020219cc00b81db05ba1cdc33c85c114a10086010800d0099008607b8014803f000c00480050cc6509a009c0030012001433380128033000c00480050cc615942cd813100e5003600680030c26184400a924f0011002e00c8671002a281400589f48033000c00281130ce2002433385d7000e29d42cd8cbc801f00140048663002a18ec253804f0d022692006c00d001e006400185bf001200143338015094e1ad40aa812519120404009c34d1212004a00cc0030b9617042df8009002a129c9b181550202290c00180050012199c2df9363094e00542e085cb02aa03940898101174a3ebc2a18007040200b461a40178006001400486670aed003e0828002801b000c00480e70029001e0508002800b000c00e800703d62164002800911760f640898e8b01de05c4000400780060074006922710b2193c002801500121ad4007801f08d222ec1ec8aff0032005c0598a41022e28fc51c8007146d005e001864f064e159c196922700321ad457f885900120f6400a8017000a18ec04f8021102e1d0c16880b3022d00860018015244e00f42e485c100d2013200fc0050226392200bc017244e001400a801d003e008454e85c901e6045a010c017003a007c00689030029007e9138005002a01340158a96803b03d40014017800a489c00b8015157a00ac54c4019800a044c65d401780061fd49138005002a1ad454c8033193e29f41938076801b000c01e8005001a0064563400d8006005c193803d244e0324002801500da006456187f50ace043400640198006005c193803d244e032400a80410c9e002425386b50206424404f87350f220d8c1b48493065a0ae423f84810e8a007c09f81470282265c3494017800600f491380c9002a010442c801700321fd400e8b31165e14ec848872d017e2c6a00ec003007a489c06480150596010400484a7003a07744828c70803b000c01e922701923a5c00a4019802a2cb474b8c90802f005416585930eaa00ba007c00300120f4c42c4005800600140078329249222ec08280170d6a0d8c1b4829702ca002486390d7057e14bc4a080eb1eb205fc072935d225a42dc8ae8bed0fca444c68c807f000200641048036803300043628209079a36f48a78f1a800b000c00783290d6a00640028f588033000c42c85ad0b2622ec00b801501ca489c7458019022e0b2c0b6801d004201e453740218006005400484a701bd007600a8a41147e08e48bd401980061ad400488590cbe489c57f86890b5a0074896817d03a2203a007d2270006478409f8105002e1ad4194836306d20cb400a800910b203d41ec800f057207ac3a28117019200dc0108aeb003211a40f18c1c801f000c0048859079a22ec35a832906c60da414b8e8b2492068403591e1027e005c15f80d32836003c08c817902ea31f400e80791481003e00180170d6a0ca41b1832d06d200541358c7d0e8a045c0078bac802f000c35a832906c60da414b832d002a13c4012810511760fc408e8335004604fc0d091e1148e435c15f81611282024c04a834d225a03f400b8745222606ac21881170192000409a8037041215d2011c00306521ad41b18369052e00948124019801e005600180150032008c5af848100ba041402c921d000600c402e801502361ad43278aff020a016400484a709ea14644508e6111660d5c2f98e5e8063000c00c80230c9e041402c801516be120402e8009033213d4450931d065a2cec44e92f70e7500862c983d907a60082011c0230182171400a80c10ce24e6c02e40238006008c060801500ba041402c8009094e1ad45ba85ad08d2046c9a3864f15fe00c4193854301b236140728a87035e148c72e88b30f76084409d40318006238c02e81050d6a00d4076828703ae088403581b51282044c01840358006193c56b82b111c6030408280190d6a07cc59e82231d0239f41f6806a804700d400188e30a92005402e810500b2006400486b50c9e008c57f866708d2046c2d08ea907aa0fb403588471a2e074404640358182000c00a8009094e0e1c24085c50ce248aa00ac00300322d8408280590182005401980298a76177c0324015800600541c28b6f0032) (q (ReplayFast.packedGroup 3 0xb200dc0190065005e0258058802b13d400d8013800e005c002c005004a129c0578019002900160028012803700b40d98011003a002c00f802100020cb42ee82b500563832008c025094e004400d801d1d12147c047804c805b017400e800b003e01e4196898b14dd00ae1a780d6805300941ec8002803307e4009c00b0001003600d801900260032002c0051a95000e0018005289100968628002804733940014021a39a000a00fd35f0005006e3568002803319440014017800a033a00ac0051465004e2d58002801f16b4001400d8cd6000a005ce8b0005002600282f0800f059c002c0030012001400980210d6a) (ReplayFast.packedGroup 2 0x1200340098027000e000400c8a4f00222dda000c01b004e00a40028007002a0174001801d0016012400780170002183c33b8ca903c208340118550801f017400789c5002f0064537401589021edc45740078082006c02c8ba5003221a2002c02709ea00540208017000a001a00bc01b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33226 : (runProg 6 (evenMask 217) (s33226,get4 s33226 0) p33226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h10 h20 h27 h28 h30 h46 h56 h64 h76 h80 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4777 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R Z5628 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2935 57),(R (R Z7068 u10 10) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z4933 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),Z7233,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4297 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z5261,Z1464,Z1464⟩,⟨(R Z2427 u63 63),(R Z6739 u10 10),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4575 u106 106) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6878,Z2651,Z2651⟩,⟨Z3690,(R Z7696 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4817 u76 76) u107 107),Z1025,Z1025⟩,⟨Z1960,(R (R Z5721 u107 107) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z7090 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z4982 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5931,Z2207,Z2207⟩,⟨(R u127 Z3257 127),Z7258,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u27 Z512 27),Z4396,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u126 Z1530 126),(R (R Z5281 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6780 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,(R Z7529 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4604 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R (R Z5408 u90 90) u117 117),Z1779,Z1779⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6899 u10 10),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3733,(R Z7753 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3999 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z4854 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7119 u10 10),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),(R Z5027 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6195 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨Z602,Z4440,Z602,Z602⟩,⟨(R u127 Z1595 127),(R Z5332 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2541 121),Z6807,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7587,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1852 100),(R (R Z5555 u107 107) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6955,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z4877 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,(R (R Z7192 u28 28) u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4275 u90 90) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u27 Z1355 27),(R Z5203 u90 90),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2345 u125 125),Z6515,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R Z7418 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z649,Z4535,Z649,Z649⟩,⟨Z1654,(R (R Z5364 u90 90) u107 107),Z1654,Z1654⟩,⟨Z2611,Z6835,Z2611,Z2611⟩,⟨Z3635,Z7627,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z879 20),(R Z4696 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1869 100),Z5606,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2832 56),(R (R Z7038 u10 10) u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R (R Z4785 u76 76) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,(R Z5639 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R (R (R Z7072 u10 10) u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4083 u106 106),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5828 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3207 126),Z7242,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),Z5266,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2435 127),Z6750,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3458,Z7498,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),(R Z4583 u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1730,(R Z5390 u90 90),Z1730,Z1730⟩,⟨Z2661,(R Z6887 u10 10),Z2661,Z2661⟩,⟨Z3707,Z7725,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z4822 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1966,Z5732,Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R Z7095 u10 10),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4191 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1184,(R Z5008 u117 117),Z1184,Z1184⟩,⟨Z2243,(R Z5991 u28 28),Z2243,Z2243⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7285,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4404,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1542 126),(R Z5288 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2501,(R Z6786 u80 80),Z2501,Z2501⟩,⟨Z3531,Z7557,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R Z4615 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),Z5519,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2695 100),Z6906,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3739,(R Z7763 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4010 u76 76) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z4860 u76 76) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5763 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R (R Z7132 u10 10) u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5040,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2316 u46 46),Z6269,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z7344,Z3352,Z3352⟩⟩,⟨⟨Z623,Z4450,Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5336 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6813,Z2560,Z2560⟩,⟨Z3595,(R Z7591 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z4659 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1856 100),Z5566,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6972 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4034 u76 76) u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1116,(R Z4884 u76 76),Z1116,Z1116⟩,⟨(R u56 Z2044 56),(R (R Z5792 u107 107) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3118,Z7202,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4280 u90 90) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5225 u106 106),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u126 Z2382 126),(R Z6713 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7442 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4548,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1658 u80 80),(R Z5368 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2620,(R Z6843 u28 28),Z2620,Z2620⟩,⟨Z3647,Z7639,Z3647,Z3647⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4715 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5611 u106 106),Z1893,Z1893⟩,⟨(R u127 Z2869 127),(R Z7042 u10 10),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z980 20),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1949 u46 46),(R Z5710 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2943 57),(R (R Z7078 u10 10) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z271,(R Z4088 u107 107),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z4947 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),(R Z5839 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3243 127),(R Z7248 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4379,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1485,(R Z5271 u106 106),Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z6755,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,(R Z7512 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z4592 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5395 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2665,(R (R Z6891 u10 10) u28 28),Z2665,Z2665⟩,⟨Z3713,(R Z7736 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3983 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z4830 u76 76),Z1054,Z1054⟩,⟨Z1972,(R Z5739 u117 117),Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7101 u10 10),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5015 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2249,Z6039,Z2249,Z2249⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7322 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z553,Z4416,Z553,Z553⟩,⟨Z1555,(R Z5294 u117 117),Z1555,Z1555⟩,⟨(R Z2505 u80 80),Z6794,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3566,(R Z7568 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨(R Z1817 u107 107),Z5540,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,Z6919,Z2729,Z2729⟩,⟨Z3754,Z7810,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4016 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,(R (R (R Z4864 u76 76) u106 106) u117 117),Z1099,Z1099⟩,⟨(R u71 Z2007 71),(R Z5769 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7148 u10 10),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4258 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5194 u90 90),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2323,(R (R Z6310 u28 28) u80 80),Z2323,Z2323⟩,⟨Z3372,(R Z7359 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z629,Z4463,Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5343 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6817,Z2582,Z2582⟩,⟨Z3615,(R Z7595 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1860 100),Z5572,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2790 62),Z6988,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R (R Z4890 u76 76) u117 117),Z1123,Z1123⟩,⟨Z2058,(R (R Z5798 u107 107) u117 117),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7211,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4286 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5237 u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2394 126),Z6722,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3434,(R (R Z7448 u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z683,(R Z4558 u106 106),Z683,Z683⟩,⟨(R u65 Z1689 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩,⟨Z3665,Z7662,Z3665,Z3665⟩⟩,⟨⟨(R Z915 u90 90),(R Z4745 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R Z5617 u107 107),Z1902,Z1902⟩,⟨(R u56 Z2888 56),(R Z7051 u10 10),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R (R Z4794 u76 76) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1953,(R Z5715 u106 106),Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z7084 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z4970 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z5848 u117 117),Z2194,Z2194⟩,⟨(R u127 Z3247 127),(R Z7252 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4384 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R Z5277 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2463,(R Z6769 u28 28),Z2463,Z2463⟩,⟨Z3515,Z7520,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),(R Z4598 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),(R Z5401 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u56 Z2671 56),(R Z6895 u10 10),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3719,(R Z7743 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R (R Z4850 u76 76) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1976,(R (R Z5753 u106 106) u107 107),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7108 u10 10) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4223,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5021 u107 107),Z1222,Z1222⟩,⟨Z2258,(R (R Z6130 u10 10) u28 28),Z2258,Z2258⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4432 u106 106),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u127 Z1583 127),(R Z5308 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2512 57),Z6801,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩,⟨⟨Z780,Z4642,Z780,Z780⟩,⟨(R u100 Z1848 100),(R Z5549 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2741,Z6930,Z2741,Z2741⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z4870 u76 76) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7168 u10 10),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5199 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R Z6455 u28 28),Z2336,Z2336⟩,⟨Z3380,(R Z7407 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z641,Z4523,Z641,Z641⟩,⟨Z1639,(R Z5347 u90 90),Z1639,Z1639⟩,⟨Z2602,Z6822,Z2602,Z2602⟩,⟨Z3619,Z7614,Z3619,Z3619⟩⟩,⟨⟨Z859,(R Z4679 u117 117),Z859,Z859⟩,⟨(R u100 Z1864 100),(R Z5598 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2818 126),Z7016,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R Z4899 u76 76) u117 117),Z1127,Z1127⟩,⟨Z2071,(R Z5805 u107 107),Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7223,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4292 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5245,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2408,(R Z6734 u10 10),Z2408,Z2408⟩,⟨Z3443,(R Z7481 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z687,(R Z4566 u106 106),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z6861,Z2644,Z2644⟩,⟨Z3675,(R Z7691 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R (R Z4768 u76 76) u90 90),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1921 u117 117),(R Z5623 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2901 56),(R Z7056 u10 10),(R u56 Z2901 56),(R u56 Z2901 56)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4778 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u57 Z2936 57),(R (R Z7069 u10 10) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z261,Z4071,Z261,Z261⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z7234,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4298 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),Z5262,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,(R Z6743 u10 10),Z2429,Z2429⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4576 u106 106) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1706,(R (R Z5385 u90 90) u107 107),Z1706,Z1706⟩,⟨Z2656,(R Z6884 u10 10),Z2656,Z2656⟩,⟨Z3691,Z7699,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z4818 u76 76),Z1032,Z1032⟩,⟨Z1961,(R Z5723 u107 107),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R Z7091 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,Z4115,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z4987 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z5977,Z2210,Z2210⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7267,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z515,Z4399,Z515,Z515⟩,⟨(R u126 Z1535 126),(R Z5283 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6782 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3527,Z7535,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4607 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),(R Z5410 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u20 Z2681 20),(R Z6900 u10 10),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,(R Z7754 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4000 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z4855 u76 76) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7122 u10 10),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5036,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,Z6245,Z2295,Z2295⟩,⟨Z3337,Z7338,Z3337,Z3337⟩⟩,⟨⟨Z605,Z4442,Z605,Z605⟩,⟨(R Z1600 u91 91),(R Z5333 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z819 1),Z4654,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1853 100),(R Z5557 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R Z4879 u76 76) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R Z5789 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,(R Z7195 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4276 u90 90) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u27 Z1358 27),(R (R Z5204 u90 90) u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2346 u125 125),(R Z6555 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z7419 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4539 u117 117),Z651,Z651⟩,⟨(R Z1655 u80 80),(R Z5365 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2612,Z6837,Z2612,Z2612⟩,⟨Z3642,Z7628,Z3642,Z3642⟩⟩,⟨⟨Z882,Z4702,Z882,Z882⟩,⟨(R u100 Z1870 100),(R (R Z5608 u106 106) u107 107),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2838,(R Z7039 u10 10),Z2838,Z2838⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R (R Z4786 u76 76) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1940,(R Z5648 u117 117),Z1940,Z1940⟩,⟨(R u57 Z2940 57),(R (R Z7073 u10 10) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4084 u106 106),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z4944 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z7244,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4307 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R (R Z5268 u106 106) u107 107),Z1475,Z1475⟩,⟨(R u127 Z2437 127),Z6751,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3469,Z7499,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4584 u106 106),Z705,Z705⟩,⟨(R Z1734 u36 36),(R Z5391 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2662,(R Z6888 u10 10),Z2662,Z2662⟩,⟨Z3708,Z7727,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3974 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z4824 u76 76),Z1046,Z1046⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z7096 u10 10),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4192 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5010,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2245,Z6001,Z2245,Z2245⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7290,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4407 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),Z5290,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2502 u80 80),(R Z6790 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3534,Z7559,Z3534,Z3534⟩⟩,⟨⟨Z768,(R Z4616 u107 107),Z768,Z768⟩,⟨Z1791,(R Z5532 u106 106),Z1791,Z1791⟩,⟨(R u100 Z2700 100),(R Z6907 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3741,(R Z7768 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4011 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,(R (R Z4861 u76 76) u106 106),Z1092,Z1092⟩,⟨(R u7 Z1995 7),(R (R Z5764 u106 106) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z7133 u10 10) u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4245,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5045,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u46 46),Z6271,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,(R Z7353 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z625,Z4451,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6814,Z2570,Z2570⟩,⟨Z3596,(R Z7592 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z4660 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1857 100),Z5567,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6976,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3780⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4035 u76 76) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1118,(R (R Z4885 u76 76) u117 117),Z1118,Z1118⟩,⟨(R u56 Z2050 56),(R Z5794 u107 107),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3119,Z7203,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z363 71),(R Z4282 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u27 Z1364 27) u28 28),Z5229,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u126 Z2384 126),Z6717,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R (R Z7445 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4554 u106 106) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6844 u28 28),Z2623,Z2623⟩,⟨Z3651,(R Z7646 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4716 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z5612 u106 106),Z1894,Z1894⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7043 u10 10) u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),(R (R Z4791 u76 76) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u46 46),(R Z5711 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2944 57),(R (R Z7080 u10 10) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,Z4091,Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R Z4948 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u10 10) u46 46),Z5841,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u127 Z3244 127),(R Z7249 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4380,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1487,(R Z5272 u106 106),Z1487,Z1487⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,⟨Z3475,Z7515,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),(R Z4594 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z5397 u90 90),Z1744,Z1744⟩,⟨Z2666,(R Z6892 u10 10),Z2666,Z2666⟩,⟨Z3715,(R Z7737 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,(R Z4833 u76 76),Z1060,Z1060⟩,⟨Z1973,Z5741,Z1973,Z1973⟩,⟨Z2965,(R Z7103 u10 10),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1197 56),(R Z5016 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2252,(R Z6107 u10 10),Z2252,Z2252⟩,⟨(R u126 Z3302 126),Z7323,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,Z4425,Z555,Z555⟩,⟨(R u27 Z1564 27),Z5296,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2506 u80 80),Z6795,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3568,(R Z7578 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z777,Z4627,Z777,Z777⟩,⟨(R u100 Z1845 100),(R Z5545 u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R Z4018 u76 76),Z87,Z87⟩,⟨(R Z1100 u30 30),(R (R Z4866 u76 76) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7154 u10 10),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4259 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5195 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,(R Z6409 u28 28),Z2325,Z2325⟩,⟨Z3373,(R Z7398 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z631,Z4464,Z631,Z631⟩,⟨Z1633,(R Z5344 u90 90),Z1633,Z1633⟩,⟨Z2585,Z6818,Z2585,Z2585⟩,⟨Z3616,(R Z7596 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),Z4674,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1861 100),(R Z5573 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 Z2792 62),(R Z6993 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4043 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z4892 u76 76),Z1124,Z1124⟩,⟨(R u100 Z2061 100),(R Z5800 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7213,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4287 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5238 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2396 u106 106),(R Z6731 u10 10),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3437,(R (R Z7449 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z684,(R Z4559 u106 106),Z684,Z684⟩,⟨(R u65 Z1692 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6849,Z2635,Z2635⟩,⟨Z3670,(R Z7688 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4746 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1908,(R Z5619 u107 107),Z1908,Z1908⟩,⟨(R u56 Z2897 56),(R (R Z7053 u10 10) u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1954,(R Z5717 u107 107),Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R (R Z7085 u10 10) u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z291,Z4100,Z291,Z291⟩,⟨(R u71 Z1167 71),Z4971,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R u127 Z3254 127),(R Z7253 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4386 u107 107),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R Z1497 u125 125),(R Z5278 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,Z6770,Z2472,Z2472⟩,⟨Z3517,(R Z7523 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z4600 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5403 u90 90),Z1757,Z1757⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6896 u10 10),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3722,(R Z7749 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R Z4851 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R (R Z5754 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7112 u10 10),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4224,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5022 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,(R (R Z6131 u10 10) u28 28),Z2261,Z2261⟩,⟨Z3319,(R Z7333 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z571 u28 28),(R Z4434 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u127 Z1588 127),(R Z5329 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2518 57),Z6802,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z7583,Z3574,Z3574⟩⟩,⟨⟨Z782,Z4643,Z782,Z782⟩,⟨(R u100 Z1849 100),(R Z5551 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2743,Z6931,Z2743,Z2743⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z4871 u76 76) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5777 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7188 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4264 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5200 u90 90),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2339,(R Z6495 u28 28),Z2339,Z2339⟩,⟨Z3382,(R Z7409 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1643,(R (R Z5348 u90 90) u117 117),Z1643,Z1643⟩,⟨Z2607,(R Z6829 u28 28),Z2607,Z2607⟩,⟨Z3620,Z7616,Z3620,Z3620⟩⟩,⟨⟨Z864,Z4687,Z864,Z864⟩,⟨(R u100 Z1866 100),Z5600,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7026,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z4921 u90 90),Z1128,Z1128⟩,⟨(R u100 Z2074 100),(R (R Z5807 u107 107) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3200 126),Z7225,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4294 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5258 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2423,(R Z6735 u10 10),Z2423,Z2423⟩,⟨Z3445,Z7489,Z3445,Z3445⟩⟩,⟨⟨Z695,(R Z4567 u106 106),Z695,Z695⟩,⟨(R u65 Z1700 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6864,Z2645,Z2645⟩,⟨Z3677,(R Z7692 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z956,(R Z4773 u76 76),Z956,Z956⟩,⟨(R Z1922 u117 117),Z5625,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7057 u10 10),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R Z4780 u76 76) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z5634 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2937 57),(R (R Z7070 u10 10) u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z262,Z4080,Z262,Z262⟩,⟨(R u7 Z1139 7),(R Z4938 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7238 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4299 u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),Z5263,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2430 127),(R Z6744 u10 10),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩,⟨⟨(R Z702 u80 80),(R Z4581 u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1712,Z1712⟩,⟨Z2658,(R Z6885 u10 10),Z2658,Z2658⟩,⟨Z3692,Z7715,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z4819 u76 76),Z1038,Z1038⟩,⟨Z1963,(R Z5728 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7092 u10 10),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,Z4116,Z297,Z297⟩,⟨(R u71 Z1175 71),Z4989,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z5979,Z2212,Z2212⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7270,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4400,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1536 126),Z5285,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2482,(R (R Z6783 u28 28) u80 80),Z2482,Z2482⟩,⟨Z3528,Z7548,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4608 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),(R (R Z5413 u90 90) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6903,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3737,(R Z7757 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z4857 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5761 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7124 u10 10),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5037,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,Z6247,Z2310,Z2310⟩,⟨Z3339,Z7340,Z3339,Z3339⟩⟩,⟨⟨Z609,Z4446,Z609,Z609⟩,⟨Z1606,(R Z5334 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6809,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7589 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),Z4655,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1854 100),Z5561,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 Z2780 62),Z6962,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4031 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z4881 u76 76),Z1114,Z1114⟩,⟨Z2030,(R Z5790 u107 107),Z2030,Z2030⟩,⟨Z3115,(R Z7198 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4278 u90 90) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u27 Z1361 27),(R Z5206 u90 90),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2347 u125 125),Z6653,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z7421 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4540 u117 117),Z652,Z652⟩,⟨(R Z1656 u80 80),(R Z5366 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩,⟨Z3644,Z7634,Z3644,Z3644⟩⟩,⟨⟨Z897,Z4703,Z897,Z897⟩,⟨Z1871,(R Z5609 u106 106),Z1871,Z1871⟩,⟨(R Z2851 u63 63),(R Z7040 u10 10),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R (R Z4788 u76 76) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1945 u46 46),(R (R Z5708 u106 106) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2941 57),(R (R Z7076 u10 10) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4086 u107 107),Z269,Z269⟩,⟨(R u7 Z1146 7),(R Z4945 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z5833 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),Z7245,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,(R Z4308 u90 90),Z436,Z436⟩,⟨Z1476,(R Z5269 u106 106),Z1476,Z1476⟩,⟨(R u127 Z2441 127),Z6753,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),(R Z5392 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2663,(R Z6889 u10 10),Z2663,Z2663⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3975 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z4828 u76 76) u106 106),Z1049,Z1049⟩,⟨Z1969,(R Z5734 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R (R Z7097 u10 10) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4200,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u56 Z1191 56),(R (R Z5012 u106 106) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2246,(R Z6030 u10 10),Z2246,Z2246⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7295 u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4408 u117 117),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨(R Z2503 u80 80),(R Z6791 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3563,Z7561,Z3563,Z3563⟩⟩,⟨⟨Z770,Z4622,Z770,Z770⟩,⟨(R u100 Z1792 100),(R Z5533 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u100 Z2706 100),Z6909,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3750,Z7789,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u76 76) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4862 u76 76) u106 106),Z1095,Z1095⟩,⟨(R u7 Z1996 7),(R Z5766 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7146 u10 10),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4247,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5049,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2319 u46 46),Z6275,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,(R Z7356 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z626,(R Z4455 u117 117),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5341 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2576,Z6815,Z2576,Z2576⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z4666,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1858 100),(R Z5568 u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6978,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4036 u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R Z4887 u76 76),Z1119,Z1119⟩,⟨(R Z2052 u36 36),(R Z5796 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3120,Z7204,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z364 71),(R Z4283 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5233,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u126 Z2388 126),Z6719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R (R Z7446 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4555 u106 106) u107 107),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5371 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6845 u28 28),Z2625,Z2625⟩,⟨Z3661,(R Z7647 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4735 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R (R Z5613 u106 106) u117 117),Z1897,Z1897⟩,⟨(R u56 Z2884 56),(R Z7048 u10 10),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z983 20),(R (R Z4792 u76 76) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1951,(R Z5712 u106 106),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R (R Z7081 u10 10) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4092,Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z4950 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5843 u117 117),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u127 Z3245 127),(R Z7250 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4382 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1490,(R (R Z5273 u106 106) u117 117),Z1490,Z1490⟩,⟨Z2459,Z6760,Z2459,Z2459⟩,⟨Z3509,Z7518,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R Z5398 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u56 Z2667 56),(R Z6893 u10 10),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3716,(R Z7739 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R Z4836 u76 76),Z1070,Z1070⟩,⟨Z1974,(R Z5743 u117 117),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7105 u10 10),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4216 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5017 u106 106) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2254,(R (R Z6111 u10 10) u80 80),Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z7328,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z564,Z4427,Z564,Z564⟩,⟨(R u27 Z1565 27),(R Z5299 u117 117),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,⟨Z3569,Z7579,Z3569,Z3569⟩⟩,⟨⟨Z778,Z4631,Z778,Z778⟩,⟨(R u100 Z1846 100),(R Z5546 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2738,Z6925,Z2738,Z2738⟩,⟨Z3757,Z7834,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R Z4019 u76 76),Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R Z4868 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5772 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7158 u10 10),Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4260 u90 90),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5197 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3375,(R Z7400 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z632,(R Z4515 u106 106),Z632,Z632⟩,⟨Z1634,(R Z5345 u90 90),Z1634,Z1634⟩,⟨Z2586,(R Z6819 u28 28),Z2586,Z2586⟩,⟨Z3617,Z7607,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),Z4675,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),Z5575,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2815 126),(R Z6995 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4044 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R Z4894 u76 76) u117 117),Z1125,Z1125⟩,⟨(R u100 Z2067 100),(R Z5802 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7216,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4288 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5241,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2401,(R Z6732 u10 10),Z2401,Z2401⟩,⟨Z3439,(R Z7470 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z685,(R Z4562 u106 106),Z685,Z685⟩,⟨(R u65 Z1694 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2638,Z6850,Z2638,Z2638⟩,⟨Z3671,(R Z7689 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z917,(R (R Z4747 u76 76) u117 117),Z917,Z917⟩,⟨Z1919,(R Z5620 u107 107),Z1919,Z1919⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7054 u10 10),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4797 u76 76) u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1956,(R Z5719 u107 107),Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z7088 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,⟨(R u71 Z1169 71),Z4973,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z5858 u117 117),Z2198,Z2198⟩,⟨(R u127 Z3255 127),(R Z7254 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z506,(R Z4388 u107 107),Z506,Z506⟩,⟨(R Z1498 u125 125),(R Z5279 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6772,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,(R Z7525 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4602 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1763 u106 106),(R (R Z5404 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2675 20),(R Z6897 u10 10),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3724,(R Z7750 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z4852 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7113 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5023 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2267 u36 36),(R Z6163 u10 10),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4436 u107 107),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u127 Z1589 127),(R (R Z5330 u90 90) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2522 57),Z6803,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,Z7584,Z3575,Z3575⟩⟩,⟨⟨Z783,Z4644,Z783,Z783⟩,⟨(R u100 Z1850 100),(R Z5552 u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2744,(R Z6949 u28 28),Z2744,Z2744⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z4874 u76 76) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7189 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4271 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5201 u90 90),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R Z2342 u125 125),Z6497,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R Z7412 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z646,Z4531,Z646,Z646⟩,⟨Z1650,(R Z5350 u90 90),Z1650,Z1650⟩,⟨Z2608,Z6830,Z2608,Z2608⟩,⟨Z3632,Z7623,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z875 20),Z4688,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1867 100),Z5602,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2825,Z7027,Z2825,Z2825⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z4928 u107 107),Z1129,Z1129⟩,⟨(R Z2080 u120 120),(R Z5809 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3201 126),Z7227,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4295 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5259 u107 107),Z1447,Z1447⟩,⟨(R Z2425 u63 63),(R Z6737 u10 10),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z4570 u106 106),Z696,Z696⟩,⟨(R u65 Z1701 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z6874,Z2646,Z2646⟩,⟨Z3679,(R Z7693 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z4774 u76 76) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),Z5626,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7064 u10 10),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R Z4782 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1936,Z5636,Z1936,Z1936⟩,⟨(R u57 Z2938 57),(R (R Z7071 u10 10) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z265,(R Z4082 u106 106),Z265,Z265⟩,⟨(R u7 Z1141 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5824 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z7239,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4300 u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5264 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2431,(R Z6746 u10 10),Z2431,Z2431⟩,⟨Z3456,Z7497,Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z4582 u106 106),Z703,Z703⟩,⟨Z1729,(R (R Z5388 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2660,(R (R Z6886 u10 10) u80 80),Z2660,Z2660⟩,⟨Z3696,Z7723,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3911 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,(R Z4820 u76 76),Z1041,Z1041⟩,⟨Z1965,Z5730,Z1965,Z1965⟩,⟨(R u121 Z2956 121),(R Z7093 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4190 u90 90),Z298,Z298⟩,⟨Z1182,(R Z5002 u106 106),Z1182,Z1182⟩,⟨Z2242,(R Z5990 u28 28),Z2242,Z2242⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7283,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4403,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,(R Z6784 u80 80),Z2488,Z2488⟩,⟨Z3530,Z7550,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R Z4614 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),Z5514,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2694,Z6905,Z2694,Z2694⟩,⟨Z3738,(R Z7760 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4008 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1083,Z1083⟩,⟨(R u7 Z1992 7),(R Z5762 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7126 u10 10),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4239 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5038 u117 117),Z1235,Z1235⟩,⟨Z2313,(R Z6255 u28 28),Z2313,Z2313⟩,⟨Z3351,Z7342,Z3351,Z3351⟩⟩,⟨⟨Z621,Z4447,Z621,Z621⟩,⟨Z1614,(R Z5335 u90 90),Z1614,Z1614⟩,⟨(R Z2556 u117 117),Z6811,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,(R Z7590 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R Z4658 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1855 100),(R Z5562 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u62 Z2781 62),Z6965,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R Z4032 u76 76),Z141,Z141⟩,⟨Z1115,(R Z4883 u76 76),Z1115,Z1115⟩,⟨(R u56 Z2038 56),(R Z5791 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3117,(R Z7200 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4279 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u27 Z1362 27) u28 28),Z5224,(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R u126 Z2377 126),Z6675,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R (R Z7434 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z654,Z4547,Z654,Z654⟩,⟨(R Z1657 u80 80),(R Z5367 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2619,(R Z6842 u28 28),Z2619,Z2619⟩,⟨Z3645,Z7637,Z3645,Z3645⟩⟩,⟨⟨Z909,Z4704,Z909,Z909⟩,⟨Z1879,(R Z5610 u106 106),Z1879,Z1879⟩,⟨(R u127 Z2868 127),(R Z7041 u10 10),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1948 u46 46),(R Z5709 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2942 57),(R (R Z7077 u10 10) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R Z4087 u107 107),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z4946 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5838,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7246,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4372,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1484,(R Z5270 u106 106),Z1484,Z1484⟩,⟨(R u127 Z2443 127),(R Z6754 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z4591 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),(R (R Z5393 u90 90) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2664,(R Z6890 u10 10),Z2664,Z2664⟩,⟨Z3712,(R Z7735 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R (R Z4829 u76 76) u107 107),Z1051,Z1051⟩,⟨Z1971,Z5736,Z1971,Z1971⟩,⟨(R u121 Z2963 121),(R Z7100 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4204,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1193 20),(R Z5013 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2248,(R Z6031 u10 10),Z2248,Z2248⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7320,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z551,Z4415,Z551,Z551⟩,⟨(R u27 Z1554 27),Z5293,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2504 u80 80),Z6793,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3564,Z7567,Z3564,Z3564⟩⟩,⟨⟨Z771,Z4623,Z771,Z771⟩,⟨(R u100 Z1797 100),Z5536,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6912,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3753,Z7808,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z4863 u76 76) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5768 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7147 u10 10),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5052 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2320 u46 46),Z6278,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,(R Z7357 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z628,Z4462,Z628,Z628⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5342 u90 90) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2581,Z6816,Z2581,Z2581⟩,⟨Z3614,(R Z7594 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),Z5570,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2789 62),(R Z6982 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3783⟩⟩,⟨⟨⟨Z194,(R Z4041 u76 76),Z194,Z194⟩,⟨Z1121,(R Z4889 u76 76),Z1121,Z1121⟩,⟨(R u100 Z2057 100),(R Z5797 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3121,(R Z7205 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u27 Z1366 27) u28 28),Z5236,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R u126 Z2390 126),Z6720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3433,(R (R Z7447 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z4556 u106 106) u107 107),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6846 u28 28),Z2629,Z2629⟩,⟨Z3663,(R Z7650 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4741 u76 76) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,(R Z5615 u106 106),Z1899,Z1899⟩,⟨(R u56 Z2885 56),(R Z7049 u10 10),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z986 20),(R (R Z4793 u76 76) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1952,(R (R Z5713 u106 106) u117 117),Z1952,Z1952⟩,⟨(R u57 Z2946 57),(R Z7082 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4095,Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z4969 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u10 10) u46 46),Z5845,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u127 Z3246 127),(R Z7251 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4383 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5275 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2461,Z6762,Z2461,Z2461⟩,⟨Z3512,Z7519,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R Z4596 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),(R (R Z5399 u90 90) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u20 Z2670 20),(R Z6894 u10 10),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3718,(R Z7742 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3988 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z4849 u76 76) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z5748 u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7107 u10 10),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4220 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5019 u106 106),Z1210,Z1210⟩,⟨Z2255,(R Z6114 u10 10),Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z7330,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4430 u106 106),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1582,Z5301,Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z6799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7581,Z3570,Z3570⟩⟩,⟨⟨Z779,(R Z4635 u117 117),Z779,Z779⟩,⟨(R u100 Z1847 100),(R (R Z5547 u106 106) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4020 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4869 u76 76) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5774 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3092 u64 64),(R Z7167 u10 10),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4262 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5198 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2334,(R Z6411 u28 28),Z2334,Z2334⟩,⟨Z3376,(R (R Z7401 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z635,(R Z4520 u107 107),Z635,Z635⟩,⟨Z1637,(R Z5346 u90 90),Z1637,Z1637⟩,⟨Z2590,Z6820,Z2590,Z2590⟩,⟨Z3618,Z7610,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R Z4678 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1863 100),(R Z5582 u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z4896 u76 76),Z1126,Z1126⟩,⟨(R u100 Z2069 100),(R (R Z5803 u107 107) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 Z3181 62),(R Z7217 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R Z4291 u90 90),Z387,Z387⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5243 u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2402,(R (R Z6733 u10 10) u80 80),Z2402,Z2402⟩,⟨Z3441,(R Z7479 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z686,(R Z4564 u106 106),Z686,Z686⟩,⟨(R u65 Z1695 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6852,Z2642,Z2642⟩,⟨Z3674,(R Z7690 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R Z4749 u76 76),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1920 u117 117),(R (R Z5621 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7055 u10 10),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4816 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1957,(R Z5720 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7089 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R Z4107 u117 117),Z294,Z294⟩,⟨(R u71 Z1171 71),Z4977,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R Z5864 u117 117),Z2204,Z2204⟩,⟨(R u127 Z3256 127),(R Z7255 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u27 Z509 27),Z4391,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1499 u125 125),(R Z5280 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6779 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3522,(R Z7526 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R Z4603 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5406 u90 90),Z1765,Z1765⟩,⟨(R u56 Z2677 56),(R Z6898 u10 10),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3732,(R Z7752 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3998 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z4853 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7118 u10 10) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4228,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5024 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),(R Z6194 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨Z599,Z4438,Z599,Z599⟩,⟨(R u127 Z1594 127),(R (R Z5331 u90 90) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2535 121),Z6804,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,Z7586,Z3577,Z3577⟩⟩,⟨⟨Z811,Z4650,Z811,Z811⟩,⟨(R u100 Z1851 100),(R Z5554 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2772,Z6951,Z2772,Z2772⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z4876 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5781 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R Z7191 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4274 u90 90) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u27 Z1353 27),(R Z5202 u90 90),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2344 u125 125),Z6509,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z647,Z4532,Z647,Z647⟩,⟨(R Z1653 u80 80),(R (R Z5363 u90 90) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2610,Z6832,Z2610,Z2610⟩,⟨Z3633,Z7625,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z877 20),(R Z4695 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1868 100),(R Z5604 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2826 56),(R Z7037 u10 10),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4067,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z4931,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5812 u107 107) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R Z7228 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4296 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z5260,Z1461,Z1461⟩,⟨(R Z2426 u63 63),(R (R Z6738 u10 10) u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z699 u80 80),(R Z4571 u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6876,Z2649,Z2649⟩,⟨Z3689,(R Z7695 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z966 u84 84),(R Z4776 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5627,Z1924,Z1924⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7067 u10 10),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33226 ok33226)
