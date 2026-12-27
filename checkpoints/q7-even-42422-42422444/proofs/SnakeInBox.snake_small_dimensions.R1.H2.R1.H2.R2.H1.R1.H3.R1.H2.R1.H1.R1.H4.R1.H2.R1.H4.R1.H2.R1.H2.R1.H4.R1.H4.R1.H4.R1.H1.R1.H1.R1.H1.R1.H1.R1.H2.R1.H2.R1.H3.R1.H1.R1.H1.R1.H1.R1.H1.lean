import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22128 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85767544438812) (lf 155653) (lf 155653)) (node (lf 164929764360204) (lf 1035927976699134006) (lf 164929764360204) (lf 164929764360204)) (node (lf 5973385237) (lf 16845668388) (lf 5973385237) (lf 5973385237)) (node (lf 3211553) (lf 999917876343980120) (lf 3211553) (lf 3211553))) (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 12885606464) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958062288) (lf 828752500516749320) (lf 123709958062288) (lf 123709958062288)) (lf 3457383)) (node (node (lf 10256777031044682629126) (lf 125351037157416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1017928978064244931) (lf 136347495612500) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108541542600) (lf 792716007721582612) (lf 128108541542600) (lf 128108541542600)) (lf 136348770959400)) (node (node (lf 2885984291) (lf 102260219002932) (lf 2885984291) (lf 2885984291)) (node (lf 5436448837) (lf 1130531058946473992) (lf 5436448837) (lf 5436448837)) (node (lf 136904835801273) (lf 1507360) (lf 136904835801273) (lf 136904835801273)) (lf 1116998270033264704))) (node (node (node (lf 1335435) (lf 1116978477548339228) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 126456051843126) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1130507971483648042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391789) (lf 107764890763326) (lf 3391789) (lf 3391789))) (node (node (lf 253969) (lf 123151745187880) (lf 253969) (lf 253969)) (node (lf 1126004373065261234) (lf 981894675970031688) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1603338648727339076) (lf 107761266884616) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375481)) (node (node (lf 118759605059732) (lf 1008900880973856812) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907840344261) (lf 136347495776340) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927727) (lf 104463537258516) (lf 7449927727) (lf 7449927727)) (lf 981879282806915083)) (node (node (lf 24741763391493) (lf 112155823800372) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436465227) (lf 137998641610772) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 1071953479344177188) (lf 1941693) (lf 1941693)) (lf 981896878281670732))) (node (node (node (lf 4630814725) (lf 8043645193033766928412) (lf 4630814725) (lf 4630814725)) (node (lf 11879678096) (lf 981886979388637242) (lf 11879678096) (lf 11879678096)) (node (lf 137453652033738) (lf 138002266783818) (lf 137453652033738) (lf 137453652033738)) (lf 3277119)) (node (node (lf 5435957261) (lf 1035930175722176552) (lf 5435957261) (lf 5435957261)) (node (lf 96111964126363120197550110) (lf 125357748158536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012188368994) (lf 675616911664529420) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 774704907143184412)) (node (node (lf 2214830101) (lf 864785693569187884) (lf 2214830101) (lf 2214830101)) (node (lf 57730333745161) (lf 126458467762266) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 11812388886) (lf 2007219) (lf 2007219)) (lf 425991)) (node (node (lf 56628540153895) (lf 1117012562409111604) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436448841) (lf 137999849668634) (lf 5436448841) (lf 5436448841)) (node (lf 3482023) (lf 1071953479478394918) (lf 3482023) (lf 3482023)) (lf 1138772))) (node (node (node (lf 1237127) (lf 112160655638556) (lf 1237127) (lf 1237127)) (node (lf 169328347742228) (lf 900825484362317888) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195679) (lf 16846225512) (lf 123710025195679) (lf 123710025195679)) (lf 3277139)) (node (node (lf 12013707411) (lf 112155823800360) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421881) (lf 8486484170782192386124) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274537) (lf 855780695619387404) (lf 7047274537) (lf 7047274537)) (lf 85771235967004)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 999890383049900058) (lf 8121147447) (lf 8121147447)) (lf 12214951990)) (node (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 16845766688) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260687) (lf 107764488994884) (lf 3260687) (lf 3260687)) (lf 1117018061242564708)))) (node (node (node (node (lf 548883) (lf 1035913683047612444) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 981884780365398070) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 1130496976098770982) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 972881985465417790) (lf 3309861) (lf 3309861))) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 91268592222216) (lf 1859683) (lf 1859683)) (lf 3539307)) (node (node (lf 10134659209) (lf 1035951066443415592) (lf 10134659209) (lf 10134659209)) (node (lf 55531042021443) (lf 1035947767908483156) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098570) (lf 855765297221812244) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94561490010123)) (node (node (lf 11208532131) (lf 918839882200645684) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 137998104739852) (lf 114912724082829) (lf 114912724082829)) (node (lf 9187586568371679461560) (lf 13959299104) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 918844280247222283))) (node (node (node (lf 1597603) (lf 7527091322972686172188) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 864793388674187322) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272265) (lf 1130525563669954602) (lf 15101272265) (lf 15101272265)) (node (lf 3375413) (lf 118760409858116) (lf 3375413) (lf 3375413))) (node (node (lf 1187975) (lf 426024) (lf 1187975) (lf 1187975)) (node (lf 12953559227) (lf 1117002666804412488) (lf 12953559227) (lf 12953559227)) (node (lf 1603338648727093284) (lf 118756383326216) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473785)) (node (node (lf 50031738724379) (lf 819749695819005996) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 119853881704534) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040902862) (lf 122055723565076) (lf 16040902862) (lf 16040902862)) (lf 1116987274648551468)) (node (node (lf 55528088969221) (lf 5772050484) (lf 55528088969221) (lf 55528088969221)) (node (lf 7449731147) (lf 16442884116) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 104464611000356) (lf 17248821441) (lf 17248821441)) (lf 112157300195339))) (node (node (node (lf 13221568645) (lf 900805693018800156) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 12482936890) (lf 3691421747) (lf 3691421747)) (node (lf 745549) (lf 1130514569895690302) (lf 745549) (lf 745549)) (lf 3440961)) (node (node (lf 9731940489) (lf 1026926274868150312) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405471) (lf 136352864600136) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526567) (lf 96766418698252) (lf 131407143526567) (lf 131407143526567)) (lf 837755301926486044)) (node (node (lf 12617752724) (lf 918828887621337132) (lf 12617752724) (lf 12617752724)) (node (lf 114912455598217) (lf 125359358771296) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 114359276273686) (lf 2023603) (lf 2023603)) (lf 900819990092513334)) (node (node (lf 88859811120685952352403462) (lf 15033172020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553310987325458780586000) (lf 138001460477978) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 104464745218086) (lf 3178761) (lf 3178761)) (lf 704523))) (node (node (node (lf 9740205138888510980100) (lf 1026906483659014172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65425170161687) (lf 8412634137495366893632) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269275294) (lf 1130525566220091472) (lf 123160269275294) (lf 123160269275294)) (lf 3490135)) (node (node (lf 1220629) (lf 1035940071326973992) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 8486511192379956658252) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738633) (lf 12349177868) (lf 66527500738633) (lf 66527500738633)) (lf 10469212171)) (node (node (lf 14966579351) (lf 9150611975841031946284) (lf 14966579351) (lf 14966579351)) (node (lf 113813212455107) (lf 1130493675550572552) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130791) (lf 13153894426) (lf 16712130791) (lf 16712130791)) (lf 102260219002891)) (node (node (lf 90068884478223274941366282) (lf 900819986669961270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 2007072) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 130854233178222) (lf 3227925) (lf 3227925)) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 774704903452196892) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 981884781439172662) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287348821) (lf 16443031590) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 13557497930) (lf 3309863) (lf 3309863))) (node (node (lf 112711552868493) (lf 1008900880973791272) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 7181459523) (lf 936845488643768328) (lf 7181459523) (lf 7181459523)) (lf 3441009)) (node (node (lf 14563860617) (lf 15301640232) (lf 14563860617) (lf 14563860617)) (node (lf 55531042086981) (lf 1026943867054456916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676909) (lf 9932374036) (lf 15906676909) (lf 15906676909)) (lf 819749699509993516)) (node (node (lf 11476983971) (lf 1026926274868150324) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 138000521592844) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 15972810784) (lf 2105595) (lf 2105595)) (lf 1008916276754251848))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 2056368) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 127556905664586) (lf 3522869) (lf 3522869))) (node (node (lf 1695883) (lf 1008906378532012072) (lf 1695883) (lf 1695883)) (node (lf 12953559197) (lf 1026930672914841672) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 8191291192222633558024) (lf 130307497435301) (lf 130307497435301)) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1646665) (lf 1117015860944044118) (lf 1646665) (lf 1646665)) (node (lf 24696914000) (lf 855766396733440022) (lf 24696914000) (lf 24696914000)) (lf 100064618266676)) (node (node (lf 125905692565667) (lf 126450682986548) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040730831) (lf 137998775877654) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 118758262374436) (lf 3227907) (lf 3227907)) (lf 119856096297044))) (node (node (node (lf 11074183301) (lf 9150485866255372320796) (lf 11074183301) (lf 11074183301)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 794653) (lf 16443277380) (lf 794653) (lf 794653)) (lf 3178821)) (node (node (lf 14026940553) (lf 12885426216) (lf 14026940553) (lf 14026940553)) (node (lf 105565935583414) (lf 1035940071327039564) (lf 105565935583414) (lf 105565935583414)) (node (lf 1108016365787996326) (lf 765688905285763084) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 85767544340491)) (node (node (lf 1302559) (lf 981879282807242796) (lf 1302559) (lf 1302559)) (node (lf 128107668971721) (lf 1035953265735155812) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859795) (lf 91262015504410) (lf 1859795) (lf 1859795)) (lf 1008906378532012043)) (node (node (lf 1035927981061849222) (lf 868404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556937) (lf 138002265882650) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449)) (lf 1117012563684425818))) (node (node (node (lf 13490069641) (lf 981870486714236956) (lf 13490069641) (lf 13490069641)) (node (lf 11437512780695877238806) (lf 981890277923520576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018385) (lf 76974940848136) (lf 53332690018385) (lf 53332690018385)) (lf 3342687)) (node (node (lf 10182836931262867980292) (lf 119852807913512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1153027620231119024) (lf 125358016593996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121032745) (lf 114358605185036) (lf 8121032745) (lf 8121032745)) (lf 112159246352424)) (node (node (lf 53330676293649) (lf 11543593004) (lf 53330676293649) (lf 53330676293649)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 15570108442) (lf 2039929) (lf 2039929)) (lf 1008908577555300359)) (node (node (lf 102266125508746) (lf 918834385179476022) (lf 102266125508746) (lf 102266125508746)) (node (lf 14698569923) (lf 138003608223776) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 13154779204) (lf 3227927) (lf 3227927)) (lf 1106026)))) (node (node (node (node (lf 1204359) (lf 900805692213329948) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 8486511180285328752694) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769431) (lf 1130525563401519142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244331) (lf 15570763880) (lf 3244331) (lf 3244331))) (node (node (lf 6346382602072256233604) (lf 105557411659816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414164371814629418) (lf 8265060189303468556360) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 12349145096) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 14564139157) (lf 16643981352) (lf 14564139157) (lf 14564139157)) (node (lf 97926681115943859833552900) (lf 125351439925332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960551) (lf 91269397528596) (lf 7449960551) (lf 7449960551)) (lf 918828887084204043)) (node (node (lf 8338730055520019054755) (lf 109956800512052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697804) (lf 1130514566540247052) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105581) (lf 882802294994272292) (lf 2105581) (lf 2105581)) (lf 13422878792))) (node (node (node (lf 2483134469) (lf 8043618171436002656284) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 8412634134196832010298) (lf 7449600047) (lf 7449600047)) (node (lf 6107521051) (lf 138004279984232) (lf 6107521051) (lf 6107521051)) (node (lf 3359035) (lf 130856380121176) (lf 3359035) (lf 3359035))) (node (node (lf 927828394321723526) (lf 918836583665713192) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35738356244527) (lf 119860189937736) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 6272559594774731063308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136348502523915)) (node (node (lf 2214830107) (lf 864785692092792876) (lf 2214830107) (lf 2214830107)) (node (lf 48933166948361) (lf 136347495776342) (lf 48933166948361) (lf 48933166948361)) (node (lf 1666396739890462770) (lf 792723704437309462) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125351036878855)) (node (node (lf 1026915284114751620) (lf 119852807929908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978771065200842) (lf 1130517865746268182) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3318163) (lf 8191120071929467584550) (lf 3318163) (lf 3318163)) (lf 9329000532))) (node (node (node (lf 73735) (lf 8265060165114212745244) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 12483117114) (lf 12550824083) (lf 12550824083)) (node (lf 12839366270349736509468) (lf 16846028880) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3195211)) (node (node (lf 1812111379) (lf 1026930672914726952) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1008918473160179788) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 909804095509102604) (lf 57731273498697) (lf 57731273498697)) (lf 1008892087498440732)) (node (node (lf 6375612447) (lf 1116987273641623596) (lf 6375612447) (lf 6375612447)) (node (lf 972891882211803272) (lf 136354743648356) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2040053) (lf 882795691481792538) (lf 2040053) (lf 2040053)) (lf 1116992772206690358)) (node (node (lf 57727112241161) (lf 8264979114614571089974) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322191048) (lf 138004682096666) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 972874287944499242) (lf 3260685) (lf 3260685)) (lf 15033491552))) (node (node (node (lf 352267) (lf 8265123215508996046876) (lf 352267) (lf 352267)) (node (lf 135802505339063) (lf 105560230494272) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287299617) (lf 882780298318970888) (lf 53332287299617) (lf 53332287299617)) (lf 3424613)) (node (node (lf 85771907383428) (lf 7114227752) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 119852807929940) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 7969903243938975268876) (lf 128108608659657) (lf 128108608659657)) (lf 125353654517800)) (node (node (lf 10625756967207516225552) (lf 1008906378532012084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 206716307046488) (lf 11140382752) (lf 206716307046488) (lf 206716307046488)) (lf 1116994971498381370)) (node (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933445) (lf 134701986906148) (lf 5704933445) (lf 5704933445)) (node (lf 3162395) (lf 14496956504) (lf 3162395) (lf 3162395)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 981870486713860124) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 100062672355382) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244321) (lf 1044953872617767000) (lf 3244321) (lf 3244321))) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668568) (lf 90169080578056) (lf 140752589668568) (lf 140752589668568)) (lf 3359083)) (node (node (lf 10256777044239291965446) (lf 704552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 704596) (lf 1613893) (lf 1613893)) (node (lf 136355080093896) (lf 82473304375316) (lf 136355080093896) (lf 136355080093896)) (lf 327687)) (node (node (lf 2886000675) (lf 1008908577555300404) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 1130534357481406472) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812360920) (lf 12751192096) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 12886007872))) (node (node (node (lf 1597579) (lf 10469408796) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 12214681654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769417) (lf 16845717546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440941) (lf 114361960628286) (lf 3440941) (lf 3440941))) (node (node (lf 385041) (lf 125351036878888) (lf 385041) (lf 385041)) (node (lf 1126004373065261226) (lf 1008916274136907848) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1603338648727339044) (lf 8560172030501967134728) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408249)) (node (node (lf 972878684649324680) (lf 1026915279751774252) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907571875973) (lf 868436) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958118) (lf 107762072190996) (lf 1958118) (lf 1958118)) (lf 1026915279751708679)) (node (node (lf 55528357437477) (lf 1008918473160097844) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 137998641659924) (lf 6376005711) (lf 6376005711)) (node (lf 1153058959936815292) (lf 12349374500) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1026932871938015243))) (node (node (node (lf 9463472261) (lf 8486367050803601473564) (lf 9463472261) (lf 9463472261)) (node (lf 105564995944592) (lf 1008908577555513402) (lf 105564995944592) (lf 105564995944592)) (node (lf 1126021967331868874) (lf 138003206307928) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3350935)) (node (node (lf 2214731785) (lf 12482723880) (lf 2214731785) (lf 2214731785)) (node (lf 11732417495893935505438) (lf 126457259802696) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 108203214782563847118798886) (lf 675616912067182604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 85771235524636)) (node (node (lf 1946329101) (lf 105564659515436) (lf 1946329101) (lf 1946329101)) (node (lf 12101532535098593321028) (lf 1117012562409242714) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2056439) (lf 1044931880640380950) (lf 2056439) (lf 2056439)) (lf 425995)) (node (node (lf 88858040197222780681601030) (lf 14630469684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223437) (lf 138000118136858) (lf 6510223437) (lf 6510223437)) (node (lf 3514795) (lf 12349390886) (lf 3514795) (lf 3514795)) (lf 123154362794070))) (node (node (node (lf 1368199) (lf 85767679016988) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 16846274670) (lf 123160269373646) (lf 123160269373646)) (lf 3490133)) (node (node (lf 14161191059) (lf 112155958018088) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 9150566957436944203852) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 11812306956) (lf 8121032805) (lf 8121032805)) (lf 1116978478555529244)) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 50032947060803) (lf 1130485978969063432) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798679) (lf 11408850970) (lf 7986798679) (lf 7986798679)) (lf 900822189115768890)) (node (node (lf 58827831877675) (lf 864791189650931766) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 16845832224) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 1507504) (lf 3326223) (lf 3326223)) (lf 15301927012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469310492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 12214517814) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104422856315822162) (lf 138000521805862) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3162407) (lf 13154844740) (lf 3162407) (lf 3162407))) (node (node (lf 81000834017446539126980612) (lf 837764092583575592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526455) (lf 8486529200181396406336) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 93467615510536) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 12416376981) (lf 15033172008) (lf 12416376981) (lf 12416376981)) (node (lf 46734412161093) (lf 119853881704532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098538) (lf 9932324884) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328546860)) (node (node (lf 11476967587) (lf 105558753935412) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 137998104789004) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854496202495295672) (lf 14496235552) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 109960223162440))) (node (node (node (lf 7158066364012550996100) (lf 819740899725983772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 8265006138411358617658) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711950553) (lf 1130534359763107882) (lf 16711950553) (lf 16711950553)) (node (lf 3391797) (lf 127556503011396) (lf 3391797) (lf 3391797))) (node (node (lf 1302673) (lf 900819985864507432) (lf 1302673) (lf 1302673)) (node (lf 12685107373) (lf 13422461000) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425541) (lf 122054918258696) (lf 128108474425541) (lf 128108474425541)) (lf 3506553)) (node (node (lf 85231410240267290920763402) (lf 8043600165833586163756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026930679425286276) (lf 1117012562409111638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040902862) (lf 127553281785876) (lf 16040902862) (lf 16040902862)) (lf 1116987274916986924)) (node (node (lf 29140078338053) (lf 119852807913524) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449862223) (lf 16845537300) (lf 7449862223) (lf 7449862223)) (node (lf 141303889002688) (lf 107763145932836) (lf 141303889002688) (lf 141303889002688)) (lf 13690830855))) (node (node (node (lf 10000375941) (lf 900805693153017884) (lf 10000375941) (lf 10000375941)) (node (lf 3959857203) (lf 12482953274) (lf 3959857203) (lf 3959857203)) (node (lf 745501) (lf 1130522266477199422) (lf 745501) (lf 745501)) (lf 3473729)) (node (node (lf 11879456909) (lf 1035933474257109032) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 981896874993287244) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365787996386) (lf 855760899175301132) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 900805696441352220)) (node (node (lf 12617752716) (lf 8412634126500250615852) (lf 12617752716) (lf 12617752716)) (node (lf 128107668906181) (lf 126458870415456) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056419) (lf 118757322850326) (lf 2056419) (lf 2056419)) (lf 100064886947894)) (node (node (lf 127005875298467) (lf 1117018059967332404) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912858317001) (lf 138001863180314) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 8191210143922015158310) (lf 3211529) (lf 3211529)) (lf 1026940571136852058))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047972892) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 8486421113790339317824) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610177917086) (lf 1130534362313244752) (lf 122610177917086) (lf 122610177917086)) (lf 3293529)) (node (node (lf 29139004465171) (lf 1117004865827602472) (lf 29139004465171) (lf 29139004465171)) (node (lf 869299194305118384) (lf 9150593979034708475980) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738601) (lf 972878683977744396) (lf 66527500738601) (lf 66527500738601)) (lf 10470121500)) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 13556596762) (lf 16712130743) (lf 16712130743)) (lf 102263910203450)) (node (node (lf 90068884532267569981440010) (lf 8265042165009354391606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 2056224) (lf 5839151171) (lf 5839151171)) (node (lf 3277077) (lf 882809992380973118) (lf 3277077) (lf 3277077)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 8043555121041219354652) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 9150566945342316298294) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603593) (lf 16845684774) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408169) (lf 13960151120) (lf 3408169) (lf 3408169))) (node (node (lf 95118293049477) (lf 1026915279751708712) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 1116998268758081600) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181459491) (lf 972874285662797832) (lf 7181459491) (lf 7181459491)) (lf 3457393)) (node (node (lf 14564139159) (lf 1117019159478976552) (lf 14564139159) (lf 14564139159)) (node (lf 55531042021381) (lf 1035951066443415636) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906480301) (lf 909808493555613716) (lf 15906480301) (lf 15906480301)) (lf 837764092583575563)) (node (node (lf 12013854883) (lf 1035933474257109044) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 138001058463756) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 792724804888477732) (lf 2056429) (lf 2056429)) (lf 1026930675263766600))) (node (node (node (lf 2483101701) (lf 7527109337371195686940) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 900822185693216826) (lf 7449468971) (lf 7449468971)) (node (lf 6376087579) (lf 138002266718282) (lf 6376087579) (lf 6376087579)) (node (lf 3359031) (lf 118761215164496) (lf 3359031) (lf 3359031))) (node (node (lf 1302663) (lf 1035927976698888232) (lf 1302663) (lf 1302663)) (node (lf 12684992669) (lf 109958277021768) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229124) (lf 8560262102494514708488) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3416479)) (node (node (lf 1286173) (lf 837764094328520748) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 15033172054) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 10066542614) (lf 974947) (lf 974947)) (lf 102263909990452)) (node (node (lf 125905692565637) (lf 7114227764) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 16442900502) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 127554355527716) (lf 3260675) (lf 3260675)) (lf 125351037141003))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 696397) (lf 1130531062973005892) (lf 696397) (lf 696397)) (lf 3195205)) (node (node (lf 14027202705) (lf 918844280247222312) (lf 14027202705) (lf 14027202705)) (node (lf 105565935583390) (lf 112157300260940) (lf 105565935583390) (lf 105565935583390)) (node (lf 1108016365720846502) (lf 855760899175350284) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85771235786780)) (node (node (lf 2214846491) (lf 1026915279752036396) (lf 2214846491) (lf 2214846491)) (node (lf 128107132035209) (lf 9150621013826612281444) (lf 128107132035209) (lf 128107132035209)) (node (lf 1859763) (lf 93461307195418) (lf 1859763) (lf 1859763)) (lf 1026920779659116598)) (node (node (lf 126456052375686) (lf 16643981364) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912724066449) (lf 138002668584986) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 8560262118987189125158) (lf 3178765) (lf 3178765)) (lf 14630871130))) (node (node (node (lf 900799099506311300) (lf 1008892084881113116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107957927) (lf 1008911876090396736) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018337) (lf 81372987424776) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 123151745450024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027620096901296) (lf 126457528238156) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 118756651761676) (lf 7047028777) (lf 7047028777)) (lf 9328820264)) (node (node (lf 10625612834976808796176) (lf 136350985551916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 981897982156300426) (lf 1130507969201946632) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1693419988264484952) (lf 15972810778) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1026922978950807610)) (node (node (lf 837764100167843978) (lf 8043699250522946633782) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 138004682096672) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 972885283463430212) (lf 3277079) (lf 3277079)) (lf 868363)))) (node (node (node (node (lf 1335431) (lf 918820090991247388) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 9150593966940080570422) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260715) (lf 15973417070) (lf 3260715) (lf 3260715))) (node (node (lf 7526974222789667537028) (lf 109955995041832) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371814629402) (lf 9150503904843137646664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 972878683709308936) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 14564139145) (lf 837764092583641132) (lf 14564139145) (lf 14564139145)) (node (lf 112713432342723) (lf 1117018059967332436) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449960527) (lf 11812372500) (lf 7449960527) (lf 7449960527)) (lf 94563637493771)) (node (node (lf 1351717) (lf 109956934729780) (lf 1351717) (lf 1351717)) (node (lf 1062962225558880396) (lf 1130517865075179532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105533) (lf 11812503588) (lf 2105533) (lf 2105533)) (lf 13422362635))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 106114751766673) (lf 918836585679126586) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 138004682637422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 127558247841886) (lf 3391803) (lf 3391803))) (node (node (lf 1187857) (lf 102260219002920) (lf 1187857) (lf 1187857)) (node (lf 35738356244511) (lf 9150593976835685220424) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85764591550475)) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 868438) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 91269531746326) (lf 2023669) (lf 2023669)) (lf 125351036878859)) (node (node (lf 125355399856260) (lf 125351037157428) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 1130525562327777302) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 101166882275366) (lf 3326211) (lf 3326211)) (lf 136348770959444))) (node (node (node (lf 188423) (lf 8412634117704157593628) (lf 188423) (lf 188423)) (node (lf 169328347856932) (lf 136351925076026) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 16443441240) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 5570207763) (lf 1035937872303685672) (lf 5570207763) (lf 5570207763)) (node (lf 21475369022) (lf 13690912844) (lf 21475369022) (lf 21475369022)) (node (lf 57731273498665) (lf 1044912086343483404) (lf 57731273498665) (lf 57731273498665)) (lf 1008892084880637963)) (node (node (lf 2080595991) (lf 11543412780) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476249731208) (lf 15435907174) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007269) (lf 11006148634) (lf 2007269) (lf 2007269)) (lf 1116992772475125814)) (node (node (lf 57727112224777) (lf 8486340043499488362550) (lf 57727112224777) (lf 57727112224777)) (node (lf 941365585509941392) (lf 137999715434528) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162383) (lf 1044931881982558250) (lf 3162383) (lf 3162383)) (lf 15033171979))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 12885590080) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179345) (lf 9127067656) (lf 123710025179345) (lf 123710025179345)) (lf 3457381)) (node (node (lf 1237015) (lf 136347495596072) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 123151745466452) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 8560262104693537964044) (lf 136904835915977) (lf 136904835915977)) (lf 126453166161960)) (node (node (lf 10625756967207516209168) (lf 100062672109620) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5436448843) (lf 1130517864806744072) (lf 5436448843) (lf 5436448843)) (node (lf 136905775456441) (lf 107763951239200) (lf 136905775456441) (lf 136905775456441)) (lf 12482723851)) (node (node (lf 164929764409380) (lf 981884780365381686) (lf 164929764409380) (lf 164929764409380)) (node (lf 5704933397) (lf 138000521789476) (lf 5704933397) (lf 5704933397)) (node (lf 3195163) (lf 14899609694) (lf 3195163) (lf 3195163)) (lf 16644137080))))) (node (node (node (node (node (lf 155659) (lf 1008892084880736284) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 1116992771199762486) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704818709) (lf 1130525563267301412) (lf 5704818709) (lf 5704818709)) (node (lf 3277089) (lf 1071984266475061352) (lf 3277089) (lf 3277089))) (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 8412724209487914467392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668560) (lf 792724803009429512) (lf 140752589668560) (lf 140752589668560)) (lf 3391851)) (node (node (lf 12282159251) (lf 14630469672) (lf 12282159251) (lf 12282159251)) (node (lf 42336097181763) (lf 1008926169741606996) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355080077512) (lf 747678904554307604) (lf 136355080077512) (lf 136355080077512)) (lf 1105960)) (node (node (lf 3422871587) (lf 1026922976333217844) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082885) (lf 1130484879725854732) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854497302812360888) (lf 13153894432) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 12885426187))) (node (node (node (lf 1335443) (lf 7084369465202851627036) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7379562422871689527354) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691900407449987481672) (lf 1130514568553513002) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3457325) (lf 127556100358206) (lf 3457325) (lf 3457325))) (node (node (lf 81605370723245044590002182) (lf 126450682724392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1126003273486450858) (lf 1026930672914825288) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13134550210374361710628) (lf 111059801817096) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424633)) (node (node (lf 118759605059720) (lf 1116987273641361452) (lf 118759605059720) (lf 118759605059720)) (node (lf 125907840311429) (lf 16643981396) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902862) (lf 111060607123476) (lf 16040902862) (lf 16040902862)) (lf 1026915279751708683)) (node (node (lf 29139809902597) (lf 1117004865827602484) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449747535) (lf 1130494775867523092) (lf 7449747535) (lf 7449747535)) (node (lf 17249018081) (lf 972878685588357156) (lf 17249018081) (lf 17249018081)) (lf 1035940073541779532))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (node (lf 12886352016) (lf 1026922976333430842) (lf 12886352016) (lf 12886352016)) (node (lf 794715) (lf 138003608961118) (lf 794715) (lf 794715)) (lf 3375425)) (node (node (lf 5435957257) (lf 105558753935400) (lf 5435957257) (lf 5435957257)) (node (lf 11732412989545260630046) (lf 1117002666804592712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608643239) (lf 747674506507796492) (lf 128108608643239) (lf 128108608643239)) (lf 819740903148535836)) (node (node (lf 103914386137229) (lf 900814489111822380) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532535098593320968) (lf 14630600794) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2023651) (lf 12349259798) (lf 2023651) (lf 2023651)) (lf 1138740)) (node (node (lf 88859811084653856798556166) (lf 1026943867054456884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223433) (lf 16845766682) (lf 6510223433) (lf 6510223433)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567)) (lf 125353386082390))) (node (node (node (lf 1122313) (lf 981870486714220572) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 918839882737614912) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373598) (lf 1130517869235929162) (lf 123160269373598) (lf 123160269373598)) (lf 3359063)) (node (node (lf 14161207443) (lf 1008918473160097832) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 119860458373196) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258185) (lf 972874285931233292) (lf 7047258185) (lf 7047258185)) (lf 1116978478823964700)) (node (node (lf 6375858207) (lf 8412724198492798189612) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 137997836304392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 1441818) (lf 7986798647) (lf 7986798647)) (lf 900822184887795723)) (node (node (lf 58827831894059) (lf 8265006136212335362102) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 138001460477984) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 118759605272664) (lf 3178773) (lf 3178773)) (lf 15301640203)))) (node (node (node (node (lf 1106053) (lf 7084324429206577840156) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 8265123229802647207990) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788950) (lf 1130507971215212582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211559) (lf 936856486981271620) (lf 3211559) (lf 3211559))) (node (node (lf 95118293082253) (lf 864785690750451752) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 101166882029576) (lf 7181475939) (lf 7181475939)) (lf 3375473)) (node (node (lf 14563860629) (lf 1035953265466703912) (lf 14563860629) (lf 14563860629)) (node (lf 55530505183301) (lf 1117012562409111636) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 765693303332274196) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749699241558060)) (node (node (lf 12013838499) (lf 105558888153140) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 14898937888) (lf 2056411) (lf 2056411)) (lf 109956800512011))) (node (node (node (lf 1089541) (lf 8264961085922410414108) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 8486367067296275890234) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885001) (lf 138001461411902) (lf 16711885001) (lf 16711885001)) (node (lf 3424565) (lf 130855037943876) (lf 3424565) (lf 3424565))) (node (node (lf 1695889) (lf 918834384642424872) (lf 1695889) (lf 1695889)) (node (lf 12685107357) (lf 981894675970048072) (lf 12685107357) (lf 12685107357)) (node (lf 130307766132901) (lf 127552476479496) (lf 130307766132901) (lf 130307766132901)) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 8264961094718503436332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878448541828) (lf 14630469718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317522337872) (lf 130851816718356) (lf 202317522337872) (lf 202317522337872)) (lf 11543085067)) (node (node (lf 55528894341157) (lf 123151745450036) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 1130534358286712852) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371)) (lf 13690830859))) (node (node (node (lf 11074117765) (lf 8043681221830785957916) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 8265123232001670463546) (lf 3557187603) (lf 3557187603)) (node (lf 794709) (lf 1130525565012131902) (lf 794709) (lf 794709)) (lf 3522881)) (node (node (lf 14026940557) (lf 105560230330408) (lf 14026940557) (lf 14026940557)) (node (lf 105015911309471) (lf 1008918473160163404) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394278) (lf 882782497342177292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918820095219302428)) (node (node (lf 103364630315148) (lf 112161729380396) (lf 103364630315148) (lf 103364630315148)) (node (lf 119310502109321) (lf 15033253984) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 122055857782806) (lf 2056403) (lf 2056403)) (lf 981884783653765174)) (node (node (lf 100066766635142) (lf 15301640244) (lf 100066766635142) (lf 100066766635142)) (node (lf 123709085573325) (lf 2007066) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 114360350015526) (lf 3227913) (lf 3227913)) (lf 1035947770391609434))) (node (node (node (lf 9740205152083120300038) (lf 85769021194268) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11437512784544503578662) (lf 112163071557696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1130534363252768862) (lf 1843297) (lf 1843297)) (lf 3178845)) (node (node (lf 46732801122323) (lf 13690830888) (lf 46732801122323) (lf 46732801122323)) (node (lf 1153027620231151800) (lf 123158993305676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139051561) (lf 107761535320076) (lf 57731139051561) (lf 57731139051561)) (lf 94567328481320)) (node (node (lf 122058542669974) (lf 126455380754476) (lf 122058542669974) (lf 122058542669974)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 13959299098) (lf 16577781943) (lf 16577781943)) (lf 102260353220619)) (node (node (lf 102815948431523) (lf 9150485880549023481910) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 138002265882656) (lf 5839151123) (lf 5839151123)) (node (lf 3162391) (lf 12752126014) (lf 3162391) (lf 3162391)) (lf 15436177510)))) (node (node (node (node (lf 1597573) (lf 774704904928591900) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882133) (lf 1130514568285077542) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 14497022040) (lf 3457321) (lf 3457321))) (node (node (lf 112710479093893) (lf 1116987273641295912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 12885770304) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 1044931879700856840) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 12416360585) (lf 15435874344) (lf 12416360585) (lf 12416360585)) (node (lf 97926090784102505085681668) (lf 1117015860944044116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307430383788) (lf 792723704303091732) (lf 130307430383788) (lf 130307430383788)) (lf 837764098019508268)) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 1062963875027697860) (lf 16442818572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056381) (lf 828753601907441700) (lf 2056381) (lf 2056381)) (lf 1117002667811340360))) (node (node (node (lf 4630585349) (lf 837755298235498524) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (node (lf 6107586635) (lf 138002669371472) (lf 6107586635) (lf 6107586635)) (node (lf 3408183) (lf 127557308317776) (lf 3408183) (lf 3408183))) (node (node (lf 1695879) (lf 1116992771199516712) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 1117002666804428872) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 8781623031379431981064) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3383707)) (node (node (lf 18143888236565) (lf 8412553061706957799468) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 15301640278) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 855766396733489174) (lf 974899) (lf 974899)) (lf 109960223064116)) (node (node (lf 94569074278532) (lf 136347495596084) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 16845553686) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 7010528451209908797478) (lf 3285391) (lf 3285391)) (lf 9060565076))) (node (node (node (lf 13221798021) (lf 918820091528314908) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 696349) (lf 16845979722) (lf 696349) (lf 696349)) (lf 3342661)) (node (node (lf 1204243) (lf 109956800512040) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 1117004865827668044) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908841) (lf 882782497342226444) (lf 1908841) (lf 1908841)) (lf 85770967367708)) (node (node (lf 2214846487) (lf 1035922479140995116) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906121) (lf 126459138850916) (lf 128107668906121) (lf 128107668906121)) (node (lf 1728691) (lf 104457765650458) (lf 1728691) (lf 1728691)) (lf 1035927978913873974)) (node (node (lf 22542605918217) (lf 837769591886659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 138003205521434) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 855780697632653354) (lf 3195149) (lf 3195149)) (lf 1026943869671735392))) (node (node (node (lf 106507) (lf 1026906483659030556) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 1026926274868314176) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 82472499068936) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 10537312403) (lf 125351037141032) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 13691076684) (lf 5033730115) (lf 5033730115)) (node (lf 66527500509225) (lf 127552744914956) (lf 66527500509225) (lf 66527500509225)) (lf 125351036780551)) (node (node (lf 10625756950164884652048) (lf 100061195714612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 981896882577490058) (lf 16442785800) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161192) (lf 96768029392928) (lf 206716307161192) (lf 206716307161192)) (lf 102261695397895)) (node (node (lf 102266058326154) (lf 8265060179407863906358) (lf 102266058326154) (lf 102266058326154)) (node (lf 119860928987282) (lf 1130494776941264932) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293463) (lf 1044942877501489220) (lf 3293463) (lf 3293463)) (lf 1138794)))) (node (node (node (node (lf 1597575) (lf 85767544537116) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332425) (lf 138000521838634) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 1044953873154637912) (lf 3309867) (lf 3309867))) (node (node (lf 7527046280383705464964) (lf 112155286732840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414162721943142426) (lf 112163608428616) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 1044936277747367944) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 101165137297544) (lf 864785690750517292) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907571876035) (lf 15301640276) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960495) (lf 1044931880506163220) (lf 7449960495) (lf 7449960495)) (lf 94567328809004)) (node (node (lf 55528894275619) (lf 981894675969933364) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062963875027648652) (lf 1130525561656688652) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007277) (lf 972874287541846052) (lf 2007277) (lf 2007277)) (lf 112155823800331))) (node (node (node (lf 2483200005) (lf 7527136358968959959068) (lf 2483200005) (lf 2483200005)) (node (lf 105564995944592) (lf 112162668904506) (lf 105564995944592) (lf 105564995944592)) (node (lf 137453853434066) (lf 2007224) (lf 137453853434066) (lf 137453853434066)) (node (lf 3473723) (lf 8191327260602071187536) (lf 3473723) (lf 3473723))) (node (node (lf 1140957193) (lf 981886979388424232) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211759) (lf 123158724870216) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 85771235426332)) (node (node (lf 1946378261) (lf 8265006130714777223212) (lf 1946378261) (lf 1946378261)) (node (lf 48933703852041) (lf 123159932829786) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056437) (lf 93468555034646) (lf 2056437) (lf 2056437)) (lf 136348502523956)) (node (node (lf 125355869642884) (lf 704564) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750412361) (lf 16844587034) (lf 53331750412361) (lf 53331750412361)) (node (lf 3416479) (lf 11812519974) (lf 3416479) (lf 3416479)) (lf 1106004))) (node (node (node (lf 319495) (lf 8486421093999130017820) (lf 319495) (lf 319495)) (node (lf 169328347856916) (lf 7527172407557188288576) (lf 169328347856916) (lf 169328347856916)) (node (lf 105784551419033653416149022) (lf 16846143582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178833)) (node (node (lf 1812127763) (lf 1117002666804314152) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 8265123241897275113548) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 8560027917512914272268) (lf 8121032807) (lf 8121032807)) (lf 1026906486276390940)) (node (node (lf 4228112411) (lf 11543429164) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874296242312) (lf 136354877866086) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8121147495) (lf 765703198936973338) (lf 8121147495) (lf 8121147495)) (lf 12214255623)) (node (node (lf 1333122667058085924) (lf 837769593363054646) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1008921229322190992) (lf 137999849668640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211535) (lf 114360618450986) (lf 3211535) (lf 3211535)) (lf 125353654567012))) (node (node (node (lf 1155211) (lf 8412724189696705167388) (lf 1155211) (lf 1155211)) (node (lf 105015642841255) (lf 1008911876090413120) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490641) (lf 1044909887320227848) (lf 141302345490641) (lf 141302345490641)) (lf 3539301)) (node (node (lf 47832447049751) (lf 688168) (lf 47832447049751) (lf 47832447049751)) (node (lf 15235326147) (lf 125351037157460) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 675621309711040532) (lf 136904835899593) (lf 136904835899593)) (lf 9329000488)) (node (node (lf 1335331) (lf 12214255668) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 1130522262853320712) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956185305) (lf 1441824) (lf 141303956185305) (lf 141303956185305)) (lf 12483387450)) (node (node (lf 164929764409356) (lf 1008906378532257846) (lf 164929764409356) (lf 164929764409356)) (node (lf 46734814781461) (lf 138001058660388) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 15570698344) (lf 3244315) (lf 3244315)) (lf 900805692213231644))))) (node (node (node (node (node (lf 286739) (lf 1026906483658653724) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 12214501430) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 1130534359360454692) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195173) (lf 12752191550) (lf 3195173) (lf 3195173))) (node (node (lf 80999653353768227677749252) (lf 10469851164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 8486511185782886891584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589619408) (lf 828753600028393480) (lf 140752589619408) (lf 140752589619408)) (lf 3441003)) (node (node (lf 819742003734659206) (lf 1026943867054456872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734143692867) (lf 1026940568519524436) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 765693303332225044) (lf 61030076604459) (lf 61030076604459)) (lf 1138728)) (node (node (lf 6644097059) (lf 12482723892) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323595) (lf 1130485979237498892) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445854497302812229816) (lf 1044942872669356064) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 12886040640))) (node (node (node (lf 1597587) (lf 7379517370382741323804) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 7527136375461634375738) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930377) (lf 1130517867088445482) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522861) (lf 114362363281476) (lf 3522861) (lf 3522861))) (node (node (lf 1187979) (lf 136347495333928) (lf 1187979) (lf 1187979)) (node (lf 1126004372998078634) (lf 109958277005384) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1603336999258325028) (lf 114358336749576) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 118759605043336) (lf 11543150636) (lf 118759605043336) (lf 118759605043336)) (node (lf 1026932878649893058) (lf 1026940568519524438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1958094) (lf 114359142055956) (lf 1958094) (lf 1958094)) (lf 1026915282369413164)) (node (node (lf 55528894308389) (lf 13690830900) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 138001058529300) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 1044936279626416164) (lf 17249018049) (lf 17249018049)) (lf 1035940073810214988))) (node (node (node (lf 11074084997) (lf 7527172387765978988572) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1035930175722389562) (lf 1466419) (lf 1466419)) (node (lf 745557) (lf 16845881406) (lf 745557) (lf 745557)) (lf 3408193)) (node (node (lf 5436088337) (lf 1008911876090232872) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405495) (lf 13422641224) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777063) (lf 765688905285713932) (lf 131407277777063) (lf 131407277777063)) (lf 819740903416971292)) (node (node (lf 10537304204) (lf 109962706092076) (lf 10537304204) (lf 10537304204)) (node (lf 128107132035269) (lf 136354072559706) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023635) (lf 104463671476246) (lf 2023635) (lf 2023635)) (lf 837769595577647158)) (node (node (lf 88859811120682653817520134) (lf 1035951066443415604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416017) (lf 16845832218) (lf 5436416017) (lf 5436416017)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707)) (lf 1106006))) (node (node (node (lf 9740061023700435124228) (lf 1008892084881096732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 1130525565817438282) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408215)) (node (node (lf 945853788350218387) (lf 1026932871938015272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115557171377) (lf 8412724216084984234060) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258153) (lf 1044931879969292300) (lf 7047258153) (lf 7047258153)) (lf 10469212167)) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 137997836353544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 1507354) (lf 7986667575) (lf 7986667575)) (lf 918836583665713163)) (node (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 138001863180320) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 127555698294888) (lf 3195157) (lf 3195157)) (lf 1117019160754192486)))) (node (node (node (node (lf 1138821) (lf 7527046286976412385308) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 8486484158687564480566) (lf 130303739125925) (lf 130303739125925)) (node (lf 1777753) (lf 1130511269750145062) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 972885284000301124) (lf 3227943) (lf 3227943))) (node (node (lf 112710479126669) (lf 94563637493800) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 1035933474525855808) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 11812274184) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 12416376969) (lf 1117018059967332392) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 14630469716) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676941) (lf 855765297221861396) (lf 15906676941) (lf 15906676941)) (lf 819749693805658123)) (node (node (lf 15235063971) (lf 1008911876090232884) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056379) (lf 15570108448) (lf 2056379) (lf 2056379)) (lf 109960223178824))) (node (node (node (lf 872488965) (lf 8486322014807327686684) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 864793390150582330) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007624) (lf 2007216) (lf 136354476007624) (lf 136354476007624)) (node (lf 3473717) (lf 7969930296323065118788) (lf 3473717) (lf 3473717))) (node (node (lf 1302667) (lf 100061195714600) (lf 1302667) (lf 1302667)) (node (lf 12953559213) (lf 1008916274136924232) (lf 12953559213) (lf 12953559213)) (node (lf 128108474179749) (lf 130851011411976) (lf 128108474179749) (lf 128108474179749)) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878649892996) (lf 1026943867054456918) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 24696963176) (lf 82465519779862) (lf 24696963176) (lf 24696963176)) (lf 11543863340)) (node (node (lf 88255274378863047984037892) (lf 125351037141044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966989007) (lf 137998775828502) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 114360215797796) (lf 3195139) (lf 3195139)) (lf 9060401236))) (node (node (node (lf 13221601413) (lf 8265042150715703230492) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 981886980462428218) (lf 3959873587) (lf 3959873587)) (node (lf 794701) (lf 1130534361105285182) (lf 794701) (lf 794701)) (lf 3547567)) (node (node (lf 11879456905) (lf 1116998268757737512) (lf 11879456905) (lf 11879456905)) (node (lf 864796144299327646) (lf 1026932871938080844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1108013067185963174) (lf 9395453964) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 85770967351324)) (node (node (lf 103364630315148) (lf 94563772039212) (lf 103364630315148) (lf 103364630315148)) (node (lf 128106595131529) (lf 136354475212896) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056371) (lf 127553416003606) (lf 2056371) (lf 2056371)) (lf 1008906378532012039)) (node (node (lf 126455045701766) (lf 15435874356) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085573321) (lf 2056218) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 118758396592166) (lf 3260681) (lf 3260681)) (lf 119856096428122))) (node (node (node (lf 13490004101) (lf 10469670940) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 105558888316992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 792710509358055432) (lf 6510338081) (lf 6510338081)) (lf 3318163)) (node (node (lf 46732801187861) (lf 5772050472) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231151792) (lf 9150611993433217990732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032777) (lf 8560172032700990390284) (lf 8121032777) (lf 8121032777)) (lf 102263909990440)) (node (node (lf 53330676293661) (lf 1116987273641803820) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 138000521560072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136356019617974) (lf 14496235546) (lf 136356019617974) (lf 136356019617974)) (lf 981886982677020730)) (node (node (lf 94569476931722) (lf 109963377180726) (lf 94569476931722) (lf 94569476931722)) (node (lf 102157552558725185994768402) (lf 138002668584992) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3211543) (lf 972881984928546878) (lf 3211543) (lf 3211543)) (lf 136348770959466)))) (node (node (node (node (lf 1138823) (lf 94568469331996) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1130517866820010022) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 14899675230) (lf 3195179) (lf 3195179))) (node (node (lf 112711552966797) (lf 11543085096) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 918844280784126024) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1071953477465128968) (lf 15369789635) (lf 15369789635)) (lf 3539313)) (node (node (lf 14563844233) (lf 868392) (lf 14563844233) (lf 14563844233)) (node (lf 97926681115941660810297348) (lf 15033172052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999)) (lf 900814492534374444)) (node (node (lf 15235113123) (lf 12885426228) (lf 15235113123) (lf 15235113123)) (node (lf 936861435992506508) (lf 16845471756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105589) (lf 101166882258980) (lf 2105589) (lf 2105589)) (lf 13422362631))) (node (node (node (lf 1409392645) (lf 837755298369716252) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 918836584202731578) (lf 7449468967) (lf 7449468967)) (node (lf 6107586587) (lf 138003608895582) (lf 6107586587) (lf 6107586587)) (node (lf 3522871) (lf 127557845188696) (lf 3522871) (lf 3522871))) (node (node (lf 1695903) (lf 12214255656) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 13422477384) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 5534689831825006821388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 85770966892555)) (node (node (lf 18143888236557) (lf 102266124582956) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745221) (lf 15435874390) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 10066591766) (lf 811059) (lf 811059)) (lf 9060401204)) (node (node (lf 125355869642914) (lf 688180) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 1130514567211335702) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 7453250308979743342630) (lf 3293443) (lf 3293443)) (lf 7114227723))) (node (node (node (lf 1105927) (lf 8043699236229295472668) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 630813) (lf 16443375696) (lf 630813) (lf 630813)) (lf 3457353)) (node (node (lf 1543675923) (lf 109956934729768) (lf 1543675923) (lf 1543675923)) (node (lf 105015844192414) (lf 13690896460) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047274597) (lf 9395503116) (lf 7047274597) (lf 7047274597)) (lf 981870490002604060)) (node (node (lf 4228128799) (lf 94565114216492) (lf 4228128799) (lf 4228128799)) (node (lf 1044953874766045380) (lf 15301689444) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9224480056518695862450) (lf 262170) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064618692662)) (node (node (lf 57727112241189) (lf 8043618185729653817398) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085524113) (lf 138003608223770) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 11812552746) (lf 3244301) (lf 3244301)) (lf 1035951068926492768))) (node (node (node (lf 221195) (lf 10469687324) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 1035933474257272896) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223393) (lf 9127018504) (lf 6510223393) (lf 6510223393)) (lf 3391845)) (node (node (lf 10537312389) (lf 126450682986536) (lf 10537312389) (lf 10537312389)) (node (lf 5570601027) (lf 136353133035596) (lf 5570601027) (lf 5570601027)) (node (lf 136904835916005) (lf 130851279847436) (lf 136904835916005) (lf 136904835916005)) (lf 125353386082344)) (node (node (lf 10625756967207516225564) (lf 981884780365135924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 981897982089117834) (lf 16845438984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307161176) (lf 11006148640) (lf 206716307161176) (lf 206716307161176)) (lf 102263910383674)) (node (node (lf 1417261) (lf 8486421108292781178934) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 1130496975964553252) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326231) (lf 13960085584) (lf 3326231) (lf 3326231)) (lf 16644104312)))) (node (node (node (node (lf 1204363) (lf 1008892084880834588) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 138001058709546) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375405) (lf 1071975470918910040) (lf 3375405) (lf 3375405))) (node (node (lf 7527046286980775231620) (lf 5637570600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9224227824150620029098) (lf 109956934828104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 104462731952136) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 118757323341960) (lf 94563637559340) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907840311491) (lf 15435874388) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927759) (lf 12349243412) (lf 7449927759) (lf 7449927759)) (lf 94567328825388)) (node (node (lf 29140078370853) (lf 13422362676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 1044931881579905060) (lf 2007229) (lf 2007229)) (lf 112159514853452))) (node (node (node (lf 4630683653) (lf 864776895999770652) (lf 4630683653) (lf 4630683653)) (node (lf 12886352044) (lf 102260353433658) (lf 12886352044) (lf 12886352044)) (node (lf 137453853434058) (lf 2056376) (lf 137453853434058) (lf 137453853434058)) (lf 3244351)) (node (node (lf 2214731789) (lf 1026922976333217832) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211743) (lf 9150611991234194735176) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (lf 774704900767711243)) (node (node (lf 18143888187405) (lf 8412580083304722071596) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874249) (lf 125358956118106) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 882802294054748182) (lf 2007251) (lf 2007251)) (lf 136348770959412)) (node (node (lf 30239724216359) (lf 119853881704500) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465225) (lf 137999715434522) (lf 5436465225) (lf 5436465225)) (node (lf 3449251) (lf 1044931881714122790) (lf 3449251) (lf 3449251)) (lf 688139))) (node (node (node (lf 1122439) (lf 918820093004709916) (lf 1122439) (lf 1122439)) (node (lf 1387137825643986964) (lf 900825484228100160) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195727) (lf 16443572328) (lf 123710025195727) (lf 123710025195727)) (lf 3342673)) (node (node (lf 10134659219) (lf 13422362664) (lf 10134659219) (lf 10134659219)) (node (lf 21475368992) (lf 8412697194487219961932) (lf 21475368992) (lf 21475368992)) (node (lf 7047274569) (lf 91268860657676) (lf 7047274569) (lf 7047274569)) (lf 1035913685531148316)) (node (node (lf 6375596059) (lf 981879283881033772) (lf 6375596059) (lf 6375596059)) (node (lf 8560262142083443753096) (lf 16643981418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121147479) (lf 11140382746) (lf 8121147479) (lf 8121147479)) (lf 12214919222)) (node (node (lf 1333122667058069512) (lf 102266795671606) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1008921229322158224) (lf 138000118136864) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244303) (lf 118758665027626) (lf 3244303) (lf 3244303)) (lf 1117018060974129252))) (node (node (node (lf 1400971) (lf 8486511165991677591580) (lf 1400971) (lf 1400971)) (node (lf 100617327796375) (lf 1026926274868330560) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345441489) (lf 792723703497785352) (lf 141302345441489) (lf 141302345441489)) (lf 3359079)) (node (node (lf 10256632915856606773254) (lf 123151745466408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 7114244180) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 675621310113693716) (lf 136355080093924) (lf 136355080093924)) (lf 136348502523944)) (node (node (lf 2617548835) (lf 864793387331960884) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956185273) (lf 127555160834080) (lf 141303956185273) (lf 141303956185273)) (lf 981890281211904064)) (node (node (lf 1351104630041640972) (lf 1026920777310175286) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973385285) (lf 16443015204) (lf 5973385285) (lf 5973385285)) (node (lf 3178785) (lf 15973351534) (lf 3178785) (lf 3178785)) (lf 918820090991149084))))))
set_option maxRecDepth 524288 in
private def p22128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x544057858f026e05cc78d8605052e1a2c60485d903e207dc01780869e37037403b8eff02553c661338c469dff16342fd86b10c023bfc0ba4e9b85b21842615c02f026e021a603cc2b1e0a301a308c0ab048a30c22fac231188d17467878c0a800708e4615400180b2000433786110386001c0018e9a800301642e885f500013c5e1d58c629e2b163450a4f1397be3c145ed4f1181ba056c03c829704ce04ac7728eb90bf91876337861c9d43163c5fd8ea118393c160c58f049e1f01f42c7820703e13c367428ef29d973b2c0524f0b809a0834784c18b03693abe03f8eae9e0f28bc16f4f058b1e01fc10181f29e033b6c0b94eb183123ac277cc29702553bde02c80bd010e01a42e685d69dcb037407f4e95852e079a5eac07903cd18ae359862a978716345d7cb45088e2c8a31dc6b30c752e8602c80c302aa05cc07f86639d72180a30dc0ab048909a61348bc484ef16342c8846308d60f3c24342698c363bdc30d82690a9e150c142861b04ee198c5d0461b8c3609dc5d08119178d186e1228bd50b22034c5e98bbd090e11e45a64277978e09a45de861b02ae3a5413b8bc88c372f142ca80e902922f1c134828b110e2e147678bbf019601f41318f0117923be413d8baf1d5e08f402d8ee517863ad40fb85f304620604345861a9df309a45e3828b122e2f0477c81d51e07043c5b24f01978a16540748149178e09a41458887170a3b3c5df80cb04c609d413b8bc1175e08f402e817f1dca07dc10385f317863ad4345822f0c37186c0f44ecf80fa032c10b8ece945f1a9432442698b2a09a40a48887145e2e8277fc46d08c53bd630e800b0cde16da770c62f0c2b1a5430a4a2f93a216f60778b2284d316f415a8ef5145e25ec5b28663175e03a43f88bc70522288c72e85bd122e093c134826713a22d7c5e0825d0c6e18c45df864f03b63b824bdc5950b22045417646638b2a164408582ec8b87170c33145bd8b7a3972322c58f05c60b422deca23049e245c3228b5f0ac216f44e846458c8a2a541488bc68c8b25ec127864492f725ec1258644850b0a2c14246a58d4e1a9277ec28b05d93bee125825c9deb0b6477a8e5c945f163c77a8a2e9df32f045e4854f0a86163c5d7828904ce3bd44ee4ef785c62f1a77aca23056e2a52322c29b0c730b6c32286389de7092c12d4ef18762149a777cbc30a0e2f42232c46516c93bb61db85269dd703247644e8f831206d25d1c0ab015e3a3a5c2cba31dd62e1409a8b889dd704fc09b8ba097472e8c5de813b17153ba62c78291051e0b42773c0b70a4d065612581949d2b3a545d7815317613b9607f80dd01ae2e82771c1e91d3b029474e86169dc31ab42ba4edf82d611aa76ec58d06e63b5c1bc802f01113b6e30185cd8d3e17320cac25b032a0a6a76cc4bf18c13b5e2c6808106e62e5c1c48c589dab096c769ce850ae93a560aa815b177918ae315825a8bab1ac42ea46758a723a5433a4ed18a322d12767c04d0131183630686b10c2d071602e81c49d9b054c09b80a501123b2e2ed86af0ba53b2603e804301313b1e08481489d8b165402180450299398e1d68e629d870ea462a4ec18bbe029275fc05d182507160c181c49cc701f42c68e629d7b1634235400180ce000407f4ebb808e397a2dac5b501493ae634f85f09d6f17c434f85de8b6b16d42f04eb580ee01e45e14eb3809a06d20d4c6af0bd906960d081a9034a248a758c06304ea0732757c58f032207d274bc58f05c609d416845b58b6a17cc07f460b9d2e182a756c15b01fd3aae27c81ba9d531abc3054ea78d6217ea752c58f045208b4750c07f1d413a8e1168ea1831607d274fc3b308d53a7635885dc9d2317fc0ba4bad8b1e0b4c05c82d9073e05cc0528e910bfd2e7e5d6813700fa2e7a746c54f0a86018403182871d193a6e07f80671d3317b474bc6af0b91179e35885e69d2b1ad434c4e9380fe07c2731c38906e51a160408e628b7316e430841bd8d661a120dbc1b7002606f2748c6af0bb52eb60998135026e2eb45cf8e8f80960262746c58f01660b5a73dc0ab05ad1a4e0318637831207322e0c5c10d2514f62c9854b0a7a011c02484b88b7f1a942df86910a5d18d600a80290369171e02483488b8b171431b45bd853618e431d85c70b7a18a4350863504b615d40eb826c832b39ec31c4193832606542ab4e8b85620f822e1c5c30d553a26047839c9cf339e431c4e8784ba3a163518e838d6618aa740c6a50b7e192416d46658cca171c35085768c8b171c32241b9809a06e273fc2dd04de39f632286338d6a18ca73dc6b50c5138e620b8e388d3b1a7429c4e798d6a1a8273bc6b50cc939d62c782a10546095c0f7462d8d4e18b21f0c08f02950f661ec80ad07c1009e0088027065139ce0c6818b1cd939c67368e6f80fe062c0f7458b8b4a162a152c58f05560a92736c58f054939ae15785a29cd302c405a802a9ccf06340c785569ccb02045bf8e6387660dda730c5a70b15397e02f835300e539762c78a589cb7017c06780729cb3017c1a780729caf16442434e5588fa168a232cb7908762dfa231c465016e118a1a4c05f01a20d240394e538a26153429f8e518566168a727c2b10b4539362ba84a31c971a8c33bc6b30ced392628985a29c8f038c0a44e45879e0f5c05c4e438ac215da720c24f056e0a6271fc1c103b9) (ReplayFast.packedGroup 6 0x6c2a78543021e0a0c08349d781462dac5bd8b6916c208d401c837d018210ce765808a800f001c0b2861102ba311a0b2c43317923bb40b244339dda2f92098c43b1746099c60c4007988e315461181310c22153c2a1800705120a5c2c6858f0872293c4eb850718360e7e1338bb482632f3c0038c2318023ad46238eed0a4e0a5c75f843318aa0e7c21d8ba318322fc409880dd04ce031c2da40079846301c3088007188e31542c6846b0bf70a5c2c789dd181a31b2003cb77000e043c6204007980e3ad46118b9f075e30046238ebf073e02b42c6858f052e316421c8a4f0a0e2fcc06380a50bba1ac42fd8617000d2e7e62a8c5d08762e7a29ec3530a0214f40394b7781462dda603cc070a4d303614b843b0865302e0518b67018e2dea600cc01046208bc6064c0198023082603cc23180e0b0a604c43b1889301e2c883b7014616541768f030146301c0878b72980f028c14b810f08ca10ca2f5c68b0bd5300611a8c088147028c5e7416582ca2f5a2f6c6970c9e193416f42c18bda0b02320c37907b5028e0518c3082630edc1d88c688147028c3208130886716342c78a508263311c0518eaf086616342c7813118452f960ae815f18990d8e1dd859108ea12141b14bbb97ca08c45ef43638b1a2cf2051cbbb0b1e028c1b14bfd88ea2cf25f3c15f02a62fc22efc39f0a4d04be09b85de800f001c0974be380fe02e21b9c08106e52eee5dd8c46978b14645a04bbb886616342c78c1314a20a5c6118f05180207544824bb798123c3c5c74bb18a4e318a5d5c0a51d6e04025d3c28105ad2e4e2c6837781020dda5c6c58f13bb141c52c46598a0e27722facb9b1e1e309a219c58d0866028c74f843918a9000613380008be331541d08ef118b110ce2198c5c86c70b4c1718c3e858702b4122416d98ca16442c7848517da11d452940fb876a149a051c0b702da02f406280a317122f4c73185270cb1028e0b680c301f62f840518e9717c5028e0b680c3017a2e2c0628bef1cc62fb407d8eaf17be3b9c5f985070b1a163c5f280a3052e0bd45278be706c60e4451d40a382da030c05e8b8b018a2fbc7318bed01f63abc5ef8ee717e6141c5f080a31d6a2f945c9829717e205a45d880dd05862f6c0c482171d650b0e02c803303023bd40f5416d979e05b42fa8ee7016e0b0c6318beb06ce0e9409b8ed685872e3407d816d02d60b0c6188eaf1d6a054402c80a50bba1ac430b8c47052e17c25cfcc4703cf16342c78131852e2942003cbf3189e2e7c14b81f70262001c0f345e38bc602925d1cbbb08762eda2fac16902d603ec7578eb502a22fac77f8ba2858717d41614ba3976a308c62380dd1df117c60998beb026a04dc5d58b971d9e2e8c2f88c00971b03ec161ceaf184505b61618c3101f605b4320ce97187d0b0e07d8bc51d5e308c75a815100b2059c6238297046202945d385dd0d6217ec30b812b000e079c0fb80fb1d5e3ad40a88059014a17843458641186202ac5c682c2978b02dc2938f1718b92e9e07d8eaf1846059c62382311d6a054402c80a50bc21a2c3208c4704620a5c1618beb0b22163c09a816f14a6120c089810d174d17c60c085f0978702ac1204b8d85b208f232cc0fb1d5e18465e18eef17b1177e2c6843b10f5000e11880028757141c21c8a4e86cf3b0c63141c38bb6029207dc0b70a4e03ec0b381c305df0bbc11b823918190bbe60d8235189d070e631861118ba2ff407d8b8d06ce2f1432c8c0b05de070c0ea8ea085df05fc75041c38756054402c8077014a177c34f860f0b2216540b382ef0386098c6238c15180e17b260ac58d1506301e21d8c3286cf2e341b38bc4971b2f3c1d58bfd02a2016403b80a50bb61abc2e48367171a2f742e88f12971b0eac5fe815100b201dc05283670cb2176c35785c90ba602bc2c78c07171a10ec61281f11e1e07dc6158b98971b2ff461185950b1a3c3c782814b10f604dc2e88b8c980f16542c68c15181210ec787814b171e04dc43d4659816e02bc2c6858f06ee00a40fa8c2286cf0eac5fe815100b201dc05285dd0d6219642fd85db0d5e174c07d8167016e02bc1b38c070776398c5f58b97026e3b72603cbeb0c2203ec2c88485015e02dc0b383ab02a2016403b80a50bba1ac42fd86590bc21a2c32083670bb61abc2e9858f188e0a5c1618a5302de11d476e436780ee0eac0a88b93180e312421d850706cd301e2c6858f052e10cc5284b938b1a163c5c98be497fb03ec0b386110b1a163c06180bd018a2ef45f28bf117e62f845c58bef1e1e398c5ef8b9397da0a5c283843b149d03ee07d8bb486cf0d9c004813902591a6e2a5854309a5184607d8169176903ee07d8bea8be71acc34d85388be307dc0f345ed8b1a163c78a82b714a10b062c68a8281f73a6c07d8c1318620b041318645187d0b061608bc5178e0b8c30842c182a2030c02c80dd1dca2e842f68133026e1abc30885c90ba230c417182c08ba301640ea803300cd0b065c98ecf17f903ee62385d11e3203ec2a7854305123a6c5e78151018608d400081d5016e01642ca858d0b2201dc06e8ee5174217cc2f8868b0d3e18442f0863f05de02941608527052e04a4603851b1421174678c80fb02da3a6c0a88059178230347728f1b0be22e3c34f863f0ba23024118829705813c6678c8c129e372f0403b8e9b0186)) (q (ReplayFast.packedGroup 6 0xd8e31782f18d2a1892175c513044909de13b8137026a32fa13bccd90276344a134c15d04d2198c0b9426982ba01741338ee483cb183c34f863e82a30bc42cd82ea814b16540a88f0f029602941b18268814b000c052858f05ae02dc293869b18c616345e280030b1e029416b816b0c8a07920a8c15104d2000c05286450b1a2d14001858f05ae05ac6044151814a000c322858f05ae02dc60f85071761029600185950a9e150c1d58e8d050e059c1dc80cf014a01fc78781eb0296004c0848073170a044413b815103cb30245e341518b1a21ea052c3b90a86153c1d5828702a202940f243638b1a2d1472e8129110d07962ca814b02122e144434151819e000c2a1854f050e3a342ca8151019e01f402185950a9e152c2a68217021201cc0cc8149020a00ac04d831b060102960528eed18c6141c61140a58b2a052c1dc85430a9e0eac14385910b2602945de8bd70c222e24778839917a6121423a837d06c62162052c3b90a86153c1d58287014a16540a5858d03ca10ec36b836382122e120f2c0b10a4e0d8a052cbeb00062f9c1dc85430a9e0eac14381671d1a119400185430a9e0eac14381671d1a0ee40678595029601ec2c6858f183e141c6318ef1014a3afc0848b85107207945d64465819e2f9c03d843b183230a45ce805d045e04dc05f8bac877305f41d5c0030b1e0b8c30d82d2873f1abc2fc436781ae03fa1b1c3b918510d26145824483d7163c0fa417d81462dc2097c0cf0489000e0018bce800f131c2914003800630b40018c33000e000c09781eb02f90b060c481ba83d70a5c5c68c3a82fb3abc60e416d87420ea46354165815602b4235412f800e000c75780630a4e02c405b83b707560d22001c007014604bc0b68b7302ca05b40518b7302fa000a0b6c12f000e028c0b68b7902ca000c0b680a302fa2de20b6c12f0006001c0b6817d02cb033c75785950b22164c122824105da11940b2822a82fb033c2ca858d0b2209141cf82ec82db3abc051858d0b1e2e0c1b38b6c825f3bb400140a5814a2fbc0608b8a814b031c05f8b9a8007311c0038eaf0146000c5bc8c67184a033c14b80a502da09140038eaf184a2fb40518b790b2a16442c982ed02ca11945cc814b0456300c09b81f9102d02966338ef102d9000e00380a5025e033c12280cf17ca3abc75a85950b22164c176846500060594115824082cb033c031854b0a86010c039828b06a6132c0e940038bb605f45f880c70742164424280030b1e05940be8c6d18520a5c28381810eea3a740f5417d8b2212142c6843b181a2ff45ef40a5800e3abc77882c1019e09147578ef106c6177c0be853d01490d8e1188bbb1852309c21d83628a7b3abc29e85db98d23034613453d9d5e031c5ef8c0d17e105f62c884850b1e308c62e8c5917d60a5c23a8770814b2f947578eb502fa02920b2c58d0b1e2fdc6028bdb052e10ec0b2417d8bba1ac430b85db0d5e19742ca859105da11940678ef11d5e3ad403185930a4e090405881f70456020c021807312f60a2c1988149039a026c0be83791d2a17d45ef8c2908ea0f22232c063051618da160c0a316da0a5c160443980be011c03943b98a0e31b2003c007186107c603f85950b26163c75181f08757028c2c6859116de2f8461b80c9087602e41d8848517fa30d21bfc5e101490d262ca814b183a0a5c2c6858f17c22e4461b8137087620e20a8cec71d9104c60518b6e800f163c00380af02a204c45e48bd1178201ec02e82351dce18445ec8f051e1e07c40fa83a9177e2e240fb801300720d2421980bf17790d260518b6506fe0df45e5834917a5079e02e8f10825f028c2ca846516fe2d9c0f38b6d1e1e052c0978b60873f046c243846285df10a424342c18b221214051858d0b1e11945bf8b7b16ce059623a8a4c8263311c62a8131000e02dc29385430a96134c05580b30b2a153c0b2828918c60bbc787814b0582304c1cf8b770a7a3b621cfc58d0b1e276c5078129105d0bbe17782c1873e304a0b2c543000e16542a7859102d22ddc087828305da3024160413198aa001c05b85270a8616342a7858f02620a240b280831e1e318c177839f176e0d9e14b83aa85df163c61182970cb105962ca85930732052c0b28c17171e2f741be813710c105962c98399073e0ee2098c007016e149c17783671d7e01dc2ca854f0a8616440b48b770bf6308c782810f05060bb4160843b180a31a45f88f0f173a0df406080391d99001e5e78c4702ca0bbc2c7800700fe07d400d854f0a8617c4144813113ae31542c98f0f07323c1403b83671d7e078421c839f176e305c5fa837d018200e47668bdc88733c3c1dccc59172e0df44fc413198aa163c003807f03ea006c787816516ee033c2a1854b09a602e41dc853d0be2153c14480130b2a163421c8131058201cc4bd8e45029a2cf4228887a8873150c2a584d31826163421c8a0f1db2318a4ebc0d3075e02e22f8c58f000e01fc0fa89dd16ed05965e78c4700ee0594778800700fe163c0f881f703ea3c3c7828ebf0be2275c4ee8c551dda150c2a782890a4e02b42c98f0f1de20e642c7807f03ea006c00981e10b2a16342a58a4f18ba10ec160852300e6133c78a897b069e099c0a68ba5181e2edc60b813b0706215a527c593073216345d18bb9170e0df457249d78146275c5bc49dd804a) (q (ReplayFast.packedGroup 6 0x30ac37742778d861c5461f8c1b0522308c3a38c210d920abc2b0807d00fe008433b81cd0dde13c461586a90c2a170413b819b0eee08a417181dd17fa30641338c25026a04ec66147778a221ddc600877284ef3084364808100fa01fc11182e3182a30643bb827709e2141c2974c3f9842301a399c24904b91b0e1488c230d861d1c37785610e6630de0cf8249186e096a61dc62d1de5306603e8c1917f930ce0fc8ce08d8f11a421f46c38522308c6108c330d8e1af43618561033e3bcc61bc6310d5a30aa619cc21180e30ca61ac48d094530ce60a81e30fe9305603f8c15186604dc09d8d0c9867305403e807f197204d46684c2d815e020416b8002985713c42ba4c2989ce128a613c4f703751d2e36384550e95309667e8cb7026e33fa611cc210f771b9422a87ba98430ac45c34c1f801e00840da4c199832099c67e8d2f027e330260ec4e70e01306e057801f020d306603e8d511a0a04fc6624c1796fa08aa60ac07d00fe331c6a9813f1a0d30062468c009827029c1224c0f801e00840dd4c0189c6128a5fec07d17fa30022e2c5610b892ff65fe8d0f0276334a600cc011aa9171613785770b8a1ab2606c62505e530261ef8398980f007c00780f8980b03bc3994c03814e0902600cd09027e332a5fec135026e32ea5fbc04f01392fd62ab81971cd92fce0c481ce97e32ee4159809a97df01ec1d381c288e711cc23c8cb097db032c103809c83e7080c0c581f297d7138c2548be79c9615d2253c48d094d2f962e086a88257056c06e812a8d3f00fc34f4bab80b62eaa5f0c4af03752f7e02a802a97bb06040fc8bd497b7126c5ecc56d0aad2f5e0568526812308ec1578513012208a204fc4b90a1e144404f4bd3858e094414f4bd1812e053a5e5c483090a10a41ed4bc99792229c27389ca979313c427188a2978b2f141794bc78856162a5e2c9d7090d2f0624584a2977f10ac2414bbd8d12189c0fe4bbb8522161a197c64f0d0d0c9e1938015065d2ee6066809c976f0be41944bb58b06151425a4bb18aa612e25d6c07500f207f232ec551096a12cc02a82fb0651187e32e861e974b12640154ba38d4615da1dcc55b07712e7e24c849700552e7615585a2973728bc16e463d83fa0bc431e4b99823205225cbc24b05392e4603d807917192e3e3528686971b12342864b8b802206d25c4ce8b056202e45c3c07d02952e161b9837705f20e725c1c05103752dfe01b805b017e2dfc1b38b818352174a5bfc13f010d2df62ad81ba96f737e419c8df096f3010c04d4b738a260e6a5b8c42909012dbe0678b6d809239625b5c16104ce03fa045c0c100760e0c0454355808e0d5403946098c1216da5b4c2e316c92d9e17e832896cb034c1224b6385ce168a5b0ce7d05b5293e16982d5055a2772526c0d307b5283e14b815d025527761288e6c93af05ac4eb40df81be041a4edc175011225ee2ea8600907317a42eb482f9db605d23bac39f025919fe2e685e91d7219fc034477184960a6236bc0d11cbd1ad6195850f073105ce2f285ff01e205cc359c25b0d633a0c32382da8d5f11e40ba42218442087c2d146a783863a4234fc40301e51a7673981b48d3704cc07c469981e617ae2f585b28d2b006c0da42278a7218a2111c2270b42088a345c4af0655176606e81530bae174c2ec8eb9073e181407f812b02e6098c14a82d9059d19ee043867b0bad1a0e25781b68d0303341c8809c8cff03cc209810085fb0bf417d85568c7f019c74c863e8cf7173403346798c323ae431f443380ea10ca339c0791d2919c603a8ef686cf05541b3466f80a206d2336c58d1cc901ae02c806a80cf0164033406980b201a2036c05900d904ae03b812a811701d404541e980f207a2096c0770259021e03a8086838f01740e341c980ba0722080c05b0201040e02d810281ff016c07f436580f60d92044c075011119a6353869c8c9f1a9c33c46218d6618822d8c69f0b6117a634f85e883871abc0e145ad8d5e16b2326c64f0c9918c632786308c4f193c31346638ce619a2330c6950d01195e34a86568cbf1a5433d45398d6a14e232ec6b50d05196635a867e8c87190c33846558c86197a329c6430ca91826337860887df1a2c1f746058d1618122d7c6b10b5d181e35886528b771ac430345398d3214e222cc66d08b10fbe33083ee801716ec00545b78b6e002a2d9c5b3001516c62d8800a8b5f16bc00545ad8b5a002a1d5c0c300b20eaa31fc0dd00b63ab21bec15306f9162e2ac858a8c6f1564730436f81020dba04fc07d013d027603e809c896b156c25a41cd80c607321b8c08106e10dd6040837483a3018c0e841cf80c6073a0e9c06303a507d603f81f483df01fc0f741f380fe07ca150c58f0541160e2ac8582887b163421e443f8b1a10fa220c58d0881041e0308106813701f404d409980fa0262259c55b096512ee2ad84ba896f156c25b44b98ab612e2039c05f00e516162ac85848b1315642c445878ab2161a153c58f054d0a8e2c782a2853f163c14f44438b1a110a052c361014907ae03f81ea8c4b011c72d461781a23aea308c0a31705183e0518b7c8bf7028c5bd45f981462de22fac0a316d917c60518b6a8bc3028c5b445df81462d9a2eec0a316c5176e0518b608a7b028c5b2446581462e021dcc50f0b450eae780806686fb01dc06c81350255) (ReplayFast.packedGroup 6 0xe446928cbd074e342c06185ba8d370cc40008061003a003434d832906f20e141c88d451c2233a40b183a700be326405e80631b8601846a280571b0216ec6b3469b8002347c7098d8108ea017c64c869b1b011f0e2af85768b7703746ab4243848601846a08001048637e420487c688e73a1c2ba4337816616a416a42e7866e3282121c001048616ec23982e7198116ee2cd845b066202d4054848307bd090e030805f0486049226cc06108fb017c09244739d66385419e8e128487000412182e919810d261a48e29068238aa1a4c339067638da121c45b066202d405482431d463adc24183df18ae0cd462842439d36116c2d1848319820cc465882431a520a4472f424388b6018402f8c7b195211cc63a84090f8508561178bdc840b06b413081378d9212a2000c7d919fe3a8423e84871a0a1f6467f8ea108fa028c19880011c2a362c62d80c3026e38dc19d8e291996168c6fc801b05ce08546d8803300c6373c0ec80a900ce17242e58ea90b76090c0bf81f7040a06bc6ef84d9038b08bc0e24215842a19ba09bcea119fe00043ec8d051b16030c62d80631b9e385423e80a3198a006c1a481370ba236c43378b8316f6144475d85a2826f01846a58d8b02aa030c09b434999fe01840008d4b1a0a3a846c581550186018c6e78cc5003639746d885d1026f173c302817905b22d946fc400199fe018402f81251d420d0419c87d91a0a33fc23e80a30662018409b8d8f1a9e38ac62f80c302aa0d2466585a300c2353c0318dd11aa6389411a800103aa3ad46d94ccb816a02a474f43499bfa02a41a441379d420ce43ec8cff08fa028c19880b501520f6c09b8c5116f62d941738e49048104de0548331016a0f6c1bc87d91a0a33fc750847d00363a8c72e838f072204da31fc019001a03e209bc0a30b46018c030813705c20b9c6f68dbd1a8235f46718d9b1aca099c061802f03aa18fa09bc063198236f46be8ce31b36030c01785d10b96175404481371ac911f62d48ebf08fa332a75fccc11bee0cf46fc4ea199fe1f6402f8ea1090e16a46608c8e9d67017c64c4ea199fe018402f8125066202d405483db0fb23a8475b8eb29d7b0b3c64f4eb780be2dd2759ceb300be3adc72a8c8f1d770b9c5b24eb780be02a42898241191d3ad600c800d003619bc15980f89d6702d40598ebc9d5f017c74d81309d5b3b4c3994ea3803a00342ad832a9d43017c6554e9f871e0f6a74ec0a904813a6e05a806300be00745c98e17814a17e26d1c251054133fe67f8d0500be046464c4cff8fb2341467f83351b4611ec70b4da38232384a67fc7d91a0a331470b847b1d2e046467f8e130d37003419880c300c6018400c833f1a8a38646e181550d16368c2e885cf0c0a1a6c0ba4cff99fe383274cc01d001a0cac28783289d2f04646c04e178232385a74ac3db0a1e1412748c6a31d061cca746c2671c4533660318dcf19b23732694cd29067a0cfc71b4d299c660d0471a4d0580be31cc6948d27067e34ac0628d0500c2340c0318d19198a0cc4054801d001a34440aa868b0656345c24f803302fe07542e885cb0b9e16ec30281af02ea07dc0998099197a04dc6854e7f9a0a0cc400e800d065134a602f8d2900c239ae7358e7d866232c2735c47b023d355e09b8d569ccb061c0c285389cc7125425a4e618a0a140c24a84b89cbf02a42828511048139762578b829cb73a0c130468b803a00343454d5780ea00bc04485d70ba6173475c81c300ce06fc07f4839827e20e209dce5b1aae04ec66b4e5b827e04d46674e59843608f26fdc513012e0e726a9c0b305c20b526a8c62b0d45344e0d684a89073022441c80f29a1f1604686c0a9048a378a684c2ad0291341e02f80610239341668283351a45341602f8c7299ff0cd47054cfd8ad60a343a346b384921aca670c0631b793366031805f067a3222669cbc119a31b2412d4ccb96ca37ea3ecc7d9198b11343de44d18a4e13425cec58f1739330e16c8cc097a30acc5e84cc18152091265fc1d51b2d32ee0318cb9892a133a65bc05f193207546d14cb1816a02a41ef4c178b3e305a636c15b02ba39fa635c1f503de094415582a098d30264633c2ad0b45319611781c898bb03240394c59973615e25e9c2a917a53156030805f023d313e2c782a90b4531362d48e6a98930c3c623c48d0941311618684e9094131062718c410cbe128c29985370aea3a1412f4c418c5e1aa412f85350ae930fe3478530984b16840a581490096027238fc4950e3d2ede25a84b300aa2eda611c5191837123c2844c19863a0c8c0154c078cee1f06347852e8d23193c34847778fce1384380474b89e21c1a3a3c5a70b091ad6040807d0046003c35a83968e3f13e42594711834612a2385c081087d1b8601081cc8d8710ac2c346c198421bac22a87c087030f442434277985a306c1488c230d8609dc1c087111842093c2b0871d0d821b8420a871e8dc31c2c07786cd84ba18c4356857687030e04610874a87031d1c01081cd05c630646108c250a260e0460387768703158436e86bd0d9a1b842718c2b091a1a8c35486770b8212841c08530984b0abc03e800f00fe00840dd822a98331d1c1748c0f855e2ff62ad85110b451dde60a8bfd052e30623a3c2af0e2b01f403f82290446144460746c98cbe18ba13bc29118461d1c2b082770d46)))) (q (q (ReplayFast.packedGroup 6 0x35dc6c18d8f0d162da46c283351b1102ce030813504ca02cc07881551a8103c66fb803f0002030c0188331066a0cfc1e281750c06173403381871be21a2c6fe40b3842203c41e2803f067e0cf419a80b304ca000406180e9066202a402b801d001a05640aa812b05c605d4301823d1d722f441b3826306520a4c7148d0f1c5504ae1988001007e09940788335067e04d40b9833d02b2035c661812a82e7017c5bb833100c60bd466c415980be2ddc0308bb31a960b846a7412b806205545d083ab04ce07547108e250d1636a2078c265026a00fc000806300c2384c6e68d4901ae330416c82e31d1a2e82059c265026a00fc00080c301d2018c030805f00ae047408f81591b9a35246b680f102560a5405982d905c609a471140b380c2352401882cf00c235240318dcd018602cc05485d11b5e08f410b81f303ee33c46ee808703ce176471140f182aa035c06180310bfa0e7c2e685e91d7217440788b6b06ce09240b94159881e1adc01f8001018600c41988057067e086c236842b045e1b3c36a86e302b20e8c1f2855f02ea15cc30185ff0d42173475c81c31cee019c2068367037e017c5bb806305eb30446e882e18b021a6a167c1550186173c3028cc502e908be207842b0d9e1b5437183e50abe1994205421b878a1b62108c00101d2341a09ac13502aa01840ac8d4d0002017c0748e6a826b0cc405a80a9026a0f7a0c3cce102f307546cd4135807e0004061803101d20cc4054800d0422180c2e6806702f204d42d08bf1072231540c380990856086c10f84f31cc237f20c3c0a9001a006c5e88241036a0b3a09ac1350b9a030c018805f16ee0cc40318061030e34ec60880d70cfe20bc6e741878186017c5bb80e9066201842e8822f001a006c5be8bfe82f300fc00080c30062180c2e680670c0217541dd80e900c6018402f805702f2053c0c386b7023e103c21586cf0daa1b8c1f2855f09ea15cc35486a10cae39dc1a1840d06160c1c06b82430b5e399466f4179807e000406180310c02175419880b5015204ec0bc864101110b3e67085d11b3509ae006869482f3167c2d0805f16ee33a40bc8ce2842311b401f8001018605d409a813a830f000401f8135027e33a40748331030e332c6768339067633cc67a847b0b02190a0c3c061172a017c5bb85a308fe047a09ac135026602a4006809b07220e240c38210845f20bc08f421180be2ddc1988bcd1ad220bc19c8d6e830f02a4099800d013204d4061803100c6018402b8211043e35ac6ad8d631ad2357c69982f50ba2035c13585ca807f017c5bb8001066202a40308b75193231d406b803f030e32a463d815502023ae4301822f05c2329c16780bf18e2323c41787c706fe3962167c46d00be018463a815516ea2ddc0ba82cf027e20bc63842e188da017c0308c7502aa035c0808eb90c06031c170422f80be018463a8001007e31ec0aa80d702023ae430183311962329c06383c502ea04cc09f8c7100be02a40068099045e322c1038c8e845f031c02f806118ea055406b81011d72180c0318c8900f208bc5d583bd05c32d8c0ba4243827e090a135c079030616ba121c0bf0111061e3d7805f080632841988e9900be2dd45bb83a7191d00fe00080e918aa103c3ec842b007e000402f87d90486329c63d80c700c231d40aa846d01ae018c644805704ca05d43018eb906ce2dac131818684cb05040004187866e327a01fc00100be32643ec846d18f6090c65380c7059e2dd45bb83310152003424285a308b61bfc74c84d5194200fc099813f18e2026c2898098807f000401f805f0486329c063806118ea05543ec846d01ae018c644805702ea180c2f48eb901e60d9c1f2830704ca09ac20586670cc617cc35581870af21ae42d842cf80be018463a815501ae018c64480b300ae2dec0ba86030c023ae4753836716d6098c64f82e1059e0a541be8c7696f7017c5b1c13518ed20e609f89da84871f6400080e90486315421586ff80be32b4277805f195a13cc37f42438002017c03080e90486047a1a2c037017e20e2121c4d500be0eec64c840f068a195c354857904860a2c5b28c8e8487017c2c0806118ea018c644875904ce327c5b48c8e8003000402f8c990002090c02f811918e520be23f85a30f8f02d4054839307b5190e2cc8643090905e61bf8b648003090c03180011b86046468c400182f200d4051824300021f1c5b18b7b08da11fc5c181591752347c61e85a30c7e030c006801b02660acc41781b5196d2ea608c8bdd1752028c1bf8d1a97bb2d9468d4b839d2e34425bdce7d16c705e419a82431c260464693482f905e019a3e3c17906760cd4121833116c61f1c6938d2b0b02190a5b1c179066a0cc405a80a91c260f6c28982411bc5190e05a80a91d2905e60bc8e0b0486046469145f78d5215e222ec45d0c8617da34dce5f074f33041bfc2e916c505e634d8001074e2dec69383c500be31cc19f8d2b0662344473f80611a06017c6398b8302c603140318d1900ae05e465e838b1a4a2fbc2e4868b0ba2345a0bcc0611a06017c6398b8302c60e8c062805700ea0dfc30281791986346a5c1c0631a3208d468d8d2105c633025bdc69b0f8f046412145c383c639022ddc5c30af10e9e34d824300020cc408c801d001a3444194805f18e60184681816300c6346402b8379070a) (q (ReplayFast.packedGroup 6 0xa8220bc0171a31022604485d90d72105a06fc325063e0ab45808c67055a096473480df02a22dbc09280611a31037e16480df08fa2e22580c32506420ab40108e75055a0b2406f83e118e912ae0cb81ee830f12ac2818aaf1a2e00641fa8186955f00941fa8d0a8adf006c05c41878ab6342c0c38e6900c6149c26940898ade2abc0444abb8a1e0ddc00e832117a604ec61e856d03de140c0cb456f95f62c5420d8aa286ef16ac582408f8042319a044cabb08262cc200ecb05011e16ac287808906ee025433f8d250db22c141568d030ade2c04685805f00c200741ca8d3b05ca0a7c0da8bb09a770ab409283510966154c6334b018a1e0ddc692807d012a342c68b44179602105c5544d298c6a12e2692c2ad0aa2155473884b8811f143c04780898052005424b8088811f143c156837700fa02540478d29072a0f7c05a8d249a53143c1bb809500fa0ab400e8d259a1e19fc7364d21891e14642854d1f876611a244dc4ef09e2226a68cc2a1054601fc6874d17855a319c687c25704b200aa1bbc3770735342e2ad858f04ae12642ab4c3d858e30f2682c19f04b52ea62598ba90975340e33f8bd299ff05ac73a4cf5888a2c3a36cc50f0db12c162ad850f17fd2b3658284491599338673381b4867715ac12882ad0675337e1008083029d33660fd8cd785e2192c16d4cd381d20522620c1ad17d610146204ccb969a33162268b229987067c5be43a387462dec2878baa86770a7c09d833a998311342228b0a830f163c0158257030d2e565e982c7172932f617c8374996f15845114cb181d23102315ce4d0d4614dc3154beb835a138c5f58d1318f714d4668433b851e0cea63ac073024922460d681a7112125864b08b83142531ce2b6849d0aad31a60d681a711291aae2a885470d55319e0f78e6c8d9b09243664c658abe2cb2355c1cb09a505be0b786aa98bb392c2b94c5b833e241a584cb0908922b4262bcb0f08922b5a33fc67f03dd31464fd844513f930f6145833a985b067c0fd4c2998521114225886698532c142288864982f3a042ba4c1184a20a9a5f3cbe7188d301e0d386b2911b06b40d3888c90f3115443c4adf888e114c56f467f893219fa43cc447089a21e25ffc58f18cd2b96223845315c92e8e12485f317452b762238453089a2b725f8c447089a2cf25f7c41516652fa60cf88f4851b09445e982c70ad60a3409d828297bb069c44b4bcf859a2f8a416c44d10592f3612485650a712e9625d84b5064a2e92417c82f16212f063648260976713ac47e4bab855a10f42a885551ce212e41c5814a9753154c7384aaf882a10845574ba7835a2ace5598e42974306b42bbc2491aa215da5bac58f055a2dd25cac13b06752e3e2748c48970706b45bec24904b50e8e15683a2965f105420f8b2e96f70df45bcc2ad02952dd621e853f0b45216642c8b7510aa113c4334b7588a2115c566485988a6113422a885896d7299422b883e96d310644314875882a21d25b1c58f04a22f6a55ac41510e51e460008790956709246a84a2f8ad2134a35bc6b70aed0dde1bb83ad07391e6600087988f2b00043ca48db9cc212ea46cc0d100e51f1e0748efa87a70f4c05c401d803a1f1a42bc5590b4a168a41ccf070aed20be20c8afc8f8f02d41bb473585fe0dda37fc3b50dfd065e0cb818b09691bfe0fa802906ed0bd62ae82f518451b8e20a842115651b66190871e8dab35442bc46cb89ee125436546cf81de0982365c569099518a6314825a8d7310642118a9e8d6f396c351432f891a0cbc62446ab85be28bc2ba469b802a06ea154c2a902491a5611d822c865f0cbc286468b8a322c7a33fc18b097119ee19084b88ce718c412e46719d22390a336c325036612e2333c3250739199600087348cc704841a6811c8caf0004365464380021e2a320c4e5189118161e285308bfb06440fa45e989a613fa2ecc41d083e104455a45d78a3238e22e8c56112f9173e26b8cd28b5f163c634459d82d2041a078c0bf01e111fe2ce8c1688b70eec01f4231846219ca121c02f0ce100de01b824282cf059c5d3440d89ae2f02066c0cd17e10d9e02d83668817028c33643bd80ee2f3a1d5c04318b90e9e2c78c2c86fb0df41d3809c837339cc0dc43a7802607ba1d1c43d0aaa39b21bfc07700f22e5a1bec0ad03de00a41b84343835a07fa19fc0e904c10cee12882828673069c614433789b6068c5e043078cee184a182c025002206ea17acb8f0aed0b8e2a984ce85c314c45f28578859f011c74742a981be049a135c18318c909a602880f884cf111c22a845310ad09962b1855f16b907ce27281f2845f15b424a84ca8437137427888da842307cc55f84f111b107ce27984ef121d02f601780bc83cf301c25441bf81922de2060c0c1074a10ca0c3c55705fa05e624e802a82e70b5c16a8159855239b209dc19103dd02f605e867a826b05e46de412b809e0262078c037107102ce7408578811306d425c406787ea155a02bc5a5090d00fe01f8335067638d201fce27067e38aa000c03f000202cc6c08d7d00ae3a7410e8be900be2ddc1d3405780c234dc06b80631af200c41988057003a003466b8075017a04ec03385d7010e02240fb837904d635dc2e8817f0b9616bc18283291b09019e66b80bd00c234dc06b80631af200c419885cd1d72019c2e88b6b03b2) (ReplayFast.packedGroup 6 0xf541e680b8803b043419d844d021a007458e410d821a19a45f843a394222e9c4af410d8aee15bc2aa810d0746107c3dc87b51982113c22083b715a50e8e2b78251021a15dc65b83a3089a280c5d089568aef0e8c2b785551a3e043424682510aee28341f3c3e712b515de2228689143a15da1d1c3a30cd319a42b746b798f6128a0bcc49b02f115be0868a2f0ade0ab435b8bef162d1ade4b38b33035a157c35b4a2f8ade27221f4c3e9094515de0d685771a2d287620c841f15f1283620c841f129d1ade66986b6894f33442534a098a6211dc16f46898abe158450443e792c60f9c2fbc927075224ba2b7c10d089a0ab473681e112b62c8c4db81ad0add04360868b4f089a17da334c5551a3d17de0868b248adf138c5bd81fa87d3197c2fb43e3888e28321d4c56117450d961d4836485e31acc178825a8687157c72642f1856a18bc15182f103c207ea146c5731c9630d2086c28d021a0cee00e8b48851b04345a6834306760a34246810d167a0f8c4b3433b821a0d0c1f4833b056a2a244e4848d05b6191c33b833912150fa64b38b3d091a0f8e50e8b331392089e0d6824907d2159c1138b7c8797159c1248226876f0ab41b68cc51a1d0d0e246810d0ab2007415683430b4e0a346278d1f0a2a0f8c2a885551d16023c1508e6d18ce0b240f0813b003602e41b5843f076e28bc63a850b143a2ccc4e486690d0d0d0e5c4810d055a347c1e58555011e39b463381e107c20d0c5ec856f06d610fc1db86ab18ea142c4b38b4b0d0e06b4327840c86870ab468f85551cda07840478b89021a33fc0a5843f01060d845c686890c4e0d0c4b34b89821a2722557c1ad17b904366a9810d155d19a612485670cd1043669d810d003a347c2a88555055a319c00d8e6d02760a8416485590b4e313c28a8e8b17c60dac21f83b7145e0a34226895b140e2c7c0d68b8897bb2f744934d2589ce14ba68bc44d18a104360868aae8a1712342854bf5834e345a0ffc1ad03fe2dee6a78c348b7714644e7410d821a0f2e1568d1f0aaa319c736801316f611f423480ad013a052a1bbc58f17ea319a086c3cb003a0ab469285470aaa0fc46338e6d002604ec19585bb08fa11a42eb8377051e1624143810d029116ee1568d250aaa39b40f0801d111e10fc2268361136e2c8c5c686890c4e16ea1e5c3cb003a0ab468f85470aaa0fc46338e6d002604ec2168149065a2dec23e89ab0bae0a3c143810906b12dee5bd843e9a3f0ab421e844108fa347a1e5c3cb1aa70074447c44d163916262aa85470b3234642c3c28f0b0d0f2e1568d250aaa39b4216854707c20784633801b011e34ec44785d717c60f2c147836b0b12161c21f84d50b320ddc1cc83030106344c6a8c44d12b5344e0d68d1303fe353e313867c911f0ab469285551cda0784047842d1a7633fc0a5843f07160e241b08ccb171a0d5c34384d50c9e30d40d681a7089a223a6a6c44d135d34ee22689b69a330ab404785d719fe3462692c2ad088210f41b5847d08d1346621f838d871a052a68bcb7d0d9230d2681c249181306b4348ccd1186917b62f685308c9714c432582da89871a4429843d3891e159428c81c109850f2e1e583d29753069c5c4c2490b9d2aee2598055036926ae5dc814a8c97170432548ab89e222aa3a3cbe50a611ae61d983728c6f0eb41b9457d89e20b821d1c44d088a26aa172c2910e8d095e21682910c6d007600e82570b4e2c145c482e484af0ab42be8ba9074611f43ec86b91576175c2aa84410102095a55dc2ad07461f6435c825118122aea67ac19f120919fe60c84b28cbb0a3c2c2457d855a15f432e83a30cfe11f42eb85551a3e110232ecacd0afb197400e857d05c9331604a814a8baf0b54150457d960a15f427b852309fa11345818b1f0bae2aaa5d4c2e5155f113467a467f855a0e8c00e84fd04a2302433f465d998a0b9600e82e50b4e2c1432e468d8a8e110232cc6590d190b965d4865c84b300a4557425798120b9412b825898eb14645a54ba9803a2c145a687d90d7213dc2bf823f0a462d2c28c8de88d73143c1568ba906420c940c386b897e32fc458b4c3d851e162258ac44d16293026156847d184a02b42344b15889e26824d1c9ad08a6268a575caeb089a2c525ecc2d51ce92c562278ad495d72c542298aea97630ecc1b8467f8cfe39b200ec01d175719745c4c44d15db113c56b465d962e114c57643a3874610fa12ccbb70cba110212bcabb1752095c12c8c18966306042d8861917a92b7624a84b695b3105456c4acd95ba2b3233fc67f03de2c06009802906512b36566844f088a2b2a55dc2e51ce212d250dc55b092a2f623c8ca97089e2a8a35cc2ad05ca143c25984b5063e39cc68b46678a1e025433345d98d722c5a2ddc8fd185a256a255ca1b083a27b2203c5bb080d0b962a9849918cd065e4fe842113d50076156801d05ca11f42878469016202d41b583b706ee110418f8321064a151c2a8855507e600ac736813b032e134c281447d815e33fa1bbc3af06d60e52172c50f175610fa0c3c07d0102029c0588c0881bf190c2268790803b0074190842f160a037c1bb847d05ca061a23ec50f055a12ac151418789b2061c05780b11711061e192831f0a1e0ab42558d0f1cd9037e00e8321085e0c9418f8b05055a0ddc55d8d0901be0b9420b81870a92))) (q (ReplayFast.packedGroup 6 0x2a62255c56d099d065e0cb84aa86eb0dd40014945893206c425a458796de326c6d2894503aa3712132c2650b0d29860f181fa8a2b145420a842114c12276229889c942302045084a95889a23f2549cdd919ca07e46ce48b99172114c45d4a89889a113c5324a59814e08f2517c2b712f9284e02a84b2831b154c0c68aba804b00945c54a1185f200aa502c375092e0be425c49ed91e60704589410181ae04020f4c50703d1108e5c98002832f065c21189e913d6107c4f649f38ada24ac2ab49bf856e2962018c03100d126e645b88c3056e23424d9c19f03b925be0cf8ef292bf23f422389049257094c4954681809e1a024aec16902492566082811e9257095401545d9925617624a7ca491de626da4a2cc9b017a33aa255c4ab140924ae210841f157922b66dd8cbf1919038607080e30aad1b8e21685828d6736ec0ec8c8c8ceb32cc1218cfa8baf160470645af87e610f22c3c55d166d159e07a8148894f08940468244876f0adc359438d913a114c44f4389915e114c45642c9854605ac527409595ca315a047c1ff081e023c00e85a909062b8c24383cd07aa0ab423582c90296150404a83930b5d0d0e1dd8486811f07fc2078389011e00741a18567071a2ccc2b783d106762dc42cc8ae308d60ecc1ca8303076e2fac25343b797d626ca1a1c1ff0712103c04783b7068614fe4ad841512b90d0e1a1844708fb10545964343891a138c4db8b03035a0d0a1dbc1ff0712103c047847d076e2d1c2238958876f103c1db447d87120e3423e408f84a20074156808f07c239b463382a1079a006c5e7447d964a2a6c1288a88811f11f404743b7803a16942b5858686d30e645c283690d090e260ff83b7071214fa2b3c95f12ad14fe54a895a8713103c1c443b7876e07fc2078389175e175c33a84e30842267c68189ee87130074156858f0296159c1c98389088210fc29f8e548ceb2ecc50845d7803a0f445b88ae3055a2e1c5ec4589929e106c4a2456f8dc62a9c20d8afe8a2b297c20d8a6e87970f2c210841515590f2e57c841b15410ede0ff838d081e0074156858f076e0f2c2cc85970ace395428a855508790f2e1db801d055a163c2b783d10f2a0f2c2aa854108820e1c2d143cb803a28bc58643b796be12341db83cb1649159e156847d0bae15542b3844088fb0074156847d090115be207848700390e3600e85a5055a163c42b81ff081e2efc5718a130b120e3228ac01d055a163c68c814b1caa0e2421f4137826e096a284c48d18890f9e4d3844913850e8e0f083610a19089e246850883ff07fc32083e7003a07fc2d48227055a163c4b7856f0aaa15042d18515071a0e8a2b7c96f05920e8e22383a287cf163c00e81ff0b520ab449585410b4609442aa848d044e14541c6856f0cea0f9a495c1ff0592089c320856f152a0b24320856f0ceb111c50a8ba7138515be246856f07cd190600e85a9055a0b1c77e456f940e2e9c4db42c9859215ba0ffc22703fe09444958675074626e422386409373111c4d94977888e114c4f9492b937207fc1288247044e26fc495844712ed24ae5498447091a24ac271856107520fe45f34a9389c630224bbc48d12ee138c2b08e4317ce1a8c1fc85f2937f19d40ff49b99372089a1d1c3a3137d25be4d9864192ae2e9c50141ff83fe089c549864112dd257e223895e8c83190454ac44712c5190624684e30c82111c4e14a93964626e64ad848d09c619044db496f888e26fc620895e8c8306b41f441ff855a089c15082b51cda07845bc80830c82114c271896f03fe2cec2fbc55f182d07fe27182ad054212340ff894d12ba023c1f282cd0bed07fe1568e6d03c207fc54489a692df25bc54a499d8ada13324b7c4e3132e07fc4a146419646138c4db81ff12b515de1888576844f25bc1138541055a163c4ce85150b461a2400e85a904a21554320499d8a82155400e82ad0b1e26742d485a315260e36156838c933b09444e98b250cea0f2c2468b5e8ceb09442aa801d0c830ab421e844108c2159e0408bd88797111c59583e507950ede4e084471369089e1db822716462d3c2238b44894f111c4df4227803a094412382271686111c2b3838112c606b42538ab88acf0e0424689b912ee26741f285670cea1902113c01d04a215245a7895b161e26dc2d28a1109aa160c21384e5044d130628c84c0844f123454f822713d12d3e00e8b43855a163c42b8555071b0e342204a11936e340c50344a7861e129a2b7c01d0b520ab46338e6d1a12052c0098bed177215bc179496f92de0edc592845315ed25be508896e95c70ab423e496f92de0b245718b339642111c5a14a9395362c924b7cae3152625bc15682a11cda0ad40f0814b0106335c0fe4ae395c62c92586c2ad16ea39b41f0845f08c22f8a571c97315122a6e2238b46951300741568e6d03c2023c230843f02960d840418bbd171925862b48960945f0ab468c82a1143b0b340474a138b4a2efc215846b079a121a508c01d0b4a0ab42c7885702960e4c215848692c3169421387b989f6160a1c0c5a5084e0e023dac5a508562eea164c2ad05420b24047c2ad011e007463383e1003602e41b5845f087d1a26344844708922b52344cb0d08a62b8a334c675081915de1878a9a8797284c1e589608adf046424343b7855a00742c7851510ad0cee1e882ee821b) (q (ReplayFast.packedGroup 6 0x132c3f64257810210fc3608017015e02c405386e103b2095c16a808100fe0a5c6ae8db71b6a10ec3b7877f056e1d3214bc017015e02c405386e103b2357c36080af05aa076400b80b1014e1b8414b8dc884af02bc16a807f1b72372c14b8d60842b07640ed8d9283071eec61084d502521c040c18017015e02c4053821483071eec3f780a700fe095c6088779030608f439581e31bad060e05382450566060a12bc7bb015e01fc527418380fa01fc1148511030508563708293048a1aca0b9c55b02b31444626412982e6085409481590eee1b0c26a84d10162149412b850f0545095e01081cf0162029c1ee82570fae1e9c1e18c9084af095c65742a3830e0c845564257897e36f210ac173042a04a2118c07f044709441524215814e13541228cfd0eed05ce094815909aa31d411741298d82304c26a812902e602bc053800f00e60b5412b87fa82e7085409480af00fe135416a81730462152417287e6842b04a401084d5039a02bc03f82e302e504a60ac8129044601fc10a8779054e0a8c2aa82ad154e1b9422587d08447056409482230fda08c6058852b0042074464142238162149c365421580fe322c1188c76832b1a4c7314129874e1354222842d0b0a029c03e807f0ec20adc10a872f0a22088c1148745033610e415986e30dd6065430681290fa5085615b87f500fe08522c2c07d00fe16642cd82290ec21cbc3fa82b7042910b626a877d00fe0a8c14a85a10b3610b2222c6c10f0d10b6053800f004201cc21681b517690e9e36087810e021d6c2ad84d505b20e9c3bc82b708890e9e00b80af0162029c37083a700fe0a9c14a82930aaa15244bd890c888b0b641498e06842b078c6ea415982b2161410a818285c715241714215816202bc00b80a700fa003c03f802109aa01cc370842d04ae0b54122868d04ee11142a485690b160a9c08a81470376085460a86df0dba136c35e444589aa029c00780731742132c222468d816202bc040860d17421b1a306c0810d19162e0408547088615a426a858b088916160ac84d5030613462b580a7001e01cc2168c3c888b134426b87d5088a1f2a268c7d7088a1f3214bc2970ef9132e05884d088d33bb4265429580fe0aac151421580fa01fc111821509ce1f7439381e30ee5085637e86ed03c61bba0c1cc1d0fc1056626a86f902b2326410a8183154e09de05880af08d508c614b8c9e830702bc03f85470aa21554267823118ee01fc6458c9f054e060a118c27502e5085663b80811951060e14b877882b331dc03f8c8b0102329405880af09aa15a40ac85850b4a149c2348caf177a10fc3e7415980fa029c007807f004213540ac8cfd0376060c0e2c2450445060e52c8c8e82b315a425e807f004213540e684cf0aa6060c0ac8276830700840e68c89001e31ec03f8c8b03ae060c30681c4830701fc645818318ee01f463880af03f2085411882951d791be637d84d709c21be2654c43f177a1f423e7c5070f9d320e65784bf19111bee37d800f0042073c64481d718f706ec6414c758162149a5d2c50f174931b628784b28ce7311c5f3867d0a6a19ca5bdcc5d188d13a62748b7a89d713ac5ee4c5b88a21134434409b8456032c04d40eb849a03ac12e41858622311a0bfc17f030a096a0e3c17f03aa071a62bc883034e202a4b2c5611da62df2450c8a1138a068c49048919122316c4b24c458a6e096a620c0691db605ea615c55b0ab2141201ac0c500692af62b08abc9853138c4804c098b2e0f5c24342898ada0a2214ec24b03c60a72602cee113652fc6070802a97db06b431545d78bae38ba5f2c55709a6064c5f24beb83da0a925f2c27d03992f760d3862a97b3144425a4bcf878214c2261c4c30951130626f84c0971f325454dcdbf03aa367a49ac5a10295010e0218a9a923701345dc488b926a246c0d3888a85f3108c17c800296f72e3c2108c5c89771584615436d8a1e12ea180c36d0601244e0c48281039915960ab80c70bc509b62b281c104d918e672082b70c7124366f38d9703ae36ea453cc050ed504fe486813f121e135c4894895921e229c0d688949397067c0d189ca96a72dec298490d89e2138c26e890c92f7011c670413f89ce13845a94037817e04fc01b897b02f51b8637080b8977f0ac40a54bbd995610ec6524bbb8836157c27a85731d0a34125d9c1571a610a6e127829a976301e403b8cc6975f171c24346b7808e06ec0da851109651abe06386ae832306440e64529858614a2138c05b00ba09c2315c62b0a661ada315c62b0ae92e9e0e581b485ff154421e844105fe2ec2165c2cb02a12e8e14581509743169421385828d6701943598de69737064c0e846ed80fe01f411186ec970300dc5c083668b9f069c2e74b9385720b6a5c5c2ad05412e260778732970b092c14d4b7b97ca15d25bcc06300c2154c2a2828684db093c15b826c96eb018c030856d0956154c1444b4f8ada134a5a1c09716e52cce2d4848490f321e4614466d8a2619b24a2c51112891b0e2b585a5051e1b0a2dac05b0b692cae0a98c6c806b0cd401a8068961b014c5b3474789e21d1c6154abd973615d255dc1f504551a560468694955b01f4040839a954f02042204aa1869232a254fc105050d105e156807f015e293c20b4a9b819202723d0c44708a61e8254cc2b1029d1e463c8844d08a6) (ReplayFast.packedGroup 6 0x56c29280d504c602ec0aa820b1a5a348c1d2838300760e5c219420b82aa01d406b8b810b6a0e9416041658222011c03880730312073413180d1075633c47198d89022e349c1cb8b7e82bb09f40978164822304446a5811b1a8904460388625022103560388189039a098c31283ab059e07dc0ae80d51a8204460888df881ab37e46be8ce3022e03520aec04717e606240e6815b184e01c43128317008e01cc5f9805f031207340ad84c5059e083c105856d01a20eac1d383b502b90d36207812f06990ed620780a704a204bc044816509010dbe207804700e201cc5f984c5031207342b680d1015a02ac05383a700be09fc0dd812f09ee0d36235848101110c5e6ff82331bad0b06716838319ed073e155829e837f157c3bc417591da03fe22988fc80e32fcc0388189039e011c07f415d8bfa08a2097c58d0aae04061f983f1005501c60388189008e06ec24a86b681ff062475540e582aa03fa06acb7f1a3501c60c481cf02020d3c0728017069a0624023805f0d260b041908c19036a04bc10b820d037e01c407a813301aa011c0ad8263062e3bb40ae8d7d02ea180c2ff8eb901fe351c69e8d33073e283a0bac0c702ea11d43578e00862f3ac409040718312017c1a780e5002e0b0460c8321025e06fc07a81010b8e36240388d26825f0c5c023818900be171c1a6834f01ca005c08086930ada056c160831d183206d4258832109920e9c3fa836f116a198c0978eb118d608a21d0c26710a90dbe72b8858862f0b040c485c7069a011c0da83210b360acc2438858843f105420f88fe82b7062411781ba82030d3c07280170312011c02f81cd0376041460c407180e2171c0ad821f02021a4c120826303ee2dfc678421f8b8e35220adc047031228bc02181bf043e0522080c5c71bed0396023818903760c5c63a831d062e1a4c0c481cf0992056c1b78101008e0e9c02f8c191a86244c072800313e50c5e0c4831686df062407d8317839a062418b81ce82b71a4c5068bf3062e04be3498047031206ec18e812f0516198c0828e690a4d04060c481cd0b8e38d40c481cf062e28341a680470312017c6308d2b03760c7425883211ae20dbc0ad8e31074238dc080840908750dbe04083b506de1e044fa41019c6e38c4080843b9dda38ea080c43b08e20402517c3210375283608a8e18872f07dc16740e381c6286c0dd4317845e0b0602382c08013002418b426984d20e5c25c415d82ba056c0aa81611aa90576506815302ba34d2506cbb31a5d27d6031802b039e07341f98a1a921b0fcc07340b7815602dc1ef49019e1a15ca45ac05f008a2fc240fcaaf115220260d181a7124d1fee22b845310911fd607a81468fdf26f420a89b68fdb034c1ef47e7916222d420f88ae8fc3166424347dd9dc2077a3ebc1a709ce04da136c2b716c209b23eac56108e51f4e27c8e628fa30a4c09047cf91fa246421088de8f9b21bc21088528f97066c731467f928a19fa3ddc987107603bc52447b1804e0e5a3d3ca2f130d0a6e15b829a8f4321bc2288b168f3f113440f46918496069c348478788aa20223c0c55304aa19fa3bfc5a105fe12e23becb1d08aa220a3bcc5611415040e0aa8102842b085454d469585621a52047c49f011d07fe24f81fe8eef16a4241441788523022165c28b0595008e011841684cb15c4132477380ea2ec222ec5950295105e007841682031174080476f8a1e0f441cac32107291486290852e8ec30eec298475b803a1d362898bfe832b15a40ca8cb888d312542344199839606623a5c42b00ad1d1636181068e5716a41588bc50d651c9e2df85748e2b144c5ce470796ba14645af470187620f7a37eca7b01de211237dc0791dc50f4e27083d28df30ab4633440d97821032372c24f0be51b8e29885c10c5d1b860d686771d06311425146df82aa05d209bc24b026d1b76190836c8d9716a462746c9856e298a0a6c14b00960522028c051009a0532363c2b30291129636484a48d830f446fd41f983f2339a35ec3d107391ace2d482b105d91a367768c628997018c265465d8a2212e2306c9f508a627f21c5c38b197907e66ed81f91b3d182e1c58bf68997062426541c78832107c537419183221a4c115406b838e00cc035458b84a61aac6394585874a08e47604069818601a20f4c23303d1152632a83c88a57062c10181ee8a4b06245f044d184fe155c17e80e507e901ae305806a89970bf45ef44bf9522295c15b8a20888b287c54682b714a910e64a1892f056e24da216c973078728344b343a78ab60b021cbc05301f1076e20a890083b3105455841d783ae369c6e381d51939075e0ed81d903ae32020edcd9503b6321a172c42b0b050b8e4bc892d035a285a16ac44d08a2200214acb8f052a085463f42a5940e292415b8a7a8547292c50582b715010a5e44c888d11910a565c781db03ae3212067c0cf04ef0124039425788aa115c568423d8a4e08ba00bc74b002d060e7218e791c8104a63d087b108921e7a058c08100fa0c841cb401f8046007c1fa40af8a26394201fc4d5007d005e09480a703061b0400b80af048a1c52057c7070d82029c11e81db001e00840da8d9a802f005c2b584d50b36197200bc707002e02bc05880a70dc21b04007802105aa095c14a823d036a085212bc0af002e02c405386e109aa095c13b860d09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x144425989450762156c00b80b707b21fb41ef8391063e00ac2b680910b561c54169842301c210bc4ac4091820a024414581f101c2047200dc4d50b6a0ec400d83dd8db20f745eb822e87630ec4117401b89aa0f642878e63092a31b402a81b500362f5c38046f191fa1b2622a880a82b7056c26746c5883e2b621afc01709aa12cc1af806f0705106651f841914851ade2af8b028d6700ec65c4287962e106458141c7838e29f420a8a7282470414143803b0c1e038409146af956a219a349c7fd08aa23520c6c553031a12d233fcafd088e2c9a337c45310b919a601d835c8ccb11342278ad08cc71f1c52a465788ae2b3a090c453162101160908125008a2362321c44d08a6239231fce17026101c6038835a8c5321cc22a8afa8c4b23bc20c88f2859b0b3405c45ff91ae105446a45f788922192235c46b0909174e22a879e8b6b138c2da420f841e121a2e2c48709061184107425584aa2a7a2dac4f1122115de1458429072d12ae0e584aa8a83113447a453b889e1134567452d98b6115443e452589e223d226cc455100d134e4f5844d13d104e609c84d3109102d605a87fb152d13162628ac089af03a439989d089a704e42288aa283b3076455244d18566132604b814a898b267c260c4eb11bd11d6077847288e316a4179408b88aa022a22dcaab08aa214a22ccaab088e2ae21cbcc21072e1dda045c08b109110ee21d89e108761b24512443b946a0adc4f744338ec237ea204c733076b03a45e840df8566037a1d3c55109a5022e428841510950006000808a825f00040974101800204021cfc0010cfd0e5e000872a82f300040bc4395800227ca1c1c001173d0cae0008a10821b000408642dd800224aa144c0011a1d097e0008ba4843300045f142118002275a05cc0010171083e0008e448057000401541d78e2a023a0ddc45314b902d622a80b482731154226884e825b122c2b1866881bb093c14d82b70b8a2cac16e80dd027204b41cf845882f70adc0bbc561182d03e60d3848b04922f3431440df8a26025c11540b588a6211a054cab7082a2aaa031caa90aee2afa030c99b082a266202fc50f0739006e0e5899c800300040dd82910fb20e0c000400d891e1302000c705001a1e5400d800d042206ec00086430f1e1f0c3518e8300be341c31f80e90cca1acc77d8763058e0974124874880bf1f0c3518e83000206ec2d48eaf051619943a484551986195c38b82b117fa0caa00dc0df001b00343ec40198a1e0e52006c1bb00320a2c00c81bb0b523abc031805f001a006c03080a9055e168c28880b5041d02a6054806300be003400d8241036a22b2030c06300c2150429d8286816b2de405a806300be086429381d7169e13fa00cc25f0eb2006436280f90ea61d643988177034e32c207cc1bb056213c42d48eaf0152003400d855b0b46144428782410e1a02743ab81ef15320a24337875509f207e200cc1330032003407c817788523152050c17b014205da12fc25f0d4612ec3fb425f837610a462a800d003203e415880e90b523abc74183970e7a092412f8cc3034e1ca45fe87de872f06ec2d484870ac20eec3a34383885613621b7cdc103aa325a1a6c5190a5d0a3e1568da284fb137414441bb8e0a09f427881bb0fd20a243f8427d9a1a09f414787f68513157418b41bb8f3209f42b681bb09f232ea0ddcd0d04fa0a24147878303761f7c37b84f1182e157c3e241bb8e0a343413e8289051e1e0c0dd873d034e0b6c32382958cee3a0c62283388377018c02f80a9048a006c00681bb0e0a0a5426a87830e0a0a2427585f70e6d0a26382806304fa15b403082b50512154c269851716ea1354686828f06de1cf41a6873686df09f415a801b001a1e645ba84f9037602a412287e3034e366a1a6c55f0e4d0cae275879284fb09f43cc43178a321c9a13ec27d0f790b3e12487d485830acc04b8513045909fe159851110ad09f613e8d0d05261f641c084530de109f63af8d0d0152018c12282930fb225841c0827d038236f213ec4530f490846108842108361eba108c78f082a1e2a107c1bb1159082e28c852c83e7122c26b84a0838738d422d8cac82cb365c2c08d9c82c70c84636416187a61964297415d8a360efc296415b8932062425a4111883e247a084c8911141035606a84e3042103560f9821109ce2372023c32b0652143c731403b808e01c40398bd70075022e13f812f09a100ee023807100e6034401d86251bed00ee03883ab0c4a338c023807117e606240e6815b00760dbc3128525011634dc06a84791a8237c4084838301e2346a06ac08b008e01c40c481cd0c4a2fcc0ad81bb09ee03540ab8d41122637b206ac03b008e01c40398bf300be029c0c481cd02b613142b680d1015a02ac1d38d3704fe0d32045c0710c4a35f40238071075606240e6807317e6056c29280d504c602ec105808b1a5a045470d408b80e20eac0238073017606240e6826301aa18945f9815b0a4a082c0aa805b00ea0e940e185d31a36011c0c481cd17e6056c2928115059e07dc0458e0a807700ec08a81171c2900ee03883ab007633cc08d8ce88077059408880d5008e01c40398bf300be029c0c481cd02b613142b6826301760e9c03a803b1a22364406b83a50b6a05840b18d8302ba363201dc1650222016c0238071075606240e6807317e6) (ReplayFast.packedGroup 6 0x6f433b8a7314fa2a1422983e5091a311c61a8a670dca0c0c0cd8a2b074607fa1f7c1c71512015432b85610ae61a8c0de8e8307f2113421a4315931a24ec6818a7e801715842ba86a31d061ccc4b2803d0d4218cc1248271037a12345c88be7033a17ac22a85f301d6115c22582f70b66002c1f7865308360c522f5c03d0aea1a8c0de848d17222f9c0ce85f301b60bdc2f5869e8a8309242a04737834e2df2398c3bb0af91cae66188168e530afc35345498f2e2aac2b284530a911b16463844d11891abe2818e1c8c3b1874464893f1986264230ecc350b6f223414b81a3123916d64c4845313150b8e22682e28ac7112c224886084170f141054541849e25fa292c24f06b5137672186a10ac209241ad449792aa170c523443797060a6a21aca7512722e0c4c5429b80822e44246856104921ccc0ce83a904e20bdc06d85b70b6618741f78435086e089c5c6829b04662f521bdcc2306f6082a221c97513fe2fb449443f9851a12345bd83e383360c0c1d142e582820b7a12fc25f04e7125c13941d58b4a0b920cac4f7032901ae0ea806a801b158c00643a381be0e8c5a143df8d5e107c5b4438d8a1e12d21afc547074d0d6e2468be707f214e2054c0a908361084581431b90c6112c57c42d393fe113450b42a5937e0b6a045cc51089a0f8a02ac00109ba13c402a88b30002015404584f10b6a1b641c4429d940625d4494829d13a9015602a84e30a4a0a9420a805509e230a2152c05509e2138c18082a500aa13c4271808b085200042b885251792114c33888e701d23424382829305a50c062a0890684ab126c18d83f10601056e22986c480ab13c4045805502b61b6412a41f1938e11344d8415b80aa056a02fcb23149229ec2e1895a80ab022c02a86d909e2017c1ef88fc80bf0004152808b0852135402a86d9092a13c402f819b15ba398c5ec835b01d219c41c6405f956622742214055854a13c426e808b03e2015421484d507a20c8436e850f00be025c012835e8e2f05ac16b44d988521c32152c2a509e207c427884dd0f0d0a9604584d90db20a92386c5a9090d136627884e309b223d2382c5a906751c0613383a18742115c2258aca8d0325e420f89748cdf19bc226845510fd19be589845110d5095e34082570cdd17de2fb881d08a6206a2fbc45508ae26821d0c2670bee0e82152c4f107b90a1e143841f17dd0a8e151841505491bde56f8acf08922c1a366ca4508a628e232bca85089a29d2242c4850cad1a4e597882e8a7727fc58c89530b8629d2090c53b02422b9a32bc65710d11a0612b886a8ccb221422a8b1e8c87286420f8a0085070a0c50f4625962a268a306c9f908a6281a2ffcaf108a62c722e9c60d089e11344f8452d8a5a21bc22988608a5b115422b8ad689972dac22a845310790ec61d889fd08a220aa242c45508a6216a199c33313e2115c415433388aa114c414412398b614b4588408b8116048a01fc03f19420ccc653408b811613bc27888d48117022c27885710f9d0d6e2d087e10d02053a045c89b06b613bc04584d5090a158455986cd033603a473185a10291022e2b8800109aa022c26584551031132e22a80b5104e143c3e58ab2896f0e4422e8124890b0004455446993f611244f84443913e2acc457442388aa113440243cd88aa113444043b188aa20b21adc57101a90d5e20d842115f90b4e16884451c110a0e5468b5712d629540c1c1e3030509ce18f8c6c84ab190c479844f11c108f61458282843f174c40e84511359086e08280f51219084612886f8824b16a472740e38202110a05bc66515d2114c589400189e20002048c32107a20d5a000c0010249015622988e880770bb42418211090d000616985b500aa12c401d84d5016e0004214835c80ab005c01d85b50e3e0c74169805505ba135424a8001012225141cf84290ada1acc02a895901c616441d8409185a600ec2da871f00aa125426a84ab036900ee2da821f05a616d424a856d0ab6005c26a84b3007602445db8027197209d413980030995024626a85b505a602444a2803b092a12cc02a8017063e0b74015835b09aa16d44a2821b17a213bc349421b81c6045408c860e81231354048403b85a616d426a8495096602444a2821b002e01542da831f05ba15b4015810504aa00ec00084d5023a01542b680e30b2211a411e83cd09090b4e2da84d50ada000416983d988520f621efc41508a6238a1eec3dd11c2115c40043dd88aa114c3ff43d99cc616641d8c46909050d6e27785fe85a716d426a8e63043f143c10dc4ef11aa114c46940018002056a0f8c4dd11ed056e27884dd1212113447b412589ba2452091c4ef0435038610f8624800316d400084d5003715b465c4001802e16d4000801b06460c7416e86d9092a15b42ad81cb025e2b3200dc5b5003602de26a8495096e15b4359401b89aa006c1ad800080e301c425b40018ae210bc04480b70b6a135424a8bd90366144425989450ada156c00b80e1063e32e401d860f16ce0004139812481c315c421780890b6a135424a80b70a2212cc5ec81b3128a15b42ad8017099e00ac19482dd007604bc091860f05160e542d58e5310f102de05b85b50a1e13bc3c840b78b6a13547318091892a12cc02a856d02b606d200dc5b5092a15c426a83b10036144425985c707ba135424a8bd90366)) (q (ReplayFast.packedGroup 6 0x11d2030cb1d082a2cd202fcb91044e2e341198b3080330184210841b1351002e00587ef0031002e00c800b0ac2041c02a85750d463a0c12489650e66066c02f80b7017a02a42b085750d42143c36c83210ede03b425c83610912154c29c83f70ac215d435181bd019a14340f08141157a0ad40e782a2819b308c43540bd8ac215d43518e830e661ab432683df171205bc09040b78a5a017e2b0810700aa15d43518e830e6603a400c85710266017c20480bd08da03342008055016d02f61e18cc301c1017e0998561020e01542ba86a31d061ccc0748019001615c402f846d019a1b1c20080b781d6162202fc56100aa15d4351863b00be00740ad83c30b86106202fc05512ca066c2b085750d5219842b8851101121f4c05b83d301c1006605e80dd017a002c00c846d020e015402f80f708aa03ac40b40f780aa15842ba86a31d06036a076c50f08520c841e886bd1dd60d6202fc5610aea1a8c741873312ca00f43508633049209c4236849f0d5a19340fb80f708aa03b41fd83a90922124c02f817705be15f415f82bd0e4e031c28d86e90d4d017e35d805e81ef15842ba86a31d061ccc356864d05ca21ba06dc95b198623f205ec01908da002c2b0810700aa15d4356864d0d5217042b88133017a036c3a08743133e0b7c297853102ba147416d80c70e51036e21480db030502f600c8133017a11b4083805501d615842ba86a31d061ccc07484091a1210e40bb40bd8a5a02f40dd40db8a220acc5c38429019a03d407b8383073e0a4c27c8523139e146470f40bd803204cc236810700aa02f407580db08a62532075c5610aea1a84319824904e21ab432686a90b821a8c3108bad05be14bc29880c70a3a146c3948c1681b715842ba86a31d061ccc0748d0901d502f62b085750d463a0c39980e90d8d006605e821f017a2eac005810700aa25942b085750d463a0c399803d03361a84319824904e21ab432686a90b8215c414980190272057406d81210c52115421180fd0db605dc16f857d057a031c353412185ca219a06dc1c705a9006628783790db20c8436e866f01b60bd41a88361003102f65d5800b020e158402a8121017a007409140bd8266143c2ba86a90b8215c40fb809704fa07c436c842f05263874675817b095e37ec1dd86170afa02f464d417b9c3a025c15981f702660b0421981910b0d04860058bab0ac2041c02a85750d463a0c2b8873308120074090817b085e060e149823f1bc905ee2b080550aea1a8c31d85710db20c8424b8293047e10146f041218ac20c5a06dcc430e66156c24f84b90242383c2a884890a8a0ea45cd80db05ee371418c817f13da19442d684510da1048e1378183123e113449041218972383c24483fd075103ae0bd893280bf18240d7404187562dbc116400b820e015402087ef0ac215d43518e830ae2002c399869301d2017c06680eb171221d2075c5610aea1a8c74187330d5a1934172886880bf0d5c0ec4041820e048402f804101bb26dc22a882280830154236877d0ac215d43518e830e66259401e86a10c66092413886ad0c9a06f431d848d16f62e440208d03033a13741d4845701d6112c0a0829b07d6037462c85b1057a186432d8bd50a160d945c6405f82462734091856100aa15d4351863b0d42093c0ff805f0a4a261a127c5610aea1a8c0de83f9037726dc22989a68247158408380550aea1a8c741873301d204cc02081230812342414141238d8e158408380550aea1a8c31d8d090d9a060c29d845312950486090821f0242041c02a81230ac215d43518e830e6601040a088388243093c0908d4d13890486083824f0ac201542ba86a31d060484204801d0375093e099810700aa01042b080550aea1a8c0de86a10c4a0fe4047826f049e060c1ad891e84df26042268982808315841468b7b008215d435181bd1722123435086330c763a0c1248733033a0ea426e8271086e0fac1f68698838f0f142be40fd857e03f413741bb8376248c0c18984837715842ba86a31d0625940bd888b198622fa0a3c4471081041e08380550ac215d43518e83108a11544c586fd0e65041e02a81c7020e29ec0a3851503760c5468485411286265c2b085730d463a0c68288d0862b2f442298a6c837715842b986a31d0603a43998996828f29ec2b08571019a15d407486a30d523a0c330873308a6262436c889907a6264a083c10700aa071c18a8571019a158428a85730d4619dc0dd8bd1028d06ee2d98c4903750c56074856100aa15d43518e8307de1ccc18a8991082a0f9424681ff0a8217ca1f7c5611d0606f43998991131a16d420a83f8820f01540e383ef0ac215c40668107062a123c20d84c4891f15841f78571019a041c2b986a30cee051e741861c820f2f4428a8c5d0a1229d2066c4290fa205240a3859b0676120c2438169019a004408343ef8ac203a4756898a86db143c730836c838f071c2b080550ae61a8c74183ef14e6123c49e898f19861b12247c45314ce2f440748671131d0fbe1f7844d038e01542b085730d52170452f80550c0910d63ba85e487df0fbc02a8561038e15cc350843514e629f41f2845314ce1b64543848f179a263a21ac3ef00aa15840e385730d521984544844d0db229dc1e988c487df0fbc21a45b394ea114c534450994ca142452f443580aa15840e385730d46) (q (ReplayFast.packedGroup 6 0x89607f819b044a08ec0df8e4c847714cc29b8ed4844b03fc0cd85d11c9a12344e8421180521a6a0faccd31df507ae0db80fe83d31c1426240b789c602dc06e419997da25c202fc36100bd056624e819882a316442c68463090e0f4431b8003079e3b7a08ec34f0d6504462298b2281ff04440dd811d09d603fa08ec4eb11d902de27588b7101602dc47e4111804e17fa04dc111013606ea088c0270909026e27583dc811315d45f685d0809f225c4888bed1151012608481a3034e0442013c1510112125408e865d0a221f4c01381590ab60124159852c80932c0455d804f0092129c04d417b946e115441941518112125408e865d0a221f4c0ac856d0ab6163c12882ab161a163c2b6825116ce013c0a7852c823b02240a8811d02b215b4133828682a302a408ec089023a05642b682671755047604481590a5a125402a8151097204742c9856d04a2084450d81cb184a056e5eb83a682a3056429680551602084408ec5790d463a0c35485c1051a114c4d388ed147a25bc4a640e38656038a044c05504ca15d435485c10112070a073c2ad04a203d40828e4701cd02262298282804f056429680270aee2eaa013c027081e02242ec870d02b61dda044c02702b215c408e82d5011104762b8802701120564013840f0b520a2c15f85a1090e120c02283af020a0a8c17f82690efe171c09340278ae214b4013815904c60474288823b11b609dc5808bab0a2207dc158855b0b520494138817b173a178422e81eb071617d400185f91c2e060400381670a7a18442ee867903d10476013852d0482032c5df402782b2156c1548495004e0ac408e8511044a08b432e80930091047601382b10ae2047446d8599054a0bca08ec2a9004e056424a855b054a0ac42b6815105e616445df8bf7009e2f5c19482fb17c90126580832903ea0bec5b1402790b2056416982a9092a12e43d88159054a16a41658ba3023a012413b85c7004e02b4235411d82b2047414082988333094c0cc417b8ab612d42a585a2822f045c0bd42a9854a15c4154842f00aa1aba154c15905520b5615882be8553056415482d38b420afe145847085531c042b885030551009e0138b0106520cac17d844085530bfc25a42a5851605620cbc34b032d0a6645683dc84cf13e41ec41598c1a05d40ac855b04ce144414c800b140a1a54152812515990a962a580030cba2f645b6817d0c8a04c214cc26717561634288855b189a002a133c1bb0ac230dc113c94d08a6256a0bbc44712b502de2b080b682b30ccc00580550bee158412485750d463a0c42c85a902b205dc22b83dd074234142c68c0f129105de0ac800b10b216a402a85610aea1a8c741855b10020a64157851102ee0e820acc85900aa15842ba86a31d0617dc124800b1712156c22983dd04ce34142c68159101d04060808455044d0a8e2d484831dbe054214ec99f0782269a060c23701810a6e476844912090a6640e8811198620aa146cad7179e2aaa141caf3069a2bd2138c5a902ed09be22b883480cf143c033424f870604ba0e2c07f00fa029c0e242279022114c407421f863e0db20f8c4e711d5076647d84e71635073e45d844711790436470844911e103de086839880cf019c25c406381ee018a033c2fd00cd071e584844708a62b820cec3cd0f41041e08384550339070e0bc852e835f06bc22a844b12a106be408844710250676223887a832f0d1c2434191888e1154438418392ba0aa20bdc043029d05e63458b228137026c11240f782f205ec58d40bd817a03da0bdc30b061e2bba0bcc30d061e2b520bbc58d0b4505be28c8b5482bb0bf433484ce828f16342c9800305f2051a0a9c1530a79056e06983af07b50216042820082732a841a482e7027105362b78b391642104c5624147873a0dca01fc03f038504e61a48cac82473bb4778848082430bcc1768bc305ad041e437844b161d04064088457129103f61568441029a040207bc83f089629c206cc84508aa29ea045cbdb02f20e52005c00b1446002c07680d909a206fc02a85750d5a193435485c10d461884045813308da002c4f3892f175a14bc29882df05b6147428d80c702ae1d7435340ed940e115441840e192ee11a206cc00b0c19022e07680e1001615c404581970db209f4321408b81da038400580550af21a8c74183b1020e007404580d9089a03f206cc9751de62752045c00b01c203b41d88055020e00740458431026615e4351863b1d0603642268979125a067c45840d99252278c4ba89d5053a06ac1258efb03c60a6406c80f6820f0ec409985790d5a193435485c108660c84170852f09a60efc1e3851d078a27943a8874f05be0b6c0ab86a681fb25e477989d881db002c02a80ed01fa0b4c340844305c618aa07ec0ed001601541698443091a0b8c1f440f781e60aec21a40ed81c2002c02a857101da0b4c34084eb0fcd03b62bc86a3037a19dc1d882d3091a0fa41f18c4681c3174c005c00b0ac201544e88575049211cc35186ad1d06193407080ed01ee2e2444340f785ca21b2076c0550492158423980e90aea1ab43268d090549038600589d1049201542b085750d463a0c07089411a0a2332075c81501de255a070c0e10016158402a89d1049211cc2de888681c3002c2b080550aea1a8c74184d70d8d03360cd8964817b11540a340b78492) (ReplayFast.packedGroup 6 0x1ee20b8c46f0bd905b629a8167800215d20b0c0550ae900c62708030823b04743e9415d855a159a0aac49d095504263cd810880cf156c033413f85d2083a093c49b02b900ee01d82f28237156c1274113822a3032071c70b01c5043e2d28045978e10ac36180570906060c1a986d7008a00442ce410b852210ac1cb40158b1a00541ba40078b22001a084c0c70a91040e268802681eb1b0c06740f383c20172072c2c31499035e0cf87dd1a0903460d381df052a184a061c5bb0a5d02ee2c782ad10ae007202dc4f700b5027621380ce80d725840674069942612d202ec2cd1821014e40f891112d6067c4e6404b8d7218dc599403d8a1e16342ad84d1003a04940058251143a0a3a01ac05517cd00c628c8160800b08fc0db80051b35002623680ce800b207c0db823f000a35d4018803500a600140cc82df0c8e192435285750a6a157c0048401050d0026741825d137500160688505066213fc0298035006206dc11f803d00ba378c1498d9b033200140d288930356228a002c3311bc612f42078005023e09ec64780c300d636f2002c0050176031c05f80c302e23244637810900960f4404e40058662001464784bd00d636f42638dfe800b378c647810b066201a42e485cd000a01a42e586070b9206a46f88d410206039420a8008800b06a425e833100d6016408583471b7a37dc6a0827502aa03946f680050b09017620781b704c6158414985751b2e049c64686a90d5a066407480590066030c03485c10c9a0b3c2e682db0e76055c39385850a6100f611f8de30526098c0688505069e014c0db823f022a043c01e8d391a0234fc2018286807b08fc08a81b71a36366c1b385ef0bce035c029803d00b9034601a80b3847e37f202ec401028203ca029c035047e014c6f38de502ce1412029c031006a15e4356864d00a6066416f823f0526098c02e85051c060464089811b1a3a350c64a836701863ae430182e1028211dc36f405d866215e4356864d05be02cc0ab86a90b821854351862105c214bc23b83a5047203d45d680d100ba1ce44d986f481a3031c06840f5818e1c8c39280d182da178a029c1b7047e082c0b38d9c806b00c406a8001052608fc27184f1060206dc6cb84291bca076c143403180622d642738918806308fc0db80d1041604fc0678b5912e608fc6cb829304c60cc425e8053119e265437080f50c261a3c75481df0a621724062803500620812029c053123105b6353865508ae0f22029c4291b3a11b41318331097a014c22a84250cd616e44da80f58dc207ec309826b03b9014e23680530dc207ec30981df00f201640b64053885236745fd8bf90e7e20844da844708a610041ff89c1134a34546cc81e704aa014c07a85170b1600aa0b6c6e104e607ec30986470d1e08cc0ef82df05b614c40628157074a1a9a0b3c429019d057e31a802507e9033e067819d03ee00740678ccb044a07a414c8a53089a2922055c19f0d4602ac3564153855a09441478e6d056a078466c413184a604bc749815881e3298461d862281a70adc16940cf83fe06742688baa8183067c347869701571884741864d0402341413082db05be09340ab8345089a03c204fc6e10c8e1a3c504405b8ad2160a003c54b09a214440038bd909660c8402d8ecf075604c202dc59516ee033c7524041800618fc758817c800f14440038041040612bc10682e3073901062c780070bfa16542c6854f0a96150c2a683790a2207dc1538321063e010429e85e10be2017402d822d0bb6385c01c83850dfe102c2fd861102be030202dc2070261001e2a5866d0b2a16342c784d10a2207dc055822b013e0bac1c5839116de000c70b85f50bf21784605815302ce001c0c0816d18c61774283823300b61bea055c5950a2212bc55680ab05ae08a45b9839d075a034c05c42d789a23b3c618415382a6177a055c4d105ae3b3c05582e38c2e04c2055cecf0156163443c40ab8156121c1aa813085af12bc288839d0c2e2dda16ac1ed011d0b4e5e880e90d623bea165c58d07710aa60618c40854f156c25c85930aad03460688894828f01440da40d181a2272c634892481a3243c4e58968802b00545bb80ad8b1e0eac03980ad01a239ec0a3421f8ae2087c013416b82d60862152c4e10382301466142738dc21f02023c56d092a09cc6368325099e2e9c02341fb834e07ec311862d0c9e341429b833885470e340134299833e29841b1896e852f267c7798a34851b0a24153406d818601b20ccc199052e26440cf893e823b047438f428792a62fa44d7408180fa02041cc428389e62f3a140c50f0cf509de168800284d30ac4133c5a9077101c6778807084cb07b40ac400d89be0032120c88304822732129c31f064a0b72120c0ef163904fe09f84ff1b3d082e11f80d50a0a367a096c3e5025900361058659001908ee57b83111649089654a890a83ff35444b341e99a7627220ccc49f0b6d02de2958ba28113002c024c4e30091013e1c784b68093089402481ff016d01260f481990ae2013c02486a3011210b2024c49f0cee30d40848049083e23f2027c48d093e0fa4404804e833306644e841e9816e08940f481ff812e2efa0f4c225093e07a4207870d07a2131421089b717da256a0f4c0b703d215e43518e830dc207fc49b8aaf1de507a6112849f0ba227444db84e903d1)))) (q (q (ReplayFast.packedGroup 6 0x26da06fc1670abe26f40b3855f01be00042bc80a902ce15742af8b370db2038206fcb3509d6240a05ec1b30cda009a03dc44700f502de118872e812f3bcc13080e908a6025c5e88a3c812f3bcc461825b0a6a059c7798a311de602ac49b40718562052202dc19b00b6188c14d800d185a11240f08af517a60a6451e405b8c5a1a940b6825a80230044353401b8022159200bc017003613e424a8071045d006e27c801a802f13e42b68097063a02dc00b832305ba15b42ad849509f20554097800100b502de27c8e18813b0b6c05e40958ada2e5411f8de2812309241784085833e021203cc7050d11016e36c8688801b016c5a3809d001a2ae45878079167e13f406780910129027602d8b47001a027455c407b80f6016c5a3856b001a2ae427e80979742033a02dc9c3020e016c04b8001142a2c3c23e8ab280b7016c67a8962812f016c4b18c650aea1a8c741862104c23bcc0748a51055a337a02dcb0f02060252006c905001a2d1c27a805b167e2f744e1405b920a00345a384f5012e15e43518e8300b602dc0cd8b7d138502de02d8905001a2d1c27a80970af21a8c74180271386330c08f405b801a2d1c02d8b41120a13d404b85790d521704768852e80b728542b684bd120a00345a384f5012e15e43518e83016e0a2c02d89c3004e2c3c22a887b09a2258c5ca80de816f2a0c4e18905001a2d1c27a80970af21ab432686a90c2a1a8c74182df05b6055c05b819b033e009c08fc963161e040e268845510f502de0ee8ef302fe08d416281e50391016e0cd8905001a2d1c27a80970af21a8c74189c31de629445e982c7016d0036006842b019d003600681030b4a016c03d4103920a003427980970206380c27b807b80f62cfa081cb3d078a241427980451506025c30d82c316ca119c0b88e3c81bf25bc52840a5855a215a006c9051682003459e86c3142a00c45a2400d96822cb40068b44812f2c3c2098b2c80f72c3c03cc079168e270c275890480f3270c03c8905034e01ec067840512c210345a0407995720c3c2728079033606b44b1810715ca144c27285590566037c16081e1089a2cf42d2885703ae2d142fe80a5065d01e62ac813700f101ee2ac87d700f329440678107012a16940eb40778502009a03ac0971531004603a801100aa1fcc03b8b9080eb1fcc008805500ea01de34386a500ed01d6008811f05b2002c03d807500f21f9428685330a6e059c35186ad0c423a0c32681fd0e5a1d0c12e82df04b605040cd81030dd1047e008811f02c200442af87c8823f1e1408f8127055e004402487e5025216a43ed844f0f5a134422886e882530ef45fe412780220124351863b024e1c943878129004e1c2438d837f08aa111c38986bf007a1c82094c6a31d06066c5be8708823f1e1408f86a2824f1a8c3108bac823f18ec3a1837f0ef60b1c3df8455051e1ba203bc0350af1004600886e908aa1efa008c7f9019e004408f83bd0566215c109807700f2358a08fc77305660ef442b820900ee01d46644011877a1d2c008812702520f5c61240118252049c213885700ae16942138483029a05140218bb90022047c0b48744829b01dc03a8cce82530e04093c743085604a42d28559024e05340cc81a903ae1f920d4c07500f21e8c3ce87190f120c3c2728d12833301dc03a837908a60c9c38d87b30f1a06b41868d59037233320a6c5a500ee0ee402d87eb029a114c3db85190a4635ca0a6c07500f21c643d481fd0c3e3482093c42b0252215c3a5872d024e01ec03a87690eca1db422984130ece0e1c1c98cf882530ab439681270ed21d943b684130251049e03a8079024d04a603b8d6e824f18f41bf410d893e15c400240cd8b1e09da058c02b05122faa022c291008902b62f88ec50159018622a8884808b169c02280ce806b00d459180cf0332015401a80cd1606157c2ba86a3037a02a419d859b099206a43f7853f17da018201ac0cd006a033c0cc8421082a2adc1e8810d0a1e0c843b780b11d120dac5b8846101710436030841500aa2cec20083ff0ce61fba066c0cd00c2038420a87ef01cf13ac47e40cd83320154013819b0fde259430680cd01c210542af8ed3129d0386581845315b50336156808b84a2052c736820d1ce100d620780cf0332015401a814d18ca0f2c08685750d461aa474181bd0b82033404583d10fc22dc41b4809701c219fc20a8b0681c30c843b783b30d0a1cd4694408b8796103c09486f7004e0f9c2ad819b1de6096c130824708022b2c520837b0b1e0ab407381c700a2022c2b684f9024e0fd2066c05500161c1437b802701c203341f3414d812a00d4054844700aa053435b8574829b053422380cf0d4606f403081a98ede1b641b08b1f02f2306a0a6c449088e066406780550ae2053457f8ad30abe134438288f913a215d44ab80ab14f100d60cc80cf00aa15c401a814d13a22fb408684470892255c5698513012e0f441b48b70821b2ca420a8b0a806b015401a83ff088e31945f34035806a0f9c275810c806b12340cc805503522c0c2af8575006a39343518303033606f41d141a980aa14fc5f687ee8323064418d4199815206642af8415019e01542968b230aea1a8c0d48b1d11fa13ac06e41a9837a1dbc36c8361184619920d2c7050015066643b84551605060e12e89d0830330044e8417d8ad2) (q (ReplayFast.packedGroup 6 0x167c2cb84d90e0a00ec1e78bcb03d604fc230805d177e1c02048c417019d020628c8b5680ef05bc5a84067813a2b0c048807700ce065403385691556027c26a809113de2b044cf88df019e01dc033808101de214c04a87b50876301c53140819582267c04889ef11be069c067846d1cb6191c347808114c60b6c16f8d250a620af404c409f819e0754033409d8102027422c807700ce163406788570566116a04eca63013a28d44cf88df09c2251c03b806701762b1c05a834d06f2030204ec947133e237c14c8ac6812b163c052409181ea019a03bc99f012a2b04287808100ee29742298a7a80ef16842c98095158216645fe894700ee067c46f407780ee16842c98095158216645fe8947158e03c40488a3480ef16842c98095158216645fe89470a1e2a744f788df033e01dc22b815310a5025e224800c812b02544a3808114c6025c04f86e104e6191c34782df05b614c411c8099874a042204bc4e711bd02562898a9d08a62aaa040c04500cd01de563899f146a0a644a34067933e2b24033845b1592033c4cf846d00aa2b1c03b800b14c6037c35486ad0b82193416f82db0a5e14c428e851b021101de2d482b100ee2594555819b088e009c165800c80ef27bc06f88df0d463a0c03b819b033e009c268894680ef098414b807381d23422033c4c11581017610b80fe809b0c1407f4047914a3bcc460401f87822d4a00cc4f70ad2075200bc00b0027037c3518e83003201cc0098027033609840748d090a59004e2b6807300ce07dc04b8017047e143c01a858f0ab612541288557002612e410f8325008e056400f83f3025e061c04080e300fa11ec549401f84a2037c356864d003e39b414682ad056a0272023c07300ce07dc2b6804704b207ba023c07f002601cc03381f7007a02f40674013802e01cc03381f7008e0254287858f0ab612542b682510aae18d40128c1f095e0fd401e8013025e01341cd836b1cde15b402e8c1104ea056a033c073016e01dc00b80190152011c287856d00e600d42c7855b092a09442ab80df0d4606f47418001019e019c0d780bd033612bc36a82610a6e03ac009812f009a0e741cd83d5075a0d84079850c802715b400981cb0316056c04c839d07360eb402e40bd8b1e156c24a856d04a2155c1f9850f09720c9408d81cb02b604ac3558ee701f603da033c56d00e6163c2ad849504a2155c156803d04b2391c0a38066815301dc00c807301be1a8c7418027033609840748d090201025e1458b9480ef15b424a80bd00e608c42ad8251012e04bc03b84d1020d025e0d8826480ef01dc00c80271e1615b424a80bd00e608c42ad8251036204bc0cd80df0d463a0c38082ab067e053a03bc22300e700d40398133002e006406f86ad0c9a1aa42e086a31d06000404b8ef3019e02a403b819f11be234423682df0a620b6c06383bf05760ae43818010814f10c44af407780e601dc268817700e601dc26880170032037c35180971d063bcc0cd80a9047e029c37687310d6902a674182b103e9029e03b850f092a006406f86a31d06025c779819b0972094c03984d1064a156c2b68e9302b204bc4b1409780ee01cc268893700ee143c24a8097033612e4192801900e613442ad856d033e1bbc09881ce812f0064039807709a2037c0008097014e24ca04bc0df0d463a0c13080e900e2025a053c0cf06f21aa430a88bb0156077c51480a304d101de03b801901be1a8c741802703363bcc51e40778032037c3518e83004e066c779801708a628cc1e0857d117101ce00c80df0d463a0c039802703363bcc0bd845304dd01ce00b80a90032037c3518077002e143c24a819b0972035c741832500e6087c0534007800e05ca053c50f092a066c25c8253064a156c524886f089615b406f86a30c763a0c77d8141027a2e145cb82b503c20564015812f18ca20e4082828514e101ce0cd855b00fa029c3b586f30da601cc77d819f02861c7406785db189a071206bc4550dd6037c00b800108aa038422380d7089a1154356864d01b21b9c405885305b60b7c2be82bb057216fc1e383a50021035e287849500ee066c25c83250ab6000400c824b01ae094c06f86a30c760474081819081af16340518007035e035c401411d8a1e125403b819b0972094c067801904960c9400b855b01be1a8c31d8173020606bc4268bbb1005040e2b6812f039605640f08771056a08f2070c50f092a01dc0cd84b90606000422a883707ca1eec20340778032037c3518e831de61eec13040178206038424a8077002e1b6400c811d04a239c400c849500ee005c36c80e1023a0a2c15684ca823b037c3518e8303360a2c7798a2908a6289a081c1030031038600c80e10207033c214856d0a2204740fb80df0d463a0c24a807703360984074825b048e3bcc27c8331000200d4081807d0462229c33a41038ada125403b81b1017a1b642ad812f0d8e1c02070c03505b213e4000823f019e10a4701407b924e29844c34019819e06ec00c82b500f6143c070407b8b1a01ea070c55b01be1ab432689b708aa0b6c4118125132d00660dd801909a2037200cc01904a22e2c06e4019924e1b6400c807b0b1a143c1bc846d0ab6037c356864d0d4618844db845513a23a4c45480dd130e15f409281e314c208fc4cb81fd0342375416f82bb133e0f1c4ed407b80f6) (ReplayFast.packedGroup 6 0x15c40098503004a00b403f807d183e308460981f90e5d00960038005004e143c2b880130a060634291800900aa0094151854b001e08fc702821b00ea05e2016c57100aa0014003801301be1aa42e08017004e140c3518e830012097c0cd826101d201c4059401781862742004c005000e009c000805500121a8c06f85750ac203b2004c6211d06005c22a895b0012037200bce830c420de402a8817110e09f433286d90f9a037405a857912de30b441880ab107607845e980d8800f009c002805509a2001c00580df0d52170400b86650386115413e8886802f009c0028007002d009e00280270026009c01680df0d52170435181bd00aa04441bd8453163d00a64b8827d12d9009e00280270336015401489f912ca269a014c029000a16340058173004e066c02a8001005e00cc01a81bf0ae61a8c3108e8316fa20c4042892e806700a4002858d001605cc013819b00aa00cc01a81bf120225944ef402f805200142c6800b02e6009c0cd800112fa274422b84bb10461a8c019862100f500a60068029005e002c00f8562805f00140098097005b2bd413e8af280530034016802908922532016c701000a009c00585a90562012c017802d095a0104054402f8562010c54c8117022a0e5a016c701000a009c005805508ca003c258802d085211940078067009e046454c891b007d00b6158805113561c32015c13900cd00a60008005004e037c006844907ce02ac02d8a6c8013067c130814304010016002802b0ef90016002802b0052007c0048b48805300ac4e68b57000a015401480790c822952004c02b111d00162b880050012002c06f86ad0c9a1a8c741802b151a273416d80f1056a0a3c52a4009805617fa000c0090de200ac48880cf005e037c3518e8300020ac400f86411152029c006858d04ce03fc0cd8ef311710006017800105661344013808b00021344013819b005e037c3518e8311723bcc4544001805e004c00080270066009c0cd802f01be1a8c741802d008d00ce15680510d390006067802f00020ab4128803d00661b6419083d10cce00e428784b909321be201cc00d04a2057c0da8f091a160a7c223852304f205e470d4033805e004c2b88503005e0004156802302ba331412f8f0913b9000601780df02661ab432686a90b8200044688703118614c416f852f05b62e4c1d280c702ae0042017c00b019e16a402a88a9005e0cec07f819b12ca0e22017c067000613bc0cd8965116d00b606f86a90b8200041a68916805702240178447001a037c35186770056000401980390942101401684a30336026c15983090626114c0de8e83170e0acc0fb8a3d15ea1eac4d3825104ba39b412681ed00be03f201cc4530056037c3518e830a6e123451d845510be34240748182806700ac017803308a62bd2019c02b0002037c3518677005e3a0c6238185080a3bec4d3402f81ce26da015c033005e0224000849f007218ac47e8455005500e6275802e80671344016402f8112000406f86a30cee274462383030302066c0de802d091a0e8c06e402d821a012406f86a30cee0004016881f186900b64b8810d0092000406f86a30dc219dc40f81808057315c4114029939a25ac14c8910803f0ac40858029005613440168063003e0afc02e814a805b00ac01484d1064e16a4085846d03ee0ac409982d901aa14146c38c53014202f430085d5005a2a6467780bf010e00e40178dad0226328a016c21d1be900ae0148173177e0eac5bb402988521ddc015810b0e0a00a402a81d916b2114c0f8402988521ddc014802b82a205ca014c02908521ddc382857702163084158802d0112013407f821100a200ac0c7818900661a342a18123010217a42668b54806716a405e80b7126900b611d8b58805316a43828577066211b40fb813305b2040405086030b9a01bc0518243055201b405e8173005a00cc0818197065a00a410881cd19ba087410a41039b5602dc676406f89b2040c0378ca0820716a42e381971959040626c85a90202040c2e3819718f9040e0378c78820316a419881f70266028c12180bd0202335410e8d7a820304cc0fb83310486065c66d821d1afd01be03786d71c5503ee209806681ef16a409040f38b1e033c28980bc81e30ed477d400f801e0492075c00f03ad038e007875a81c3003c3a640db801e1b2a06bc00f12f502be00780ae81a3003c1bb40bd801e313205dc00f032502de00782208153003c2d1404f8006007c2568e188007007c05480cf001e002c15880270a1e1b2c09282710a9a150c2a5854f054e1174027838b16661c5c00140a981da007c03380a9019e009c02a84210af21a8c741800b000e115440580b58e56208a054ca07003e015401385610aea1a8c741800b136e036c00380ce803f002c00f80a90ae203540248079943e014c4b24075888e003200fc0cf016a01542d480a90092019c50f85610aea1a8c741801f15e201e43318074803f012450f856100aa007a05ac0a90092015450f82490ac2090423940a980922732052c28300cd027e1dd809d89ce00ec61f409989ce0342048c30f00cd01e600787148077069c14a40218346077a007cc2f001e30ac62f800f0ab6156406a400f8076003c03f802100fa11fc601403b819e00ec04885970ab210a42e2807881230244122403b8122033c12284290ab6))) (q (ReplayFast.packedGroup 6 0x74c00f81c1015a2ff200fc00d09a2004c30640098026008c00480b5143d0036011800d000a067c0218007004e007a006c00d102e006e22a801e801b004c01e802300120014006801b125e00d41368937160a089a00dc023000a001c021819f054a009c503400d92d60a9450f4009800a00240118ba90026281a004c013000e01dc25e849f001a0024067845305de0f444fc4009800a008c24584db034e024c07c81c1034e136c1fe8e5b001100160028022801b14040034005800e001402389cf002625f401889d0800b273400384d50072006c0068045124e273c00280ce801b007c048801b000e00e426a849f004a014c49384c300aa003200dc041000e008402284d5009226dc3a089cf03e619f433b864d0d1e349429085310a3e0b6c16f80c700361954229844d00bd01060108303136e0c444d380cf0d820372010c021012226da010c49f01ba004c4db802101f626f2010c00700ee00e401080e1015e02540258c4a8043001c01c8327053a02140478df2801b016c0068307004100ae0208006804f00e400e8261080210146ce86831be50076067803909aa18bc2e085310776015a00cc45300b9001e0098023000e25f44e88031139e01c404b80ce800f001c06740098c260772003c09700e201e4011801d012e01c400380790046002405a8b548013008c03c8007012e01c412481a709ce2fd4004400780f2008c05380270a22001c03a8097003201f42a185450336022400b8b7d0c5e18540158e3f00c100ae02680a908a60232003c027004600ac0348007089a138458f4007804e01a44a2801300560744053819d09a22bb40118013010e10446e9844f000d021e2278ada80d300ac03c8023169600c45a6402b8a22004c0434027819e025c00c80a70a86009c011804d005601a4046c4e115e501a62298016804f010c05380231872033c03a80970a8e1514046850f005631b403e8069175e06d40138c94811b01e41248023044e023468283bb0dc500ae05486dd064215442a280d7005501e60678013004601e404b80710a8a02dc50f80a1013902de51084e11416281c30680a901f638da05ac03116ad02ce06780190166114c4fb40b3819e006450040b1813a028406740ab8122130a049c4a516f9009e013809280f701ec049407780ee024a01cc039012502a60208162814f01e406740a187760232049c093019d02563d38048807b01d4067400b801600f2000c0950001006600c8000813705f4000409783aa0002049c10f0001023e00580e4811b1d2c000408b82ca0002044c27f0001021e0ca8000810b175c000408380161112040c00b097d01fe005852880af015c000407d976a000203dcee9000101e6215800080ef15fc00040758b4a0002038c569000101be005882480db002c421406b8016289a033c00b14f5018e005883c80bb002c535405180162032025c00b05a101260058996808f13dc000404589f60002021c00b047d010627e80008073160400040358016250a019c00b151900be0058930805b002c516402980d60002013c0011bf201446fe84af0af602ec09a402391fa008c226890a804b002c0db8053047e3672011c175000210ac47e86c90002002c01188a90d8622dc2d288d1004e230c069823f0049009e0758b051221009600582d1137237bc1ff8dea8047000400586c3116e22a42d288d10de21d2c1c783850722025406688c305a226e40578897047e18e461983b6803f033c00bc8fd002626dc0008a07002e2c7400c801d963e00c45914017800209242738737034e00ec2e780990c5e1a3c58f865f0a62258402e84a8802703d4000400f81221f5a006c05b0e21002e022800080132cec5ad812d16ad001e57981c113f1001600083370cee1a3c2d283430a610006012802d09a20004017800b002e0a640044001805200140138000800b166400280128003001415680010aa2154c2a280d08003007400f82ad000a0004006804b0aaa052c1508e6d1ce205ac06580c91dda001409d800500c600d4017836f1b41000600e801f0b1e003c15680050002001c571814b00ce0ab41be83e10431000600e801f000a0ab42aa80411cda39c4633837105aa0f84000814b0c1612e200fc2ad000a011c003800d0aaa0124736837d0295007600e800589a200cc156814b0072007c0118093011a00140238043017100160028007008202c201cc03901c603cc2d54067855a0b22031c2ad0aaa39b400e813b008e149c1af40338892111c0194027888e009a02fc3310791017619a806680b713b40334055867a019a028c34100cd013e20e8066809b13cc033400d887e0032025c441001901261b5800c808f117c006404388c20032020c3f1001900fe2c6800c804b009422a8026807b232c4c98a8b145a1a44547402b86ba00aa016c02d08a6009a000c00116b100e60008aea806b0004383403380022b52017c001123100b60008af68053000452d402780022c92012c0011111005e0008b5e802700040478b0516b1002e0008972801300044e94007887a0032002c5af0019000e04080768003033c0138003034a0014013850f00060c8435e80830db2001c02a800101be1a8c35486210b82005c014819f0401000e0048007004e001428780350026002c00185a9001e036c1588071022603dc5cc860e80270024003800500aa) (q (ReplayFast.packedGroup 4 0x33c00380470012143c00c804300360004040804b1bd9006e0068007008e00243324019801a001c023800909a21992006c01b000e008c01c8019001a002c067844708a6015c1dd801f007e1354002800b0c96007429882b51df6097413080c1048e2e2c445800f1471007e0038039019e015c1dd84d501d2342432580130105006600280190045006e0038039000a008c067809f00ad00660588b1c802f00f404d400f807a02ba006c77d007a033c0038039000a008c24383bb002e069c00384d50155002e011803d000e1354019800f00ce00240068091008a0064075800a8033001c0198067001a0244022800908aa01b2006c03d000a00cc0d3800709aa003c03380090fae12a433e8631001a011401680eb0d9e01b2006c0050066003c00384d5034e12a433e86310032069c033873704c203a40778bd10019006601e8033000e135400281a7095219f431886270fae003c1bc8067008606dc13080ef003200bc07580508033001c0338201011635d40278036801f00cc03380190122001401181a7001e006c035845500c6001c26a84a90cfa18c403982608033001c0338009008a006200ac0130029006e2298066802b01ec00a400d802601ba004c01b0026002441880090046006c0188886801300f400680230026002401584bd0566) (ReplayFast.packedGroup 3 0x401480090006004c002400380ca00040148009163e0184006800b163e000c051800700720094007845315e5002e0068b550006008c0068005034e2c7c0058059000e135401d809d0c26191c34780c503ba0b6c16f8d25046e055c23c83a508aa0042001c0010006103c00b80050012004e006802301322d52001c0a70046001404c8001001a005c649807f000632d2006c02b00030024000800d000e011c00a80cf0026022412b4013802600340038047001200644b640138002004c00680090165006600680050046000400380470012330c579862f0b820292000c00d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22128 : (runProg 6 (evenMask 217) (s22128,get4 s22128 0) p22128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h24 h28 h30 h35 h46 h56 h63 h64 h76 h77 h80 h84 h87 h90 h99 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22128 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4911 u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5468 u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2149 46),(R (R Z6376 u35 35) u99 99),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3470,(R Z7727 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5041 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1384,Z1384⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6796 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3789⟩,⟨⟨(R Z515 u12 12),(R (R Z5159 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1706 u99 99),(R (R Z5759 u106 106) u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7042 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5330 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1935 46),Z6024,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3117,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z3117,Z3117⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4950 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z5502 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2256,Z6460,Z2256,Z2256⟩,⟨Z3528,(R (R Z7769 u35 35) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5081 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1496 u77 77),(R Z5664 u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6856 u35 35) u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5201 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1750,(R (R Z5784 u106 106) u117 117),Z1750,Z1750⟩,⟨(R u56 Z2832 56),(R (R Z7138 u35 35) u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4223⟩,⟨⟨Z876,(R (R Z5363 u90 90) u106 106),Z876,Z876⟩,⟨(R u7 Z1981 7),(R Z6108 u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),(R Z7521 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5543 u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6548 u28 28),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3610⟩,⟨⟨(R u7 Z338 7),(R Z5110 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1574,(R (R Z5697 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2634 u35 35),(R Z6901 u77 77),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z4056⟩,⟨⟨(R u46 Z665 46),(R Z5243 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1838,(R (R Z5831 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u121 Z2953 121),(R (R (R Z7241 u24 24) u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨Z926,(R Z5395 u90 90),Z926,Z926⟩,⟨(R u56 Z2042 56),(R Z6244 u77 77),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3335,(R Z7587 u24 24),Z3335,Z3335⟩,(R (R (R Z4588 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5589 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2431,(R (R Z6648 u35 35) u99 99),Z2431,Z2431⟩,Z3703⟩,⟨⟨(R u65 Z421 65),(R (R Z5138 u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1633,Z5727,Z1633,Z1633⟩,⟨(R u56 Z2673 56),(R Z6983 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7329 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z1023,Z5431,Z1023,Z1023⟩,⟨(R Z2082 u120 120),(R (R Z6308 u24 24) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3386,(R (R Z7689 u24 24) u28 28),Z3386,Z3386⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4916 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,(R Z5473 u107 107),Z1106,Z1106⟩,⟨Z2196,Z6404,Z2196,Z2196⟩,⟨Z3495,(R Z7737 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z269,(R (R Z5056 u63 63) u127 127),Z269,Z269⟩,⟨Z1393,(R (R Z5637 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2507,(R (R Z6811 u35 35) u99 99),Z2507,Z2507⟩,Z3809⟩,⟨⟨(R u76 Z574 76),(R Z5173 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1720,(R Z5763 u106 106),Z1720,Z1720⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7059 u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5341 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z6040 u77 77),Z1954,Z1954⟩,⟨Z3121,(R (R (R Z7469 u35 35) u80 80) u99 99),Z3121,Z3121⟩,Z4471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4955,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z5511 u106 106),Z1126,Z1126⟩,⟨(R u76 Z2286 76),Z6484,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3563,(R (R Z7799 u35 35) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1530 126),(R Z5670 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6865 u35 35) u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z609,(R Z5212 u106 106),Z609,Z609⟩,⟨(R Z1760 u106 106),(R (R Z5792 u107 107) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z7155 u35 35) u99 99),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4246⟩,⟨⟨Z880,(R (R (R Z5373 u90 90) u106 106) u107 107),Z880,Z880⟩,⟨(R u7 Z1993 7),(R (R Z6142 u35 35) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R (R Z7532 u35 35) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4992 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6580,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3616⟩,⟨⟨(R u71 Z361 71),(R Z5121 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1582,(R (R Z5707 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2652,(R (R Z6921 u24 24) u77 77),Z2652,Z2652⟩,Z4068⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R Z5258 u106 106),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1857,(R (R Z5842 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2957 121),(R (R Z7273 u35 35) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4322⟩,⟨⟨Z943,(R (R (R Z5402 u63 63) u90 90) u127 127),Z943,Z943⟩,⟨Z2052,(R Z6260 u77 77),Z2052,Z2052⟩,⟨Z3351,(R (R Z7598 u35 35) u99 99),Z3351,Z3351⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5015 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1360,Z5602,Z1360,Z1360⟩,⟨(R (R Z2452 u107 107) u127 127),Z6680,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3722⟩,⟨⟨Z440,(R Z5143 u84 84),Z440,Z440⟩,⟨Z1650,Z5733,Z1650,Z1650⟩,⟨Z2680,(R (R (R Z6994 u28 28) u35 35) u99 99),Z2680,Z2680⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z5301,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1898,Z5976,Z1898,Z1898⟩,⟨(R u121 Z3046 121),(R (R (R Z7370 u35 35) u77 77) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4383 u106 106)⟩,⟨⟨Z1046,(R Z5444 u106 106),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R (R (R Z6322 u35 35) u80 80) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,(R (R Z7696 u24 24) u28 28),Z3415,Z3415⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4927 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R Z5484 u117 117),Z1110,Z1110⟩,⟨Z2243,(R (R Z6422 u35 35) u99 99),Z2243,Z2243⟩,⟨Z3505,(R (R (R Z7748 u28 28) u35 35) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z289,(R Z5066 u84 84),Z289,Z289⟩,⟨(R u76 Z1439 76),(R (R Z5646 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2524 57),(R Z6834 u24 24),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3828⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1729,(R Z5768 u106 106),Z1729,Z1729⟩,⟨(R u126 Z2816 126),(R (R (R Z7075 u35 35) u80 80) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4196⟩,⟨⟨(R u65 Z849 65),(R Z5346 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z6060 u24 24),Z1963,Z1963⟩,⟨(R u126 Z3195 126),(R (R (R Z7473 u35 35) u80 80) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4486⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4965 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R (R (R Z6508 u24 24) u35 35) u99 99),Z2295,Z2295⟩,⟨Z3570,(R (R Z7821 u35 35) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z326 71),(R Z5095 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1542 126),(R Z5674 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,Z6875,Z2605,Z2605⟩,Z3868⟩,⟨⟨Z625,Z5222,Z625,Z625⟩,⟨Z1818,(R Z5800 u107 107),Z1818,Z1818⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z7179 u77 77),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R Z4254 u90 90)⟩,⟨⟨Z897,(R (R Z5377 u90 90) u106 106),Z897,Z897⟩,⟨(R u71 Z2013 71),(R Z6176 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,(R (R Z7548 u35 35) u99 99),Z3321,Z3321⟩,(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1274 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6602 u35 35) u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3632⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5712 u106 106),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2664 u99 99),(R Z6934 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z4083 u106 106)⟩,⟨⟨Z705,(R Z5269 u106 106),Z705,Z705⟩,⟨Z1861,(R Z5853 u117 117),Z1861,Z1861⟩,⟨(R u121 Z2961 121),(R (R Z7294 u77 77) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4343⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2067,(R Z6272 u77 77),Z2067,Z2067⟩,⟨Z3357,(R (R Z7616 u35 35) u99 99),Z3357,Z3357⟩,Z4644⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5021 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1365 u28 28),(R Z5609 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2459,(R (R Z6724 u35 35) u99 99),Z2459,Z2459⟩,Z3757⟩,⟨⟨(R Z461 u12 12),(R (R Z5149 u84 84) u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1657 u80 80),(R (R Z5742 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2684 56),(R (R Z7017 u35 35) u99 99),(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R Z4146 u84 84)⟩,⟨⟨Z778,(R (R (R Z5309 u63 63) u117 117) u127 127),Z778,Z778⟩,⟨(R Z1920 u117 117),(R Z5992 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3071,(R (R (R Z7381 u35 35) u77 77) u99 99),Z3071,Z3071⟩,Z4393⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5454 u106 106),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6340 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R (R (R Z7705 u24 24) u35 35) u99 99),Z3425,Z3425⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4940 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,Z5489,Z1115,Z1115⟩,⟨Z2248,Z6440,Z2248,Z2248⟩,⟨Z3521,(R (R (R Z7752 u28 28) u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z294,(R (R Z5075 u84 84) u90 90),Z294,Z294⟩,⟨(R (R Z1469 u30 30) u61 61),Z5656,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R (R Z6841 u28 28) u35 35) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1737,(R (R Z5775 u106 106) u117 117),Z1737,Z1737⟩,⟨(R u56 Z2826 56),(R (R Z7100 u35 35) u99 99),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4211⟩,⟨⟨Z859,(R (R Z5353 u90 90) u106 106),Z859,Z859⟩,⟨(R Z1974 u110 110),Z6080,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3201 126),(R Z7514 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4971,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5536,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2304 46),(R Z6528 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3589,(R (R Z7829 u35 35) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5104 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1555,(R (R Z5686 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2611,Z6889,Z2611,Z2611⟩,Z3967⟩,⟨⟨(R u46 Z656 46),(R Z5237 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1833,(R (R Z5812 u107 107) u117 117),Z1833,Z1833⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7204 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4289 u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5382 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2024 u99 99),Z6216,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3326,Z7575,Z3326,Z3326⟩,(R (R Z4576 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2370 46),(R (R Z6636 u35 35) u99 99),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3663⟩,⟨⟨(R u1 Z392 1),(R Z5132 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5718 u107 107),Z1606,Z1606⟩,⟨Z2669,(R Z6940 u80 80),Z2669,Z2669⟩,Z4094⟩,⟨⟨(R u7 Z714 7),(R Z5275 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1866 u99 99),(R (R Z5862 u63 63) u127 127),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7312 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4362⟩,⟨⟨Z980,Z5424,Z980,Z980⟩,⟨(R Z2077 u120 120),(R Z6292 u77 77),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,(R Z7639 u24 24),Z3376,Z3376⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5029,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1374,(R (R Z5613 u106 106) u117 117),Z1374,Z1374⟩,⟨Z2472,(R Z6785 u80 80),Z2472,Z2472⟩,Z3778⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5153 u84 84) u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1692 65),(R (R Z5753 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,Z7023,Z2695,Z2695⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z5320 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7416 u35 35) u80 80) u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4416⟩,⟨⟨Z1082,(R (R Z5463 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u46 Z2141 46),(R Z6358 u24 24),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3441,(R (R (R Z7714 u24 24) u35 35) u99 99),Z3441,Z3441⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4913 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R (R Z5469 u106 106) u117 117),Z1103,Z1103⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨Z3471,(R Z7728 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z247,(R (R Z5046 u63 63) u127 127),Z247,Z247⟩,⟨Z1389,(R (R Z5631 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6799 u35 35) u99 99),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3801⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1712,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1712,Z1712⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7046 u35 35) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5333 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z6028,Z1937,Z1937⟩,⟨Z3118,(R (R (R Z7454 u35 35) u80 80) u99 99),Z3118,Z3118⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1123,Z1123⟩,⟨Z2259,(R (R Z6468 u35 35) u99 99),Z2259,Z2259⟩,⟨Z3530,(R (R Z7777 u35 35) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5082 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1497 u77 77),(R Z5665 u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6861,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u76 Z596 76),(R Z5202 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1754,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1754,Z1754⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z7145 u35 35) u99 99),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4229⟩,⟨⟨Z877,(R Z5366 u90 90),Z877,Z877⟩,⟨(R u7 Z1986 7),(R Z6112 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z7524 u28 28) u35 35) u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5544 u106 106),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2347 u77 77),(R Z6556 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1577 u63 63),(R (R Z5701 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2635,(R Z6902 u80 80),Z2635,Z2635⟩,(R Z4060 u90 90)⟩,⟨⟨(R u46 Z670 46),(R (R Z5246 u63 63) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1839 u35 35),(R Z5833 u117 117),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u121 Z2954 121),(R Z7246 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z938,(R (R (R Z5396 u63 63) u90 90) u127 127),Z938,Z938⟩,⟨(R u56 Z2044 56),(R Z6248 u77 77),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3337,(R (R (R Z7590 u28 28) u35 35) u99 99),Z3337,Z3337⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5012 u106 106) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R (R Z5597 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6652 u35 35) u99 99),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3713⟩,⟨⟨(R u65 Z422 65),(R (R Z5139 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z5730,Z1637,Z1637⟩,⟨(R u56 Z2677 56),(R (R (R Z6985 u24 24) u35 35) u99 99),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4114⟩,⟨⟨(R u7 Z723 7),(R (R Z5291 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1876,Z5964,Z1876,Z1876⟩,⟨(R u57 Z3032 57),(R (R (R Z7336 u35 35) u77 77) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4374⟩,⟨⟨Z1032,(R Z5433 u106 106),Z1032,Z1032⟩,⟨Z2083,(R (R Z6312 u28 28) u80 80),Z2083,Z2083⟩,⟨Z3390,(R (R (R (R Z7690 u24 24) u28 28) u35 35) u99 99),Z3390,Z3390⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1107,Z1107⟩,⟨(R Z2210 u35 35),(R Z6408 u24 24),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3498,(R (R (R Z7741 u28 28) u35 35) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z270,(R Z5059 u84 84),Z270,Z270⟩,⟨(R u76 Z1426 76),Z5638,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),(R (R Z6822 u35 35) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1723,(R (R Z5764 u106 106) u117 117),Z1723,Z1723⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7061 u35 35) u77 77) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5342 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R Z6044 u80 80),Z1957,Z1957⟩,⟨Z3123,(R (R (R Z7470 u35 35) u80 80) u99 99),Z3123,Z3123⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4956 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z5514,Z1127,Z1127⟩,⟨(R u76 Z2287 76),Z6492,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3564,(R (R Z7801 u35 35) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z320 71),(R Z5090 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2589,(R (R Z6866 u35 35) u99 99),Z2589,Z2589⟩,Z3863⟩,⟨⟨Z620,Z5214,Z620,Z620⟩,⟨(R Z1762 u106 106),(R Z5794 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7156 u35 35) u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4248⟩,⟨⟨Z881,(R (R Z5374 u90 90) u106 106),Z881,Z881⟩,⟨(R u7 Z1997 7),(R (R Z6144 u35 35) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7539 u35 35) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4549 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4993 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6588,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3617⟩,⟨⟨(R u71 Z363 71),(R Z5122 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R Z5709 u106 106),Z1585,Z1585⟩,⟨(R Z2660 u99 99),(R Z6923 u77 77),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z4074⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),Z5262,(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1858,(R (R Z5846 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u121 Z2958 121),(R (R Z7274 u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4332 u106 106)⟩,⟨⟨Z958,(R Z5406 u90 90),Z958,Z958⟩,⟨Z2057,(R Z6264 u77 77),Z2057,Z2057⟩,⟨Z3352,Z7602,Z3352,Z3352⟩,Z4628⟩⟩,⟨⟨⟨Z164,(R Z5016 u106 106),Z164,Z164⟩,⟨Z1361,Z5603,Z1361,Z1361⟩,⟨(R (R Z2453 u107 107) u127 127),Z6688,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3730⟩,⟨⟨Z446,(R Z5146 u84 84),Z446,Z446⟩,⟨(R Z1653 u80 80),Z5736,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2681,(R Z6997 u28 28),Z2681,Z2681⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5302 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨(R u121 Z3048 121),(R (R (R Z7377 u35 35) u77 77) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4384 u106 106)⟩,⟨⟨Z1049,Z5447,Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R (R (R Z6324 u35 35) u80 80) u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3417,(R Z7697 u24 24),Z3417,Z3417⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4929,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z5486,Z1112,Z1112⟩,⟨Z2244,(R (R Z6424 u35 35) u99 99),Z2244,Z2244⟩,⟨Z3509,(R (R (R Z7749 u28 28) u35 35) u99 99),Z3509,Z3509⟩⟩,⟨⟨Z290,(R Z5067 u84 84),Z290,Z290⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5648 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2525 57),(R Z6835 u24 24),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3829⟩,⟨⟨(R u76 Z582 76),(R Z5185 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1732,(R Z5769 u106 106),Z1732,Z1732⟩,⟨(R u126 Z2818 126),(R Z7076 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4199⟩,⟨⟨(R u65 Z851 65),(R Z5347 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R Z6064 u28 28),Z1966,Z1966⟩,⟨(R u126 Z3197 126),(R Z7490 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4968,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z5522 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2299 46),(R Z6512 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3572,(R (R Z7823 u35 35) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z327 71),(R Z5097 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1546 126),(R (R Z5676 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2607,Z6879,Z2607,Z2607⟩,Z3875⟩,⟨⟨Z652,(R Z5225 u106 106),Z652,Z652⟩,⟨Z1830,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R (R (R Z7181 u35 35) u77 77) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4260 u90 90)⟩,⟨⟨Z909,(R (R (R Z5378 u90 90) u106 106) u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),(R (R Z6206 u35 35) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R (R Z7550 u35 35) u99 99),Z3323,Z3323⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5001 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6624,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3633⟩,⟨⟨(R u71 Z370 71),(R Z5127 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5713 u106 106) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2665 u99 99),(R Z6937 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z5271 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1863,Z5855,Z1863,Z1863⟩,⟨(R u121 Z2962 121),(R (R Z7295 u77 77) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4346⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2069,(R Z6276 u77 77),Z2069,Z2069⟩,⟨Z3372,Z7628,Z3372,Z3372⟩,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5022 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1369,(R Z5610 u106 106),Z1369,Z1369⟩,⟨Z2461,(R (R Z6741 u35 35) u99 99),Z2461,Z2461⟩,Z3763⟩,⟨⟨(R Z462 u12 12),(R (R Z5150 u84 84) u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1658 u80 80),(R (R Z5746 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2685 56),(R (R Z7018 u35 35) u99 99),(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R Z779 u12 12),(R (R Z5312 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1921 u117 117),Z5996,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R (R Z7382 u35 35) u77 77) u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4400⟩,⟨⟨(R Z1074 u117 117),Z5456,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2128 121),(R Z6348 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7708 u24 24),Z3427,Z3427⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4941 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,Z5492,Z1116,Z1116⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨Z3522,(R (R (R Z7753 u28 28) u35 35) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z295,(R (R Z5076 u84 84) u90 90),Z295,Z295⟩,⟨(R (R Z1470 u30 30) u61 61),Z5661,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6844 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R u76 Z592 76),(R Z5194 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1739,(R Z5777 u106 106),Z1739,Z1739⟩,⟨(R u56 Z2828 56),(R (R (R Z7121 u24 24) u35 35) u99 99),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4215 u106 106)⟩,⟨⟨Z864,(R (R Z5354 u90 90) u107 107),Z864,Z864⟩,⟨(R Z1975 u110 110),Z6084,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3203 126),(R (R (R Z7515 u24 24) u35 35) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4978 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1222,(R Z5538 u117 117),Z1222,Z1222⟩,⟨Z2310,(R Z6532 u24 24),Z2310,Z2310⟩,⟨Z3591,(R (R Z7830 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z334,(R (R Z5105 u84 84) u106 106),Z334,Z334⟩,⟨Z1556,Z5691,Z1556,Z1556⟩,⟨Z2612,Z6892,Z2612,Z2612⟩,(R Z4051 u84 84)⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨Z1834,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1834,Z1834⟩,⟨(R u121 Z2949 121),(R (R Z7220 u35 35) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5384 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z6224,Z2030,Z2030⟩,⟨Z3327,(R (R Z7578 u24 24) u28 28),Z3327,Z3327⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5586 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R (R Z6638 u35 35) u99 99),Z2401,Z2401⟩,Z3665⟩,⟨⟨(R u1 Z396 1),(R Z5133 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z6944 u80 80),Z2670,Z2670⟩,Z4095⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1867 u99 99),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7313 u35 35) u77 77) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4364⟩,⟨⟨Z986,Z5426,Z986,Z986⟩,⟨(R Z2079 u120 120),(R Z6296 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3382,(R Z7641 u24 24),Z3382,Z3382⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5035 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1375,Z1375⟩,⟨Z2485,(R (R (R Z6786 u35 35) u80 80) u99 99),Z2485,Z2485⟩,Z3780⟩,⟨⟨Z493,(R (R Z5155 u84 84) u106 106),Z493,Z493⟩,⟨(R u65 Z1694 65),(R (R Z5754 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,Z7032,Z2700,Z2700⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z784 u12 12),(R (R Z5323 u90 90) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u46 Z1926 46),Z6012,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3106,(R (R Z7436 u24 24) u80 80),Z3106,Z3106⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5465 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2143 46),(R Z6360 u24 24),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3443,(R (R (R Z7715 u24 24) u35 35) u99 99),Z3443,Z3443⟩,(R (R Z4732 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4914 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R Z5471 u106 106),Z1104,Z1104⟩,⟨(R u46 Z2154 46),Z6392,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3472,(R Z7732 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z267,(R (R Z5050 u63 63) u127 127),Z267,Z267⟩,⟨Z1390,Z5632,Z1390,Z1390⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6807 u24 24),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3803⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1713,(R Z5761 u106 106),Z1713,Z1713⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7055 u77 77),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5334 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨Z3119,(R (R (R Z7461 u35 35) u80 80) u99 99),Z3119,Z3119⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4953,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z5509,Z1124,Z1124⟩,⟨(R Z2268 u12 12),Z6472,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3531,(R (R Z7780 u35 35) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5083 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1498 u77 77),(R Z5666 u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2584 u58 58),(R (R Z6863 u35 35) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3860⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5206 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1757,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1757,Z1757⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z7152 u35 35) u99 99),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z4231⟩,⟨⟨Z878,(R Z5371 u90 90),Z878,Z878⟩,⟨(R u7 Z1987 7),Z6120,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3302 126),(R Z7527 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4990 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5545 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6560 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3614⟩,⟨⟨(R u7 Z341 7),(R (R Z5117 u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1579 u63 63),(R Z5703 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2643,(R Z6919 u77 77),Z2643,Z2643⟩,Z4062⟩,⟨⟨Z695,(R Z5248 u106 106),Z695,Z695⟩,⟨(R Z1843 u35 35),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u121 Z2955 121),(R (R (R Z7250 u28 28) u35 35) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨Z940,(R Z5397 u90 90),Z940,Z940⟩,⟨(R u56 Z2047 56),(R (R Z6252 u24 24) u77 77),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5013 u106 106),Z141,Z141⟩,⟨Z1355,(R Z5598 u106 106),Z1355,Z1355⟩,⟨(R (R Z2450 u107 107) u127 127),Z6656,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3716⟩,⟨⟨(R u65 Z428 65),(R Z5141 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1639,(R (R Z5731 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u56 Z2678 56),(R Z6988 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4116⟩,⟨⟨(R u7 Z725 7),Z5292,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,(R Z5968 u77 77),Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R (R (R (R Z7346 u24 24) u35 35) u77 77) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4375⟩,⟨⟨Z1038,Z5436,Z1038,Z1038⟩,⟨(R u57 Z2086 57),(R Z6316 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,(R (R Z7693 u24 24) u28 28),Z3412,Z3412⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4924,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨(R Z2213 u35 35),Z6416,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3500,(R Z7743 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z287,(R Z5060 u84 84),Z287,Z287⟩,⟨Z1427,(R (R Z5642 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3826⟩,⟨⟨(R u76 Z576 76),(R Z5178 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1724,(R Z5766 u106 106),Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7070 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4194⟩,⟨⟨(R u65 Z845 65),(R (R Z5343 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7471 u35 35) u80 80) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨Z35,Z4959,Z35,Z35⟩,⟨Z1128,Z5516,Z1128,Z1128⟩,⟨(R u76 Z2288 76),(R Z6500 u24 24),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3566,(R (R Z7802 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z322 71),(R Z5091 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1536 126),(R Z5672 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2599,(R (R Z6867 u35 35) u99 99),Z2599,Z2599⟩,Z3864⟩,⟨⟨Z621,Z5215,Z621,Z621⟩,⟨(R Z1763 u106 106),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z7157 u35 35) u99 99),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z882,(R (R Z5375 u90 90) u106 106),Z882,Z882⟩,⟨(R u71 Z2007 71),Z6168,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z7544,Z3317,Z3317⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4994,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),Z5559,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6592,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3619⟩,⟨⟨(R u71 Z364 71),(R (R Z5123 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1591,(R Z5710 u106 106),Z1591,Z1591⟩,⟨Z2661,(R Z6924 u77 77),Z2661,Z2661⟩,Z4080⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5267 u63 63) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1859,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1859,Z1859⟩,⟨(R u121 Z2959 121),(R (R Z7275 u35 35) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4340⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2058,(R (R (R Z6266 u35 35) u77 77) u99 99),Z2058,Z2058⟩,⟨Z3353,(R (R Z7613 u35 35) u99 99),Z3353,Z3353⟩,Z4632⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5017 u106 106) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z6708,Z2454,Z2454⟩,Z3742⟩,⟨⟨Z450,(R (R (R Z5147 u63 63) u84 84) u127 127),Z450,Z450⟩,⟨(R Z1655 u80 80),(R (R Z5737 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2682,(R (R Z7009 u35 35) u99 99),Z2682,Z2682⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R Z5306 u63 63) u127 127),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨(R u121 Z3059 121),(R (R (R Z7378 u35 35) u77 77) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4387 u107 107)⟩,⟨⟨Z1054,Z5452,Z1054,Z1054⟩,⟨(R u57 Z2099 57),(R Z6328 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3422,(R (R (R Z7698 u24 24) u35 35) u99 99),Z3422,Z3422⟩,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4933 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z5487 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,⟨Z3512,(R (R (R Z7750 u28 28) u35 35) u99 99),Z3512,Z3512⟩⟩,⟨⟨Z291,(R Z5071 u84 84),Z291,Z291⟩,⟨Z1447,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6837 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1734,(R Z5772 u106 106),Z1734,Z1734⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7084 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4200⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u110 110),(R (R Z6074 u35 35) u99 99),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3199 126),(R Z7491 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4969 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2300 46),(R Z6516 u24 24),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3574,(R (R Z7825 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z329 71),(R Z5100 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,(R Z5678 u107 107),Z1553,Z1553⟩,⟨Z2608,Z6880,Z2608,Z2608⟩,Z3881⟩,⟨⟨Z653,Z5229,Z653,Z653⟩,⟨Z1831,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R Z7193 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5380 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z6208 u35 35) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,Z7569,Z3324,Z3324⟩,(R (R Z4574 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5002 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6632 u35 35) u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3641⟩,⟨⟨Z387,(R (R Z5128 u84 84) u106 106),Z387,Z387⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5715 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2666,(R Z6938 u80 80),Z2666,Z2666⟩,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5272 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1864,(R (R Z5856 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u121 Z2963 121),(R (R Z7298 u77 77) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4350⟩,⟨⟨Z973,(R Z5421 u106 106),Z973,Z973⟩,⟨Z2071,(R Z6280 u77 77),Z2071,Z2071⟩,⟨Z3373,(R Z7634 u24 24),Z3373,Z3373⟩,Z4652⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,(R Z5611 u106 106),Z1372,Z1372⟩,⟨Z2463,(R (R Z6757 u35 35) u99 99),Z2463,Z2463⟩,Z3775⟩,⟨⟨(R u76 Z467 76),(R (R Z5151 u84 84) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2686,(R (R Z7020 u35 35) u99 99),Z2686,Z2686⟩,(R Z4165 u84 84)⟩,⟨⟨(R Z780 u12 12),(R (R Z5317 u90 90) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1922 u117 117),(R (R Z6002 u35 35) u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7400 u24 24) u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4405 u117 117)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z5457,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6352,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3428,(R Z7710 u24 24),Z3428,Z3428⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4942 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,(R (R Z5493 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2253,(R Z6452 u24 24),Z2253,Z2253⟩,⟨Z3524,(R Z7764 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z296,(R (R Z5077 u84 84) u90 90),Z296,Z296⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5662 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6846 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5195 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1741,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1741,Z1741⟩,⟨(R u56 Z2829 56),(R Z7126 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4216 u106 106)⟩,⟨⟨Z873,(R Z5355 u90 90),Z873,Z873⟩,⟨(R Z1976 u110 110),Z6092,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7518 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4515 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5541 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R (R Z6542 u28 28) u35 35) u99 99),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3594,Z7843,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z335 7),(R Z5107 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1558,(R (R Z5692 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2613,(R (R Z6894 u35 35) u99 99),Z2613,Z2613⟩,(R Z4052 u84 84)⟩,⟨⟨(R u46 Z659 46),Z5240,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1836,(R (R Z5822 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u121 Z2950 121),(R (R Z7231 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2035,(R (R Z6236 u77 77) u80 80),Z2035,Z2035⟩,⟨Z3331,(R (R (R Z7581 u24 24) u35 35) u99 99),Z3331,Z3331⟩,(R (R (R Z4586 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5587,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R (R Z6644 u35 35) u99 99),Z2423,Z2423⟩,Z3689⟩,⟨⟨(R u1 Z398 1),(R Z5136 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5725,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6957,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4100⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1868 u99 99),(R (R Z5868 u63 63) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u57 Z3020 57),(R Z7320 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5427 u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2080 u120 120),(R Z6300 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3384,(R (R Z7668 u35 35) u99 99),Z3384,Z3384⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5036,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1378,(R Z5618 u107 107),Z1378,Z1378⟩,⟨Z2488,(R Z6791 u80 80),Z2488,Z2488⟩,Z3783⟩,⟨⟨Z512,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z512,Z512⟩,⟨(R u65 Z1695 65),(R (R Z5755 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,(R Z7037 u77 77),Z2706,Z2706⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z811,(R (R (R Z5326 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1928,Z6016,Z1928,Z1928⟩,⟨Z3114,(R (R (R (R Z7437 u24 24) u35 35) u80 80) u99 99),Z3114,Z3114⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5466 u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2145,(R Z6364 u28 28),Z2145,Z2145⟩,⟨Z3445,(R (R (R Z7716 u24 24) u35 35) u99 99),Z3445,Z3445⟩,(R Z4909 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4915 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1105,Z1105⟩,⟨(R Z2160 u58 58),Z6400,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3489,(R (R (R Z7734 u28 28) u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z268,(R (R (R Z5053 u63 63) u117 117) u127 127),Z268,Z268⟩,⟨Z1391,Z5633,Z1391,Z1391⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6808 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3805⟩,⟨⟨(R Z545 u107 107),(R Z5172 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1714,(R Z5762 u106 106),Z1714,Z1714⟩,⟨Z2735,(R Z7056 u77 77),Z2735,Z2735⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1953,Z6036,Z1953,Z1953⟩,⟨Z3120,(R Z7466 u80 80),Z3120,Z3120⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4954,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z5510,Z1125,Z1125⟩,⟨Z2285,Z6476,Z2285,Z2285⟩,⟨Z3534,(R (R Z7798 u35 35) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5086 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1499 u77 77),(R (R Z5668 u106 106) u117 117),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6864 u35 35) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1759 u106 106),(R Z5790 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z7153 u35 35) u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4232⟩,⟨⟨Z879,(R (R (R Z5372 u63 63) u90 90) u127 127),Z879,Z879⟩,⟨(R u7 Z1992 7),(R Z6132 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z7529 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4991,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R Z5546 u106 106),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6576 u35 35) u99 99),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3615⟩,⟨⟨(R u7 Z343 7),(R Z5120 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1580,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1580,Z1580⟩,⟨Z2646,(R Z6920 u77 77),Z2646,Z2646⟩,Z4064⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R (R Z5257 u63 63) u127 127),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1856,(R (R Z5837 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u121 Z2956 121),(R (R Z7258 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4316⟩,⟨⟨Z941,(R Z5398 u90 90),Z941,Z941⟩,⟨(R u56 Z2049 56),(R (R Z6256 u28 28) u77 77),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3341,(R Z7595 u28 28),Z3341,Z3341⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5014 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R Z2451 u127 127),Z6664,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3718⟩,⟨⟨(R Z436 u77 77),(R Z5142 u84 84),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1643,Z5732,Z1643,Z1643⟩,⟨(R u56 Z2679 56),(R Z6990 u24 24),(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z5297 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R Z5972 u80 80),Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R (R (R (R Z7355 u28 28) u35 35) u77 77) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4379⟩,⟨⟨Z1044,(R (R Z5442 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z6320 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R (R Z7695 u24 24) u28 28),Z3413,Z3413⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4926,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,Z5483,Z1109,Z1109⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨Z3501,(R Z7744 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z288,(R (R Z5063 u84 84) u106 106),Z288,Z288⟩,⟨(R u76 Z1430 76),(R Z5643 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2518 57),(R (R (R Z6832 u24 24) u35 35) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨(R u76 Z580 76),(R Z5181 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2815 126),(R Z7073 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4195⟩,⟨⟨(R u65 Z847 65),(R Z5345 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z7472 u35 35) u80 80) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4961,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z5517 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z6506 u24 24) u35 35) u99 99),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3568,Z7808,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5092 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1541 126),(R Z5673 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2602,(R (R Z6868 u35 35) u99 99),Z2602,Z2602⟩,Z3866⟩,⟨⟨Z623,(R (R Z5221 u63 63) u127 127),Z623,Z623⟩,⟨(R Z1764 u106 106),(R Z5796 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z7173 u77 77) u80 80),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z887,(R (R Z5376 u90 90) u106 106),Z887,Z887⟩,⟨(R u71 Z2012 71),(R Z6172 u77 77),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R (R Z7547 u35 35) u99 99),Z3319,Z3319⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4995,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),(R Z5562 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6600,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3620⟩,⟨⟨(R u71 Z366 71),(R Z5125 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1600 u87 87),(R Z5711 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2663 u99 99),(R (R (R Z6925 u35 35) u77 77) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4082 u106 106)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5268 u106 106) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1860,(R (R Z5852 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2960 121),(R (R Z7276 u35 35) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4341⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2061,(R (R (R Z6268 u35 35) u77 77) u99 99),Z2061,Z2061⟩,⟨Z3355,(R (R Z7614 u35 35) u99 99),Z3355,Z3355⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1364 u28 28),(R (R Z5608 u106 106) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R Z6720 u24 24),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3756⟩,⟨⟨Z459,(R (R (R Z5148 u84 84) u106 106) u107 107),Z459,Z459⟩,⟨(R Z1656 u80 80),Z5741,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2683 56),Z7014,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4136 u84 84)⟩,⟨⟨Z774,(R Z5308 u117 117),Z774,Z774⟩,⟨Z1919,(R Z5988 u24 24),Z1919,Z1919⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R (R Z7379 u35 35) u77 77) u99 99),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4392⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5453 u63 63) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2105,(R Z6332 u80 80),Z2105,Z2105⟩,⟨Z3424,(R Z7701 u24 24),Z3424,Z3424⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4936 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z2247,Z6432,Z2247,Z2247⟩,⟨Z3519,(R (R (R Z7751 u28 28) u35 35) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z293,(R (R (R Z5072 u63 63) u84 84) u127 127),Z293,Z293⟩,⟨Z1461,(R Z5653 u106 106),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6838 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3832⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1736,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1736,Z1736⟩,⟨Z2825,(R (R Z7088 u35 35) u99 99),Z2825,Z2825⟩,Z4206⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1972 u110 110),(R (R Z6076 u35 35) u99 99),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3200 126),(R (R Z7512 u24 24) u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4509 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4970 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5532 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2302 46),(R Z6524 u24 24),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3579,(R (R Z7828 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨Z2610,Z6884,Z2610,Z2610⟩,Z3899⟩,⟨⟨Z654,(R (R Z5234 u63 63) u127 127),Z654,Z654⟩,⟨Z1832,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R (R (R Z7195 u35 35) u80 80) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6212,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z7572,Z3325,Z3325⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨Z88,Z5004,Z88,Z88⟩,⟨(R u121 Z1279 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6634 u35 35) u99 99),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3656⟩,⟨⟨(R u1 Z389 1),(R (R Z5129 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5716 u63 63) u106 106) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u56 Z2667 56),(R (R (R Z6939 u35 35) u80 80) u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4092⟩,⟨⟨(R u7 Z713 7),(R (R Z5273 u106 106) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1865 u99 99),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u121 Z2964 121),(R (R (R (R Z7300 u35 35) u77 77) u80 80) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4354 u117 117)⟩,⟨⟨Z974,Z5423,Z974,Z974⟩,⟨Z2074,(R Z6284 u77 77),Z2074,Z2074⟩,⟨Z3375,(R (R (R Z7636 u24 24) u35 35) u99 99),Z3375,Z3375⟩,Z4656⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,(R Z5612 u106 106),Z1373,Z1373⟩,⟨(R u46 Z2469 46),(R (R (R Z6772 u35 35) u77 77) u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3776⟩,⟨⟨(R u76 Z477 76),(R (R Z5152 u84 84) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1668 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2694,(R (R Z7021 u35 35) u99 99),Z2694,Z2694⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z781 u12 12),(R Z5319 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1923 u117 117),(R (R Z6004 u35 35) u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7404 u35 35) u80 80) u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4408 u117 117)⟩,⟨⟨Z1076,Z5459,Z1076,Z1076⟩,⟨Z2140,Z6356,Z2140,Z2140⟩,⟨Z3430,(R (R (R Z7713 u24 24) u35 35) u99 99),Z3430,Z3430⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4945 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R (R Z5498 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2254,(R Z6456 u28 28),Z2254,Z2254⟩,⟨Z3527,(R Z7765 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z298,(R (R (R Z5078 u84 84) u90 90) u106 106),Z298,Z298⟩,⟨Z1495,(R (R Z5663 u106 106) u107 107),Z1495,Z1495⟩,⟨Z2560,(R (R Z6849 u35 35) u99 99),Z2560,Z2560⟩,Z3854⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5198 u90 90) u106 106),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1744,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1744,Z1744⟩,⟨(R u56 Z2831 56),(R (R (R Z7130 u28 28) u35 35) u99 99),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4220 u107 107)⟩,⟨⟨Z875,(R (R (R Z5362 u63 63) u90 90) u127 127),Z875,Z875⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u126 Z3206 126),(R Z7520 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4981 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5542 u106 106) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R (R Z6544 u28 28) u35 35) u99 99),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3609⟩,⟨⟨(R u7 Z336 7),(R Z5109 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1559,Z5696,Z1559,Z1559⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,Z4055⟩,⟨⟨Z663,Z5241,Z663,Z663⟩,⟨Z1837,(R (R Z5827 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2952 121),(R Z7240 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4308 u90 90)⟩,⟨⟨Z922,(R (R Z5393 u90 90) u117 117),Z922,Z922⟩,⟨(R u56 Z2036 56),(R Z6240 u77 77),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3333,(R Z7586 u24 24),Z3333,Z3333⟩,(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5588 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2429,(R (R Z6646 u35 35) u99 99),Z2429,Z2429⟩,Z3696⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5726,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R (R Z6964 u35 35) u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4104⟩,⟨⟨(R u7 Z720 7),(R Z5288 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1870,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1870,Z1870⟩,⟨(R u57 Z3021 57),(R (R (R Z7325 u35 35) u77 77) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z5430 u63 63) u127 127),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2081 u120 120),(R Z6304 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3385,(R (R Z7669 u35 35) u99 99),Z3385,Z3385⟩,Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5037,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1381,(R Z5619 u107 107),Z1381,Z1381⟩,⟨Z2497,(R Z6795 u24 24),Z2497,Z2497⟩,Z3784⟩,⟨⟨(R Z514 u12 12),(R (R Z5158 u84 84) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7038 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5327 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨Z3115,(R (R Z7442 u24 24) u80 80),Z3115,Z3115⟩,Z4440⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5467 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2147 46),(R (R Z6374 u35 35) u99 99),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3469,(R (R (R Z7717 u24 24) u35 35) u99 99),Z3469,Z3469⟩,(R Z4910 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22128 ok22128)
