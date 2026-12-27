import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 127554489204768) (lf 57349)) (node (lf 2886000675) (lf 136347495727111) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 1053952271081603124) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690218) (lf 693629111553441800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 900799099506311300) (lf 102263641554984) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 864776897073512476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980237) (lf 1116992771199893558) (lf 13758980237) (lf 13758980237)) (node (lf 206716307161204) (lf 8191327221019652587528) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957257) (lf 15033491508) (lf 1044953874765119568) (lf 5435957257)) (node (lf 16040452263) (lf 1035927976698888232) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 123158724788296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 7674737324360576057356) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 1035933476472012864) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 8633895976193365557292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101264080) (lf 9150639029324633423974) (lf 15101264080) (lf 15101264080)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335429) (lf 3219847) (lf 972891874627551264) (lf 1335429)) (node (lf 55528894275619) (lf 900805692213231644) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 119853479051316) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 999873890375434248) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 9060515880) (lf 1044931881982099498) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 85768618557468) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1035930175722405946) (lf 7449862223) (lf 7449862223)) (node (lf 16577847519) (lf 7674512144379207122956) (lf 16577847519) (lf 16577847519))) (node (node (lf 10134659219) (lf 136348770959412) (lf 10134659219) (lf 10134659219)) (node (lf 105564995960976) (lf 105559827677224) (lf 105564995960976) (lf 105564995960976)) (node (lf 1843417) (lf 9150639012831959007304) (lf 1843417) (lf 1843417)) (node (lf 3211559) (lf 7969687075554907602964) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 123158993625164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 900814490185564204) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 936838890701586468) (lf 1892455) (lf 1892455)) (node (lf 3539277) (lf 7969885235038023893014) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 792723698531827748) (lf 2483101701)) (node (lf 11544076420) (lf 8633850931400998748188) (lf 11544076420) (lf 11544076420)) (node (lf 1663051) (lf 8633913996089433210934) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 864785690750451723) (lf 7674737344151785357360) (lf 139275)) (node (lf 95119232770189) (lf 9150638988642703196188) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 900825484362317888) (lf 5436448785) (lf 5436448785)) (node (lf 3383707) (lf 8781343810401557757964) (lf 3383707) (lf 3383707))) (node (node (lf 10537312403) (lf 100064887078966) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461588500) (lf 15033090088) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584816600607743361050) (lf 9150621000632472748108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3506477) (lf 7453250299084138692628) (lf 3506477) (lf 3506477))) (node (node (lf 103914386186389) (lf 126450683002891) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953551024) (lf 1035951071141085228) (lf 12953551024) (lf 12953551024)) (node (lf 135805726941383) (lf 5460866824533992112136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 7453223280784909303834) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 85770967482396) (lf 828755801064947750) (lf 188423)) (node (lf 1035927981061849222) (lf 819740899860201500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 9150503894947532996662) (lf 129207314768067) (lf 129207314768067)) (node (lf 958517) (lf 909828288926007304) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 972891881070067792) (lf 1433739)) (node (lf 1433647) (lf 105557411659816) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1008926176184057920) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7453232280287582666764) (lf 3260687) (lf 3260687))) (node (node (lf 12416376981) (lf 1053944574500093963) (lf 12416376981) (lf 12416376981)) (node (lf 828762948696850582) (lf 1117021358502264872) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12913148743045081579550) (lf 123159932862554) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 1044949472692011028) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 15033491556) (lf 6375596055) (lf 6375596055)) (node (lf 1679561) (lf 981886979388424244) (lf 1679561) (lf 1679561)) (node (lf 1925227) (lf 6124985639985762959368) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 127555698114586) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548869) (lf 3391859) (lf 936845484885409824) (lf 548869)) (node (lf 11476967587) (lf 1053968763756265483) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 123158993141812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726093) (lf 6493947543058389352456) (lf 15906726093) (lf 15906726093))) (node (node (lf 352267) (lf 105557411561483) (lf 7674737338654227218470) (lf 352267)) (node (lf 102815948431523) (lf 900805693153017884) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480269) (lf 7379562422871689527354) (lf 15906480269) (lf 15906480269)) (node (lf 136904835801273) (lf 1071984263790706696) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731940489) (lf 9060515892) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 918836583665713192) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907527) (lf 1008926176720928840) (lf 65427317907527) (lf 65427317907527)) (node (lf 3473693) (lf 8781559983183671934988) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103366643826858) (lf 837764095402262572) (lf 103366643826858) (lf 103366643826858)) (node (lf 7181492323) (lf 74775045341192) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 1044926383081701398) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3441021) (lf 828753601907441700) (lf 1335431)) (node (lf 29139809902597) (lf 123155771621404) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 15033204788) (lf 128107668906183) (lf 128107668906183)) (node (lf 1076488969238724782) (lf 6493992579054663139336) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95118293082253) (lf 126450682626059) (lf 7674755355251759988778) (lf 95118293082253)) (node (lf 26941055082509) (lf 1008926173768138780) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 8486484160886587736122) (lf 16040730831) (lf 16040730831)) (node (lf 1949918) (lf 8781316788803793485836) (lf 1949918) (lf 1949918))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 981894675969933352) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1117004865827684428) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408169) (lf 81368021467156) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236565) (lf 112159514984524) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 1008918478260371500) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 936842189236469802) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 1044953870872805398) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9463472261) (lf 85771235524636) (lf 8191147092427720228900) (lf 9463472261)) (node (lf 56628540153895) (lf 864776894657495068) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040083011) (lf 864791190724673590) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 6494019600652427411464) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 94563771711499) (lf 7674755358550294872112) (lf 253963)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 8633977051981774651456) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 76969974956044) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 1053942377423388726) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 123159932780584) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1035947767908483158) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 936849887495585812) (lf 3260721) (lf 3260721))) (node (node (lf 103364630364300) (lf 136347495612427) (lf 103364630364300) (lf 103364630364300)) (node (lf 6644392003) (lf 1116987273641754668) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394278) (lf 6051162634893771505672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 7453232287984164061210) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 1053928084040663068) (lf 7305703377987562766374) (lf 1237127)) (node (lf 22542605918217) (lf 8486322014807327686684) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1053942375477067830) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 1071957875511640072) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 102258474123275) (lf 130857454469230) (lf 1695879)) (node (lf 7449485359) (lf 119852807651368) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 9150566950839874437184) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 14564139159) (lf 900825487650652224) (lf 14564139159) (lf 14564139159)) (node (lf 1107986125593821334) (lf 900814488306352172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321435) (lf 1053962166686482522) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 693636810148102166) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 126458870415371) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1116994970222805044) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549482) (lf 7969660047360073564168) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457383) (lf 1044943975536443418) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 118759604551712) (lf 548875)) (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1117004865827602484) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7969687068957837836296) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 112155286634507) (lf 8191291208715307974694) (lf 1400971)) (node (lf 129204361715875) (lf 8486403079600620503068) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 8043681238323460374586) (lf 5436465223) (lf 5436465223)) (node (lf 136904768684216) (lf 6051198665889813790732) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14026940553) (lf 126450682724363) (lf 14026940553) (lf 14026940553)) (node (lf 4362477585) (lf 102261292744744) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 9150566955237920948296) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 6493929535256949604372) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 123158724673547) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 864785692227010604) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007363) (lf 666609718516678668) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 7674638250666331865110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7969741127546529169444) (lf 1597579)) (node (lf 55528894341157) (lf 774704901304713244) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 126450683117620) (lf 14027399305) (lf 14027399305)) (node (lf 202317522141232) (lf 7453223270889304653832) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112710479093893) (lf 136348502523944) (lf 972878686393663536) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 9150566931048665137180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 1035951072080609338) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 100061329932299) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1053952271081603112) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8634058123372137234508) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 6493992585651732906004) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 1117004865827602443) (lf 51129237069845) (lf 51129237069845)) (node (lf 11732412989545260630046) (lf 1035922479141011500) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726957799) (lf 15570763899) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178841) (lf 84666556350490) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 127554355183652) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 981870486713958428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1008916279908171830) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 792708305369038856) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 123156845395975) (lf 8781587024572645507120) (lf 647215)) (node (lf 103915460010125) (lf 981879282806915112) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1008918479602548800) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 972854491231813644) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 864793392096739386) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 126458870415446) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 7674737328758622568468) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 119853479051275) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 100061329932340) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 7305541231908302716936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 765696603209416730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 94560953106443) (lf 8781442903887011250214) (lf 9740061023700435124228)) (node (lf 1333091880732508168) (lf 1008908581581832220) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1495245659191222346) (lf 8486484158687564480566) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 2040055) (lf 7969885227341442498568) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 109960223064116) (lf 127556636950590) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 128649974415400) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 1117015865776078912) (lf 1728659) (lf 1728659)) (node (lf 3211543) (lf 7969786150348663422988) (lf 3211543) (lf 3211543))) (node (node (lf 14564139145) (lf 105562445103168) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 123156845461548) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 9150639022727563657306) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 972859988789952534) (lf 3309887) (lf 3309887))) (node (node (lf 1297054836638056464) (lf 136354475335800) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630151028807) (lf 981890277923356724) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407546245291) (lf 6051207670890045292552) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457387) (lf 891802890870751264) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 15569764384) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 774704900767809564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658451976) (lf 126450683002932) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7449927759) (lf 792708304429383688) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957888517) (lf 15033491496) (lf 828759099868315690) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 918820092602056732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1008918479199895610) (lf 6375989323) (lf 6375989323)) (node (lf 1007709) (lf 828743704692031500) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 128652189450292) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 918839882200645672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248486510664) (lf 1035937872303915080) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326241) (lf 6272586620770541846548) (lf 3326241) (lf 3326241))) (node (node (lf 120409073901723) (lf 1053952271081603083) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 8633941012189639344172) (lf 12953559213) (lf 12953559213)) (node (lf 1053968771877191842) (lf 127552745070604) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3391821) (lf 891813891356016662) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 15033491467) (lf 7305676355290286866468) (lf 7158066364012550996100)) (node (lf 11544076450) (lf 8043555121041219354652) (lf 11544076450) (lf 11544076450)) (node (lf 128107668971721) (lf 1117019159478976564) (lf 128107668971721) (lf 128107668971721)) (node (lf 958547) (lf 1044925282630533128) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 891809487940730928) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 1035913683048103964) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 1053944574500438074) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 693631312589963276) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465157) (lf 123157516566539) (lf 29139004465157) (lf 29139004465157)) (node (lf 837769598262853778) (lf 112156897542184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 1117015866581385292) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375405) (lf 7305658332095684329492) (lf 3375405) (lf 3375405))) (node (node (lf 51129237020685) (lf 9060515926) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926223028256) (lf 8486484153190006341676) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288167) (lf 127556905820234) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342681) (lf 6272631660065350516762) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1220741) (lf 981870486713761803) (lf 7969930278730879074340) (lf 1220741)) (node (lf 127005875298467) (lf 1053928081825628188) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8043699250522946633782) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 7969786148149640167432) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 94564711235591) (lf 936857586492899398) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1053936877918584872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 105559827857472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 7674584201973245181964) (lf 3326221) (lf 3326221))) (node (node (lf 12282224791) (lf 981886982677020730) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 126450683117608) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 128649974808662) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 8191264177221939052564) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1116992771199516724) (lf 14161633475) (lf 14161633475)) (node (lf 15638249672) (lf 8190984947447971807240) (lf 15638249672) (lf 15638249672)) (node (lf 3391845) (lf 7969786158045244817434) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205152083120300038) (lf 3489988619) (lf 936849888703545382) (lf 9740205152083120300038)) (node (lf 58827831894059) (lf 7379562406379015110684) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027432139) (lf 1035951071812173878) (lf 14027432139) (lf 14027432139)) (node (lf 2023607) (lf 1044946173351772168) (lf 2023607) (lf 2023607))) (node (node (lf 3288473613) (lf 119852807651335) (lf 1044949476047454278) (lf 3288473613)) (node (lf 11879702695) (lf 100061329932328) (lf 11879702695) (lf 11879702695)) (node (lf 1728661) (lf 9150639008433912496192) (lf 1728661) (lf 1728661)) (node (lf 3326231) (lf 127555697999884) (lf 3326231) (lf 3326231))) (node (node (lf 972878684649324680) (lf 123158187737099) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 1116987273641361452) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062288) (lf 1117019166458445926) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440961) (lf 6493992586751244533782) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 126450683117579) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1116998268757737524) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 7305586267904576503816) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 101166210138144) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 891806189405683744) (lf 90117)) (node (lf 3422871587) (lf 136348502524004) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 1117002666804314164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 6051225685288554807304) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1138699) (lf 102258474024971) (lf 936839987327385638) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8486367050803601473564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513101) (lf 8634112154473037873206) (lf 15906513101) (lf 15906513101)) (node (lf 1693419988264583256) (lf 1044953869933281288) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 15032811531) (lf 1071984269159415896) (lf 3288604689)) (node (lf 1450033) (lf 1053942375476805672) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 109957874368584) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 7969885229540465754124) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 1035933474257109003) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 9150404810258172526636) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 666607519493423112) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597573) (lf 3375485) (lf 127557845057568) (lf 1597573)) (node (lf 29140078370853) (lf 918820090991149084) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013063) (lf 1035947767908483124) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943791) (lf 127552475889672) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017446539126980612) (lf 6711214091) (lf 127555698245674) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1035913683047989276) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1116994970223034426) (lf 14027448523) (lf 14027448523)) (node (lf 16510730462) (lf 7969660049559096819724) (lf 16510730462) (lf 16510730462))) (node (node (lf 10403094675) (lf 837769595577647158) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944592) (lf 1053947873035026472) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885001) (lf 123158993223756) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 8191048004439824875540) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 123158993141771) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244527) (lf 9150485875051465343020) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808365639) (lf 127554355683364) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 1044943975268007958) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 85765396856839) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 7379562420672666271798) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007715) (lf 7674593206973476683784) (lf 1007715) (lf 1007715))) (node (node (lf 253969) (lf 900814488306286603) (lf 7969885249331675054128) (lf 253969)) (node (lf 130303739125925) (lf 94561490010152) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 8043681241621995257920) (lf 5436416017) (lf 5436416017)) (node (lf 3178761) (lf 738667307118886924) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 1035927978913873974) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 6711590952) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 9150639015030982262860) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522861) (lf 7674638249566820237332) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 128649974693899) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953518256) (lf 1053965469650599980) (lf 12953518256) (lf 12953518256)) (node (lf 135805726941351) (lf 5534653800828964536328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 1044925283838492698) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 85771235917852) (lf 7674611237864660615206) (lf 319495)) (node (lf 1035927981531652230) (lf 8043600157037493141532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 123157516828726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 936849886690279432) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 127557308973136) (lf 1695883)) (node (lf 3288719403) (lf 109955995041832) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 981890278594658368) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7674593209172499939340) (lf 3293455) (lf 3293455))) (node (node (lf 14563860629) (lf 1053944576715079738) (lf 14563860629) (lf 14563860629)) (node (lf 1107986675685277862) (lf 819749693805723692) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1576312102422429726) (lf 1053965472737607770) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3440955) (lf 8191327227616722354196) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 15033204747) (lf 6375858207) (lf 6375858207)) (node (lf 1646725) (lf 123157785034804) (lf 1646725) (lf 1646725)) (node (lf 61030076604459) (lf 666607515802435592) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 909811792090742810) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 972874282441244704) (lf 548871)) (node (lf 12013838499) (lf 1053968765970890854) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 112156897542196) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 828747002958528520) (lf 15906726061) (lf 15906726061))) (node (node (lf 614411) (lf 105562444922920) (lf 7969885243834116915238) (lf 614411)) (node (lf 129204227498147) (lf 8043681221830785957916) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697804) (lf 864793388808405050) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905708339416) (lf 5534689831825006821388) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 11879456909) (lf 6711312395) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 102260353220648) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 981894676641169480) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 675621310113693716) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 109960223178824) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366643826842) (lf 8633913990591875072044) (lf 103366643826842) (lf 103366643826842)) (node (lf 7181459523) (lf 792708309462679560) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 828759098526138390) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3473789) (lf 747687702258040868) (lf 1597575)) (node (lf 55528894308389) (lf 85768618180636) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 126458870415412) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 828752500516749320) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479126669) (lf 126453166161960) (lf 101166881423408) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 981870487385358364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 8634058113476532584506) (lf 13893198023) (lf 13893198023)) (node (lf 16510730462) (lf 7453160222693544607756) (lf 16510730462) (lf 16510730462))) (node (node (lf 12013723795) (lf 918834384642424843) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 123158724673576) (lf 3557187603) (lf 3557187603)) (node (lf 15101272265) (lf 1008926176989364300) (lf 15101272265) (lf 15101272265)) (node (lf 3457321) (lf 936830091722489876) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 1035940073541779532) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 9150503889449974857772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777123) (lf 127554758336554) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 738675003700281370) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 819740903416971292) (lf 1044931881579446308) (lf 10000343173)) (node (lf 30239724199971) (lf 900805692213329948) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 8633941017687197483062) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 828755799051681800) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 94567328825388) (lf 7969930285327948841008) (lf 385035)) (node (lf 130304007577765) (lf 900814488306286632) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 9150485886046581620800) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 891789696731185164) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1053942377691824182) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 119853479051304) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 1053962166686400598) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873))) (node (node (lf 846763051944411276) (lf 123159932780551) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 9150620983040286703660) (lf 1630403) (lf 1630403)) (node (lf 8781695141208057757862) (lf 6124949611188743929864) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211615) (lf 7674593216869081333786) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 7674638259462424887334) (lf 1368199)) (node (lf 26940786663433) (lf 8633895967397272535068) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1116992771199778870) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 891787497708175368) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 102263909990452) (lf 909835981346619454) (lf 1433759)) (node (lf 3154468903) (lf 15032811560) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 123158188032064) (lf 6107586579) (lf 6107586579)) (node (lf 3227925) (lf 8781415867995595816972) (lf 3227925) (lf 3227925))) (node (node (lf 12416360585) (lf 900825483422728203) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 918828887084269612) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 1117012562409193562) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162431) (lf 7305604289999667413014) (lf 3162431) (lf 3162431))) (node (node (lf 35736342749213) (lf 128657893941354) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 900825483422728244) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355992209000575352874) (lf 8191020976244990836744) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3359083) (lf 1044953871141240858) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 15570763808) (lf 286739)) (node (lf 15235080355) (lf 1117021359509012586) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 119852807929908) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960551) (lf 1044919785072312328) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 9060401192) (lf 1044949473899970598) (lf 1663115)) (node (lf 129205167055019) (lf 8633977032190565351452) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 1008916280176607290) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 6124985642184786214924) (lf 1007723) (lf 1007723))) (node (node (lf 14027202705) (lf 128649974415367) (lf 14027202705) (lf 14027202705)) (node (lf 91880723694654925561987088) (lf 1053944574500093992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 123158724902984) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 7674521155976508391444) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 109960223293512) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 8043645201829859950636) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 666609718919331852) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7969786155846221561878) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 8191102056431446442020) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 7379472334386467536924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 128649974808628) (lf 15638143177) (lf 15638143177)) (node (lf 202317522141232) (lf 7674584199774221926408) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112711552835717) (lf 136347495235595) (lf 999900284157935664) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 123155772112924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1053965470590124090) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 981884780365135883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1117002666804314152) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189211) (lf 9150566957436944203852) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244331) (lf 7674584206371291693076) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1116987273641639980) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 15570264126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227993) (lf 891797393312579610) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 123155771719708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 900819987743703094) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 123156846141484) (lf 1044953872617635888) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 123156845396008) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 918839883811356736) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044239291965446) (lf 864793387331960843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 15033204776) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 128657893703766) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 7969885233938512265236) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 119856096378970) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 123157516566580) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 7453115184498247565320) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342687) (lf 7453250302382673575962) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481320) (lf 101166210334758) (lf 9740205138888510980100)) (node (lf 1333091880732491784) (lf 837755299309240348) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12249052440094493458444) (lf 8634058111277509328950) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712130791) (lf 1044943974328483848) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 9060401204) (lf 972891874627551294) (lf 1187857)) (node (lf 7449468967) (lf 136347495333928) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1053947873035321408) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 1044931879968833548) (lf 3227927) (lf 3227927))) (node (node (lf 101165137297544) (lf 981890280943468608) (lf 101165137297544) (lf 101165137297544)) (node (lf 136352328261814) (lf 94564711301164) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 126458870415460) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 127553415413782) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 136354475212811) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 123158187737140) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900334283) (lf 6124994647185017716744) (lf 130307900334283) (lf 130307900334283)) (node (lf 3260783) (lf 936838887815544864) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 972886377069330464) (lf 1106053)) (node (lf 1351717) (lf 85765396955164) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 128649974693940) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 891787497707929608) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42333143932933) (lf 15032713227) (lf 7305703380186586021930) (lf 42333143932933)) (node (lf 8633913991695816810634) (lf 8633995046589074866204) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 918836585276473402) (lf 7449731147) (lf 7449731147)) (node (lf 208915397509212) (lf 666609714825691148) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1812111379) (lf 136347495333895) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 105558888153128) (lf 105564995961004) (lf 105564995961004)) (node (lf 189124053770312) (lf 1053952271081832520) (lf 189124053770312) (lf 189124053770312)) (node (lf 3178789) (lf 693635710636474388) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868947) (lf 1117002667811340360) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559197) (lf 9150449846254446313516) (lf 12953559197) (lf 12953559197)) (node (lf 195720855199842) (lf 127553416159254) (lf 195720855199842) (lf 195720855199842)) (node (lf 3440973) (lf 127555698081814) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 85770966990876) (lf 7969759141945038684196) (lf 1089541)) (node (lf 94569074278532) (lf 1008900885000323100) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 1117021358502264884) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 6272640657369000624136) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 837764092583575563) (lf 972874282441359408) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1053928081826021404) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 1116994970223149114) (lf 5436465229) (lf 5436465229)) (node (lf 3449251) (lf 7305604284502109274124) (lf 3449251) (lf 3449251))) (node (node (lf 10182836931262867980292) (lf 100062269456391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703204) (lf 1053954470104891432) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961290) (lf 1035940071327170636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391789) (lf 7674593213570546450452) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875818004) (lf 6711590923) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 8634058105779951190060) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608413863) (lf 972891876976427088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 6493992588950267789338) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1351813) (lf 981870490002604060) (lf 1044949473765752868) (lf 1351813)) (node (lf 127005875364007) (lf 1116978477548339228) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 1008918478931460150) (lf 129206375243971) (lf 129206375243971)) (node (lf 135255098540210) (lf 1044931879700398088) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433745) (lf 94564711235595) (lf 972886383511928902) (lf 1433745)) (node (lf 8707709976289488486540) (lf 1116987273641295912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 1035933474257289280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 123157785665594) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 128649974808616) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567303803656044572) (lf 136347495727190) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3408183) (lf 1044946174157078548) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 1117012562409111563) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 900822184887795764) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 5534689829625983565832) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 101165405028378) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9731907717) (lf 9328558120) (lf 972878685722574886) (lf 9731907717)) (node (lf 58827831861283) (lf 7527136358968959959068) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323595) (lf 1053965470321688630) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781943) (lf 7969930263337716285448) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 119852807651339) (lf 1044953874094030918) (lf 5435957261)) (node (lf 16040468655) (lf 981884780365135912) (lf 16040468655) (lf 16040468655)) (node (lf 1777813) (lf 8043699260418551283784) (lf 1777813) (lf 1777813)) (node (lf 3162395) (lf 909804095509348364) (lf 3162395) (lf 3162395))) (node (node (lf 118759605059720) (lf 105562176782400) (lf 118759605059720) (lf 118759605059720)) (node (lf 11585104751532957909034) (lf 819749695953223724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958062288) (lf 1117021365481701482) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473729) (lf 7969732112650693017622) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 126453166162020) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 981894675969933364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7674521149379438624776) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 891803990382395424) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 909820588183601184) (lf 155653)) (node (lf 6644097059) (lf 136347495727115) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 112155958018100) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062978719843958954) (lf 6125012661583527231496) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 106507) (lf 102263909990440) (lf 972868784883220518) (lf 106507)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432077) (lf 9150620988537844842550) (lf 14027432077) (lf 14027432077)) (node (lf 206716307144792) (lf 8781623031379431981064) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436088337) (lf 15033524276) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622121) (lf 1116992771199516712) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 1035937872303800392) (lf 52232641470535) (lf 52232641470535)) (node (lf 3375389) (lf 1044943974596919308) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 1053947873035026443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 7379535393577343860780) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 666607519896076296) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7674593214670058078230) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138823) (lf 3391869) (lf 6272640672762163413028) (lf 1138823)) (node (lf 24741763391493) (lf 85767678656540) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035271) (lf 1053962166686400564) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911055) (lf 6125057697579801018376) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098442) (lf 9328951336) (lf 909820588183765034) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1053928081825906716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1008926175781404730) (lf 14027448519) (lf 14027448519)) (node (lf 2015470) (lf 8191020978444014092300) (lf 2015470) (lf 2015470))) (node (node (lf 12013707411) (lf 864791193073483830) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1116998268757737512) (lf 1466419) (lf 1466419)) (node (lf 1777865) (lf 112156897624140) (lf 1777865) (lf 1777865)) (node (lf 3260711) (lf 738671705165398036) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 112159246549068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 918828887755554860) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 792724802137096230) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7969930271034297679894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 85770967089180) (lf 7674638258362913259556) (lf 2483134469)) (node (lf 30239321546787) (lf 819740897712701468) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829174317131) (lf 864791189785149494) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007699) (lf 7969741112153366380552) (lf 1007699) (lf 1007699))) (node (node (lf 385041) (lf 918828887084204043) (lf 1044943977012838448) (lf 385041)) (node (lf 130303739125901) (lf 819749693805658152) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396576851988690042896) (lf 1008916280579260480) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 765688905285763084) (lf 3211529) (lf 3211529))) (node (node (lf 1286293) (lf 1035927976698888203) (lf 1286293) (lf 1286293)) (node (lf 34638307680295) (lf 126450683002920) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 123159932780630) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 1044931880505704468) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 128652189450326) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1117015864433901612) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 5682227753418909384712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 828759099599880230) (lf 581639)) (node (lf 8486322024707295297670) (lf 1008906382558543900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 100062269718582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 972878683709308936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 100064618266676) (lf 127557845844056) (lf 1302663)) (node (lf 3288719399) (lf 112155286732840) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8486484164185122619456) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 7305676342096147333132) (lf 3326223) (lf 3326223))) (node (node (lf 12416376969) (lf 1116994970222805003) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685277846) (lf 837764092583641132) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1576312102153994270) (lf 1117015867520909402) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3473723) (lf 6051225692985136201750) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 15033524324) (lf 10671579287) (lf 10671579287)) (node (lf 1679493) (lf 102261292744756) (lf 1679493) (lf 1679493)) (node (lf 58830516477995) (lf 7305577260705321746440) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408231) (lf 7453376403172240179226) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3473779) (lf 127555160375328) (lf 155659)) (node (lf 15235063971) (lf 1117019159478976519) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1035940071326974004) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 693629113566707720) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 109960223064104) (lf 1044943976341749798) (lf 1155211)) (node (lf 129205167038635) (lf 1008916278163341340) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 8043645209526441345082) (lf 1695823) (lf 1695823)) (node (lf 136905708339384) (lf 5682263784414951669772) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14026940557) (lf 9328951348) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 981886979388424232) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 8486484168583169130568) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522845) (lf 6051207677487115059220) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 109956934729739) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366643761306) (lf 9150422824656682041388) (lf 103366643761306) (lf 103366643761306)) (node (lf 7181459491) (lf 936823497538797576) (lf 7181459491) (lf 7181459491)) (node (lf 3457353) (lf 7305703369191469744150) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 3506557) (lf 7305658340891777351716) (lf 1204363)) (node (lf 55528088969221) (lf 1053928081825529884) (lf 55528088969221) (lf 55528088969221)) (node (lf 14564335817) (lf 128657893703732) (lf 14564335817) (lf 14564335817)) (node (lf 24696963152) (lf 738665109840494600) (lf 24696963152) (lf 24696963152))) (node (node (lf 112711552868493) (lf 128651921014824) (lf 891813893100847152) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 8486484144393913319452) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 9150566947541339553850) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 7969669056758351577100) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 918834388870463542) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 109957874253864) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 981896875664425036) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 999880487445200916) (lf 3522857) (lf 3522857))) (node (node (lf 51129505521691) (lf 1035940071326973963) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732417495893935505438) (lf 123156845740076) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108608643271) (lf 972874284790382640) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359063) (lf 765696601867157530) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 837755296490422283) (lf 972878685588357156) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 918820090991247388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 900819986804178998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 7453250292487068925960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385055) (lf 981879282806915083) (lf 8191291214212866113584) (lf 385055)) (node (lf 103915728511117) (lf 918828887084204072) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 918839882871832640) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 909804095509102604) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 1116992772206690358) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 1035947767908483112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 1117012562409111638) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375413) (lf 127555698065428) (lf 3375413) (lf 3375413))) (node (node (lf 103364630315148) (lf 123159932780555) (lf 103364630315148) (lf 103364630315148)) (node (lf 1663171) (lf 9150638997438796218412) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 6272523563778688778248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244383) (lf 6494019610548032061466) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 7969786164642314584102) (lf 1630343)) (node (lf 26940786647049) (lf 9150404801462079504412) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 1008926175512969270) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798647) (lf 972852292208803848) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 105562176487476) (lf 936857579513495614) (lf 1695903)) (node (lf 4228243499) (lf 6711312424) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 1035951072483262528) (lf 1794259) (lf 1794259)) (node (lf 3326229) (lf 7305703363693911605260) (lf 3326229) (lf 3326229))) (node (node (lf 14563844233) (lf 105562176667712) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184567) (lf 94563771777068) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 8634112174264247173210) (lf 15101321423) (lf 15101321423)) (node (lf 3244351) (lf 7969687076654419230742) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732817) (lf 128657893703691) (lf 35736342732817) (lf 35736342732817)) (node (lf 56629748359235) (lf 918839882200645684) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992207350703931434) (lf 1044916486537379848) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3391851) (lf 747687700647411744) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 108856349278240) (lf 548883)) (node (lf 12013887651) (lf 1117021358502264843) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658452038) (lf 15033090100) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7449960527) (lf 738665108095631368) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 119852807553035) (lf 1044953871946547238) (lf 1155085)) (node (lf 129205167022243) (lf 9150485866255372320796) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 900822186766958650) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 6272559594774731063308) (lf 1007707) (lf 1007707))) (node (node (lf 936845489248239752) (lf 128651921014836) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 1116994970222805032) (lf 106114751783085) (lf 106114751783085)) (node (lf 189121973370952) (lf 1053965471529648200) (lf 189121973370952) (lf 189121973370952)) (node (lf 3277089) (lf 8191029990041315360788) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 109957874253835) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 1008911881190506540) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 738667312957390860) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 1044931880639922198) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597587) (lf 94567060045835) (lf 1044926384021225508) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7527046286976412385308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270217) (lf 136347495727156) (lf 14564270217) (lf 14564270217)) (node (lf 24696717360) (lf 7969732104954111623176) (lf 24696717360) (lf 24696717360))) (node (node (lf 112711552966797) (lf 136348770959400) (lf 127555698294832) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1053965468576858140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1117015865373425722) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 981884783653765174) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 981896874993221672) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 123158993338444) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260715) (lf 1044925283435839508) (lf 3260715) (lf 3260715))) (node (node (lf 51129505521685) (lf 15033491542) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 1008926174841880620) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 936857582399258694) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 909811792090497050) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155205) (lf 85770967367708) (lf 7969885242734605287460) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 85768618278940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 8633977046484216512566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 123156845395979) (lf 1071984266475061296) (lf 1187979)) (node (lf 6936768500368374268044) (lf 94564711235624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322191048) (lf 9150503900445091135552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 6493992581253686394892) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 102260353220619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 128657893703720) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 136354475212886) (lf 6241869901) (lf 6241869901)) (node (lf 3506485) (lf 8191246162823429537812) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 100062269456436) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 7674476113383164837896) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 7305703371390492999706) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3489988615) (lf 891813892429758502) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 8486340029205837201436) (lf 1400875) (lf 1400875)) (node (lf 1495245658989871116) (lf 9150566945342316298294) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130743) (lf 7674755336560062316552) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 5771788299) (lf 127557845057598) (lf 1140957193)) (node (lf 7449600047) (lf 900819985864507432) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1116998268758032448) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 891813890684928012) (lf 3277079) (lf 3277079))) (node (node (lf 118757323341960) (lf 981890277923356683) (lf 118757323341960) (lf 118757323341960)) (node (lf 1531963) (lf 1035922479140732972) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 128657893703780) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 6125057705276382412822) (lf 3375425) (lf 3375425))) (node (node (lf 1297071879269629968) (lf 136354475368568) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98530627489893313900199942) (lf 105559827677236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 6493929528659879837704) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 127554354970656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 127556636950560) (lf 1138821)) (node (lf 29139809902627) (lf 819740897712603164) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270279) (lf 136347495612468) (lf 14564270279) (lf 14564270279)) (node (lf 16040943847) (lf 936823494652723208) (lf 16040943847) (lf 16040943847))) (node (node (lf 42334217805837) (lf 15033524264) (lf 7453277332776530870314) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 9150503880653881835548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 9150503897146556252218) (lf 6375989319) (lf 6375989319)) (node (lf 1941693) (lf 7305577262904345001996) (lf 1941693) (lf 1941693))) (node (node (lf 3422724115) (lf 136348502523956) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 981890277923356712) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272265) (lf 1117002666804543560) (lf 15101272265) (lf 15101272265)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 1117002666804314123) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 8043681230626878980140) (lf 12684992669) (lf 12684992669)) (node (lf 1603345245797105700) (lf 765696606900404250) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457357) (lf 127553415659542) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 85771235426332) (lf 1044928583044513828) (lf 872488965)) (node (lf 11074289796) (lf 774704904525938716) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906121) (lf 1008908583326662710) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 6494001586253917896712) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 837764098019508268) (lf 127555160490032) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 1116978477548732444) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 9150620990736868098106) (lf 5436465225) (lf 5436465225)) (node (lf 3482023) (lf 7453178237092054122508) (lf 3482023) (lf 3482023))) (node (node (lf 1243008891726479364) (lf 100064618643510) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1387172460461703188) (lf 1117004865827602472) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961242) (lf 1053954470105088076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440941) (lf 8191102047635353419796) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 9328951382) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 9150566939844758159404) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 127557308473424) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 828752501724708890) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 123155772399644) (lf 1044953871812329508) (lf 1105927)) (node (lf 819750800901554310) (lf 7379517370382741323804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 918834386253217846) (lf 129207314784459) (lf 129207314784459)) (node (lf 991349) (lf 8781442887394336833544) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 1035922479140667403) (lf 127556637884486) (lf 1695889)) (node (lf 8707709974640019669132) (lf 100059182432296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 1053947873035206720) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 6272640659568023879692) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 102261292744715) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 136347495727144) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1117019159478976598) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7969930269934786052116) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 1646787) (lf 918836583665713204) (lf 1646787) (lf 1646787)) (node (lf 136355080093896) (lf 5682263782215928414216) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 891813891624452122) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490004101) (lf 100064618266664) (lf 999900283486847014) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 8043645193033766928412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1117015865104990262) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 119856096297012) (lf 1044949476315889738) (lf 2214731785)) (node (lf 11745452199) (lf 123157516566568) (lf 11745452199) (lf 11745452199)) (node (lf 14497235092) (lf 1008918480139419720) (lf 14497235092) (lf 14497235092)) (node (lf 3195163) (lf 936825693676224524) (lf 3195163) (lf 3195163))) (node (node (lf 118759605043336) (lf 105559827677195) (lf 118759605043336) (lf 118759605043336)) (node (lf 11585104751532957909018) (lf 1008906383632285740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313240) (lf 1117019159478976612) (lf 15101313240) (lf 15101313240)) (node (lf 3522881) (lf 1044925283570057238) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 128651921014884) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 123158724673588) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207851638955) (lf 7969669054559328321544) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408241) (lf 936839987327189024) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 891809487940616224) (lf 286725)) (node (lf 11208532131) (lf 136348770959460) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 981896874993221684) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071985919098699946) (lf 6272586614173472079880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 105562176487464) (lf 127554489401382) (lf 221195)) (node (lf 129204361732267) (lf 7527172387765978988572) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 9150639002936354357302) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456441) (lf 1044957168468213768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 6711312391) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 900822184887795752) (lf 4362477615) (lf 4362477615)) (node (lf 47834326425623) (lf 1117002666804428872) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440925) (lf 7969903243938975268876) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 1116998269764829248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 8043618180232095678508) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 74774642688008) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3416479) (lf 6494001601647080685604) (lf 1204359)) (node (lf 55528357437477) (lf 981870486713860124) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 1117012562409111604) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 6272631650169745866760) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136196747268) (lf 126452897726504) (lf 7674737340853250474026) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 1116978477548617756) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 981886980059775034) (lf 14966989007) (lf 14966989007)) (node (lf 2015454) (lf 1044916486805815308) (lf 2015454) (lf 2015454))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 109956934729768) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 1035940071327055948) (lf 2040025) (lf 2040025)) (node (lf 3309863) (lf 765693303332274196) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 112156897542155) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 8043699245025388494892) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 127554489901094) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 1044949472826228758) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 7969786163542802956324) (lf 2483200005)) (node (lf 30239724216359) (lf 837755296490618908) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060803) (lf 8043645207327418089526) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 1044926382142177288) (lf 1007667) (lf 1007667))) (node (node (lf 647185) (lf 94567060389932) (lf 8781541988576371720240) (lf 647185)) (node (lf 103915728511141) (lf 837764092583575592) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 900825485301841984) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 101164465258508) (lf 3227913) (lf 3227913))) (node (node (lf 1220741) (lf 1035927979182309430) (lf 1220741) (lf 1220741)) (node (lf 34638307680279) (lf 136347495612456) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 119853479051350) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 891813891221798932) (lf 3244337) (lf 3244337))) (node (node (lf 103364630364308) (lf 136348502523990) (lf 103364630364308) (lf 103364630364308)) (node (lf 5033746499) (lf 1035922479141126188) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 630578716770140168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178845) (lf 7305658335394219212826) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122439) (lf 1035913683047514123) (lf 792724798043455526) (lf 1122439)) (node (lf 26940786663461) (lf 819740900799725596) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 1035927976699150390) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147479) (lf 127555697967112) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 100059182432267) (lf 1071975470918910040) (lf 1433735)) (node (lf 4228259887) (lf 5771788328) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 8634058116775067467840) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 14563860617) (lf 1116994971498381370) (lf 14563860617) (lf 14563860617)) (node (lf 1107986675685179542) (lf 864785690750517292) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025195727) (lf 1035947767908565082) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 828747003898052630) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 126458870685798) (lf 14966579355) (lf 14966579355)) (node (lf 112163609395332) (lf 1053944574500094004) (lf 112163609395332) (lf 112163609395332)) (node (lf 13355992209000575549514) (lf 7674512142180183867400) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3424615) (lf 7674737332057157451802) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 108863999754272) (lf 286731)) (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1053954470104891444) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833036972) (lf 7305604282303086018568) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1269899) (lf 109960491499560) (lf 7969930279830390702118) (lf 1269899)) (node (lf 102816082649251) (lf 900805694092541980) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 900822185827434554) (lf 5436465227) (lf 5436465227)) (node (lf 136905708208312) (lf 666609712812425228) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879456905) (lf 126452897726516) (lf 11879456905) (lf 11879456905)) (node (lf 4362477609) (lf 123157785034792) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038939215151174) (lf 8634058121173113978952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178785) (lf 6124994653782087483412) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 123158725189704) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 7527136367765052981292) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772475619) (lf 972852294557827080) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 7453277321781414592534) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 3539325) (lf 7674593222366639472676) (lf 1335435)) (node (lf 29140078338053) (lf 1116978477548240924) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638077641) (lf 136354475212852) (lf 15638077641) (lf 15638077641)) (node (lf 24696963120) (lf 7305649318299359805448) (lf 24696963120) (lf 24696963120))) (node (node (lf 95118293049477) (lf 128652189450280) (lf 909828291610361904) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 8634058096983858167836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 123157785378874) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 1044917586317459468) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 100064618528822) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1035937872303685672) (lf 12550856883) (lf 12550856883)) (node (lf 16711885001) (lf 8486484170782192386124) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 127553281196052) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 1053954470104891403) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 94564711579692) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608643239) (lf 127555160989744) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 101165404782618) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122437) (lf 837755301926486044) (lf 127555698196516) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 85767678754844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 8043681236124437119030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 981879286095626284) (lf 1044949474571059248) (lf 647199)) (node (lf 130304007577741) (lf 94563771711528) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 8043699256020504772672) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 936825693675978764) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 1116992772475125814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1053962166686400552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 15033204822) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391797) (lf 127553281441812) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 119853479051271) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 900819985864507444) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 6493884492663606050824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 828755800259641370) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 94567060045864) (lf 1044931881713664038) (lf 1122313)) (node (lf 1333091880732508196) (lf 7379535384781250838556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 981884781036519478) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 105557411659787) (lf 972886377069330494) (lf 1695919)) (node (lf 7449468971) (lf 126450682724392) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 1053965470992777280) (lf 1728707) (lf 1728707)) (node (lf 3162391) (lf 7453277316283856453644) (lf 3162391) (lf 3162391))) (node (node (lf 14564139157) (lf 105558888153099) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 981879282806980652) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 9150621008329054142554) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 891795194289324054) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808796176) (lf 136354475212807) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47834058006599) (lf 105558888153140) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245323) (lf 5682272789415183171592) (lf 131407546245323) (lf 131407546245323)) (node (lf 3441003) (lf 792723697592205344) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 114354578505760) (lf 548899)) (node (lf 15235113123) (lf 1117021359777448042) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188665352) (lf 6711590964) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449960495) (lf 747672307484590088) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 119856096297000) (lf 1071984265803972646) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 1008918477186629660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 9150485882748046737466) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 6493920523659648335884) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 128649974415371) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 900825483422728232) (lf 106114751766673) (lf 106114751766673)) (node (lf 189124053770326) (lf 1117015866312949832) (lf 189124053770326) (lf 189124053770326)) (node (lf 3293473) (lf 6051225691885624573972) (lf 3293473) (lf 3293473))) (node (node (lf 120407194820755) (lf 1035937872303685643) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 864785693166534700) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 747674511809495052) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 8781442895090918227990) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 765702100767555620) (lf 1597603)) (node (lf 94569074278532) (lf 774704903586414620) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 1053968763756265524) (lf 15638012041) (lf 15638012041)) (node (lf 1007733) (lf 8191093033839028895752) (lf 1007733) (lf 1007733))) (node (node (lf 6346382602072256233604) (lf 94561490010123) (lf 1071957878195994672) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1117015863360159772) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1035930175722520634) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 123157517230134) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 123158993141800) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1053965471798083660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521677) (lf 15033090059) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028272) (lf 981879283478380588) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 127556637384774) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293529) (lf 6125057707475405668378) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074183301) (lf 85767678558219) (lf 1044943976207532068) (lf 11074183301)) (node (lf 100617059360931) (lf 1035913683047710748) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 9150485880549023481910) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 123156846174252) (lf 15570763838) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1035922479140667432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8265082710607389065360) (lf 123158187917376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293453) (lf 7453223273088327909388) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 981886979388424203) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 136354475212840) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 126450683117654) (lf 6241869853) (lf 6241869853)) (node (lf 3522869) (lf 1044943975133790228) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1053962166686400523) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1053942375476805684) (lf 15235342531) (lf 15235342531)) (node (lf 16644907238) (lf 7969624018563054534664) (lf 16644907238) (lf 16644907238)) (node (lf 3375461) (lf 7453277323980437848090) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205152082650513412) (lf 9060122664) (lf 909828290939273254) (lf 9740205152082650513412)) (node (lf 58827831877675) (lf 9150422815860589019164) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495245659191222284) (lf 123157516943414) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2023655) (lf 7969903241739952013320) (lf 2023655) (lf 2023655))) (node (node (lf 2214731789) (lf 9328836660) (lf 7969930297422576746566) (lf 2214731789)) (node (lf 11879702699) (lf 918834384642424872) (lf 11879702699) (lf 11879702699)) (node (lf 1777875) (lf 9150620994035402981440) (lf 1777875) (lf 1777875)) (node (lf 3293463) (lf 972878683977744396) (lf 3293463) (lf 3293463))) (node (node (lf 118759605059732) (lf 123158188318784) (lf 118759605059732) (lf 118759605059732)) (node (lf 34638576115755) (lf 1053936877918650412) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025179345) (lf 136354475212900) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408193) (lf 6272631657866327261206) (lf 3408193) (lf 3408193))) (node (node (lf 1297071879269613584) (lf 126452897726564) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 98531217785703672605851654) (lf 1053947873035026484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 675614715057192968) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 792724797103849504) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 936859778536783904) (lf 1204357)) (node (lf 29140078338083) (lf 837755296490520604) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 123159932780596) (lf 15638012103) (lf 15638012103)) (node (lf 131407411994831) (lf 972852292208558088) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 6711214087) (lf 7969786166841337839658) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 123155771998236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 102261292974138) (lf 7449731143) (lf 7449731143)) (node (lf 1933500) (lf 7453151215494289850380) (lf 1933500) (lf 1933500))) (node (node (lf 1812127763) (lf 136347495333899) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 123158187737128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 9150620998433449492552) (lf 16711950553) (lf 16711950553)) (node (lf 3162407) (lf 7674539170375017906196) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 981896878281670732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787617948) (lf 1008916279237083180) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 195720855199780) (lf 792723702625468452) (lf 195720855199780) (lf 195720855199780)) (node (lf 3490125) (lf 7674737329858134196246) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 774704900767711243) (lf 828759099465662500) (lf 1409359877)) (node (lf 94569074278532) (lf 8486276978811053899804) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560262142083443769480) (lf 837769592960401462) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 864785695515344940) (lf 7453376415266868084784) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 9150620974244193681436) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 9150639005135377612858) (lf 5436448841) (lf 5436448841)) (node (lf 3547567) (lf 1044919785340747788) (lf 3547567) (lf 3547567))) (node (node (lf 1220755) (lf 100062269456395) (lf 1220755) (lf 1220755)) (node (lf 11363716796102272647188) (lf 119852807929896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357895706) (lf 1117004865827799116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457325) (lf 1044926382947483668) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 126452897726550) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953551032) (lf 123156845854764) (lf 12953551032) (lf 12953551032)) (node (lf 131407143526567) (lf 130857453969518) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 7305649328194964455450) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 123155771523083) (lf 1071984265669754916) (lf 73735)) (node (lf 1035923583015338118) (lf 7527091322972686172188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 8633995060882726027318) (lf 129207314800843) (lf 129207314800843)) (node (lf 958565) (lf 891813890416492552) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1053936877918584843) (lf 127556906319946) (lf 1302667)) (node (lf 8707709976289488437388) (lf 102258474123304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229187940496) (lf 1116998268757917760) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 10134659209) (lf 1035930175722176523) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 1117019159478976552) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909938767) (lf 1117021358502264918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 8191291198819703324692) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 15033204743) (lf 4228112407) (lf 4228112407)) (node (lf 1679555) (lf 102260353220660) (lf 1679555) (lf 1679555)) (node (lf 16644907208) (lf 666607513789169672) (lf 16644907208) (lf 16644907208)) (node (lf 3506533) (lf 972878684917268506) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13490069641) (lf 100059182333963) (lf 127555698212902) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1008911880116764700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1035927976699265078) (lf 15906480331) (lf 15906480331)) (node (lf 1693419988264583256) (lf 1044949471886704648) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 15032811527) (lf 8781587038866296668234) (lf 3288473609)) (node (lf 16040452267) (lf 100062269456424) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 918844281857867848) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 105562445217856) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 819749696892747820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101313232) (lf 1117021358502264932) (lf 15101313232) (lf 15101313232)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567))) (node (node (lf 6644080675) (lf 128649974808587) (lf 6644080675) (lf 6644080675)) (node (lf 127007486189767) (lf 109957874253876) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458690250) (lf 1044917586049024008) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3441009) (lf 972868784883023904) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p35217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0f3925aa4cf08ac892526582ae04ca8fad1f5050544ae048912a8a73019c02680808a6b14e429a912e8dc31b8406952638a561602930c42b0101497e08984a501e149762719134a4b7044c25380f08d731ae4051522b85f60c8236fc05f01a6017c36f880f0de648ac0a75259876a07ba92bc10d0399495604491eaa4a71e0436146af80be022c3579236a4a320143bf877d0775493e03584250b76101a916c3c72459471e8e380d28f2720843c9524d81220bdc07844678126119a36dc05f01a61b6c40f86c300ea001c913524b8e1e07d28e4c0d323920542924c10b248d11a60498468a48f01ac17c80f0a483076c0439240a48b0374077831ca4870ed453c472786921c9a920c11f069247aa91fc03d014548f606e8320a4771b1c3995237891e017c1e39236a473017c91bc40f07ed48d606986df0d8e01d2372c6e501a548ce150831ca463017c0a8522f81b203ac18e522d8bc61142915c34304b948a636d80d2a44f09041274809904e2024326522580be09a402080708e8f1b1c3a3522381fa09ac1728726a36b0ecc190472780be474c3e88727049a004c00391b4a3a7017c36586f723a5471e8e382528edf1fd43b751b781a646dc0fa51bd8032034c8de86b08e6f1f4439b522184120b6a3c5c7730f151ae635c80d2a43f082411b521d8dba034a90dc10b063148668f681eea42f017c07a809f00e61b1c3695215823e053a13ec37904f9469e03591a6a41703ac9055213811209f2908c12303991d864138760a41f017c07e81d303de053c906d1cb0e25482e06c83208db31eac3b986d8880301b425283cb0801482639b87d10dad481e17c8320a3c3023408582c923c1481640a8778a4070be412e52018d0247fe34d8813104e20928fec7530e57200c39551a785f2469a3dec8270f791d7e18783b68d831b043af4815902e2052371c6e301a545d6330832906791cbe3979175062547ee194833aa3f312a407851e98cc20ca48f451f784fe47d606991bd0e6147ce40f872ea3e308042d28254a3df203c39151ed8e261b1e40786c6a3c7018c13591e2a3d7018406991c902a947a619d918d06f9479e418875ea3cb198419d919d0d01478e01f80708da32084368512f8c9a1a6c8978806a35b19348d687d6a3c3014c05b51d78112018c10091d704fe1c848efc8210e61471e8e38722a3bb018c8eb471f83a206ac06980a10d731b6c40f86ce8d6f28fc52b823115711abe3c580d30d721b92116c71f0e4e1abc35b86c30f1208b28edc6df01a508b61168074a3b3034c1fb86df0f0b203c3c251d78402093a8eac3c70a160fea8e9c071000a053a8e8c04d22a1473e04984a301e147368e480d28e971d2c06951cb901e1bca8e4c6f3238f203c36f474b8dc245940a746ef8d6e1d2a116c00907ed08a640f86ee844b0894116822916e54716030804101fa470e03891a981a646a436147018fea1c028d8d1b10e3d47060ec814ea37f207c38f46fd90421bf23c0c81f0f0146f641086dca3771c3c0f851b981a646de8d4870e8343023c0d046f58dea1fd439251b5829e01c48d9c6ef2363207c36151af90421ba28d6c831100d45560499154a3571adc39347ed904e1fb2120c72701a61adc37142398472008412047458626034c3a291a9903e1b6a8d3c20704b9200631786bd8d7a20028a0c06d07961012411c04f22811d76411869a834b023c0d246bf8d7e1d728c6d18d0ebd469610882130cb545ee1cd917aa347148c8d0c5d30d15467e2c185d0837706040dd5185a30a1d7a8cec8130e9f209c3a746bb902a1aec3bc83b6a33719ac1f9850ea33313b427e51978cea0db43474775a2b200e2360c6c10eea0ee28cac3b9069e464e3ba875990621d628c8c30f2279463e0a281c6a31b20c43a6515b867a1d4634d915b0ea1202e405864ca31719c4352518980ae08ea8c3c7c30faa1d9a3ddc8310f7546164188810a30714f432687bf102e202a3d6c8310f5946061c5838d066a0a622ccc5990cb51c1e383917f902e1d422ccc033006a16628bec21705fe0a628bdc0ab039145e617e829889bf147c34544d589aa037426f514387a6450a8bbc09309560f4c2345175903e1d128b9c395071d45c606c80dd0ae945be0f485748ed7207c3b5516d87321a7a8b5c40d1ce545a60368400a2cf1e1c8b2c7f50de9458e2d685b70cb5458607180e90071457e32f859f22bb1a6c3ed915b902e20a28acc20b041a196a8abc06d095610028aac4ad08d1454e036868b0ce610223e4c81f0f914546033843b0101453e338868ea29b129c26e514b8bbe1764339865aa293019c0878080a28f019c21b8080a28b19c433b85d4a287024c2558462a27f024c1e6913ea283019c0888431010144fe23c84a308c5109e2528427080144f634d83b7104a209c3bb513b8c1a44e61ce869ea26f0e6c34f51358aaa1a5422591338a7644c634d87bb225f20c4411512d8be244ae17f829aa253083c14b51278d2a112c2f551258cba1a042ce912390261f6641387d8a2430ab488fc69b0e7e200c415511d8c1a1a7a88dc6950aaa112c2a051198996134c078511786de4456296868ea22704c40cf46838cba19a4341511189de13c401c510f861a18d2886c697065a0e841bd510b841e0bf4132510999ae144c662510798c6144c628467f8cba19fa882c4bf1a71) (ReplayFast.packedGroup 6 0x1e148d591db001e093a981c08b09361e42980c01f046d45ee8bd839b01e202340e452ff879610748b4464d8b521fa432652af83de4abc04f52fd80aa02e297dc37907614be61e68468a5ef015c11e52f587ee494c03a516780c2142c415916702a94bce021806101ee4bc441382290d9d4bc60d9809ea5df0b9c1da83aaa5db163c2ff52eb85ce0ed4371877107553c2692980728277011c09d4eff9e12169477f52e9809202e2973c2fb095218a2972c08f0ada15a40788027033d4b8e0f2812903394b862a39112a5bf027c95781f0a5bb043c8a3c04f228d4b6e0ef8349029d4b660ce81a10262153221ec04d087a02021b3c43906cd4b5e089831ca4fb165c93e45c18a6215d22dec5bd0b82196a96ac4ed0aa50f5e17d80f087ab0f5c1ea865aa3eb0224176837923e94b4e8d8824ea5a3129420152cf873a0b72966c1fb244a46c4126413b844604ea965c11306414b2620f8402a58f06ac0f752c589261e42961c3bd0d3d4b063048604a327464c1db52bf8c1244da95ec2fb06314aee17d831ca573044c26c52b78b1e181295ac60b05b94ace090815ca56307c405092af8da21c42956c4b108114aae2588406a5530f2c953c4b122d1482601e80f524114a96194837aa2a304448a852a3807a01c2950c4a522d14a7e19d874f0eee0eda94ec41f22d14a6e2d98408a533054437a8254a52f1a242ef42d385a60b4434f5295a3ce1d72949c3cb22d14a4601b83e6a4e31824938528f8a1605528ddc791237548fe91f81f0a51b0f2c204528b805208da944d159047d4a1e2598406a50b1ad43a642d98c160b5a16ac2d90d3a0b52938c237041a1812930c7a30989497e304869ea48307bc91fd2170e2548e604f91d5a3aa1b4a918c6c700f148b60868485017548a639b827ea44f182c16d5209813e482413f472f81120a8c0fe872ea4471b4c90bc6eb027947c634d877d07710f3e1e883cf0cb547a603891b32381475e3ac874ca3ab1b1c03843678d1217721b0c3610ca60d9a36fc06b0dbd034e0f080d28e5f0b8c39746b9810a1ae28e3c063244d471603191c68e3f03dc38f46af892e1aba116c065045945ae0e991c484fb022413e4831811648b2417c2f1248120b603291f0905712648ea4829810a485a413c1d324e120860369260903f01b492f481783a648c2407c1d32445203624892389017021491f480385d6475a3fcc69723d11fde209916a80eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c45eb8d2617aa2f6c6930bd917a634985e88bcf1a4c2f345438d2a150a29fc6950a7d14ee34a853a830b021c0c2424d80c60932051c0850145029e04280a684ff022413f4187810e061a0c4c08703110fde03283f6813f021404f444f8116113a1fac06507e90fee03283fa87f301941fc425180c6094212ac06304a9093e031824e84a7018c129415580c205520a8c06102a1054e0308152829f01840a7444d81161132050c0850141029604280a4867f198419f433d8cc20cf21a0c66106810cee330833a85070224141445181161142340c65d0d010dee34b837a8a831a542a0453d8d2a14f21c0c69707010dfe34b837e86fb1a5c1be46858cba1a12140c0890501167e32f859e8b37197c2cd459d8cbe16723fac81710151f9e40b87e68fb7205c3ed47d5904e20323ccc8270f311cee413873a8d67203c35947b3901e1eca375c80f0dd51e4640f92288d5b207c356477f903e1e423bec77f0ef91da63bf87688eaf1dfc3ab47438efe1d0a396c77f0e591c363bf870c8f871f543e147af8faa1eba3cfc7d50f3d1e3e3ea878e8e171f5438547f190061fc23f4c8030fd11e76401879c8f1b200c3c647dd90061f7235ac8310d691fae41887ea8fc720c43f147738ee61fe23e9c7730fa51ee63b987b88f571dcc3d547d18fa21fda3e7c7f50f9d1ed63fa87b48e2b1fd438a46b190421ac238ec8210e391a6e417869a904b20b434d480d904a1a6a403c82b0d351f1e414869a8c9b203432646b5900e19322adc7c70ab5006635a80188d671acc00c46b18d620062356c6ad0031486607e805f24314a0e1bc81db05da0eaa8e0c11f00c24702927c4a5249d480e0359202a3f719848fd51a38ce6468a8bec09122f945e60489178a503016c8a3442780da109a231c09308c502fe04680be8177023405d425d80d60972232c09308c90996035826484c301ac130425f80d6097a131c06b04c50a7e048829e852f024414b429981220a6214dc091053544a60489128853b024414e512d812244b2201c06d08050576034815c8173023405c40b7811a02da05ec08d017902060338080a227023c889419f811e067a0cec08f0339068e04781a2880b01b4202440780da101a8abc3d322ad45260269148a3a304448e8510b80d6442a397c72f04fd1ba636288210dd204f290cd21900e149fe1508236a4fb165401c527b890a136293cc2b3242b1d4c39fc8030e7d478e07f91e2a41b0b9c08183b506251cc61cc911c8de7076c36e920d03dd1b760ed806306924852069c7330e62203c41086f30dba034c0a8440980da102293bd1cb0ed9034e2af80d2a4eb0e541c647718fa21dc2391c723101e1db23cbc7730f2d1bee40f86fa8483090412a5273810a03e41548045013d49c608c814ea4df0b74936c10b064149ae1b58320a4d3)) (q (ReplayFast.packedGroup 6 0x212c9db8935030224b6049808d003a02440478fcf1d6e09dc04e82a7129624b49388fbc907b4ecc11b87f91eca19a441e93b5276e23f490089d2a76b1974070802f011e155c0c0832d0d2e3d9c34d876906fa0d2412e8fc4a40308c49b650378cd2256632e8697240121a626685808ff308dc070808d005e023c9db88cf04ba1fe445c832d0cd24ecc04781811ece3f141a493b49083204c3a791748ff340dc420423786e21fe411b895910d222e47b288410cd21a5c9db93bf119d4f2619e8757103a19fa434d3c7060621a434b8f6510964f242ab93d5a76e24d29e4c65d1e321f5433187fd0c5e267e30886a490d33d9433486970cba4f24306860b10d24edc4cf9200a7a7204c340499f8ab2155c4cf48698cd2218c43493d18d024f3e2c393cd90264f2e3ec859aa7930e64046801d012200bc11e82dca78f023404893a305a94f162ce93c38fba1d4a4acc3710ff2248c7b2884f0cd24edc4ac8695277f155c78c48eb864e0cf211bc3710ff208dc49188850cd223ac11193bd864e4792223cf2503563a42221c443088e46f29dad3bf06f9251e3348665128d40ae2ac8f189d8b1d448fd4eb990261d3c8fd423786e21fe47b28237109620f641e88490cd2088c78d91fa846f0a8400e802f277a08dc1de93b3278640ac7628eb906f24ed2815c2a1003a00bc11b83bd01c209740b593b7126a225c81588fca7870a8400e802f046e06049dad3b52786088c11888a4a78721ec113890c9b3b09dc6ce4f278cd23c6632e92009d8b024478c8ec5035606bc7934ec59e3202340488e9503523b129e0c65d0aaa48029dfc763102a1a029dec2a101c2035418e83c0a06f05140e2502b8122088c9da902506f240ac716826b2081409681b8f77069240929ddc44b0a751fe64b393b30ff23d944368181277327749dbc093011e4b529dac08d0122023c7588fb9054a3eea7b2c39b27391fe64a780e1003a00bc3fc825d116a248411e808f140e08ac7db83491ec91fe645a89210ff208ac50353b381be00b40ae53b18aba14f29d7c5ab0cb54eb640386bd0c59367634b8091011e0e046ce9294a757197c9d4c801100d4e9e40387dd0b353c660468091011e3ad47d681b31e314e8e00e802f04794e4699385e88d7f0d3c35f86809f63201c35e86309d931a5c3ea4eb9811a023c7648eb89e5319a49d14ec9a7223ca40d78ec89d733ae47d853a585960c7278dc7571e354e8e1a7867f0d7f1afc40e53a189ba122a9cfc32922b5475e8eb834ea73b023404781c8a7370c0c318539981c2035418e53978d7a201a9cac65d0cfe204c9c9c7d90faa190c2ce4f1b903a1a0275ccf1b03663ae29c8c1a903563a6a9c7c2fd041e097a9c6d1b3029d4e2e17c9384a71318f4324850e842f085410b865aa70f022417186e2a70b081c12f5383941e0e7405c538180c607ec35652c987964b229bfc11f23914df604584990f214dee07c81031b8d08ce13481fb04654de607f810120894dde08582bb01754dd623f869ea6e70bdc18e5371894a13629b7cef900863d329b6c59f22461a029b5c5870b394da6186913ca6cf4c2c2f453658c5e4d8e35e88189e133c241fa53618c0e1824231535f8f721b329aec2a324254d6e01e846f01414d6617182e51db94d5e3048600a6ab046408f8e8ca6a7121c5075351825e06929a7c6b10d89472603091c8a47748ec909534d80b608f29a5c05b00714d260fe82a724254d1e17181fd054609fa9a2c0ef01ba097c0108080a6870794094815ca39b074c8e68152a6830b3c191c10b01750c6e19180db06354cfe8bf8778a67b0cbc1c4533b816a073299cc5850b394cde3f187d6a66b14b42be533182460672995c51f23314c561b8868ea6271f6c3f75205900e1af431a4a0f821a02ea504c3270eae0cea4fcc64b0b3527a604280892665275640387f10bd927063f58738935b1d8c8bf9174932f11742a649838326153a4afc81b0cfd23760c988a989da153a433c8670f821fc445489f9141122a643387c10f8a1da439f895f1152182c46e495f810e0214044869f12be2374158830d262a260a4afc08701120e5498948a990ce1f0439f808501120ac418588a8928b48141dc4911828a13f2433c9e91382021c0448997265624444ea9331135a156443384ed0a9e064c4af8945132e27a44e0932b1222275499889ad09da15342ac88670ec61d9440a873f266a283c34f85ef0d45283e33186710d02283a99ac08501120e6c1ce898311ba4cce18682b0a6631174997d3250a99244604380850112155c2aa8867135a182448849c1810e022c2ae856913aa2704996c4e30a854cae50486a70cc619c4507868110261fb44fc53298c1a4c861ca869e928b0e0419686a70cf225124cbd321132e27523d0c7a10e860aca992c6510d4d265e4f4856909da153499286630ce2283c34088130f32265c4d6865d08ba282434989f9264f1fc440349f9a61a27e24cbc08b010a11cc25c84bf0af214744cb532593d24c8e2b486a6a643021c045854109c6270298dc28d0c01244634f839d072e244446e895f06520e0498d8764a63f05bc0e3531d8d3618ec33f531b8e7e0acc11188a8a6330e4c34f5317851a0e2298ac3932627257c488931186520e02987c20905314c360458089260d4c2e40a87eea61347fc33f53078b0e17b2982c0630f12) (q (ReplayFast.packedGroup 6 0x1e4c39054718b0a166aa37c2f10e4d173e3a783408b97173c32785caa8db070c05b546b810a00f405086d30d9e1b1c8e5879100e2091c0a754698366516a7d9d4691f6606bc7655469836606a475d5467859a0c62a22c34905e24732a0dc1fb28353a161e3844c87470394013819f27f206921bdc3a306f539b603580671c8a01a46fe86790d4219dc74294451cd9519640994638e9e0ceaa30c22b23f521064208684a8bf0d243a54dc59b8a371c0d78e009b8b06cc0d48dc4a8bb08c42cf545ba4460282a2cc0671bd94bd600b800725e9515e03480671bfd51460338e228d1b19c434644db8a4e136aa22c3491285510e33a836d0d195106338868a89b7136c8a783711132039c06b806b00ce006c014823d2886391471a82672881510e07380d700d6006c014823d288a40c41369442a88b039c06b826904d60c8482344db9132136ca1bc371229d136e26d892f8cea0dbc34744db89b612e40368067003600a4a1b9457087e174c11e944513ee514411580d701ce0c84036806920863de4281892ea53f0c9c94f5457a86e136c07380d700da019c00d8029047a263c20684131c5e099c1908e52a8ab0c3c1dd4f758a063dd2a29c8ed045625eaa1bc4db0cfa039c06b806b00d2019c00d8029047a0c84a2394531be638f42819436a8a7511c24890ef00d601a408094531eea140c28c87b5283d514e035806904da01047bf80730a061b243da8518a88f01b403580671c8250fe816826d20d143be036806b00ce10342098e4089b7149c4df8671287a1a2c1b790ef113250fc00d8029047a136c07480e701ae0c8426e944689b7006c014823d01d2039c06b8321288e0f8426d544780d6019c721902f04da41aaa1fc01b005208f407380d700da01a4190944704d209ac8218f79208a140ca1f892ea88f035c073832100ce006c014823d288e38a4719943f28a35124124830f130151261878924a88f019c1338e57287e511411589f7927a09244fb544591ca092448750ef937e0dbc33885270d1650f407380d700ce006c01494470ba60c8411e944921de5114a27c26704d23962877d0ef114d513699c944ba7860cea877c87d114201b4034944b1f420d24877544b8b0a169431693cba7961ff2a24c06b085e423aa22c0671c6a416413594449d0b01b40338e850b4a39c2a23c0e901ce035c035806900ce0c8426e8e7b1f4a423c865826b10fa0d24879544581ce006c01492cb047a411aa21c32120d951061908e58a87f03a406b85d309b950f61b889bea87724dc4f38249113150e633886a6a86f0c3c4b649bf8a4e453a497c9bf125e09244495435876650b2a19c2671cb550c61ce933aa0330d2480c542f82324722a16c0e701ae0c82a15c393078150a60358069065e0da2a13c06b00ce39fc849826920b550961358269207d508e00d80290479508607480d709b9507e3648787081e0fd4a0ec00900e54bbe0ea92eea8370b948e35419845a093a8cac1d903b64652a0bc6550cb20862a0ac29f0532504e1979411872a0e2aa07c1fb281b0bcc127540ba2c2100aa04c4b30805501e2c78606a80b187c2c785c6a8070bf415e831ca80312049ffc3cd08c54ff633c86a48a8f151c0d253fba34a09729fcc3970d3d4fde29b8188a7eb076408f8154a7e70f6c32d53f181ae03541e693ef80b200e29f6c54922854fae1758254a7d304b40ae53e7821202029f2c1c126614f8e1ce93e18392073409181a4a7bf12bc2fb83db08c94f7640387f10bcd449e89393db8fe21f029ecc39326794f5e034806702e94f56035825f005e03c28c1c5570d2a0cb40c091829a77161c2c48d3aa77319dc35153b38cca19fa969c5870b354ade33c86a6a22b1a741e050e98d3a07240e3805101751f7e3cf87dea1bf201c3ce8476a15745fc3ed8fc393f20cf27c5c14103993b1630985890bcd0b6e1ce860d016a0b6a6cec5212331282e02a80be928f024c04892b6917b08dc45e8671128d26ce3308ec4928f1a3434785230bb1248e3f0872d04dd22f62eb88bc9243418483b85e3210122f63fc8399046e024c0468091124622f4490860b0c0a229416d82dd0c06160c181821b0c2218bc4a7859c924322ac07180e1115e18a430990e8917b251c3fc8399046e038c0708093012222f485190df0d02204c3ec89210c52282c2f190e89243024c04680910c1618144fd82dd0b06086c2ce48bd81c200bc12e87f9073208dc0718921117a26cc31448bd81c200bc12e8921117a43a24d9c8bd011a0244305894105b60b74181821b0c5e4ce44a7c7db0ffd22f604980910c22184c45e894a92470384017825d046e28444a788b51243092483f48bd8c16180a3fcc7f9046e248c45e93b301c203540178921110924b6969807492430c2c12e831d1f1641941a490aa90db428c77c82a521691fe611b892d0ff220f633891148ff324b47b2883d0ff208dc471886d13664ee44718f6510da0cb40c085571242367450b492191c6024c046801d012200bc0478609140e122c30284cd0b1e1754490823f04623f0a4d9c08d011e26cc04e93b727aa2772496c7f9125a27d29eac1811d6d4ed63368589225d49c6113859ea40312fc3164fbd8b0a197c89749358126023c2a8492d8ce208dc45cc5270d1d212e017825c907b08dc9ea8f651096060449688b88ff308dc3fc8f65107a) (ReplayFast.packedGroup 6 0x4bdc13582e51ef6388c4178ead055221ba711c069082201ac7c381fb01fa039402e839527ca3db404381d1244a1b0c8df94750f2137861028ddf0daa1c7c208840b01ca01ac015801b00523784836900b25ee03f40e99047244a1b0c36491f30e2a07c40fa83b31c460e549f28fd907ce06ac2428ef09c47069c035906d105e0e7c778837503563f641c2909f05d64d226f0c2051bbe1b5438f841100d600a407f8de11ffe4bdc0e99031008209b403886c90e2a07d41da90849bc31b5438f84111bbe08146f0846b08f2398c24282a11da2388c0458f069cc7377c36a871f04d61044102840b105e3cec80e8e631dee0aa4826501d80364a2a7b1c23106823d669e1859e9cc7375c7314de18816378279dc26b10dd3b46172826b082200a423584791c463b4478392f7092e45ac76d4e2384d603fc01e8e229ddb16042058e799cee1a7a38fcd8f1bbe1c7c2c0488185d6477238fcddf00d2019c0bd86d5040a01b40348881203a3e8c07e81d300d201b47d1806b211a43c4178872704d21c7c82b4e7781d2035c79d4dc384d24b32440c0d7081603a426c846b040a1b5401492f70906121434f8dc3117e2202731c30d110d220620582051bae00a497b88809c47475440548818bbe0dbc44048bf860609aca234881860621dc44388a110fa0c3445f90ab072a0b543b188811c3f09d48864dd786e2177a6e1c69f01ca01b403580691b864c641de93e5217241a47c690071dda410c7ea834901fa00f413491e89b8701b4035942d20d2401c776904301fa00f491286c50da2202c05082a1054e069c0d5909b073e0e147ea46d59bbe363c36a8580918f01b40338e5f1cca103473146d59bbe01a4033817b081603a406b86d509b120d6707839503390fc617281fb05520fc2417c0d7003651b21f8c6b901460fc436991ef049d1d161de92ca8dab081436a871f80524bda36ac20508d611e424284830e8a1b5407380d70e3e0c840338e5a8e3f08146c78ddf0afa11ac23c848509061d1434f80e701ca035c417839725ca1c7a417c485040a03942418ddf0d3e4f943a2846b08f21c7e035806726f601740a28835105e391470f8e771bae38d470882e50116125c38f483580da01ac0338e411c3637447178e0f04ce06ac41d482f80d601a40338dff1c8e388c73c8e130a060b940e9808b092e4dfa36ad319105e1b54014916d231120be033869f077a396a3a2c483090a11e423582051bbe0394036806b00d2019c01492f7118e4c6436a869f077a4f947288e531c7a396470c8df51caa373c7048503092e03dc41746d587660c0c36a839905bd1b567ac806726f6039c036806900ba00a414b88350e8a370c36a8e2f1be2385471881d31c76125c8dc46d580d601a4033804501461b5436b87150dde0c4c1338e171be638ee0e981f49b8701ac03382e505c638ea3a2c06726f601b4035806900ba37446e38dc91ba6372c6e1935903a6099c24b87449eb3039c033802905420a5c7aa8dc905463732463c029040a4bdc241848508f2377c073806d00d2019c965869f1eb20e5487788bf118e3d8c1548e2f1be2140c71a48bf917e0c3c43750f99e3623aa877c06d00d601a4033805d1ca638f472c8e191bea39546e785030116125c07b94451ca13d66241869f090a3d627b1c06d00d2019c6eb8dd10a06370a7acc20501ce4b2c01492f708163d648a280e700520b5414f8f470bb13d660a2839e9eab0a941548e26918f25b418688c69e8f18743524f3d854e392279dc48309b13cb607380d706393a060c98e6d865e0e2a6f4c6792851363e6c78ddf89f608126c7cddf09b627c4036806b1b1e103c2088f2d13ce26d4333867f102620643ec86bd28ee19dc2e886110c59363e6ef84db13e21974102806900ce37a47408dfd1b1e13e479689e7136a141c2868e6d0cfe3ce6036806b10261f64a3b85d10cb6187419289eb1012161c4f04f2d87e626d26f1c40b0bbd377e102806d00ce00a46ef84b909f6139c6f48de29bbf081407480d7081613746ef4f238c820cf26f4c4db1bd227c278ac8130e9e23aa6efc06d00d6019c01490891cde13ec6ef4deb869243b26f4c5131369378e7388ddfa5ee378c27244e780da01ac84590ef2111139682a841320a50e8e87c841321f50816102806d00ce37941d18f511eae3d1c2098f530d12139c4f88839020201ac79c805d136a13944f044e7840a01b41d18ddf1ea11396333867f102620443ec87ad2712143c2ce84e509ce01040fd934f2449377e03680671bca104c2908f528747019c03682051eaa01a46ef840b28410816102840b074650842078de928463cca6f4c06b1e76378e13488988747102c1028411081e0e8c6f185211eb9378e03480671bbf15dc0ba43a380d601a402e8f631ebe3cf478a8f2d1bc2120c23c8ddf1e460e8c27b854c9bc303a406b84d89bbf047c0e980fd08d611e42428f591d4a125c0d5946a9b0b19fc6c1c6b5102109066f4840d1bcd08160338ddf00ce01a40ba85210a2201a40338ddb03a636140358de11bd6360c20580e901ca017426d8839136a15d44f883f30a0e14341f784ed13ce19dca108de7020a19fc40987d928ee196c19288091bc608141788349048151de2c1859b13c150ce3c3878522ca476c00681508e3f011438f481ba866391a3c7c78f103551d61f8824ea8e7)))) (q (q (ReplayFast.packedGroup 6 0x103c0358ee31db24894361822925b63bf21f6c08507d9202e205840f007e0464035805d1ffa202c767808501ea508c7f983ed83f60fb491283eb269d202e40594231fe5202e0358ffd007e01740fd86d7091212046f6901f2012022c1e3934f23c50fb60fd8269010a03d491286c3045246fc9c0815107da033412746b3840a04d49eb424b8086021408c81d31bca03dc36986cf23961acc3c8824b029d1bae07480d724f51b5e015801b07cd139e23c84d8882f078428581508757466489f4319861a0eea122c1df28dd047620b820500da04748078245200e0c6479682cf1bd90c6603680691ede04640358ffb007e3b2c07a831907561b4c04f82a1203a3fc4374922487570c6403680691ede046401f9216863301b476580f500d23dbc08c806b1ff6039c07280d7004e069c7d9819d06ea40540ef82f106924b6c39386f704d21dc47f883ab07660c6415082b7200601ac0368ffb04020bac07a840b0056006c90987370dae202c23583e6848b08140368069023a3dbc08c806b1ff6105c8f186c304524b6c80a411d840a105c01f806d00d601a4243824509ce1bac06681d303aa3e647c18f9f1f1a104c8f1826b1f423e8c36186c50d1246fc8d7813d002604741268f290a4227c2375c417040a03f401f806d00d601a40f887130d8e1bac45f91e3106a3e0a45fc06d00d23e3441ac1190279139e0b9840b040a105c12288350826139c08c9435117d139e036806909cd22fe07e803f03a6490241ac245090e105c102806d00d601a48448f9f023250b41d98deb241d09162438417040a03f407280d700da01ac03480270036069c0d981a9048a42247cf8f011fce074c05b819d05420dd441a91e10576414c853922503f60bac91d483580d201b47cf806b2112430441a826b0e4e43b2122c41700da102c0348413048a3e64273cfa1252e3e8a122c48700da102c035824509ce41d494b908c848b08140d38417117e104c0d9806d0816091477a8f05252e3c0a122c417040a035c00d80b9016e18341228ded02e5091612280d70036120405c4245906a039401381d3033a0dd407e806d12be12f4122495f811642fc135872721d520d603682e505e242e2122c0d7003602dc15081d3023203f401f806d00ba1e4490e874b0d86477c03891e3106a09147119213213522fe0d481a701fa01b406b806b00d2017400d8fb31f8e3f747b580b903a612042448fe51bda022c2478fd523c60b948d447af8a421602287c6670a1e1ebc4af4173840a04d40b94487881603a406b848709b920d645f806d288e20be1349042890f081409a806900ce14840ba441780da019c102840b01ce035c0348e5f1bf2046420b8e1b03a605448e587131cc639bc41a80f702063744729882f090e4b0ca33483580ce01b40348df903a607c441a81b3105e3742731c06700da01a46fc81d3023205448e5871301ae006c08281f1106a069c0d98dd10172447405b4de583663792711c0d700360b0405b4de581ee028220bc4171bca16042908416906b019c03680691bf2074c08c806b1c8220d40f8871323964b6c735483580da019c0d98dd101ca035c0368067004e006c0d381a9106a02da6fec1b325613796102806700da01a46fc8e1b0232102c07480d709b211ac2428dd11bbf010c3c7c0f728d1105e6ef84db13e2199c33f878f082d377e2898ddb89b627c2417c69f090f03a406b848709b1203e1a4880e89af0aa405143f190321a12120c52109ad0816205802b00360f9c12084fb040a377c24e882f00d601746f283f10a16376ca2c8f611e7e11e42428f5b1d4e3cbc04580f5288a3d3a2b2c7cf0ac9376e1208de3105d0fc6235849d0816039c0348f131cee12147458f0b0d3e075c1f887451e210fc603480671bb603d401e806b1e1e017400d802904d60b941f886b924fe3c326f6d2c3285937966ef840f105e019c6f68de30481377e41782411bbe01b47ab8de38d12378a6f0c1fb0499377e27d82409b1f09dc88648c781ca009c0d2886f872e067a41bc78f082920be12084fb02e701a4033817289cb199c33f4241840a1574417883704821394463886f0af2363a437c8c70aba13fc43748c780da019c2ae80691ce237e4280886f8af626d2272c06d00d2231c27384e508263e7c860850110dd139603684e70aba01a401490f721863e84249826b05ca4bdc272857b203620e48b548c780d601a4208840f211e3e9446390ca9baf1a048ce833c918f142c437c26b112520de4378204848301b412088371ea6104c7a848378822103c7ae424180da019c1208de4905f0814417886f106e0ef4a16486f8aba102c07480d70afa1372417c40b105e39e441bc06d118e20dc208840f21c120de86d841321b120be102855d0afa20bca16471f88221c7a417c40b2842019c43788371b1e10341b885df105d363e03480671bfa142c4da4837893a01ac034805d081e1044810908f1f4a43cc07e850b106e5112437c40b284201b44378dd7074521be036806900ce39c46fc8501136920be2088e7e8e3f103c88042059b1e377c1028581081601a40338e770d3e05ec0738744840b363c6ef82050b011b5610091c6840b377c36a871f082201ac0348205204642547d490d301fa074c13582e50e4e43d2102c2051b1e377c36a871f08223bb40358069005237847b88f931f0e) (ReplayFast.packedGroup 6 0x3c2e02493e69e0f079c9704f038bf245f2780c2fd22513ab62ac89a29cc7398c042808911aa278c75689ec9deb0f342324e6391aa08c44f1498d8b4a1fda448c1930aa11e860c9854f0cb20e3a3cdc08701124c422f5c4b505fe03c2239c2af131a1e6c15784730d2a1e8415785eb13191e863058085011223344e882310f4222422f5c5eb1de911ce23982ae9123022c042847511211e6e2f584730d2a3bd44eb44738bd62244330808b010a201c3ce84731cc612e43cd85809dfb1e7423a4ef58ad2398a76cc2b312f9263615785eb131a398a4cec6610d2e201a4ccc6530711265618183c0931b0abc3cd857c856708c415948c39db2236a3cdc5110bd6224404580850a3a147c4cc89950c16230c25f84730f3620543ed8ef4918726744c688c30cce08c49ca4ef58b36167c31e82310cfe23824cac08b010a265450289bb097e199c2398ef50cfd266604580851332285425f84730d0a3bd640a879a9db3182c4ff4e639122022c042808913da182c46a89e304620acc73187408bd72244330808b01123b6498685eb1d8a17b430888670c924ee42ae913513a215a44f14eed89624bfa771c20704b93b663498661264d3b4688f82b09123224433089a70c1227fc34993271d9f022c04485eb1d8a18444338ecb8cee1a92756c2b313824c32448cecb1d5a182c30689af261a161c3f787db1cf22242765c089010a08c4159873d22fe1d0c330833b0c8e1a6a756c8c50c12237c98685870fde1f6c73c88709d0f0cbc1b14e7984561672157c2af10f139de25c8580855f0abc18588b70c16242c48b930d1ceb161c3f78e718fb6166a731c79f08e90abe43c8e63122e182c15788b712161cf411387db0b3d398e73187ef0fb64b4c4854e6b844e242a157c0850112182c45b890b044e0aba731d30d1215397e11393389c470be41314e218066007c11e4e1b86a60982700c20704c137f6985867e9bf303441fc4deba6c218026f1c63526c61a126ecc0ff0fed3756959817c9b8f0a8c9064dc5895e0bfc2fd86288fef4bd4a0c471f84024faa1d1c3a31cfe1fdc74143a38e3e0e8a3c7c03d0f1d362e2cf8d89929e18ba2a3c1310a8d361e024843b27cd26860fd82f10499257e08492e8918f0adc90f485d83ce4cc20ddc5570375215632d83cf1073164c01c48358b665022417c20f22f10afe02d823b057e0b0c34f478f81ea48e22a5c1310a960692375d43f04d620ba36bc6090b2a116c2ff46b98d721b5c518822b14791b5e111822714a91ae650c8a2b0462286a359c28d05ad1ac61cd83be8a1b193c32a91a5089b0be412f43ed8576015405b41738cca16140b9431f864e44ba0b9d3cd0d0104762d2940c80571acc2908069005605cc08e840b063e103ca1092971f4d0dfe8ff8684863f00ac2058173252e515a125c6c300e1091e2a78468848315a42bf402b82e61acc1f6840b00d6019c01592971c8d0816244869e80571acc290802a80bb1aec342402b80561acc0b983ed023a514434484f700ce361c6c48511136a27c41f9850d0a0e19fc4f386771e7100ae102811d02e61acc1f68241005626d41f9850d0a0e12fc08e820502e61acc1f682410056144426d89f10cfe20743be88130ec213dc4f38839020a074c248811900ba2784123831f0dae092c0fa936d061e506a18fc4db13e219fc32e806705ca0bcc41a8d8b1cba16c479c4247840a04740b986b307da090401589a11072046409a805d0606092c33b824710ba50c4796424785d60bc40d4837f12b650a449b82471131092e08281d309221b5c3a581f506920eda015c40b00ce00ac00d83e70a4211ac12586b9063e39d470e8dd50912113408186b0889b0464033844d0d6337b472b444d83a60f1c24b808b01d20394033805d05ca2154358850b0f26113473e431f881600ac00d852104961ae41f3846b023203a4072806700ba1bac6e98dc70116125c1e3831f03a6373c08182e510aa1ac428587931bb211362e0844c8d7301ac0338e430dd6372a125c01b081600ac1f3846b023201ac033804304961e3c70b424b8036102c01583e708d603a406b806700ba092c26e8e1c8497010c042811903a603dc1258de487d715dc2e042418036102c01583e702e611fc6f6824084971b4c36891cb0d62054406883eb0495090635982410a4220e2120c48108d6102c359824107da0474102813501ca019c013895f1c3a38646e38491020e1ae40f081d91c4238042a488c7039a067a35cc04300ce01ac70b82e500ba1ae415494231c29257e240846b08161acc12083ed040a046408e80e500d6019c02e802703a6257c6ea8dcb1b9e124408282e510aa1b5c28581f11bb2069c6e28dd18a92067a4afc1d3040a22fe02180f71bf9090623c824090ab074c08191c8906b01ac0338e5b05ca391a358c6f10d624872405d2130e6e4e1a36bc7130e1e472c3c886b187de0542243c1b301ee4aba18fc40b252e03a406b84d909ba3cb42bb860d01ce039406b8067004e4b0c34f831f073a0b341ca819d1b8a21542858e86848303a406b824087db121c08e840f040a1acc0b9840b00d6202c1f686b1252e424a358c40b28464a5c07e840f007e0464205805d284e416c03881fb0d861b1436b82290902205c87e83eb01161ac21f6d42301fa103c01f811900d6017441a8de321260fb482d483581fa)) (q (ReplayFast.packedGroup 6 0x1fd6193866f0fe9537611894dcaa2305fc0e3550f8b0a2022a86c30f0c5d542e04a8ed0aa131f543bb8318aa0f051429384fca4f308c493c55058b0e17a2a7ec22b29f9540e1118b58a2bb1a4c8ae55018e861f82768c30d1da153fe1f283df291d53f68dc93c326d553ee34a8693177553e6118944ba8964daaa7bc7c722fe1f6ca7ac33b29e7192c2ce5251a4a218d2a69c30d221e534c1db494f929e18d2a78c7d529df1ff4a2bd457231553b634a86931ad153ae2c48bc6a9b7536c0c984ed276e154c1f2845909b6523ca4554e98b1219b430994e7849216a2a72d18b096a50e2a71c4ad0ae94136257919d08d1131e263904ca9c34f6c2f352d583264b52a6fc22b29bb0c9ca2654db872e5366307869ea9af0f5420454d5861618caa69c6bd0ef553461878de2a99f062c25a8574a99b18448c554cba6c618d2a64c30d06162c72233c4ad08cd531e185862ea98b128c23354c3861a4ea27d8c30d1f6153063dd853ca97f0c3c56854bd8c22478a3fdc30d0c5d1f8e3f187faa97752e45ca830f15a552e6186830b163d52de2568464a96b20643f485a8a3bb15748ee54b3864e456aa58c209290552be33086950f8e45fc8dc8047064e20943e1831f0b1a3c3634a91350fea446c0ee858b0033046c00c41858a763c342a04019830a1c0400c54ada7b220bc33c928aa9571a543498d62a953191c19d53b3861a1aea9b3d3670d0149e693c833a9b07197433285891b064ecaa53c30b0559529619386690699528e18483b6a743023404980d501c64e82012c08f004a524aa50d48f0711527e047838aa93b149ca20549b88ce50d625694349e1b05fc78654998d2a1a4c6124bd18cd2199c5e85497983e302488d8c2ca92b19741bf549387160e34048948e9e1b15747865491811e02441c6548f866a0cdc01c548d85e2370aa40c38d071602443299480a2b719848ad4f0d9e1a1a9aa45c3970715522634a86931ae1521e34a869318e54c7640e931ca00f1a1440a90070c8e1f1aa42c30d076d520e17b8298a90346041c6947f85fe1a92a3ec6670cd2318aa3dc32f0cf24f741b4547987123c0c32d54778eba1eec88d5475828a0732a36c4bf08e151ae111833aa8d317342e49467896645a2691c5551a455196636855518b5517e11191b8a8b319a489454578c2218baa28d45d129e443aa23c67710a9365604e8d94a87f08c48af5435895e478a7c3c3931f0e26629e4c66722513e8e7d1863b0c8e4f22a14d1251026192ca31542784624db4a2e94238c82512aa10c051016d3fc67f891b8941319846b18bc31aea34dc63d869504621554504541fa7864ce2a0dc23104562b4aa0ccd650aaa34e2a06c67b27ef164c32d53f3846208ac56d53eb9aca155c55b53e79812155460f53dd905e0e229cac6550ca24e529e6ca530aae307a7d1c65d1f454f1669a85551ac14e7e1188ad0a72b09642e853098cba4c229c4c65707114e0e3ed859ca6ff448c33f537b826a06f29b8d199079a4d8602c83e69f4744a43e386411f454d661118b52a69f089c5755349a78a0d02993cab72617156469c4cd18a22334447552fb8a4a13f2668c135233129fe668855914fd4bc62ac8a28a5d334d42ac8ab2a5cb19ec42a52e19812156452952df9816156452a52db8cc22822966c30922794ac619786750cb54abe8bf91b8a5170dac74346bb8d761a0293fc32f07214996115929e959308c41158ac8a2bb457496952418eae49026c2c3271b094906320833aa47700cc14c4fa59f4a179a91cce9d0a163a9290bc5850cca4492909c3270cda1ad2907d3c3068147d663e91cd178947a619394650cfd478e33886a2a3bb1a8c30885e6a3ab199434051cd846246e6193833a8f430e5c3d0519d87b24fca504ca090d3545f61c98e6ca2f34f0c19f516784564ce2786c6531e1944be2518464a2531984984499993321a9a87ed15d0b3943de349858727b943d633985d0a1e745d419e8327187d43c6049911109fa0f340a08038a1df04fc93250eda1561f1a875c65d0cbe30d2870c5131aa5436e1d08fa6933700ac4cd4969805625a286cc033006a0a7c0778468a01f03ac076900ea17f05fc98850a782fe0722842c1cb026a0cf2826c4cf01e1408e25c862ca0431a5c330939ea03f12bc17f900ea03719dc2e850158c224ff2807c29f006e11a26fec6651bfa3b12805c1e50252067a803d4650d093c8e3ea87c7102645fc7918680a00716149d34fff8b0e39e27fdc74d06753fce1b883be9fe308ac5b04fe7804608f27f2cdd502f53f66988918d23f53f1e1f985a69f6717442e485d322d13ea63ab833c9e2b3c543414fa7928a1a0a7d2c64b06793e8e8bf833c9f4301848e648f1805623c27cfc30f2409275632f89d49f33083c17e829e9f0f1aa435386771b893e0e030945e93ab1a4c2c389d49ef71a5c3498be69ee303dc96f4f6f83d205727adc1db23e93d5e080941e9ea703f40f84f4f83c2459a79fc2ed25f51abe08086ae8d67182c35944d7808a135a79dc1dd27ed08ce02082329e73044c9b84f2f80864bc213ec2ed04f920c624b8830905b0bbc416482b80ca20aa414c03d1051386e1088e1a918f016c4634f1183ce37421f6c10b07d937960218de491730dc445c4f0f821a4e0a413c061104d208608788209e1b0e4c1c5454783ce151a286c5af0a19) (q (ReplayFast.packedGroup 6 0x1dd262fc65f0fa9315632f939298970c5c18a80f0970315543e3494ba2f603c40d280ab1f1525263ee92708c671b943b9861a87af1ebc25c83d718962e046439439231615a43088bd7160631cca438661061e18cc3fe894918be15543ea49499702321c8c587af0a4219c434594390ade252c4a488690992189c2ec4c418cee189c3524b818f5e0f5c6258c690cce12e4581830f14d7532c340483d830214f21ebc3d706e2321c58187af097231a4333868110321af431a830306160f041cc8b8087af1ebc25c894b129220f4643865d2ade558c620869719063154269957507861ac4973830314d615bc1eb92049907148464152e787864b9c3544c83907a321c6348513081655bc3d7894b129255d464183f32aee101c2ee90faaaef15b42be55758cee1a9435383c30c4e15bc92d556f907a321cab787ff102a1a043338c68aadf312c3d784b92ade18d2ab9c56f0afd55c628f8578aadf0c3c58147078aae1f520ddc1bb0e0e45d2ab6c6a505fe360c1c6812f033d55ae09a95698a4213f24a2c9450d010f5e4a589490aae15646398c5f09da15a42a686a908aa0f5aab3c6a505f64452ab2c5210af9558e1c983beaac3180478085d0aabf023c0498552aabb042405d555b8cae193c1b255598dfa1b122e1c5c30cb5555e1cd81cc8b9b19ec2e6555389da13c40d25519a0ba3a0c1349094a67f0514290857d038a151c27e42ad84ee0ab284fc1451b3940ee111933e9de30a8c1db4ee98126554a76dcedb213e3bc415390469db73b6c15182a91dd13b6e76d82a5207506460c89518aaab0bdc17d8600a60300cc9805553879a00e2aa8c11902a15506aa08b78aa9f178c13f554d87b2118a732ce65216209ac83d554b86c605a41b4533fa9464cfc8fd516189ea06448b09549a96e154a8b0c54d0a9e11940c89160831b06342a7418f831e071aa99c67b2a7e196aa12c03f00e538aea998e2b284a40a2aa3c22304dd551611191faaa8754fc1b1554197d209dc61d553f866254fa916c055245954e60f4817aaa6754e4a99553f866600e2a9ec02b111954ee180825eaa7309b41338e3eaa6f399c85a953584d641fa0a0d1110072050427e5533a0ca5094727553186720f3aa97c125024e196aa96c52f0d1554ae1b78362aa5308047ad5527897e4812a92cb57049235e2a90c0f101524f8aa8cc4f50a9d542e1d0929eaa03182c89c54ffa3e61c3aa6dc18b0719533e305916ca9830bec35254af84624d22229c48b25f2114c8aa4e6389c2398aa56cf5906751e3e154878ea92f2f2c1188c38a8ff51fc46883970d3e183c2418580a8ff1484468547b8b0e179aa2cc55528b14f9e2b489829f8f184c7e353c9a9821d729a7d5010569468633991a0a62b161c32f9518a34314a48d048698a5221a293cc52d262947d68d69338a1e30e5c0c5838a9e1b13349314d83a8fe0e22264c4d1099203c2468d4db11a235dc4f08f0d1b0614448c78d350aaa358427681932a4246642a98335029243c28c7cd4f0a264f226c1c8d11e1a27944f08d8329fe34d42aa8d611d0f0e5c0c9918e9b07234478695211ac2155469a8bbf29b60e5c6c18c77295a51ec33c83e119d63a1c18681690636177c8694d8391a254846b08d4f09c6536c6bb8c291aea1a4c1938d831ae619dc93c4f0da69e14444688d750d263c3432c832527ce30a2786c8d12a4235849a78d750d262efca6d8d770cba0e5c1ba8c291e1a31dca56933d028a33ac13a950b03993c3632e86930d361d5c3ae87bb0f8e278c4ef81a70cd20c9c8fa915b0676138410f822f1a9e3c342898d3527930f84689534f91a235d434994db1aee30a49e48d4ea3eb0c9ca4b94589cc704d427e4a09990204d4a5948d1a9b62824192832f11a230b46bd8bc318f608c419d8757103a2376334868091a3282432c94af269e23748fa858714120cbc32f83751cc6533c5be8bb511a22eb2a67c2312a4547d6a6d8c2f23ea2f12a57c5111221525e28893e7a92e13f29edc5e727b614fa93cc39729021a9ca6786a4a3eb282419294f891bb282432c839711ba064c2a98571028a072c2408ef4a3d3155469b4a09a7ce47d45e1823129b635eca9092791aa6199c63d8a0923d243841f08d14a8ef1a4c2aa9476a92f04d48ad5423a84616728fad1f527ce161ca4b8bad0cce499c56948d189c6234434981a7295e36145d4851307c22e7aa4bd3e7046247d42c3927928fa449241cc591107147d6a6d95211aca4f9c5e285870d263554271927923e9522e0c9838aa7cf30b4a9395250cbe1a4ca908c15183e138c2898bfd07c24f9ca45817f2262525aa93cc2d269f54945b88c150cce4d3aa92d4db185d401e32f9006aa470fc42ce527984620e5c99e814504ea073404a82b324f21cf43259382aa43064ca4555058db21312803c231200d0fc63ee83f09ceb39d4a825515aa2a1a12405c2e310154d3e9a7951c9b0b19a46c2528584ea18442f451f58cbe31f494291f4aa3f197c1bf551d8cfe5456891936aa95f1a4c2aa832722b6138c33794aea7bb4d648dc534f84624d3a743c32f27ba3a1a6c4c30f1b124daaa77c7d929dd536ea8a94db2a37062ca72551984620c9c35a87d726d5545e59b855516915396a1c94e50ae94a163378327250902c605881ccaa2b522c32c9506aa271f6c99c539f84564e7a957c231255d) (ReplayFast.packedGroup 6 0x15f42c08569227d213e08f81868de703dc780921f109e216c3798e25206240b420895948de70b94127826b1c5a37c43798e0290b73de48208fbb0de6409a427c0f724e621247288e091bea1bcc71e4849808a565403892250dd610448364631ab2613ec2be858100b2009407b9581076601a409081e903ee1c4436881610c62024c23c8ee92b16165c1df869d0786555492d463189f615f40f484f90c62154c1df839327c918c627d85810afa07a403484b9026a0efc1e1839b07260c0c7b3861105f6496c42d8849109e1a5433083290c621ff43a787d5067e1554abe4f6783d24ff47f24f3d808a49cc79e809e9e430e6c0e44f1d842e0a5a77bc4ad0a924ffa71dc5310ac5384e25693fe9c23083c2da825e9c1f14c40cf47478e8e0c4a6eac67d0bbd2e161e583e6804b00943d79581170a0efc1c9959309f615f40d3885d09f6102c0d5840102f607a46ea91171c1e3f725c2cb852ac937be17391b69bbb16bc32d4b85804a102c3d781b30356069cac08577170a13f42008f071e3a37742088f20970b1ebc012840b034e129c5c283c1072621743d78025081656040d584a7170a0f041cc85771c2237ba706c39300720dac11b4def80b2102c07b83b307ce00dc1e5944506e205846f781d303ea1c4c3638e0d1c1f177c7074e118f5e009420595810356129c2bb83df06e2177c70791691fd1383e7f584111c2538367078fbf1faa00f46fbc26d00e137be6f78f6d08223daa5c2c3bd11331a7c24192b8804b2e1434e802507811c5ea9883e6804b0ecc07b95812b26016427d88990f5e2e14241869d0afa129c0d581a7022613641ee842f004a5654364871503ea07541df81611f3900962be83b3077e37dc012885d02c237ba012c375004a1c5c07281e7292537de0b08df68e2f044c253924703aa07d438b8771075a0b84178925b00d237ca44cc7af2b2613ec2be81a72b020ecc44c81e7024615a40cf4e0b8a06145244cc1d3029606ac07b889903ea1c4c36387b32b2a14542818e0f1c0f106c2004b858f5e564c27d857d0356069c07b958107664c6442e8b850836382c44c8e071c761c4c36387b32b2a14542818e0e9c17069c42e81ab01ee058470586c92b2d382e1d9871503ea07547ed4e07876606ac07b8def2b2a1b2438a81f503aa381c7b34b8581ee06acac984fb0afa069c98c885d07662e14aca86c90e2a07d40ea81d31fb6381e0b08f68970b3bdc07b95810356564c27d857d034e4c6442e916d00b206cc1d98e111c1a07540fa87130f6614543338b851c16382415282a91c0e487c7015599878e125c1fb4b85970a3c6c5b44e0ba586382a78dcf1b22e93bdeac0959309f615f498c81a710ba06ac04a83b32b323bdc0b08898ab3303dc1d9851b0f661ed438986c91c7607d40ea8f6902c2565e7059595807a01ca44cc0f71c223db401e81d3113207d2ac9d5812b1d313633486671899564606c80ed09b1563e290817d0afa05d427e836b2b1b07a49f4558b89463bd2ac4c19d2b07007cac1437d865a0df2ac3c1e70339561604480871d691cbe74b8e910e5e3a52ac1c03507cd54c601b80352a615606290957f90461602abec045014155ee305869eaaf304140f85575841e0bf412e556f89560f4c20455518022005c8e354cb881a1312a43c5530a9e50a61e694b6a023128430d435180c2018c1a84fdf88ba154a7a5c30104c53bde77b9011036606ac7a5885d1fbd20f62ab883ca84750a431e9422a85350a43404d858cc23612a22c05b047d1f2e25684628ac315840c386fd0f9520de41b867ea87711842a6437f8cba15641bf543380b63ba29dad1870a7943fe24c8493094243fa6ecc2e51bb14e4e306831aa46b017c91a531fa34a0982439c091011a0b5443953178b764b2297dce1b0812535c01b835904c14a3e0f085012aa1499e04882fd01e1421e24b83c707e9376e20d92a893e3046c0e8818693d7078494749e78456167a4f0c22b289926d62c7898e9317064c1cb931e92ef11042ff495b8056262a49bc5fb08c924060a292fa91a70ca41be4899a3da01ca2e6d3630d01172e34b83290d690d1e1a38898869b0cb41d0834c8a0f19ec2e6865706d10d1e48084db13e22784115834713d6161c9b592670fc219a43ab893723f637a44ad43478a0e18741a345a3872a4c5a283c9e7120227842c2822b1cf21f843ab91fb12b637a48dc8936868f376c035865d0cfa25dc4f386650d02204c9fe943b27260d1c2eb9086868f184c4f585cb27fa24dc4da94cf01ce035c036806b00d20c74469830b20d23dfc6d285a30a0e0d1c4045393a7fa50ec03585d7212d4c6e4c7828d2711263e305931a92ef01ac03689e120364ff42c189370cd24e4a2e5c06b00da25dc80d858f13d627842e5802b131e174c4f889b521ab199c9e8497792ee0c3c06b80e70642279c86a84db0bad4356036806b21aa43142d2906ea727499c480501f8b8a54ea7abc4911ead3cfe0ed8f3e804b007401246b38bf6407a26bc3950d6503e607c84d69e73109479c4f2f81ee3cba875c66121d5445e33a9116863f198418f52eb8d264ed2221c08b088514d634a8534a5cf018ca22474b80c21d2a8cac1d123293e2e0ea92ea81a701840694f0980c250ca641c1d32aa131ce39286c900e2001c12748179eae103c8b28817002a00147844c69809a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c0eb91db0f0a421cb02c40d2bcd421e843850b09fe3a2c0b38ea2ac0718ac74b560185463a52affc211041e570aafec15d1d1557eeafe80212bf60202afec0dd2bf257ee2158ea6abf300dc8b455f78c563aa2afac62b1d4157ce0808074abe30d5c74c55ef884256ba36ac0890da947160ea8e9a8497094c8e291bf0006092aaf6d1d11d4d57ae133826b1d4e3a446e0862b23a23a82af4c5a5093e1e148f783f7002e0472af3cea32bcb05c474c55e3820e0bcc13595e1881e2632ac5c4792b15577e0f181db1d4a1524746492d8006003c49655dd8b663a9aaedd1571d3d1c9e3938e8aabb30e5c0e655d7a71e3a52aeace992ba705940b48dc108223a8aae8ce8f03a24d0c74655cf879e00e2ae6c1651d3148364d688d283ef48341da81d503ed4ebe2d893aeab97107c41a55c9873a02a40e655c789fa244499855c18d265702ae2c0fd03dd570e1ca8388ab831a5434b8caaa03f12cc80f85c5006e1022adfc1d30a06054aadec1190e9556ae04495aaab772ccc1158c02ab7312cc20455b7a3923c2480cc01507e94006827907f04d2399a7b9cf7320324002adac12f033956ce5708ac9164156c608795af809e02029d8c4e3276156b60498091011e0e4432c8552a30b1a0c8c2910ca9c3112ca70853aab570bb43a554078a46510287bc393293d3eae32f90f69e4b024c04894069e2f0e641c987f8888f111c78b4ec39d863eac0d78f24ab53138c29e55a78122023c19791729c4f02340488e272b4e37241518dceab4f0a941538e28ab4b06ac0f855a38122023c72452758122023c93a4e4987260e32713cdcd1c4e0aa472450258cee163c81255a186420b5219cc037006a0ce2acfc6930cc2138c22587f50fde179aacec6930ab21f529fbc67727ed3ea696993d10fc219047d4559b8cce4dfaacbc03509e656062a995870a994dfe9bf92d2994b0e749c04a71994a155c5384567872a159c14494a08acf00e40cd949288ab11542b3854caafb156453851e9a3d2358aaaec28d072a135c16e810b017153ce55a85571ac5539e1c3865aa9531a4c9844137865604dc19e546388ae17fa891d1232671506e257854ca7b71f64a799462840707ec101833a84a307ec1348250a77b19a49de53c195d630a41138b70a6b3506c9ac8bbe8fbf11dc3ef859ea777192c19d515f8b3e1f843ab94a922bd4e0662583c0a4a7494c8435367a3fe47528d6d1ad0b354b960fd92b985ca093a948c48525f925163348944a4e719ec1b4523f889615549ed51fd86520e0613b8380a36f19b4a7351158b12184c9b350efa3fa551a84dc3871e0e51e2829c6930b0e0c7a81cc3d90a8a11a2816c8190d0121762a9885d0a99409630e85c6a01338cc20890529fd700849484fdd8456508a7edc61d27f93ee625f86349f5f253c2cf4f9daa7e4b9240dcf9d103638e27cecf9d04d609a48254f9da06a09b48374e4784ce391a7bbc10101fa40227b6c05f01fe0b8c3704f6b8d3a07227b4c20725ed1d1e20d826d0e8d3d56276832f033643ba763c11903a648fa75bc0492ab9395627193ba90b7182c146838d0712195c0978f110c09212e72a884b10b5049e09181270a9d39560d9885a931b127c4c64e3183aa04143724e258c5212d43534e0d85fe0a7a6ffc66d04920d326fbc4a5080d216e76381a91d6d212e0d78fae90932d74579823115b51d26111822718691bce3798bd504462dfa379c22b044e2d8a318c84b01e1106e0208df6853b010403941f783e6029638a8748804b0a747b5916d01ee560401295930c620ecc0fb87130e221b44712841b1bfe3da47b684fb0b0215f4253870f0d8e4c6442e88491caa029417082390de6027c01e8f9d03a2380a379c0951db61bcc714841120851bce1528f55082240e2052c29d1ed61a7c8b680f72b020094ac98631076607dc38987110da2389420d8dff1ed23db427d85810afa129c38786c7263221744248e5509f2154c1e1802b0de608e405246f380b218141e88597027e3832052c0f7014a1bcc2358fb88de70f0c8e5805907660dac1b883e701ee00dca98825d0cc6216c7bb86f2814b029404f8a39148200f42258e309f73028401e8f551c513dde15280a5147253ec9e08a429e7b098c12f835923491bce7dc8f77204a470214ecf6b22da03dcac080252b2618c41d981f70e261c443688e25083637fc7b48f6d09f615f4363931910ba39548f7805902f600ac09f8371243e0a7401b81f90de6168407b8f3c9f3b0214000803d0f2238bc24b8e309e7b0f9c2ed846b1f3a028214ec09100720a5c14e83d105fe17fa72ac4fb258605ea424d319008a028423592b9008a027c1509273010a3e4c4248f3d1c1239547298f01023e0f1c9c08e3c90930a9c150821b012a21247808edb0822426a7b5c41b2b2613ec2c0857d094e1a747b54f939f2637d42088f8c9fab00f404f4fbf80b21c5a7cec03d008a38e27b6c41b2b2613ec2c0857d094e0e6c7b5c69f113244527b4c41b2b2613ec20085809ecf047c0a84dff8836564c27d8581080203dc1d9802503ee1c4c363959508361ecc318959309f656047b3867d0bbe37fa7b3c025083618c4ac984fb2b0205ec0a283711529106e1d9802501ee07dc38987b30d8e18c4ac984fb0b025604205842f083656546ffcdff1d06382c7394e2da2b24bda712d59309f6) (ReplayFast.packedGroup 6 0x3a349aa82f1069259323a2c35d1d423a3c2488105102e3704af38e8f0a060d74750840d0e8a1be43dc851486bb0d74753474581be3a4c2e395be8dbb57346e0435d86ba370474780df1d261d1474b82e502061b723a2c43b01b203ac18e92cb0e62564236ec35d1b8210ec06f8e930dba3a944d09233010e003474681e51d163a6c92583490e891b7636e81e91d151b760f38e8d1d36037c74983490dba1d1637a8744934312746e38e9c8e8b3a6c06f8e9306ba37048e88e9103f610ec07589a104aa099c2d08e991d2e1d149658ff30bb948ce1ae8dc101be3a4c03181cf0dc24594ae68e8b24663a940f38e9b0dba3a32919c35d1b823a3c06f8e931d3648cc973524b86ba37040e7815124671404af34dc78942126475492b51d3d0d7674d8ea701be3a4c0e780eb05e2371c74581e503d23a347528e8f010e03f41ae8e972466492c06f8e9300c6073c9be87911d3e128424e8ea91d3a109495ac3d3106948ce1d992ca86bb3a3c07e80df1d26073c13583b503ea371c7458e8f01fa0794746808703d23a9406f8e9305e2018c0e7870f0e2a1e44639849d0b420d7474e4dc781be3a4c1a482f101d63a3c07e880f1b863a5c74c8e9125ae1d14165869e96170ecc1d746ef856e4b5a365c6c300f1171e1a48e9a86bb1264109d56f1d3d056e0818e8e81cb03fc20d40df8b8e037c6e095f12bf5037e06f85c71d1e03f40f28e8d1d36084c06c80eb00e21b0c36591f30dde039412e957503f2081c74a8e911b8e09f49198e9681cb57c42e340df8b8e03ac07280df00823a44103825f04ba19ec1ae815b2695171e58595e50b8d2c2e7478e8b02ea370410980fd16163aa4b298207041e3a4474a804100e21b2c3778e9b1b8e4ad2585cdc12ca22c2c02092fbac8e3a42585c21325f603f40e78b0b00e200349c64b0b80be084c0e780fd2caa470a2e3d5fb02ee0d4c1ac85c707aa4d122e3c1771d463a2c1098e9d0a06171c411857b1681171eafd835906a6084c07581e71616083c9c794152ca6163cb2c85c69617079c7468e9b16163a52afdc21301d60974aba82112bf63a5474e96571d163a640b88ea30a06593c0f38e9b1d1a2c2e1c883791615593e109957501d6097410880d9004257ec74e96571d16020474c81711d46140c5a0964f0af5595e74a81e503d2059c74d8e8d07223a94751837909fe2c2a109d6570425596e37c878b07f14d169a28ea6acb303648a3565781b2451c753421381d63704b2b938504c63a44b0582131d15595e7538dc100be073c06c80eb0b6a16ec2dc8ea91d3a127c1098e8b03ca3a6c7468e8f05ea021c07e921d23be595c12e957503f23a5413e82a106160c7474b565781ca037c12c960b06ba056c9a58e908427084c747565585ea3a6ab29c0eb2c4b589412f52b59d4e4ad474b5651893e125424d8e9d1d423a7c211c42322ad4bee1a195751d2a0bbc04480eb04ba081c748802104c6073c06c8e9925f60204afd817108163a74751849f0a0656dc0828ea12c9f10ec75352fb9b8245ac753849f0b763a72109cea71b8203f474d81cf01d6017c97d83431dc60974aba82631d22084c1088e950b7616e42da865b1d3a3aa424f96150d8e0a74b25c41109ee3a8a97dcea71b8203f474d80ed2c8e3a441368e971d324ad4754964b1d3a16ec97d52b581da036407585b525760c84314938f07324ad2b25c1cf05ea127cb25850b1d4a079c74693552c9b021c3a5564b9e123e84044964980223a541fd85a1271d591e103934cac8b106c7485643aaea022474a5641856e0c72b1fc34304b958f62dd8ea6a07315146f59038ac770b9c17a8e971d52044c2549246a4d7043c17c926b1d3158e617c938b04c6582c7485637860212cc3145635801a053a9c3c5a12c6a3a8417e8e9505f23a5c1808ea900c20b8407780db270e58543e887850c36178c7538e9f0b763a741fc840b09cd58d617c8e97060257dab19c379031158c60ef806106924a648ed91eb23de004c12a5299801a003c94c562f85c20be47498e9b04020d249fac2550dea4fd2b16c3b50f221c3c371877106860d5c97792831d160dd4746874b2b8a045cb0d424f83fa0bac134824ea36346c403a562b9d3e55bc74e56298a1657f2b13c1d71d1d58962da8ea6ac4758447505345885616ec9a28402ac433a3caa1834300be01bc079817d06ae0dac7498e9b05e207543c88dc301123a4474a82b70635587e20784111d4215dc751561d86ea586e0d3819cac331eac262561783aa0b9c3c8561581120bb48ed5543aa865854b07c1691d31550e0b395431d42583c74d554382ca01a4248848f092a3a7474f8ea901260f4cab791570cf6171403e9542ac2b12340be835b06aa3a6cb078ea11d4e124424a8e9d1d5216cca6b560f9d1e05640348ea32c1e035406d811302223a5c6e0817d076a0d5c1b5836f1d2609ac5928b1b0a262c7c88c8b16ac1f056403483431d4657346e0817d06ae0d6c1aa8e932c1e3a741ea9613a54258462128ea6ac1f031c068848d0822125c24f8e9f1d52024c07882ff05f63a5474b820104d6583612691b100f1582e13496099d320d5c749534b879e4d2aae7c06b083601c4748803b040e573ab03ce99236b0d5c7455087a36a07d2708c2e105c60b941748e951d263844754410785ca12440328107096a12bc7528e9f0116)) (q (ReplayFast.packedGroup 6 0x3a3c36183b50ed60eb21a5c26b0db904b61a28ea9025a04acafd434583b6091c0948e8d010e04b40959625068a3a5c17c834b0a6a57346e08ea70b7a458c74e45bd9d26018c24f8451243914d61a58247068a3a5c17c8e9300c604a474681db010e5894950921d2b9a131e6e0845181fa3a3a1a5c1291d1a091c1a28e971d360bdc74a837905f23a4c10081db01de589408b803523be1bf414181890bc2178c29884691d3d0d161a28e93006604ac0968ea71d320d5c13085b91bb90d16af58035068a125424f8ea12c263a721a2c15b068a4d146e0434583b6018c0948e8d010e58948ed824701de00d41a28e9d2baa57a21a2c40922d2168420586da83b704a474681db1d35091e74d96351d26018c0948e8d010e04acb1281170066076c26386d50b7a1c04123848d096612d425786e51d3a3a9474f87970a6e3cec1e3837926021142123c4c7025a04acafd85bd0e02131c36a81291d1a076cb1a8e93025a04ac08b803500661e5412383451d3e502414c91551d2a14c4b194345806a131c12386d502523a340ed96351d2604ac09687950b7a1dbc3808117006636442fc82991d2a1a841bc8f3f0cb606241a583450b0614d22fcc0630bc21a8432d85f92749091e26386d502523a34043962503b658d47498063006a04ac09687950dca1e5c2de8701022e00cc75282471d3e14dc79d83791d2a0a642f08451078e1fca123ce8d048e502603185e10bf64e96a948e948f2b1e54752849d0fe756e474e4795ab723a749d284971d3d16f626386d502523a340ed96351d26018c043812d0256589437087950922123c74e8e9f0b7a55ba3cac035025604b426381291d1a076c04396252c6a3a4c03186d50dc200b401380df091a03c43f98ea50e4a00cc750925b02223a5c6e0826b0f2a3a7424b8e9f274a16844408e950bf60a629d2c629202317dc350865a8fe7124c24e8e9d0f2b16f4b1194088dab009c01680df01e6073c07884a91d41131e0948e8d03b658d4749812b2c4a009c016803301be3aa426380f3039e03c475084a5094e128c74e8ea51d3e169429b86d50fe61e5480888312603178414c8e948dab073c75084a71d4a128c74f8537018e1f3c2b144c79d521b540948e8d010e58940ed96351d26018c95086e30fa200d49808ea5098e16949d28e9c898f589480885e1098d4c069508035255a3a7474c96351d26169403181291d1a021cb1281db23b61b1c3c281652ba60d746e052a1893e126cb1546d58cee4a82263c1291d1a076cb1a8e9300c604acb12803305323a5410083792c7209f41418e990542178c0b28e9f1b82131c36a826926023a42950cea902523a340ed96351d26018c043812d0256589408b80350066196c2c782991d2a08041bc96390506178c74f84c70dc21c040c485310d57455435544c7806a009c01680df091a125424f84651d423a7426392a0ac73021cb1281170e6a477c380921d0312127c24d85311d3a45dc74f4299853e504414c5635abe200cc12e5625ac4a59547545605881e58146e05625ac360b8401996248b8716fc2e1561b9d26582e1788e9aabf74ebc75355ed806e4e962029225883e3a9a410c61103f200dc01085a10b2657b41a1867b04b21724749882105e609546e091bf0d8657ec75081cf244a3a4420f8feb22d2455c07780dd274a122aafdc425254157b601980df02b957962eb8ea6a72b0cc49ca940ca7eb0bcc28585a527e9575e24a849f09363a8474e8e9f0126207a9c5c2fb01e212d495b43af9d1e074c1a180f301aa3a5c18080df00de045474d963b076a0ebc753876d0b6a1b1c90cd3852c89407e0e98117000a4d54b0d9218802b077c03081cf2716564436186c70f0208a40a7800d002a553c754901f1d3a124440696150b42575aac8c1cf079e01cc205840f1d3a3a9c2dd8404a717077c03081cf000600240028041029e3a4437c91cb27161e2c2d0880d1d3a1714754954f892a0bd48ed542d80c63a5404486c30f22507674d81d51d1d1bbe17b86ee9bdf0ed46f754158b6655ba9a2c8231d4218ac74b92dd1d4d47e617d91f8a5cf099caf68e90a56b03f403942c7858e1a7a80cd627081e073c24f806505de022437087910dca4594361878b25ce4ad42d28e932716388c7488343008201d4b1c8e8b0a1640644f552b581120bbc24f8065039e1b943c587910d86103c95a52e780ca073c372878b0f221b0c20785a1256b5074406524b85f20c7424884ad1eb63a7c91b87890fa2492c74a82ef253b178c30d524b895a3a7c91b878b0d9a103c0e782b72aea3a4402080751d36582c17a8e8b03be1aba919ce9503f23fce177954e9eb716847ad8e9305f2388c19085d706da3a627adc5a10922073c03280df0b4a3aa425a82fb0c52178474d8f09249a03c474a808f04023d6c7464f0985e201a474581df069250b41d983af0eda1dbc8e596350dc1371e78483f48e8b46ac38f40df81be3a9a2b2c5b32591037e06f8e9d01da0f2c94e41cf820a3a3a06fc7451d1607a475280df039e13fc75184331d4d0d76039800907ed073e6e38e99252e3a9a06fc0df1d261d147458e9b05e2073c0f28e8d010e0d747508e8f020a07a47528063092215943704dc786ba3a843a28e8b03d23a94751857b081a13fc680474586ba3a8424880df1d26073c74781050e8a142c75281e71d36) (q (ReplayFast.packedGroup 6 0x9c017801d0062024c74f8ea7092e3a742d98425281504b6035812c81873a3c6e08e970262123406f80f101863a4c1d78e9b076a370409880c701a23b8c7538e910b6a1d1c885960082630c04096ce930187203c74d4027806a102474e81891d1a04bc0988027091a127c24e84971d523a9474f8549202211a2013ce8f0186009c754824703c23a941a2834b025a3a2cb12811703a64722013c0c303c23a941a5812d1d16009c74983452c4a10242268e9c81870d2c0138e9308123a740968e8b2c4a030c2de844d1d51030e077834b004e3a4c2048e9d025a3a2c08b80c3039e056c7508e970bf20bec17b81551d523a5437b85a50e8916f61a580271d2604b47459625022e0bfc74d8e9503be0d2492a444d8b4a1b521a5c0271d26078475284091d3a04b474580df0a063a8c22681cf02b60d147508e9701de15dc2fc82fb05ee15d47548e950b4a1c7ca39834a889b04b474583eb1d3604b474580271d26589408b8349089a16f475482470e9516f60968e8b2c4a045c3a584091d3a009c74985a50c22078475281891d1a00d4044808b10ce3a5474f84ad0a9211a42fe901a889b009c74981e11d4a062474684091d3a00d4077844d0112022c74a8e9f05fe15242348ea90bfa169480d8866889b04b436d8e8a804f3a3c01382fd1d2a0224b1282f91d2e056c0968e8b00c23a6c0ef87910e1e0ed40ef81f48697062474684091d3a14c42a488311d3d009e01381e11d4a0d140c48e8d026204bc0968e8b2c4a045c019834b1b823a3c0e9844d1d52170c123826506861d2a226c03304ba49acb01434b825a3a2c01381e11d4a0d14b12811700660d2c36f83eb83be3a6a1a5c4091d3a103c0f08ea503123a3401a808b00063a7c03984ad0a92118c366846b2c31009e0f08ea5068a062474684091d3a04b47459625022e009c016803301be3a842538e8f01e2074c0888dc10696140c75185770aea152474f808b0dbd0d2e0f08ea503123a340968e8b2c4a045c8e4808b1d3e152489f4345804e00b406f80f3039e03c42538ea083c30d2c74980331d360d140f0815b1d2e0be422685a104bd078674d83eb08123a7408b812d1d160d144f586f90f16472c1a58e9303c2142c0c48e8d025e0184b12803323d658540088e9507f60bf42d082650cf20d921f5c4091d3a045c0968e8b068a27ac37c878b23960d2c74981e10a160184b1283eb23d65854b2443eb83123a34098815b1d2e0be479e85a108990d161a58e93068a3a5c0ad8343025a3a2c0f084091d3a142c0198261270e09721a5c12d1d16171c1f58e9708123a742de8ea90b4a0d2c0968e8b03c2142cb128117089a4a648f5434b88123a740968e8b022e0bdc74a8e9b06920d2c4f546d5ac623a6a2dec3eb1d2e04b474581e108123a742859625022e0bec36a91c9048f06247468035006602240458e95048e3a7a1f5c12d1d1607842048e9d0a16589408b815b1d1e16f475491c9006602240458e951d3e0fac2fd8e0c8b7b056c0968e8b03c2102474e850b2c4a131e2d295eb03b50fae2048e9d025a3a2c08b83751d360d244f5927725dd091e25785fb053e066c23441dba60a55441fd418983120fac75482471d2604b474581d9010e102474e9625022e009c01680df05f61b540ed80f102263a8424885c70e95076e1f58ea9025a3a2c0ec808708123a740309625091a12bc25a84a90dca3a7c7528ea10f160f1c285960507e906260968e8b048e3a4c2e38e971d3606240ad82471d261b742048e9d025a3a2c013802d01be123424880f11d4204446e0880f1d1d06260ad83eb1d52091c749812d1d1607642048e9d2c4a045c01a80ef05fe3a6c74a834906f2076c36e8189092e14c474f862308d10fae1238e93025a3a2c1f58e9702b6131a1f5c5bd01de102474e82471d2616940968e8b03b2045c06f82f71d2a3a6c100962f06f20d249fa8503105a1bd47528ea30e42073c37e8ea107d606222dec4091d3a091c74985a5025a3a2c2de85c708991bfe00391c28b7b04b474582471d26131e2e386f4889b102474e812d1d16045c013802d01be03cc0e780f11d42129c2518ea51e9e3a7a123c033098e091c0ad844d1d2d091e26385bd0066091c36e45bd88123a740968e8b004e00b401980df091a127c24e84911d523a94750830124b609940788111075e3702263cea70b7a056c74b92dd098d16f62d08e9b1d4e16d475485af0b7a1bd62048e9d093e1b760968e8b010e076436dc1172c4a1d2a2dec4091d3a3aa424f812d1d16076404380612c4a045c01a803306860d1474b815b04ba55d490e86e301de3a5437e87d106f206242988deb08d24a7474f44098b7a04b474584090b8e3a4a204d63d081117e60968e8b005a037c36d4409806a17e420446db82263a6c92383491d2517e60968e8b2c4a045c24684b1095612947528e9f1d42078404581cf239204b474584b11d4a00d42808405083a3a8a2dec5bd09623a940968e8b091a07842528ea1039e045cb1284ab1d3e022c3a545bd806a48948b4453580e6001c12a43ad80ea001c126434b8dea1c7a1a2c2f9006658fa123c34304c1076e38187710e6e1bfc8f78201069209f41268309250504b601a83451d5204b43f98247068a3aa417d8e9706023a4c1a581291d1a3a6c17f8e9506f2056c0ed96251d3205946e095d300f2) (ReplayFast.packedGroup 6 0xa84127872123be3fccaed424f863600446e0824f058e3a4208ec2f90b764f52071cea7002a0d1479c40159d4e0054071811d085e13641a2c48306890d7e39884d8823b0d7c75380e3002a047474f8183885e139a08ec0111b82114404580e3025a3aa41798e9d093e00446e0805f06420c6c17b82a1283a3a5437185e3040248a2071c0151d3a078406f8ea101c63a7c08e8e95012249349238e9300d23a2c0088dc107d6582c357411d9d3a07840088dc11d42038c74f92370f1246ac0c18e9305d61c7c08e86af06bb0d0cae88e8a83070d7413a8e9d03c200446e08ea101c63a7c91b87830f26005475380df00d6143417c86310b7a491c30393d91d52023c17785e310623a34357818312c50d760718e9f1d3a3a841ae835fa40e3a4a1aec1e100223704175941d0d5d038e0718ea0845b0d24afe40e3802a037c04992471d263a7424881cf0022370402f80e31d520bec0788f091d35047624880111b82073c02f8e9b283a0d24074d61523de1c7a071c4910022370420781cf03c2017c17980e304d23a447478e9b03aa10ac74a942d2c2a1e141ae40e3802237040e795e0802b03bc071831d091a00446e0805f004e037c15080e90d3a0af41658e951d2202240fe82691d263a3c0e68e9b01fa075400a82ed0dc6480c39b95ff04fa0d7a074c0ef096d038e0f08e9d002237040718ea101d24aec91584af1d3e48dc3c586cd0806010474882cb068903a62468e9d002237040f080e31d42073c207822d25ea03bc754811d1d2603a474f84ad1d4a406474a9403096f0c841a2d2c31d3103a62468e9d03c200446e080e31d42103c0e792f5045a3aa408e8e931d4e110492584b681c7078424680ef01d2038c06f812d24b6128c754831d1d4a3a7c15092cb068a3a4c2e38e910dde3a542f18802868b0f1c2b283fb0f061e1c8ef876f068a480caba9232868b589cb2a83448acb009c06f85648b8f0a84a0781fb0e42477c7f9916d057a3a52201c40f2be50786201922b1d52078474985a51d3a168491291408807078474985a11d4e100c95d831d1d5203bc2d28439a5923a72201cea7080610e420f8e9c88730784749831508723a842d08ea71eb650e4af2440383c23a4c18a84391d42168475385dd08063a747ad943888073a9c2d085dd01be100c25894bd09663aa2201c06d080603c221cc5a11d4e037c0968ea90b4a3a74252881f084a100e018840283c3168475382f91c46078475092cb0bb2579421c919683c31684753938f1d2a037c2e38ea903c23a740088dc120323d6c75245c785f24f540718e2300d64e2a2b2ce990a1646d4b1441e185f20782128c251008246c2284d1a504bd1416b03962880230044753443d9d2e3a44215c2f72c810eb618e82a11fe500461d68ea900223a741bbc42b05470f2c41a4011a5ba3a5c70895cd1d160ddc7508e8f039e579c24881d3081a140c15180112b6d0eb696e8e9706ee57d2151c40d05450dde027915086bf067474642a383a6140c6e341079d3a3a4c1518e91020e57da151c2e500ca073c24680dd004e037c3158ea9095e12d474f8ea501160f1cb0296270dc61e448ed91ab0d861e1475383f52c5213fc1a18ea3075a10f46e0410785ca12bc74f84b51d4a581404581cf091a041c6e080412c4e48d2098cea9095e3a7c25a8ea52c0a0f1c04581f900ca073c2468d911b26090c103820f1d223a5417182a32c4e1b8c8ed880b0e6e1e149a383f507ee179428485050c9a0ddc74d40159d320d7c74b82f905da02248e280fd068601ac06f8357002a3a2c75081311f4256ac9aa808f24d2207c91c413182260be406f848d2bae491c0988ea886bf0bb413a8089238a03f4035805f004e037c181835f04da3a647538e912c5a081c246805b1dd24c5c74f84971d390d7e8e283431d2e056c01380df1d360ed42b2835f1d320d5c1ac83531d16573c80f938c8acb3a6c74a808f1d1a49fc1bc888486bf47141a1815b004e0dd419792ef0eda1dc436391d32b9e0d7c74543af9c46044c75083679d3200561a1835706b20d4c74580151d350d2e135815b2461076e74581df0e4d01d602082e902b6263403a8e930d8601ac8f980df05d24d1c4c68e9524ce3a4a096cea71d320d9c0968ea308724a5a096cea70b663a742d0812d022237041a58e9709523a640ed8e9304d60b94747815b0aca31cc6ec8715019e07d41da8e9a86cf04b40888dc106963a5c75384a91d32076c749826b1d1e0ebc1b3842f165e17741b8817506de2c5c571814b15ea0ed4193833d0cda475a1d7c40b0aca17743448ea283b7036c2da826306ae0ebc745412d89523a9c06f85c706963a5c1728ea70bf23a64747815b09521b5475184390d1213742ee85770b4216cc7528e9d025a075c0ed850b02d23a2a36acea706963a5c2fc91471b823a3c0ad84a90aca01e4364871502b63a6c2fec1d502a917e625480df0b7a3a4c13592e71b81171e74985bd860216d49ea45658822159474e444d8bf6562a204c3cb2b950d2e75384a902260bec21784d91d32044c96592c30c1a0c721a2c34325962c2c74d42478b760786af6825e8313075c9be4155876a07d2096c49d1d3a10944d040c7822647e2061ce8f1b82030c0968e971d36031c068806b1d263a6407380d70692370c748831d059637b2061c13101be030c17d925a8263)))) (q (q (ReplayFast.packedGroup 6 0x3704007826d04d6038c74882071d25003e00a80f30022370401d8e8b1d36077c007946f1d25003e00980111b82003c0208e91040e005406d825c801f00ec7458e9b03be00446e0805f002a03cc8e180131d3600ec745801501b60224001800f1d2a009c748820901c601d436191bf01d23b8c74940e986920932071c01501b600446e0826b04ba3a4a03ac01501e600440388dc0804f004c01d8e8b1d3600446e0826d004e3a4c1a4887e804f590c009c03b1d163a6c0ef801501e6035c0088dc1004e0d0c0098e9301c60224045800d1d2a3a7c10794331d2201d4750811301d101d601380891d2a083c0458e9f002a035ca198e91001a0d0c01d8e8b03be03cc0088dc100ea03a674b814f2366106a071c34300763a2c0ef801501e600446e0805f0f22476c38791cb01c600ec74581df002a03cc0088dc100be009c06f8ea102263a3c74b91c1076a3e2c746961d2b89038e0088015097201d408a40cf840e4d2a03ac01106ce3702009c34300763a2c74d81df002a03cc06e80111b82017ca378dc304d63a447538e9702263a84002c0750f22476c3a586c323de0014009807304aa103c2d0843880eb02244638e948077009c06f815d2c1201d401d8e9d002a0044067812d0229033e03a8e9705ca00446e0826b00763a7401380df02ba550c00a80f32baa1fda03ace9b004e037c0ae9543068601d474980cf0b423a9c2ec95e5086624ba067c01501e600446e082f11b863a4474781d500be231c0748e9480eb009c06f95f102b900eeb07802701be0574aa18343002a03cc06e80111b8200ec75081131d1e05f474b835706b60d547498e9b29ae09ac17281d50b42092a01dc02701be057400a80dd002200ec754817d06b60d54aee94d6807700ec03a8e96807700446e08ea30826009c06f815d002a03cc06e80d701aa05f41ad83552c42535c1ea86c3104200e401d807280eb004425c80150606045200ac0cf1d3a038c00a84b108550056071801507d63a2a00ac0cf1d3a005403a8e9305ca00446e0826b004e037c0ae8343020e1b0c8df82530b424a32083c0cf1d3a00446e0801500ea3a4c135815b00f2102c94940e381c6033c74e801500ea3a4c17280111b8209ac0ad805f0796041c8ed808b1d3e076c2d0892d03c3102c8ab41db819e3a740458212820f033c74e81db22d2041c75080cf1d3a005425995f683b700446e0801500ea3a4c205834a820f50740ed8e9f0116041c0678e9d03c216846fb410781c6005403a8e9305ca00446e0826b02b6017c08341e1819e584474e41db819e04c674e961122ad038e00a80751d260b940ad80111b8209ac07181db1d35038e01380df03c1033e01380df01c6033c09881e1aa8605720c1c4a30305038ea0e80751d26038c750812d002a0b940088dc104d6056c01380df026205741a1824a825b1694096413181c63a84098812d825a3aa2098c0111b82005403a8e931d16038c75082e504d6056c4c6849f098e102c208850b1d463a9408ec5772299041e37f91c681c70fa400a80751d260b940088dc104d6056c06f95e3020e103c2488ea901c63a5404882ff01e201a474583eb10660472071c0e31d35047602f811c81c701d47498201011212440088dc1081e0054172826b02b6017c071811d8f221b2a071c0111b82103c00a80751d260b94135815b2c1a077c1ae4075802a01d41808ea92bea038c2178ea681c73a9c071924f1d39038e03a82fd1d2a022474d83011d520b8400a815b0022370402f849f01c63a7cac583cd08f244fc2f083e72bbe016c3718e910e6e4d1a071c07505fa3a541808ea90bc63a6c00a815b0606038cb23872f076a3a3a071c0111b8209b497d407580d600540ad80111b82017c06f80e31d42473c74f808b023a3a7403a8497078e09b4753812d1d223a6475493851dc60d5c1a9835905d216842d78e9b1d16196c0ef91db0f0a592c1fb411d81c63a8403580df094a03c40188ea70b761094968407581c63a8403580150022370406f811d1d4a129c93380f11d2a04b475485e30262102c03a8e91270a3c944574131894e00446e084dd2c3e223a08ec0e31d4200540968ea92c4e0ba41e384970116056c0088dc100be009c06f91db0f0a0474415850507f50476174815b0022370402f93030d86168490c40e39d4e005407185b52bed038e1238e9d002a0c0c06f960304be04c49ea40159d2e3a9c00a80e31d260be412340e381c63a8474b801500da037c127811d092a123c7548e9f05f6024c07841cfab4608da08ece9703c2047474a82eb01c63a840e780111b82017ca0e808923b647bc38f8343004e037c1168e9a849f047474a820105d600446e080e31d42073c74b801500be03bc24684b1095612cc7528e9f1d52589c04486e30e6e0eb208ec0111b820474134843c823b038c75081cf1d2e005403681e101be093c926811d091a12c425584b31d223a9474f8ea903f6022c1799627238d093e0718ea1039e3a5c00a806d03c23a9c0088dc100be037c74a808905d622048f791ab068a093c078848d09621b8c215d6271d49093e74a80931156093c74f43459d2a02240e780111b82017c17d8ea91d365074aa7424f8b5a16cc3038ea90bc622ba08ec42b1d2d038e74b80df1d4e0054252811d1d26038c036924d1d2a0804212812d1d523ce40f0831b2726) (ReplayFast.packedGroup 6 0x387e24781050312498270cc0ff00be0ba424f91c289bb036407684dc9c2f16542cb89189c2b3ae433f4e1187260e226ffc06100c63e2267fccff0ab22a3a2f9c6550be6154a6fbc03f01fa01c26f6c08905c6476a6eec11309b9376604480851dc9371e115941f28c1090625c82409b87086c8fd4dc18456115a6c9c67926452a161ce8abd073a296c1ca8a77065228bc11594610ea61d343ee91e7289a39e45428abe9b2319ac7de4a85873a0e5453b8399150a1a742c1858715823f6c30e86011c3e29b2639c28b0b2e0862634c6950d2e2f8261dc3a1232637fa61bc65f22b9091e34e82469867079c0d04c2d91d6463452c46c187421b0452c4c2587420c3c9324c1b8cd2375a607ca8d1803155c6844bf78cba3c8a5f3c61d25d92f5e1b9817696ef12bc2314b3f811a0b52597c7130fe51f463e8871286274ed41be40a582060c4c05281f48fa3472c3e84b0b81ea4a8a578c1ad077129661d0837c93e30ca44f5c22b28952686a9d836892c70bc4176906092974f7c2a6492d897e34aa48cc13f27dd245e0ab8f9c922b52448c047f383a21fca3b6c5bd0ed90d1619983449227074c0a9445988b2565a42dc39510b524462aa8e54918f09b472348af81123db240bc033102d22ae24b8e848b8b1714b1b488f82264af2442c08d2491220607f8f7690ff03d4aca486f835227c241ac06b24cd20ce1b583c290630214ac2482d821a4a4215fc209057d20ae0338c689043197498e481f8ce63eca40bc01f22c11fd633087f4901f0e4ca404803866250323fbc65d0cc2309a103c549040d1dd602b87748fe703dcad247d183b23d9a3ccc2a51fa91e5e02a83cd09020f9a273c4a309cd1e562b187c90e1d1e0e32e88070faa1f7440986810c7a166a3b6c8d10c1a4fe223bc47718591dae39f82b48e8f13b448846dfa51a10fa36dc17f0aa515e627689008997096410c447789961b6c61d9279299a15e42b48c2508ee29642ab949915e22fdc18793ab1865132e36d8671187511de23b869d0e8d11de265869f08ee072420d86df26a61602265c4cb0af215a42b786db1876151c0d281230e891c0e73b863489970e5ca3f84778db630ec34f8af10ed62fdc1878579183615a461284e30aba1c0c3068c0f0996300425f86350ffa1e643de84770a7a0254853476b8db630ec3a5c67124f11d1e34f913916ee0e6c1cb8bf717ce1b6c61d851f0db630ec3a383a1222e2f5a3a3c5810972534a36fc6db0dbd1d1628f84fc8e5f445c0ae4727a7d24acc27e47218a42244237ec55703024f2236dc5791836199c2b48c250ada15bc48a89190e422ddc37e8bf70e4e15542ab8c0f14b230cca3f868110261f643978c410db51cbe1cd894a8e4f15e460d86670ad2526478c47218af215a46128c1b0cce526432e868110261f54381c5550aae303c89d8a588dfb306c333830d0d760c3460d86670dfa19dc35286ff8c221bd237ec30d0af215a46128c1b09c6199ca4c865d0aba244c48b8c370d021bd440988191022207417a86190faa1af43d6877d0aaa443c18c84b91c6204142c087ab0a22466c26246f5a6ca1a02377c1352a211b7e28f8c3a8b5f0e841be81a91f4d15e62908579097250e435386a91876198c30885ae8dbb197c80146db986e397c57844cb8d3a245448c85290b0215f425c84cb0ad215bca4c938115e230cc32f8f9f17ed1b56276805b25111b2e118944c8d5f02742ac911f056919362c78593053d18c604491f68bf348b42c045e58c3a462a2e6d20f2671171e1b789be8b7b18249fc45b9845616b22d7c5cd0c5916b633094f68acb08c49ed450d818619547ef450584562b3a263c1cd038a0e5caa944b78922205a246c1d303e1115e19494ac88a316d47a5443d8cee15b431286a2887319948f241a3833a068c0f3854c87ab0f548b4442b8cee1a9a20dc1c900a2071a1fdc7c70c86166a1f5c123033d02e602880b8875f181416e84af28010eb6115934886cf165c061435d86ba0d9c70c82691fed0d9e13682671c2d0d767f78e1504d63fb21add34f0b390d66305828d072a0b721aac66122790d2e84b905f04d23a221a2d17d27b204a49c7836885fb190c892420f8cce351c333820f1fba304a129c5590d35093e1ce81c6849b15643e3424ba1ae428c1bc8fe0848f4be4245423786d6558a116c82f24e5084e4378388841f199c59f420783ce538a0edc1e70349056e2c785d48263183426c40cf80d6033a096c329046247f413b82b3035e0cfa083c2ab242a0cea074c6130c59038e3a8945e81bf182c146860481a300e42cb82950187117496040758c121834468403b87360f02013c1052589005602a8ee88027042c15d93728023115c30492ec801f0dcc3448174800b0014b0d800501a2005406a80111b82037c74d82e72c763a5c7508367004d0016002801100ea005408a800f1d3e004c098400f80763a2c008849b0932003a03ac00500263a7400a80dd01b6037c08995d71d423aa42478e9f07a64a6c753401380763a2c0088491093e1274750800f9d52030c752400580763a2c00a80f301ba00446e0805f1d36077c0078e9702263a840098e930692370c75380051d21004e0078e9700263a6c013c0111b82469c7488041002a0ebc01d8e8b02263a840ef80f300be480caba8ea704223a542dc96150d8e5642007c0130022)) (q (ReplayFast.packedGroup 6 0x37c2b884070cb60cd419783872566181c06184d5115a187405f823f0baa03c41328d9b1b7a368c6d58d991b6636e40798dff03be123c0fe82ed054e18c2203c01b0fc623cc9978571276e385c0a388930332066c34c86530cf219dc35092b3080e0e242ff8293052a442c239914501e200e46df8da71b66366c6db80f3078a0bd40ef85a51d4123ce00d87e3276e051c44984611232523c14a838891e3191c31d8dd691db18744da48e58ad21a8a463c60b26411f8e34a8d090d2a1f8c3388d110cee34340b98d0a915b188c35248218c3a17623f1c6951042344445686950d26343c30e8d0d0c22445c34a836d1986313c5948643061e1f8c8db48ad8d2a20848c58d109043267c31d869506da330c37a830f16510db6449863b0d2a0e4c45688210ad20db468888c70d4a18444ca86f4918f22b4410856906da1a5444986530cf219dc7088c4f1a1a442c59485dd0492369a410c695104234221b6c6950d26343c44995630bca462c1b68d0d1e962ca462782490bb2369a410c8932ac60dc4323836b104214448cc81351d15208600d836b11260e4cad188ad0ae215cc34c83c11896231c410875718a22e7c5fe945f1655231e323864318062ccc5d1946b0ea61f7473c8d1c91631a4c68a48ad91261aa41c989990d261a5498c85f11a1e22867c3932e8aa3117430489970aa244dc27a819c91271a5c5ed88ad0d2e22844498c96915b1a5c64948a18d2a1a5c648869911423e8c2888c93114f15a42be48a18d2a1a5c64881351b3a324a449c6950d2e3244446c569287121f600d87a113060a2474f48778c3a4ee21a3c557279105e62ec944080db1a5489940258cfe4d8c900401b804a006c1b8896880cf16247e3402b8cd20c9c09a8dd6804b0094458802b0a4a54f2015c01b111a4f5c43b836b026a21f487c866910f90096012899b004a256c0128667068e006c03381792b1e0dac09a802b11e243e44944025804a0d1a035ce431c66099c72b4025804a01ac4a688e51fba24f2035c89306d6006a034c6951e310096295801b112601b4035806900ce22b479683bd114e1a9433b869f059e0b2c2c085d709723dcca8c802511423abc2818f04915b14ac00d806b00ce0f041cc901d0b0210bc40d48a78036224c1818f2d077a55ec30888a711da2474a7e8a02914f23b450948a180d6019c4e389b90cd229ac463936c912714ac446c06900ce05ea434c2691efd219630987fa89b70e5c740434989220fd2073c0bb0389035e1d08ef1221900a60e38f0f0389006e4b4834906de136c00d88b1114205cc453401b8052006c4b48349047a136c1b780e701ae01ac03383210bae206a430c66510c114be3ec874f277639e226dc34912d20dbc26d88b11142224c3338f7727a222b226dc4db061e01ac1a4867b00da01a493986570ba218444b4836f10ca247429788f290cb01ac1a4867b00da01a493986570ba218444b4836f1eee21945098fdd13f9219631787fd0fb23ffc50189b90a5f199c37a43498a5e00ac49488f1003600a411e802b111a136c07380d706420c3c1a4822b13250d2603580691ef24a7c1a4902690c3184c37a48458d2a2e02297c52f12d20dcc434834690770c9c60d452f928614bc033806912d214940ba813506e6468c41d80e701ae0c840358861130e24244d288a113ee0c9c2ac8da522b520ee297894312d201a4033852502ea04d41b991a3121e211443294df1075243e1a38581097225ec2cd94710c8626ac453890f0ab216e24bdc4db0fc21f643ab87fd11d618d418788768a5f25ec297806900ce05140ba498789b60c3c4504981873a02d430682de9287250c4bdc37312d1250e1a391a11286239443e9449127a25ce115896d8b0a53bc2ce417980ce01a40bc852b02f525a60bc806900ce14940bd495183ae07c20bcc06b00d20d844a8802b125201a40338179026a26fc4cd866921f223c24a8c521068d249625c8a6a91db19a437a48878b0a52d226dc88709b6261c4b6866712f6514c9b646b58aae3b2226dc96d12d23d9c26d897b2342260407380d7064219ac4a8856912e61a5427188ed0b0a197c73c87d70d6a484c194892492a301ac033801b005208f4a2990491c6e09ac8194925924a37a44a84f7780da01ac7b6c58f0c3a406a7b3c55d12d20d1c28e857c9eb709b47224f4f8fae1f848f387430eae04b279fc4ed22253cee971928b26853c7632d83871e393ce62b888a8960319943348b009e4b17fc30282ff1e393c8e196832917a53c2681f8689208d3b96a7487e38fc618ba25ec615097a18b2771d52f09f21dd2761d2d3262651ea025c04b01013ac69ac93c0888f3ac42234ebd8bc642ba758cec3036606a47584eb98e860ab274ac1d32b79054e2818e9502a53aa60e981df202d3a9e042808b1d7915162a284ad2a991b6624f83f88147123c23784c50db2028a752c089010a022c7734ea3a176140c85c4ea180ca127c8ec4e9f89ea13cc01c4e9da1ce18ac8584e9b8cce3c6274cc1d3029d3a5e56d830d16493a5624f965a809b013411e4ddda59603bc6ee4e938d3a4cf494286a49d231f649694e8f8cca4452746c0df095e263a745cbfd1a2e51f46eb4e8984020bac13f4e8590de55646fb4e558c16165c14586009c8f0e5414692268427084c1c84937895e24da099c19b09ea04ca2f5c0910bd5) (q (ReplayFast.packedGroup 6 0x2ffc5968661061e53c2189c21112d20c4c42988b112123e2c68b93291bfd24262ab81991a2233ec5fd932911e522c687588530422385c05f87c722fe22c405f8909017e3c645fe86670b722c9a458c0bf11624ff43088e77275922c64588c571a0e300c8e6866f1c662e8c270932120a6182c69048b1817e313478c4853862620f42ab8d130332342a41ecd1d017e22c478c431392d22a341088e17114e25a405f8a95151e292c5448a8b284e199c5198fa71e31084670b89690422331c53c883d2882171c62185d90626331241ec211198a0844665896914f2385c05f88a719823eac661481f89c620f2189c65f1912229ca1c8cc119861574271866f2306161c8c5861d199108464b48e1710a651042e385d90626171c3388a6f1926344c58384ed276e466409f81472a62284cac0883912320f9c1088441286a117440f86111d863452583cc01179d0c4e4b488a714de0c4c5838bcf0aae313c5fd8c2516512f3e32f80bf0eba479c57a83a114b246440c08b2895eb02fc5e785b915e92c1e05f8bdb160e32442dc4313914e32546818c531a1650e427183a10aae06042ae831294df29bc5478a4b14ba30945104a91937213f2429ce1710a6345c70b896910a62a345488c930aae34046848667233204d478d8bfc952302fc78c86671a01214e45389691f66214c54885571a222fec7ee8b289523197c05f87c70eba20548f38a91192e341c688818109c61bf452c855d256e315a548c65f017e475478c863f0cce083c6478d050dfa2a1e2ae842a90a7197c45380bf14de2a544298a891516199c2718f190d0215544098a870e9e292c194942722ea202451981350b0e161427e8a9315220f9430e8e5513713ece4538969017e2a3c68e8d031a163eae33393be99f7155c2ac8cfa9f4f4ca42aa8a869f4740543fd4e178a4e148470b8d129f432a545258fdd14413e2630e8f889f3b0f9401c4c4f94ba155c6274c9194de155c6484f8b951a156467e4f898dae45a48124f778a4e177a7b9c5eb0d493ce60c58c1a9d2719e4749496992d23ce47a3c1451e8d3d9e2b786290d513d560d28f4b8ade1a9a7a3c39b0d3e0e6c24481cc9e7325a40a28f389c6f38dc5714f398736073434f8f2d80aa4d0401d4ef189fa13bc1f38ea180aa07324c3c1a51e4125a67508969130e1db42938ee92a0e196487894e49dd34dc496a4ea192d20e5c2fc83971d413b8e3309130930f261c4b483970bf2344c75ccdff1a2d17e60a285210bf207324c3c969072e3a8468b83971d42261c6894eaf83264b5479c88c71de93a860a28e9f8d3e14842be85812b9215b40984e8b91d63a0609a94309c6702fc27e8783026a23ac62b4e0d89da4f9a4b4ce0d0b8e541c6d384ef1c6625a46448cc717d62b2422b496997fa25a47408c9292d332544b48c529c670e7489d94390a8e38ca740c4571b8238de1188aca9c1b369c70b8e0c9c67106c1f34e17930e345a48ec45d123938366d38d129bff2ff4a138b9e9bd33ac48274dbfa846545423b4dbd8c3a44aa6d8cdb1180522b61ce88ac9b7349bc16b4db386720f526d8c231174536ae2bf925701e1369e99f8721028a14842c0857d00aa12142a38028868b228433c917d256e0d142b7819e921324246014da58ca638426cdcf07033e0cdca3c49f78afa16042b789f6914315a445040bd821602f200dc01b1dc517ae00d85ea9b33006c74f477580361dd248cc01b1231245e00d89169073006c41c401580360052063c01b018d347e00d938a994b006c65245678036159a686c01b2a65312e00d94a09837006c6254ba180363ba20a0c01b0281132600d84c8973b006ca9f4b8180365482599c01b291d2cae00d94929427006ca23485580362152501c01b249927f600d917a93ef006c92d40f1803603c24e3c01b223100e600d80389373006c88849ab8fda1f921b6c56906d917c699e85f12315263e0ef898e8483090488749a58ad2265a4cdd329132b16f4a3f49938b0a19ac8fa42db876e09d418182da930f2ff47ee8b2a8ab70cb452c83a11e5246541dc811f035a061c37d855a930708ac2c2832724263fea4b4cba1074225a24bdc52d0b0125a681d8b2c92b73834352494d8b1e55824a1c55d00d924f607580d9063a20ca494cbfd165653f468a491d8c122f9a449c89326d5243e690861d1a3d24262dc8b3291e7509c5ce48b18cce340a456c60d016a0b72449ceb90fc122463088faa904319dc7a347e3821a13623d0c28d2712037a350d55524351a0e04e8d988c6f1ff43fd440780363a7ca1d8038870b17c4354436d91224fe42fa87a081a3006c1f38fdf0336034205fc385017e1f8c27695692332149c28888930d32345c689836d00b601545fe8359200e2e7a1b6c385017e1f8c2769569276e224c1b68c510cf20cbc7aa81df0cb50db605f87e309da55a468991990a4e345c28886990c6e0db43414385817e1f8c276956911610db640988150fb20fea05fc7e30d2602fc4468d1504cb19c4293868b1042462a0efc01b24f902fe3f180bf033315a4ab240bf8fc613b4458819911e602fc2a9419980361f8c9db88b11c2e13b4449869d0332154c1c286048333006c44987e3276e0db44588e17028e13b42308919291e4fdc32d86790bba0dcc6d840bf80361f8c9db88b11c2e051c4498199032613b434988f3265e) (ReplayFast.packedGroup 6 0x425c32e8ab308da3fdc69a4c51995e31445df4cd38cee3fcc32d4cc78ab23c9a540c44b08e929fe53f8d45150219a466981351b3a4f4466c8cc71b62144ca544cd38cd21a04409874f19a52a063348a8099a74f448534a818d02204c1f093d117ea2a047fb8cd294ff29fc8848e1719d529fe6a283e10cd21a4c53f8f189e1f0cd45c54e33872e369a6a2cd45028a19f45eb8e9f1c663c3c80cc51302593c3e33481450cfa2f5c74f867f10261f643a790189d3f0e7474f4bd78a562f5c9a181c7038a3c342be858103d23c3c00f815c9a8b19a46a293d2a17313b4aa488a89a8b1f649698cea953f2a7c2ab8d449c672fbc5c88e3319b1429e4758bf4a12f19a49e8503b937219645c5c2892b85035e8dc80d7203e517c5c540d795b2035c5895039845646e2819cbd318ee2bf42c3822b2a4540960da9454a03f19a48dc86bb04ce529280ec30b1721406680c8b21172e517c5fa5019a6d62b2656495b3044e2d9a80bd2e11e4d40569748f2688db2954ace8c0a81d33b1423680e89a0f341c6105011815203c26c7cbaf1b1e327a803cc65284e2dea7fdc1b50631039e29080e6832b00b40ca4c5bab5a316a7fbc6612b39172e33085ca90fb24d443e45f18d3a17c23ccc0f50f310bf631d82fc87b312b41ec4eb9820a3ae225bc0fd096d3fce3299322979f4edc5e747a1872a1e827f6c69308ed3a9e0438ea69fc319849b346fd8d2e1bf27eac69327210ebe1d7860087f7197c1fd4fc780be470a2b0c0eb2ad907760ee85609f671a4c98a4fab8206585a013c1d7004d0f661ec90389f4f0bc4b18425184d209420fbc10303ed3e86aa995c69f171554a704f218c16557278dc5132b352636179898c9de319849094eb98922532a4d9c6971365159e93a85669897524462540678cd6019a5c5c3a1171538ce19394f89c2f4f3c3424dff8aae301a596d1e925a64f1242ec85d08ca03b49988b2c964f19dc41c8b269bfb299c2ab8c6e9b632a042ab8ce29b37206435e899f0ff534c65398557194d34be7938c769a4334745578555153534762ab85591a61346e55a85591a6d346645395c09a2719743e38f190fb618f433386690b36319203ec52b00f9342eaab81231e41093e6148d3528b23582073c1450b02208cac7407d97ae05f49a1807d00fe093c073432385920c8a57cc66915f132266448c578ab2315a684cc4101e1341e33b93229a0b34145118555144d34162ac8b358aae2cd267fccff1565340e51585591671340662e855914cd271e215856f1882271a67fc5571ac133f6333866918c933ee79f9172999705f4090817a999326e4537c52514de13f263fc6690cca31fa662d1fb237230fa0cac395006a007c6258b2b050a06540784cc38d2e1a4c5894c678cca319a099c3370265316e1cb8b3329152996532855918b533069788b3680af015c01c4cb98726312a652ccd30ab22a0264bcb3b0ab228b2633c6670cd2319a0c7c39d031d239632788e4992b21748cc4c9384ee06047ec4c91872619dc40788a10d4e1a940f38d9a991f06048fe4c598ab2155c62c4c899556155454c4c578aae34b2628c2772309252e0b783be8a1f138c28748e58caa15a44a588e4989f199c3328c18989b19e41b14c4398360e641e0436386d60d8a612c05300ae0732601c67906261a941808368980336642a642f985f24b5a5ffc5570ab234ba5f5c2f91e792f6e33c8f4a979f1494537919897470f740a0423b806e008c11d4a138d2e284a598c39b28e92cb645484ad10b92ca6ac488a890bb13b442e4b279372196a58bd39f15d108b68be93d9201608b2583c25913712bd6276865a951f2a3c01c4ae38796519a565ca9509fa0f7c48c4a9587ca26e22c8c5930caa164448c84fc951f016427e44a5894a0f52546cc4114b92a2e95b84b527f92a261b586b094f3271c2c04a6f87ba246252ec52b1497160413289c6946712d4652481789da200c1f183e107ba00e4686858f102d2886313862501e1284e3498cb892d3055c01c4929872a4c6a487c39d016a07220d6c1ad1289242699d8ef091e73b2440948b18c3e501425592ec911b402c1b448538cbe4e9a36dc5750d4d17e622086da84cb15bc2be4211872e17e2096c211287a04b4132821112d2214c4798559111a22c467e488d825a25a4108826510a623cc2ab888d03323442446c5572aca15a45fd888d19f523ce54a8a4b0cd2509c519916d0c164f445494853825a0994108896910a63e2c458c7311d71214e42992b70ad23e842ab8cfb1a222fec446c73111e5214e6288199189d1e0e9fe836b018e0f0a096c21104ca02fc32f88070fba1a6c3ab87430eba479c4b48783152a04b462b8c03064e56ec19d412d98064ff41b59563107a325c1cc8ba31b6204b499c890e8f07099405f8782907b0dac1df43139c4a1a92132c969151e347441e855719fe344c68584ed0ad2269499788a71a361104288842b1bfa3462108c9690422099466380bf17d616e458b426594f2155c66281991985084670b8969062651042ec821110a6171c338888d264631441328928911b22342ab8c4f16522feca7e85e51a1d22365258a5d144253f42f28a9290a72a3c2ab8d13111a342a108ce17062651042ec85c7042202fc429865f15ea1a6c40387570d7a22c457191cd159623b48ae8b3091630c3ca2b4853817e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b4635866b190919b6336866f1ab92e1e34a8697170d38d64dc95689c330c2c37a4dff81d603b47b34d8f8992122a6c2c6131fa9354ea8987c694c7298c0964d45897e34d269bcabf0ab23502667c3f3199d34c634a869719191f7e25f87de9a571a5c3498cbe9a4744ac3524d1d8342079c353418d8ae60632201c0410805345e33386651aad31ee31e8c7a8bff160c2ff4d0794b2341c8864d13865a0e8479449a58ad24c944d245c98cee17221c2c3850711341e13a817f0a1917262c793571e021722679d5391fc933be49a8d990a9d11860c984f308c2154a667c5850b4e4cdc2ce4cb3861a1aba2ffc60925822eec2ff4caba20a345a63dc65f21f9316631086a898a71a5434b8cac92431a5434b8ca688b7116c96043ff87fe163c6f545e38bc62482531c5d514c531462c0857d0226129c26c4bd7897e2cda4c6c26913192f0e5e18e3e8b6f3a0c2db9094978741d4207907897770bfc14b41df8c02180c04981de97332e64a278e3504d6411a5ccd06d1eb640c255ace3520b2103c82a42a7a0523b7c15390608bc72ad413585e2956b426475e90b6955f2abc721840d1c812abe208841321112aa6722908b081e423a2dbc26b21a50f562db83d4856f0adca584a9b807e00f40024a9781fa07d253dd10321a618ac8804a639cce438c20790dc938f271c2c04a6185f618a252fca5f0aaa15645544a5f952e155c695446d88da15646ff4a35946a15642aa8a38946b28d42ab8ba6949b2934667855714f5290664d855914e524fe0a28e9e90c74edc431855713a524ee3338d23041d16be2769486882b28a42ab8b4886f709e41bd40d784da3f1a012c02501ae0f5c01280d718f5084662c8a5f0aaa298a06bc0d70422009420a8dfd033216ba20ac0250b5e084406b8a6118ca199c340881d0efa206435e893f1276312433e81a707c210546298b7f063212f43fd910f061a185c0828a410d75298662e8d010aaa427c63740d7804a035c10885af004a19f420a93d10cc6199c53093230aae083a06bd3cf01ad29060ea91ba8b5f16bc012903307c2441a4f1c21b284516be012821114ca0514631866728ca4664288937f18ed08463498d1281af1a04333900717a1009633485af004a084423b83271bae04d44f180d714822aec6ce94ed153635a2520c3270cd2375c09a9427148236745dd94fb1537155c68940d7a8fe035a4f1c211004a11dc6ba8837a84e2f0a06bc6690d02204c3a7876110221d6440e877d01ad16be1088cf3042200945cc942708ed0096108802513c616bc54d41b194b206c476445af8cd21a0440987610fb211dc1938dd7026a20541f08ab50b5e3674ab483e5106e2abc2ab81b114b232aa41bc659072a527c81d45af88ee0c9c334868110261d846eb8837025a43842d78cb2906f20dc1ef8e1929e52c8e33483fb8d02204c3ec881507f52ad6334868110261d3c55d903914592a6e23b8cf30cd21a04409874f20722c8a4f1c9e30cd21a04409874f042211dc4758135004a3674334868110261f6440a865d15363474557cab51a252a6e54d8845155d2ad61fd94ec93c700941088d37106e156455a48378cd21a0440987d91e4e190c2cd8d74804b0844334868110261d3c0128e8b08ed00965eb82111a6e19a4628868110261d3c108847711d64ef40238327028a20443ac88190f1a33bc8f491990af2354c6ba89ed0a2204b40a69039004a12fc41b89e31bc533be334868110261f6440a8f2707f6284c75794ec98a308446778bd78cfa105253fc091011a0b7253ecf0b1c7d29362ac855514f921961d0875e8bc7398473485e31c9511b6526855514a10d467b786a6849f138c77842118cd229fc34088130cba093c1a88211212e21942368c170a262cb61f0812c90cb19a434088130e9e1a4c47581351b3a3c6464483e1025a144c38dcaa10aae351a108c6690d02204c3b0867d028a2f5c20a812d0a264f441088d8e86a30d446a283e11fed0d4628886690d02204c3ec8693028a46649e88db107c22cb478c424f8cd229fc34088190d7a204c3a78693049e36141a88f270e36314409a88eb16e6295443285571a0e30c2628c5210cd21a046ce84fd0ca2366c51e8557176d1c6e1a8824f0ab708446d343519b0a093c290866914fe1a0440a86930cfa197420a835114aa1f1c2ab88a718410d4633494a90cd21a04409874f11d604d46ce82a110221d6464493291a620d441d0901e882b05145eb8e9e849f29fc349824f1e4e10542ad8c290cd21a0440e877d10261d3c4758ab31ff62efa2adc41514fe093c4688c50882b1c6c127cd85185229fc6c286690d0220443ac88130e9e1a4c4758415203e0e841278681103a1df489490251565093e3498e8b049e3abc657441594fe36143498415202a19a4340881307be11ac40e877d0ec244a455985571ac2156c6578e1987ca159a4f1ce19083105361d4814d069d10569de86690d02204c3a788eb008e0c9c40c86bd0f1a1d843498e8b049e15e40968d3513c6480425f8de3082a10647578e19195e465452c4d858cd24dfa38dc6691d625472356c3a114b206a44a243518a4219a434088110eb2204c3b0874f0d260c9c9de88eb1b0a0d4409a80470b1616346ce82351a621c6c52c879b02361ab26c2c8eb1cc636127fbc6691c2f4f446d8d0191a9d351633486811026) (ReplayFast.packedGroup 6 0x2ca2472c8e51fe62bd250cc8211b36313c34041b183623f742cac3fb25c211b466981730b2906c650c8af70cd2004c58c8a23004a197434088130ec22b94a1390f9159a3abc0d88b08943328641fd8cc10ab2155450e8a270cd243e450dc4ed2ad528661fd855914350fee32e83fb0c7a18ec9d349f7a84e28d40348ba6932708c46ca48f18b06182c4bb4595981a156452b459391e22fda265c59309950f6632a83d888b7165422d43478d2a0d1a4c1c65f2359256606a8c4292130e74484494b8cbe264a40bd3b7102d23ce7b289f68dff19844c144078d2e1b72167c935080d0616167913680270614009803b22720b3c5984607873616044a595568027061411681850026188c01d831d02162cc2009c185045a0614009839b00761a94354922f248a15d46d289871bd61a7a009c185002608b6307913680270614116803b0d4a193c35481450736555c0e38013040e181a116c5690d5106160c2822d05fb0e6441e4185845a0e640c282fd19821bfc47989592af6330a479ccc107320d144798b030d26256657c8f1891e7330459146ff99822bfc79386970d262c447578b5a85fb08b40c282fd1fba06145e9818511e61bfc7bd901691e7533c11646ff845a061417e8fdd045a0e641a2818505fa11dc84b8bd285fb4ba417e94cf142633f478c42fd87320d149748d750d2634ba0c2c22d030a0bf437f94cf19862be478c93d1192d1bfea1595a311e60c0c57c86fe85fb340c57f82fd0cd225645884185830a3f741168bd1030a533c501d3d108ed0616116818505fa33f434088130e9e43cc09a94cf1426401c78c48f387321aa42b6856f11bb306c1e042fda8560c0c17e861119fa1bd21a2c28d10b6266217ed5a312523b2c3548dff0ada306a0c2c65d17aa302c96f866911ba204c3de8ec917ca50ac4508303182e308437a84e30c220614494844b08ed08b6520822d11e63f74a138ad2845b0bf45208d93045a0d145019427146a2b3c5c38e9a9407290417e8d93045a3f741a2c46d18d231ec1a28ae70cce29921a2c2271d362db2116cd9327fa0d1430e822c85fb290417e88f31fba3304a138b23158923ce57592e116e2089c63d42fd9482280c47982fd1602334ca138a35158e40dc56242fd94060bf456f8add15ca286c34b8cc691e7280c52088f316c6509c5638ad7159a286434b85591fc12d8e4798b019fba2902479ca0305fa2c0456f8ae514361a5c81542fd940629045e888f3044e0bf429088a708da3c62479c65d16c62d945b58a3111ba15644794a6588da01a45744a41948229949fe8e8d16a618449748f291fca18ec5c48eb113653f9633e92e90c223ca47f285d70c3a284c78c4fe5a5d225647f24f2996e62f941858f289d1b4adc9fe867907264f6484d917c94cb290432e8a650c7619a462e8aff14ce2dfc379830b0d5d29965a98c2914ca2efa520c65d1fee3a3452093fd256e364c308855d045a40545888a2b16862d2c80cc4e30df9405664494ed0cba2e2480f8f18845b0cbc116834494833a347fb9019142640548188a411e4e2bfa520ca13204a2902818ccd31911409679386f3136529065208c3f9e4e30fa80acc7f202a340c78c4fe594823f94588501987262284407942b245e067c019801f006a520c6254f8b89c63e2a7fbca031fee2c4468186971e32199c5a14ff794063a3433e865d20324ff495b8d93104218442ae89211912175c5c48ff7203f26cc31f820f0dfa1ae25c4cb8906160ffa80cce8d1406208480ac67d0bae31fc34088130e9e43cc09a8ff7200f36746444ff792b23f965c482231b463c62746cb7315da4b7c1858e8d17ca1a5c78c83ff0cd218449fe8bd49d1b228460b8c210cce01a206fc0df1d1a118a79cc28d0f42392449484af1e7131ee17e8c7b1e31190632087fd0e9e51aa7b7d2d316753d9e9e1945c98a30c2c15a4a038a421ac4ab287af094e0e4cad183c118a2044c9178a031c920e2479f833514dd1ac60a286b12b1e3adc0b5955686730ce48ce4a4d949a366c51a4c01872e4cf25d0cba118013d6e8b885ea814703ec0514ea182863a8222fc45f265d25de900946d0c2225da601c679065e4ff4601831302ae0bfc1094d15a1c234520cdc19b0b5d172e27185ca82c7058c0b7955a9e531a5c1ff4295852a084a685c6eb1c8238ba64ac51d14f1217664a9199079a21720a4c1490399132e19884ca930f342c4c3418f828200e427d818e9b4b44dc7948f6500762974ab382f71b493ca61cd803b18a2252caab80130216384418e86532acd1dae3b5875294cb1a04409874f28be51ac53286471e313b6e6098181149d3af62b780f0814b0b9c1da80a49d5f3c8402a83589d2f30542898bfc88eb156423a488d911a504264cd57d19310ebe14583ae97372e6c74b4e9f9ab635ac6bf89111a7d3a2e0468b991db621ca734ce690cb53a0e048808d01aa0384ad04e69843226e2731c5770d4d39063758e4104ce394a5cdc30f1735188669f8d6b089635fa1c0c6230c4203c2191c32d0701014e02983229bd715b4327803b00264d040118dea92b7085c4ad46bf8cd20cb435f49ab889626aa5cdc30b1735334e27688e519a52a767318ab10aaa2a72731c5590aae34ca730c82100492be63338af887ff19749d443fd87fa0ffa4d5cec5135653a2725c18115453916271950e8cdb)) (q (ReplayFast.packedGroup 6 0xdc7f345ff870224a222dd1750dde234a14ac23900250906304838128c506b60d885ff004a23940d6824108b619a4340883b284e4ef409a821b0166186c1fd85570d06233c290956904ca196427882951529186e40987d90c12269422e8be728e22f02068c3df09da0f94068445b864e19a432f8681284e4ef4409821b0fb202cc22d8a390d2a28dc27188090b0a208451f445b8c1211745f39471147d090612081ad11ca19a42ff802503621a0441d8813102204d43b0845b0c361ab41fd86990aae29c473095691952138435b461b8cd217fc6988f190aae398441b445b8cd21a044098761107618244d2845d17ce116c35681731961116e0b98cec848306b42ff9427004a178447282411cc2116c334868110221d64409876107420d3488686bf128a1aec74481030e6a1c5424642418bfe3984120445b82e629d2120c173150506b647286690bfe1a0440c86bd0362009430481ad08b6210c1208557279a2fc49908b6f221e12e43d742418cd21a0440e877d10221eb440c86bd10261784235865f18f61f5410d86950c8a02cc5f888fb11f22dbc9d987fb221e0c641d383a9092a041471887ab0fa61dcc26285630c360904609484390261f6430489a508ba2f9ca388c2a88b706b447286690bfe1a0440e877d10321af40d880250c1229244238843264228c49d987fb221e0c641d383a9092a04148dd432d82e630aa0d6c5ff11ca00940d8832d0cd21a04409876108b631a478c855717c22fc41d081ad14b1116e334868110261d844d28be31a0e2fca196c8e50cd217fc01281b11492291c34088130ec2341c730832c81670e5414683590166116c62548e58bfe23944a683fb0aae39840b98c70929b17fc0d880250c12269422e8be702e631e2472c5ff1cc205cc534483782e6339235bc5851de1172630e85c88bf317e498345ff83621cc42ff90970d6e17fc0d8942707c204b478d8b7a8d6f2f449e885ff83621cc435b88e5106e509c0d886092632253422e85ff17ce1f74633902c929b1a0c1fd48e58d6e06c423b8609263206c45e8868110261f642ff93cd11c917fe276845d2b0200cc2ff859a8d6f26d435b94271fba2b6235bc1b10c124c644d2925f1e2e509c5c389e30a22253463394231e3205cc35b49e38362182498c89a5284e2e1ca8f81b1134a497c78b86092632508c0b986b70a42253235bc6b70aae2ee24dac4770362182498c925f134a3c5c4f18511129a2f4434089b51025253643b861d0cee31045f3856f129a29e48ab49e38362182498c86851026269441089b598d22f4478c832d0aae05cc611432d98d2197c5238a4514a2295c527832d1c89239632f87d518aa31a41188b868eb718444da4683976a155c51d45958c124c621a7c035033d06c62ca815b93c600ae0d880231a6a06c40ad8c890eb600aa120c513233500ae0d8815b191213b40118c0b18ba00acab4415b8362008c6058593026a34946ce866700d234b2011c1b100464ba412086671e321a4c6ba81b100464ba412086671e321a546b081b100464ba41a78c290b2604d412086671e321a5c55991990cf219f46578525065e286457a8bbf1416056c341434f8362008c1a788e50d2a3582472c1b119fa4ba478c434f8362008c00992e9004a0d3c67e88e50c8e1a5c34088130e9e0cec6578eaf1d61239632e87c7261245fc6688c76869f06c40118c28848306c46a780238362008c1a782410046286c74d88e4943706c43ad94ec91cb06c432e8d590d261d7478c87eb0c7a289a120c023036209041a7c75b191109060d88a35004609041a786670d023c6434a86790eb6248450c8d9b176d1d6e33c88e4869f197460b86790b2604d42908d9d09fa1a9c6a3858109c2157434a8347097206bc86f42419542199c78c86951b262aaa011ca35069e090400981b1004a33f42ac8a1b1e4e1a0450e8695026a1d6c49080232ad22edc3288d9a8eb71d6c1204a1b83623c6450e8695026a36746374241869e156400981b1146a009467e8bd503623c9c34086950d2e20646108be50d7a3fcc2d1824116e50d3e0d88a3514aa0d3c644875b943628721a7c1b114ce33f40098025069e29cc0d88f270d021a5440c8aab0d7a3fcc2d1824114790d3e193865d0d2e26cc1d083550faa52cc02391f102061d6c763834e946b28d400981b119b2199c652867911ca01a46714a35802606c46528cd917ea312419386671e32375c34a81351b3a338a511c249186128760d8883b1a02164a50cc32f0b45008e2d18f210cae008c06f45a98c3216a24fbcbdb07024ff2401c4ed10062f3a0d8ca1d036230247ee8cc107f506c650e81b113ee288c1978a19284e19e45ed88e527fa0fec51a8a41872a2234a0885611c4a444c2e14a1988ee1a4c52649f7943a06c40098a231d5e29044fb8b6b0cf22862511ca1d03622b1c7ee8a230cf2239459a83fa958f2f7434b8a4d8cf22394602846d1d3527dea13867911ca2e9433389f694832fb4a138b8e943b28740d883fb0ab215545268a4125c23f745144a418aaa2902526c1b10cf2004c7578a4d25c2509c51d4a4d91ca083c526868094cb1a543498d4a9483364c10793d11a41289e31f86790cba364c107844b23ba44d250ec1b1143a3f741fd85590aaa330433c88e5144d163e2c78d0c943b06c41fd92e108da2f6c45385690a3a) (q (ReplayFast.packedGroup 6 0x30c67b8661030a32f41cb82db067e35bc0c9834726d22f2c20d856910f90d1e0c28cbd0d260db46c0433f8d2a030c67b82db06aa0c3c5af42db85b606be0c28cbd067e06bc6a0433f830a265465e42db830a32f41cb833f0bf106be2aa8e0d1add06160618cf7187223940c28c8507420b6c1ce8d79035e350416e833f8aaa427c6b742dd8cc21a5c3ae869b23ce1e8216dcd79157e030c67b8185190a0b6c1a38a5902fe06046b7856911510b6e55f8557067d06160c28abf05ba155c16d8d7885bb30e434b8362830b239489d8d41030a35e42aa82db9b2635ba0c2c8e5073a30e433086970d361d5c3b4845b0d2e06146c08d41187219843ae87bb0cf235e4450850d0d4d06bea18813522ea1d343a791e70eee0b6c952418585ba264c61c83290d2e2afc0c289a1068e4c440bf81811ade26748ad879d035e13b42a98fdf088211d46a043479872198434b929485bb0b744c98abf030b35e433c8c391b261a9c6ae8d6f0aba138c2ab8181030a14f216ec27511ca182c61c8a1106f226841a3839d1366086c6bc82dd015227da1a3c6791af22afc61c866111421a9c6b78d5d0aba138c1a349a193262afc2ab8d79114235ba4c9d50111cb30e40618cf7179635f4a4b91fb0ea61af4186950b1f463212450c0c319ee0e846c98c8490b713b452247a18eae116a3b5c7a110b63e1a2fcd11d1a8106168c388d2818735f43a88d6f030a0e6488e8d411872197c0618c850bf221123b1c4e30fe91d460cc8d788bf345fc81c8b5e830b35e40c28d811afa2f2c0618c85187235743a88d6f0bf2228465e47518cde138c7d94185830a0cfe0cc8d6e830b061455f8c39067e32f433095651aba157480c433f87260cfc92f8d40867f0cfc1c7c1352b250cfe0c28bcb157e30e40618c85064e35f4a4b809d0ab211ac1c9833f0ea61d5439f870b056606f413a817f071e0cd4505944513262392358d45f04461d4c39f8c50830b30e45e586b10ea21d348f392bf17963604a3f818519791d466be80c3239a3212358c6b11af117e65e5827709da161ca4b93830ec61fbc2fc832281872a245cb8cbd187219840618d370d2e1d4417e8bcb172e32f461c83290ed514362ae8d6f122235721b1cd7d0b722d7a061c0c30732497c5d240c3972e32f461c8d7d174a2afca4b80c304ea3c047ec817f030235bc7ef86510cb20d8a061cba50c122e5c5d48d6f06ce1434061845d25c6195c32786039342180a5d4cb97197a2afc2ab89b2974f088ca534ba5972e32f46c082fd179630e41568b5e972f19e49ec938f25151daea358b5e830b47f40bf803b0736071c09a81c9012a0c0c0c28bcb1afa08c43b58340830b00ec1cd81850391139e23c913f09ce13547f5958327e24caa5c7c0fd23752e2684790cb04d639ea375c6eb17311f2e2a487ca955f2fcc1868b70910f199444391d495532abc554484990922e243a493f316f12e265ae874917912e1e32e869b24823c625bdcad914c12dae185824921de517a06fc61b01bd18de2b286368c83386432094c6855b0c2c1564a9b8456529c39e917f0fb651ac3258e78855b088c15692152a89103e2078a9a94e729cc5b54ab5956a4024209840d1c5d2dae590830b172d2da671490430822411a5b2c43d17b634225b1cdc91b9e099c6e54a9b953601ca1c8cb3307212cfe07e8078966b0b941338de095932b24ad98bf504462e5a594c45123152c8e34180249437286c71b4b19811a024c2454b1787ca163a584cd6f18ea09245a84143872a050c1a24b038b0e446c73887be9603086c4d94af99b6645a2541c1451c660732434cfeb26991bae43486eb1506099c72085031be52a0e71785031be11bae375826d04d63dd2434ca830a063de44348df495ef0b2c18d4ae595be2b3c1868b1a95bf0c3c80e4ad981de48f2563c1110b012a562068e569507390482146a3a5564a1c3514a79897e2ea22ccc3330b3129d683a849d20f929ce187830d15a929c62ae86a694d3148c8cb4a4d97b6364c6014a499e7e0facab44a478ab20f8469f4a4588ba560251fc667182d28f69cb94c6947319845764a378bae412a3c1cbdb0f06498a51ac5592a4d289e18d8a2694671384ab54a278bbe412a50ec3e12831286e115822716d1278e2ae86fc936b02b408a49a587320efa4b4c477045625a24c0cb17273e089c5b7496988ee08c456c494d951615d495b49458462333a0a0c3df07ca050247cc4bf1f5d23ce1978a19072a360c18948e58cbe23948018bca91cb197ca1f9003187122c6719939c90870cc433c91a5189920de30682cb0055202614581908fa719ec5ce954b06ca09644b4457991623e22257c6791cc50ebe3058145073a15e448083e30caa26e425783ae829302bc0a44773811e02440468f6b05b91156aaf845501e11bbe0488b3e814f1a0c01281ad014e0e7492f40a7814e156c0d646bf87c224fa167c0b5073a1824456898128620724143828b2596048c19093f10915029e0d6846b0d06069c33e8373059e0a841ce80b5028a0f840e593430bbe3e6c77c8f4d26de046491180a6859f08e4341867d06e60f842ef8de88323064416746838d063d1c0d646b7a1e21a9c51986a4896712c425986a882873ce472340b1828602c2341c1ad00260a541698b308c8b00ec18a88f2895f182c0e682c10c0a1804257954c8c37) (ReplayFast.packedGroup 6 0x3b7c7fc8de51e6e03cc06c80a10502069c0d58531019b0fac7e24027804e10d41b140278016033401390751ff20e4676f8e3f047641e4248845b01e603e438987a7098a1fcc235846f05cf3f14151cef720ed0a0607980d91bca028445584ce819b116c07981091c7e0334039803f0791033636180271ff2042c832823b20f241d4248806508b641fc2198057a0e60ed47d583c312d5009e00580dd20fe10a41ea92aa801741f40059075019a3b7c7fc808500ca08ec83c849308b603cc0eb8057004e476c3d180f9098a38fc235846f20ee013c83f84370545015e1408e3f021e015a140c1d7047641e4249845b01e6037407c87a70f9a1314235846f20ee38ec9ff40f988b61b1c43f40cd801641d483e80cd20fa41dc1e38ff903ae042c8328065047641e4249845b01e603e48308ded0f0a0fd483f84ff20f60626219812c81f3015483b8ff902164194084823b20f203e409382c1243d049e71f8e2b080640a207cc1d700ca03cc36186c905020622066cff903ae042c8328065047641e4249845b01e6033436186cd0d8e1e043d58ded01f213143159061078a11ac49b9080819b3fe40eb810b20ca019411d90790926116c07980cd098a18ac235907f21020b9c8308ded024e1e1407c42e7926e37142d8919c824f3fe40848e3f08b6002495a40f988b608ec83c810b20ca18ac840849301e6131423593df1ff2075c0848e3f01ba03641fa880d0a1616847c08dc520c222bc3e785630a625534231865b006a19e40ae40cd9ff2042471f823b20f2116c07985890216015e1739064801741f400584e720ee015c76f810b0ad2419202bd07d0016139c83b845b00ae1b4c363856920ca043c1c84057a0fa002c273907707a603540668e3f021e41947fc82e905c6420483089370bf611ac8bb80f91bca40a479b81270412015a066c4e720ee033411d90790926116c079850d0d861b343e487ab098a11ac71d91428a1b116c43f44e7847641e4249845b0a1a1e9c36384e720ca042c08783911dbd143622d823b20f203cc262846f1dbe042c83284e785d2139a005c23b20f2002c76f810b0a19162602f87a70f461b1c013800300e515a611d90790c564204a0a907e8017002c7fc450da0ca18ac273d081081241fa005c085047641e483e849308b6036c273877f004e017c000800b1c7e043c832850d20ee11bc051844f05420aa415285e120524c3c830450d80be38fc03f915689cf116c11d907901e61b0c3d184c508de41dc8ab84212b2a38fa22dc23b20f20374205845b20f610349499074899f3cdc23ac37920ed116e20583639eee41fa15fc1671f010a8e1e683e685031c5418381f4847703cc089810d0222419476f8ff91c7e021401e805f06c6420414080e500e62c2c814840b06da108ca9a8e65054641d411d82bf0da2177c83084e705c641dc24b921c85470d8c840811320ca044471f810d1dbe0a045859535007a03cc039840b0545113690f90608847104483f840920e90a067fc836d05010de60d381ab1f8a048c6e84281822641940868edf022238fc36286d106f20a0421186c700be3fe40798ccb089a41846f6879914ea069c0d58f111f8911361b1844d21010a06211915707a61b1436886c323e60d8c84081111c7e3fe40868edf0226419406c84cf2b1624dc2f0906105c61e6415281a703560a047e28375199606721bcd07706f210b6703907486f31b0c0888e3f00be043476f80851ff2044c832849706f1108e7fc836d085a108c83b845b1dda41f2211cff906da108c216445b9ff203cc0899065022238fc361805f03120b9e1739072885b41d43648715022238fc02f8ff9021a3b7c089906501e610b424b8a7520ee15dc10390731f8a0ed4963442d8d8602141bc439190fe38fa1b1c11320ca044471f805f021a3b7c01e80851ff2381c83a849f06c641ec20892b50d860de67d5907286c7381c83a849f0226419417481111c7e017c0868edf010a3fe4079842d06f2487436883910477016c1b1823b05423cbc1e4c4fb1e6d0e460428e3f007a38ac7e343799ff20db60ea907286c70f9c27d846b1bca3cda1aac70f01fe0c3c0fa434b9246397a1a3c30b044e224a0e5c1cb04ea42fa19fcfdd161d0c7e740884085b719d4a9542938c160e7416f82d9015e2022147c2390636412a0ffc34b16f6206a0d7c5891b0906160128cf9190e0e8465f406d83aa1e4200cc185197a01b41ca8019157e30e433087511ade1a542ab869f265255ec6ae8d411b0235f4422875d09c6161c3f587f51d263212061c2850c5101b65af8c390cc22f2c00c8abf030a32f40618cf714220c241118d790a42099445387af149235bc34a86af1a820f7c56584c900420a3c1c840199af230e419f8d6f0d2a19840c28cbd072e357427181af003239b495b817f0aba4f2200cc2db067e35bc0d78d5d09c61a540618cf7030a32f41cb81a7141a219c5088c850cda0ea4193806d071243c40ff831f0526456c00c81350aba31646d5431f830a51fc65e41ff830a32f41468d8120a635f20d7c185197a0e5c2aa85f9035d01b616d80c319ee32141d4866d067e35bc6ae84e3030a32f41cb81a7141a219c329869f0d4e157400c8555035e18346a04019864e1a54330831f0d361d748ad806d07921d5c3dd833b0a7a07fc0238018867f06147068cbc85b7)))) (q (q (ReplayFast.packedGroup 6 0x48620e9156822f38fc81490651c561e3a02bc0091e6e06cc02b40f985f6419483980cd8206496205cc009075502960048f370236127427f81dd0a6244fa040cf810232105a036c4ff0a160afc83d401580123cdc0f481e71f023fe47e281a90919002e3e887f2801313ec83d81450002002483a8065002a41e44168edf010a020483b8497014a02e471f887f01ea002c36186c909fe140c38a907d1f02129c0f48ff90fe63f1404780f105c201b483940b9814a005483c8431025902960049075002a41e427d907b0822028a040c01520f2002483a84fb20f6208c71f8411002a41e44118e3f028a20b476f800920ea21fc36487150f6a13ec83d81451c1614547c084ff0242020483e404b890202e200ac009028a000400a8035079a0f7c83b92fd1dbe11bc052804b1c7d005683a84fb20f610340a28001009638fc00a87a70d8e1ecc83f887f0a363b7c33e80b907c2177a00ac10109f641ec206849101f2131476f846b0029012e83a84fb20f61034022c12d086e41fa004c4fb20f6002471f8421009641e4022812c8097002471f83cb084d00260048e0720f100260048edf00960f2c052846f20ee12ac0f940a589f641ec209887f0d9a1eac364871501ea05142628493091e41f483b80819e2202947e2400989f641ec0a28001284202e4416848108d641e483b848f010238fc080841301f21e9c3d286c70f260a740398079205200248f082c1089e54dc20485e28103016400084210101012e1e584fb20f6000408b812102463e047e281d9019a3b7c0e8804b02a21be43d580f92b5e38fa07cc145105a41e400080b909f641ec0808413014103361e581d102423e040918fc503b2045c27d907b009605448e58713014b1fcc7fc40a3904638fa050c46b0902061c262405781ea21fc02b86c920fa1c544a8409f88424aa202bc105007a21fc36286c90da21c54050935b0fe611ac173404b8a024a9c83e40458002104c0258e3e802b21fc36486cd0e2a1eac00a84ff20fa3fe43f98eb91f8a11bc3e59076802b21fc36487b50a29002e208925310fd001e208812c8003001c76f81091c7e042c832800120fa3fe40eb823b20f2116c079801520c2002c15082c11c560294839401580be075c24988af1bda1c5436381f5061e2cfa005c0071dbe042471f805f02164194000907d1ff2075c11d90790926002c32b86530cb203cc06d8f1d1f8a41cc0438dee800f000483e8ff903ae08ec83c849308b603cc00a84c50f521c540f880451e6e3fe400380d9034e06ac0664045847641e4000907d1ff2124c22d80f3008606cc00a950501410056003823b20f20374235846f27fe41da003c0010a6222a400a81a7047641e4000907d0926002c06c812f033a41cc1c381e320c2001c76f8109021638fc8328ff9115e0ed438a8a96800f002c00a81a720e604bc06c819d070e4184000907d03c608ec83c849301e6001c832810f1c7e017c07c9614800f41cc000907d03c603cc7fc800702a900567fc800120fa075c07981f1000f000483e81d7047641e4249879480033fe422d823b20f203cc00a8e3f021e04248328edf000241ec776843520ea01942488007008a05b479b81c500860a0404f80570d9d01167fc80151c7e042476f800120f6001c21a810f08b641947fc90730786490a003c1b30791000600a8e3f02123b7c087906500163fe41b6845b047641e407980d9008a069c0d581271f8a41dc14095b5091e028c1ba83870002001c4059060808b005471f81091dbe3fe41b6823b20f255e438c87ab024a01141e583cd20ea41dc2378eb8824b08ec83c8ff906da55e438886d1002a38fc0848edf021e41940798f7101420a5c23783cd20ed01160848edf0016194c32c80d5008a010c8148f37024a20aa00ac06f025600540bd41278366057a013c503096d00567fc812b1f02074c037805f001608ec83c80f31dda41d424883910216015483281270d8e37b48308215004e022c04390771f8a04bc00a4027804e41ca093c06f001608ec83c8127041608f2013c06f1ff23bb483a83910216419411d90790922017c22d8fab0d860624013412b80de017c7fc800b08b608ec83c80f301b204ac0ae907306620a8c79b817d007e3bb403990750d8612441c8810b002a419483b808b1f550a8e00580d90256057422d80d500b22e741ee812c852f002c06d80d505420aa4152902920c2082c02d8b33052d0a0600586570ca6196406d82a1054a3c7483040279c7e116c43f8b3f1dbe042ca9b400b847641e414090750922002c76f80271c7e3fe4085906508b60a8c95a8b3f000641cc02f81d51f560d52151c00b1dbe3fe4085906501e61b2438a85fd20e50a0606e83cb03e745a40e8c41f20fd061e247907680173fe40138e3f007a002c22d823b20f24ad436286c90d9a1b4438a87ab0fe63f140c3846b08de0a8a0c3c45b047641e407980d91bca02842628f37091e11d20afc3791e6d009e11d9079004e41d408790650c5642041bb907e804f042476f80851ff2043c832800b047641e4079802708d611bc83b83cd1c261f2c2988fc5035607440f9886f030e3cdc08f815e83e7124403287010df61b84387830703e5009e11d907909223fe40848edf004e41ec005845b1d721e9c3d287850f261b446f28f37050200241fa850302bf057c7c042818212) (ReplayFast.packedGroup 6 0x367c2d68c2e8087530418e40159c063edc1358fba8013098c33b93fa80033fe40048f37000200540eb804320f2015c0828edf008a11ac97e81a703e21c4c8e5805520ea023c04040558086015c76f804508d6015404f8b84808b010c02b8edf013e011402f8a7c808b00540219079020a011483b849903ae022c0048f370142387c8ed91bb2396069c0d48fc5014641d40478bc31f0201b4a1740a38086015c76f800100aa02dc83c8045002a15740048f37079602947c0928f014641ec84092ff0c5603b483292d907da0b3462540a58002010c02b8edf00aa02dc805856725c5028604f80a11f0202940478ae301f1023e021907920ea03145e1840d011d03160229077078e1b1c3c2804320f204140048f37069201b4a128e3e814b010c02b8edf00aa023400a9079020a075c2ae804500123cdc000871303e207d40d381a9060e02dc7e2906505760b24094900b1742505c2a640a185c2010c00a9079020a075c00080a120ca033484080a323961c4c84340a380123cdc08c809f01460052050c04320f218ac05090808147105c57190748143002479b8119002a010c83c810503ae0c1c83f81f508121c4c83a91cb082d027e04f81d120e9027e205804300ae3b7c00a9079020a075c022907700020f1c052907b09fe0d243c387850e2a1e9c050957880db01b400a408f82ce41ea021c01503ae002479b8043011e3e040518c832396459438986c902360b8406281ef0766208c71f809f1bed028e285842c811f208c0518fc5011e046e0229077104638fc02f8043002a12640eb808b171d023e0f2808f00020b8407884a901f34204066c2f520e5028e71f80fd00123cdc02f8043008a41dc00a849903ae022c29b8e8510de1c0437d86e10e1e0b840f783b3013f0c14965906480cb00fc02dd2b523da3d4a021c0091e6e069c0d9882d1dbd0056022907720fa005424b848f20ea376c83c401581f241f400a8043023641e2021c043210203e483d80150846028a00ac043210241cc0ea907d008a41dc04580091e6e000402d8e3f007e03f495a81170d92258c38a80150bd5016e021908120e603e483e800900020474032805b12c603342f54065a0fa019404f9074823b41f407c8009020a03dc08190791dbe419404680c7019b07a40bb405ba0fa010c84084b520e6075402290770116002479b8001243a1e44368870f00b63b7c04680cd03523f140f380f105f6055483240cd83aa011483b808b243a1b443c8870f00b63b7cabc90791b0e41fa02dc1d500123cdc0d980571e5e03340f782a120ca0ecc4474043a0e6075402290770116002479b82f5023a3b7c02180f700ae016c051811780be048202dc0f920f641f4205805b1c7e104408b405b823a3b7c02b80091e6e03dc83982f503aa41f402290770116376c83a8065243a41fc36891d100b63cba08ec0f920fa000408e840b023641e4253927a823b41cc17a81d5008a41dc04580091e6e047471f805f007e03f4090d1a92569047683982f520fa000404f907500ca047483c84a7245a20b4218839d02621a7a08ec1d5008a41dc0458001020a38c48dd87ab0143069c05092fc823741ec205840d022f4aa483a40f9a0fa3bb405280f90236015c08b8bc2823741f405280010239045e7858ede81f30294096405780123cdc0d98056814b10cc83f40498a6211a2022c0091e6e011476f811700ae06cc7fc4045808a14943cb4045a0f6012400483ab20f2049c0224049823641f40248fc502563b7c83d844101f241e40929075105a069c052411b82563b7c2408545001213f2024c12b1dbe012483e84ad0a92500205cc381131d012605c907902563b7c83d844100123cdc07c811b1ff2075c1e6810503e21c4c8e587b3251e3e040f281290902049c0908093000203c40248464823704ac76f8441017241e407c81a70902257a07cce3f0202046a024c5e105c2012475b803905420a1c0fc8e5520c209fca7f80f882573fe40048f3703660eac02b4125801211f4095411ba0f641dc0048f371c7e00fc08b9079082601cc36487b50236048683b84ab02be41d208dd07b022e41e471f84130926002479b803f00e61b343d584c508d646649ff41178002060c83f40fb9fd638d202dc2a120520aa48328095054e0bdc000831c80af015c83281251c7e045c02d80091e6e03ec08d8fc502323e04090882905420622090ce3f00b6023c83c840b1786104c1e5907b080a4d0c27b891680af049409082a100ae102c5e183cb248a45a202bc1251c7e41e402b8ff8824b045c000928120fd045e83f81170002451a08bc117030e048671f80091e6e03ec08c8f8102363f1404a882908162f0c1e5840522d24d0c33d924515b23cec1ce81cc81f741e40048f370086048483d8125024e03ec71f86e910fd0626152844c830f0a8404a8001022e4dcc15340fb800257bc07d412ba332450a07dd079024241ec092812700123cdc021907501f611ac09e86e70dda1bec3dc812b20fa057e27f851482570f340048f370f96384c7e2853110de3fe207dd07901f6002479b804328b5049e20681e120e9049683c80fb00123cdc021907708de516a090d07901f6002479b8043024a38fc090907724464d6a090c1251c7e41e407d80091e6e010c04a812120ea1ba42074125a0f203ec0048f371ff2059c7c080431d8d)) (q (ReplayFast.packedGroup 6 0x286c2898a7b00af14847584055808a199c5648ac3061e005c53584b90dea125430888b704720c6c17a80550bbe286c85a851309860dcc53d8343010205bc7ca8f451d2a403202acac915860c3c022866714d63ac429584b90131008e11c8ac90816089c186887910ea015402886670d021bd49d9881d092a0bd43be8319020a38c40ea87ab098a11ac01181a7237501561868a6b0cce0146573822716d900fe0228681002e2054535840b21d608e418d80510bae28dc85a8daf1e8a00fc1b94051a1d64db40288373014e06b403e8eb080a31a0440a8a6b0816014485a8daf1e8a00fe023805502ca40347ca8105007d01567a290b50686396c080829d00ae1b0c7ca8229104e4032028ca6b0dea10dc02a805100c601740ba4063881610cc3088e9d1cb20d5c080898d20d901461f4867b0d02204c3ec86f50c221444028859b0b0617441ab817c80ab0d0c2d0840b00aa014420f83431ca642b4080835704a241a202ac40b00aa01762958eb080ab168472c90c3020216ec128906c80a314440ba403f9d8e06d43e34027a086140c7bc401784720c6c53980171fde015400b8a7315923ac42888e7724a1005e02e85df0816175c2d0805514e6011411c831b00c601b4038837300a238a401392b50d861e048df803f1ef20d5c813904105e2095400b842f083e41144069042807f102c95a86c3045256fc20f9042804f00fc798842f083e05848229043004e3de2028c051044a2b541178aec80a3102c03885a10a2201440ba8357013e03f495a82510d92419c38a81d5011e10bc835408f8472023a04fc2391c7a39440fd81d505e209543928715085e395c047d579034e0f840154051811e03cc08280f701fa395c6e78eb100a2133405d408f881601c40b085a1011e027c0508df51cba394c2da95bf0a0638f437b86f903f646ac3c58df904a902862d092b504a21b0c11480a10b6a431cadf8f9681433dfcadf9068813f16842d985bb1cba0944838408f881601c40b085a1011e37d40e981531ca6144421280998b023ac2047c40b256a1b0c36382290816017c0b08511085e107c04790c11f1a074c4898e991d460034aa7408f84521e0430885a12b3256fc7c78093079a4e5448c40718b42144411c903f02f605f4727804101fa4ad412886c300021e042da85bb216e42b436c849f07ee566427f83c5215e42cc049814719e613e448b406d8a2208e41a1866906e61a0481f817d1c9e206440e8ac9026a017c02080fd256a1af43be883b0d8e0edc5768b731216075470c954f221d018e02e84370bbd017602a8a73008a08e418d904b216a36bc564837306860174036807101023e54047816b00c63d12047c239216a02047ca904b044a144472d881b02ea0d4c12c808f028a00ac4318aca811f03f41a18daf011e01cc36182291d36244a047c67b0816104c20890cf094a4312040c35702ca206a031c2250b421444875814b0232209c0ba86f10dee01bc8d791ab0102023c340806310322dcc395821d0d7609c41788254811f1684333869b227a48141ff872d092a04147d3827080e30d0c6d790b50472412c2888ad515da08bc0388e5b02d605947a28f950232209c37891af1686199c78c8081836a04f2038c343216a01bc07e805700e205d47ca86c3026a074c1148913029e199c1958dd680db0c6c539900c80bb08e4825805d07761de440a86810cca2f1ca818c3080bb0d0c6d790b500ba396c0b581651e8a3e5441381d323961c4c0368b590cca3c6453581b52af101b611c904b00da2f1c1118c3080db42d472d816b1e8a05947ca88270de246bc08c8239209636bc332806325e63bcc78583e11d6d018e09d81b51e31017685a823920961444037805f008203f402b81751f2a04d40e9805d04864e3c85e90a101120bb4031806d1862199437a8a6b0c32104c08b406d83fa088c5e3866523aa21846eb88190c62192c3f485a880c72d648b586650c321bd202ec06f103641bc5ac82450cca1aea02bc34306ae41bca4690bc80ab29cc18d8055216a42c429285de80ab29cc0228685103a1df402a8ac907760c6c1b9834300ae177c6d790d302de05a40b88f451f2a396c41380fd23961c4ca4a81b50919015e02b8daf086636b202bc40b0d0a20743be83bb00ba075440c86bd0e56204c39d8de30c5e125417a806d13d2015c03189072a8e227a02bc10500ad01b608288d911b6015e37291bb0f560dfc262405594e608e418d8a270a4a411a022c31b04722e6c4248a27146e43ac022805717360c6c6cf806d010201542d68af280ab102c6cf85ad17f2246c48f805481032de42dc8ada80db01b44718a8c80db2e6c18d903f06e60d0c20585a100da2c945fc856501021ca43fe91bf04e618d43618101284a3d8a036c06d116a2a32036c52b208e0d0c20585a100da155c28d87b7235602044018c268103159454d87290e3e09ba036c0810aca2a6c39482730112017c03640818ab6296a036c5650c6e2a6c39487770ffa0bbc13983192946443c08081d5092a46ea02bcb9b0472212418d8a27008a102c8758bc916ba28145008cf500aa291c2ad8abc80ab367c34d9121259a28f4902877d0e5a1d0c176849509720c6413982b526f207545c78099022d011618d82391736212481f8a2706e628dc02a80451aed01564018a1c808b0c6c11c8b9b1092) (q (ReplayFast.packedGroup 6 0x22c40a28ea102e603ec102866727a2280c7ee8b3a840b2a3469341f58a22066c0dd8a831c661c840a286bf090a071ca3f85470af500a60cd81bb005206765418e33040900a60dd819b005238cc45881451d4203ea014c1f30aaa14440cd81bb135238cc39081451d42194432c84f10052292c6c1819c83e707cc10793d114063f745a741f3833606ec0fa88b1041e1a0440c86bd10261fb46b48d2d03e603a45468d6683eb0f840f9c12d0a26351a0ddc1f5037607cc33385130d02204c3ec820b04264dac10d8b2d0055084e69083e11525082e289855721aa34841f08d0e83e707d40dd81f30416155c10793d0841707d45278fdd144907d60dd871b0376144c5968c8883e72a942ab8d4a837706640cdc1f30336297c54f851307c2303a0cdc1f30a22466409a819b1a2a04c47d48db0833713b48cc93b707c20f740dd8d1b0056066c97487750cc64f420f9c5110e8e07cc68a81f51276385a0fac1f3028a04c48c7812d284e144ca188bac83e70f848f4893b27a24f120f8d17501e500a60148580802b005470482671c0907be2d992a723c5079617d918a83c752e456941e18ce21b6a0eed587287107668fd80f283af2dfc3418b8283a34dac23b402d806600b456541cb85c607f49ae41c5846225b20ddc3e110b906de34986dc81c7064c07140cf865e19e4aa583cf019e46947ce802a8357086c5c3401180223e220a4c39d029106760cc8f54831307644274187873a1dca008c61f0021035e02080d68123024474541838d3a0e120a6c66f0299054e06c89588283149c8cc413daa4a31f209dc6bd0f3a1f742cd858312ed04c6098806305fa026a098cc2901361a0ca1e8c2e813704c423b8bf3013630a2098c131027a4b840a080f302a630bc32e8ec9102604ea0a9c17d0bca30aa0a0c17d185623b4031413daa02018a098c18302a6060c09e85110d0a204c3ec8815026230a432f817d1856018c48281410f8e4f3448e814a82831a1440987d90282052e969847682830e7430e814b162e39540a489b8827b30a432f817d1856018c482813d0c7a161c34084771026187448e88ed1caa307c07986b50282294a09ecc2907c204f20c1cc290306029c617418380c6183499080f302fa30ac2f2847717e62f4c61492d30fc22bac3be886482fb05f46178173185105f66148bf315d605ee1878177a9de51c20afc67111e504c603186971fda2864079406380c62abc5b88177185604c46178aeb29de397c614406395d605ec5fe8063048605dc6158b71061630a4758834a80c704c4617806314d22f4a031c15f02ee018c615417b84723ac4205817716e20c2c0bd85d9209505ee2058177026230bc0af817b0bb2510a0bdc40b02ee388cad8840b02ee17648004177826230bc0be85d317fa05ec0bb417d826230bc346837102f905de6148aaf026230bc18d8eb1047205f4784805502ed05f6557831b1d6208e4825417b826230bc33988b882ef2bac5b88c291d6209cc39487d924e1057e0988371185d0556a7487e70ffe531a0a9c5c7185d04c6614832d185204c43418bf3014e302459185e117a619a45b885a111fe240c55793b314d61bd41d383a90976130431941318cfa30a45b88aeb002e04c411b8477068e03ca0a5c61d0dad04ee09d8680826304c47ed8c2a826330a46178eb1242d026e04d8611231604c209ece9707e2166a098cc2f026204ee3338c1482631784501409b8b0e2bac18793cb0c5d025e2258181037648348ba81d50ea61d343aa87f10f76479c385911b0a7e4c440de864909d213ac13c827b0136025c2f384a1237904ae0958231061a0ad43308131068206cc0dc950882631d5c3a7869b0eee06dc18c412b8462198439e87430e7e45fc3bd834106760c6432381b50d35049e8938910824b3c1ca734121845645e42cf411d875a190c2dc411b9e921a247ae4117861e3ee2080d431026a3f0a07cc22b061e09cc297872881e732bc5f180f3187a2c3c07bc22b1eb240e2079c0f30b8e32d2079cbe3067e32ba071c4ed0aa611fc2d740cd9ad603161158b50817752cc63e40b79cee4812052d4cf0471028e32f87c6814308dc341409f865e2232047c6f315ba2b141188afe81030e0c34f407d9092413a038c3df151d01b6197821280c70924000405d873a02d40e588ac80af0c3c2dc94ef0c8639e202ac4131f5d011633080e2807f08ac2dc86472899008e309830f1dc9005e18d8239004600fc0228017284e014481f83730686289c205904b242e167c9b68d8b1f5e1f8420f84370cce125439690431c522b9c1fc810104de1e243c582f323561b3429a4051861a0c2c570403f8046005c022803f00a23f745b840518472011400b8023007e485c028837328462d9c5ba830f144e156c4018a3116de155c63d40518472011400b8023007e0c6c81f830f28462d9a01fd4231585008e02b8239008a3ac45648023061a0c3c18d8873002e43ac02888130fb200fc05383df07ca0f840b992d30b36177c56b89690b0619ec2c78b0728d100fe01f8acc80a31a043338ace807f205442288a71301008e0118017008a0144a1385048047005c02286670d02204c3ec805d007e04d401189f91bad008e02e8045002e01540118ac280ab005c11380450cce1a0440e877d159201543af405d808a005c3338a6b09721bd4308831b0bbe) (ReplayFast.packedGroup 6 0x23442308397010619c434f85f3053a2bd2060d43901be030402d8671010e0224071918b0252048c1b78fce825302240438fd1106217bc2fb86a11f5a3f341da897882470ce44188481296d038e3388d230bf6462a06fc0c1040e50e2060c05b018219c4043808b0112462c06f8fd31fc63c046918bbb225a3c0c7e482090d423f047da8fd704ce0ed444440dfa872151ca8340c18ce2022c04280891dce3a9c69194392316151c8968f031e49016ea1c80df0182016c04380850112038c0f38ea71d6a1acc8c540e38182037c02d94e30ce23a9c0d293510a8e00cc32d8575010a022c0448ee701de12d4258864d01c6219a06fc76d0182016c091949b06b224a49ef80de8247016c060951b1d4d038e77f825f1dc1030602d839d0182064c0e440c180b60e7427686712af6256c4188ea5040e1a9a02dc39d016a016c060957b0b5d030602d80b5073a021c0458089227255ec162949b1fa501964a9879b11dd016e0df80b5073a1a7c162805b0f2e135404580892152268c25f899080b7148c2399199134615544e64003834e0324043808b0112000c1ce913b0d3e030416280e31fa606fc7a090050a3e016c2c0840b00ca10c472640e3aa0244ec07140c1aa0244ec0608ea501c70664a4d40c18a3e50e4042808b01820e7434f82c31dae0af477782a11df63a9c0f380850116069c0718ee11d9a55dc2c081f7106a09b40888dd281c7069c045808504ce07dc76640c1aa0244ec06094292a0244ecab894c5225e13cc2a740c1aa0244ec060819308ce5314ab840c1aa0203042a493348183403c86c81a480070a4c001405b8b0255dc3f1400392f604a410980e309a614a48d081a70afa43a40e081bf0862102c00185490f960f6c01b854527da048c06080850112076c23385f50bde46249588dcd1da637647758261131a3b72001c0030192022c0428ecd00b6374a0e0c52909a643a434e81cd1d6e283c00f857d03ce1cbc0ba41298426038c294869f0b0215f40e181c103ce04a40ba843b288104a6094872e838714a42be839723420abc0e18eb7141e007c0ba81e90e5d0abe4338087010a022475a8ea71e0237147598ec10b4a3aec2128ebe84270f84071c0e3055e38cc34f40e38a3e38cc34f8473057e1a7c16b82cd12fa26ec071846b0aaa3ba44e840e3810e022c0428089134e497c99980e30e7227443dd821326590b360428089059a0acc4cd873d1dd245fc16f89af239a17c449542df810a0224159873d0fb61554938889485af266c4628ee90aaa233215fc51f05ae0afc4a989e90e862014186870285af021c04588c911761e6c1538767026a1f0c99584fd119a1944538932c857f021c04280890f363f643b282230e7e4ccc44442a58e7e4cca149c2930e960b7c47082d7142a0afc0439319123e259415291fc85bf0afc8b642b5856a150215fc2d7142a0afc435869d123e11cc2ac89b1223a23841668a0485af247c15f886b299e238416b869f072625943cd82a58eca1cfc15242d788e618242ac89b0859b0214044930d13820aca160c2b3255e1cf215fc0e705250aee3cd891e856b138c4e442a7935a1e6a152c08501120acc5024293a87a27ca0f1cb2303c60916a8081ac83c70a5c3418293014e2e545be8b9f0cd21a0440c86bd14f218d418781e2829313c427684ef048a052401c4293835a029c59182930d060a8e33e801685270e749ce83ae81730a34305839709ae0d642d18a7f021602bc19b94db017106461ce8293184a064214ec41b16650a5ea138130850308e479a427b960200aa0f8c1f1026102ee05d8130847b091411e427987964d82138cab51552099c1348b99152a342a128cc4b069e0e32127d22105bd091601b860b0b2e0a2c3008b770c0908ee19d8130844f013c548421d843a4a9a112d5751c460b5a10ec4b1255a174c8a942158d2a093a109c55d2871082e7b391cc840b08ac2e641aba2820e8a016c02d2b05066e36e8018817f197c51c40298a2200a40cd81ab017e346474d40bf833602fc073956507264c6410280eb2856079c41b8914840b066c05f87af01ce208cac78147040a4c641f5942b106e203a102d319276e120c01582390c360b0c65c41f3a73220ca0d5c19b017e06ac1c9819903e62c8c1cc80e71ab22a8460b8d471686327c5d78223192507d691783c283e7066c28880bf03560e4c68c802927fa1844419830307fd06ae0cd869f033229942888265017e55943d784a701ce00a40d583e10056086c0f983c11836183a0f9cb8711ed06ae3d795650782129c44c40bf817e00a40d589c5186e26f20d5c0bf03360664532819b004a19e4353855d033202fc014865d1e32209431f8665041e1f0c29e817f03e62d940dd87af021a2a0c01581ab0436504c5c38edb17bd07ce5268ca11b4e392a0ddc4d10f5d02fe2898025033600a474d81990d2a1a4c05f95c113b22a3452641ab8056086c32e8b87149e30145f78cb316d9066e0cd81350052164c098419b833614448cc94ab005204c40dd81ab005506ee01483e11a2a30dc6d8419b8a224664a55802903763a6c1fd819b182e2d0c1118bae837714448cc94ab00521974a18839d039a02544038e9b07f61e746ac8d47150234920cdcb87147e3c6207dc679072a39b499e92b703ce3d6c3524029833606640cd81bb03e6155401481f51c66))))) (q (q (q (ReplayFast.packedGroup 6 0x3be415082a910da487c827404d849e0132067cf0b02da3be49b784871e99032e23b822b1afd02866b88ac1197e207c6af40898142533c05086790cee022432880c907820c5418b862901e215cc35440c98ae2506c35440c181421cc4009869f05960f02050c0a1033219c41df86770cc6194406080290472175c75880030d02206435e905120ba05a40b7817107823fd47be8f351c720c0c5f581d5023203f437a8635206a0bd424a8f828183497c14a40a1833219c433b80190142497c87582391092175c6d180c11aa635da060c671264e1a7c7969474814319dc3388019033219e40608b57014203245ec815516f103265e28b6b18f9030600c80b10c260282058c61316c10286643847716d62f32045cd7316a6092463b4089ab4622f2043c6a9018e50aa041c1991aed01b60d0819f003e0942032c39b028601761468999125202a41c681e70701016e09a805c801b304452d809d16f1000e006800300b6204c34086651042219a02dc083001a019450c805b00060284340406580b61d8400186810cce23d43cd895480b7020c036806511d20194043876100b62964473867910321af443c8085933e5432041c0650e76016c0428089266622da032c0830ec2000c045942300c9022e3b0879b010601941158882810701b402d800307660a8a036c8c7001b0034001808300da4c32041c00300b60ecc0128087011627b40cc80df13ae204c3de89c302824ada036c7ef102a0302006c00d10ce037c4098761000602240368e8f020d01b6006886701be204c39d800300b6021404493331d1e237c4619320801b048c001805b0766009406f88130ec22054006815702b20324001805b076619f432e808313a2019400b806d0512504c1ca8845164e402c05889a68193037c40987ed0006016c1d980250cf2022c0448af50b0617b44ff400d8006016c1d9802501be204c3b0867901060d94939825b001a13b457a859102c601944c58133019d0036001805b0766009433c800d233a4134355400d80b60ecc0458089001a3a94852926d200a0ed484e400d8006016c1d980250686003406480cb011602147cc882f06ea0e540de8efb1d560ec493b814e837b0b1434f41238006037c409876100b60ecc012832f00c9038e34987d48143038c001405b8006028402d80e38cd2199c498405b8006016c34040a18006016c0608fdb0d021994433406592161e6c4ae405b90260194001805b0d06028407182a1118645b2071c7ed1d9d0286001868311b6000c34188130e76021404482b10616228a02dc00310261cec03280850112038c050942700b621e2050c0651026038c3b087ed261a028411b94cf020f11dc3cd89608143000c05088bb0f3622da071c8130ec2242c3cd823712b90196477806511820214044810710261cec76c4065820e204c3f6876101c6019450c8985261a25f2083c0030d02199c4b740e391de249c08388c101c625f2083c003124e19a4012868110261d84463806481c7021404482c081bf000c060c0290d09016e18582b08007000c149888900060a4c477805b124e038c46080850d61016e2e380de8007038c00188b701c6000c46a8003037a038c4388199119a1a542ab85b911b5000e042808900b6226c00182a50e11000e0de8003010e02140cc88950182155c9bd405b80b6088c735405b837a016c0de8309010a022415587410e16000c04381310332070c091405b8cc20c34042808926661cfc3bd83bb0e7a45fc08383410c8e06d402d41bd81be0a4c001885101c620fc043808b010a022499987390f76070442c86710d4e215c0a0c55d2659038e00180e310be038c0a089cd0aae11cc0718131010e022c4db84e30a821f143b4879b264203ca071c1410006038c0de81c391f6155c42341bd81be19c407186a70aba050400181bd03860e54994957b1a42322498685870fde1f6c73c8d04838721342ab8956837b037c0018293010e022c3cd82a70ece04d43e1874509c2150c42c8975036a1b0488b893281c7037c33881410006021c045847326421a9c2ae81bd0f8a14fc47d895701c60a9a0dec47301be4c840a080030526021c386876900ca06f43cd8a59222e239a0dec087010a048c4264141828206960cc81308283037c0cc81c303820694043808501e60e540e487550e16050488e8ead037907260a088ea8387069406f8003033219c40798939072a39b499e832f14324adc09282850d4a0b6c2df83128383000c0cc885e834b037c0cc8131054e050609a8140825315643ae40df81be06644f940df800621ac043808513b6155c06f89f3024706f4071c1350181037e001886b0aae021c04587050f760ad2060c7af0a4255a4416913f0afa3c1c75340038006038c39c87bb0182276c8f382bb12ca037c47082931312048c2aa899b1361048e34a80870116016c31c85408183066406040e38006037c470829313d2262206fc0c10332000c07189b1011602144ed80df0aaa3bf43e040e381c6000c1498989016a281409189db01be1efc3e087db0fe21af49868a1506b2086c45993392a1a1d6c43341238326243a071c00312ca000c06082bb0ece1f0c06f819913b5037e00180870116272427185410aaa44ec4d840c1800627ca02dc08501123b42001c2930006016c4e680c10eda268c2aa847327f1016e060819300b6) (ReplayFast.packedGroup 6 0x54c75e4157a23a322207cc68301121874a7680f91e4e250207cc399019210f433b83c11e96306a064c67701921a0c0448cff0d4a1874a768d2e81934ff47ed80c901f217141b5836081f319dc0448dd5046e34740648fdb0a0e3e641b5824b01e5032695b8a8b011245ba060c65d1842295435a8be48153310433b8f4b099102260648399223a03240548089018200ac710861b2b0e533c85c40c98182066414a80c90d060f8467e8db10cfe204c3a780f31e463ac411d40c98152030414a84590cf24ff49db84ed108603241b58acb07ca00e43e98598819313b433c891d0c46216c284815706660da2054c0890ae615c401d80a91e8e0a52054c0f91835022606080c9011205a406c85510192022422f8169052a036449a839b0c16306c054824f032105a649a86a70d5219440c6838081131a9c0b48399011105a60648651132e05a2064c1a10d4e1944398854d01923bd20d0c0c1256e1a0c0cc84ed0a9e05fc2a684410d5218440d08c4118ce00a433f881318ee35d465787610fda0c8ca7585e6834310ac35386290ca20322060c39301821a94308883d0d0633f4a15819f86061bd20cdc1d90261061e5ec824915e5041e6ab8d51033235240838695183216e45a24107820e15542ab8d2722762a8a083cc191aae2ec40c38cdb284e041c00c4187a87a30646ab81870032355c341817710261d3c8fd82371941061e1158b4482cf086c0b3417b8e2a05620bbc685005220840bb8d170d0105de0bb86810cce1a1401486651fb630620bbc68500523f6c34086650cce3f745a241438ee2050a0b6c8d7052e27920b4c2390055059e5c3863b0c8e47920b1c19f247601b204bd22f1299000e001809681af000c06b415f80063f1a0adc0032379034e00180d282b3000c370414f80061e420a1c0030dc5050634f82d326a5048e700822481f34e8c0c340b78cd6251204fc52d0046102c3a5867109be176402a8c2119c62d2c187866113a62084a768265016e027c510918a813f1604268810d1506322202bc0c72315015633880230816027c02a85c71172149ca2085d90246208402b8b1d188e53f467340578ce2008c205893f0b8e208421e852704ca510402b932903762ca457c80f9112e164451090f481f308ac18780f880af050402b821129fa34820a0cb4f1a0a30da091c0230816149ca2085d900aa027c0918141125a2d24115830f1f5d050629394410ce222e42e380230816447430683df2742179459481ef0b2243d431281e108d2036426e920b091656bc16882711691048e33888b919c1041ea66863680ab027c33885c711720c6c02a8b1d188e2e4c8e689490ea501564c086711172041c2938239208e008c02a94ef28ba2b4204fc0230ce2102c45c852717e2510457485d9061e027c4c080f9a9de167a04fc67111722fc4574830f0a4e23f4011865f081604c421e893f104209945288fed146a301c0dd8d08807f009433c8bdb065e504c9fe809f2226170c52640238282008c01f8123025a03e40a1942304360f840a1815b041e053a0aac0db01ba2e020a7c39d0d02206435e939d24c6297425c8a6b0c5a0c0c30893fd004a0a1c16c41438286329c1f08da7191209ea0a1c39513a6050cabd802482870e545ed933d050a325207ccd6102463f745a4403f82460e6407c821b073200fa07cd3bd284620f4637403fa23a004a011c141004600fa066c52b0c89008e0118d11019a03e41f085250c8a2a7207cd4cf291227742928d6b138e066a066c399223a008c09194cf291235c43fb94190f8e1f6c6b58fff16a10196032876a807f008c6888141024603345a8860b1ad600fc0a1869e807f00fc2dc801911da314a066c023024635c46b580cd19d22d441878d8929fa3ffc30987e10efa1cb43ab94550ebe075407c40cd804603340914143873a0f8454e4095800619a41869427139e0dd49de86bb10761a0437a8a6b043e0bd41d481351026207424a873b0efa0c6408286e30e6e0a0c99980950366576455541418282008c00b41418246008c096813382662ef45a88d6b06162a6c13a85650e52551c121814118ea2c24a7e8d710c3a0ff47b64141953609d49ec8cad06520ab44f08d711fb60062099c1331302508a099cb4b176e088c32093bd0c224ff4637412380462fec6138ae902462fc41878131041e29ac25c92628247309c47e81230d063082091ca8b256e0dac3c189a5127a15d2011c12d0046468c6118c210a462ba4a1b817b17e1008e29194372346008c181810702462d2c5a685c715f60c9ca26821b02660e5426b911d169e3a440db86130ffa545c31684b912f504ce8d18b4d1696161458683e1026634146d3951682671a5c4294123861e339467189e106520c9c0914107a99252fc5c94023a346008c08394ef02662ee46b382230b3d04cea7791a30046041c8b38bb716d6171c6374107820e2b42011d1a300462d2c0bb8b4c8047148ca1b91a30046359c672822b00ae53bc9b58d6d2a022ab41f08bfe8047148ca1b897319c6171c6378c3b0046329c4638d68824732340af8c46820f2d2c0e28b4c81f309bc8fd820305e20ec4391825480ab0c3c115805501f1037e23c846480f756bc06e929321ba56bc08890e300f64394067c40d025901eead7807b2026043c85a8f0b02ce3e6c0e980df019e0ed486b40dfa16a)) (q (ReplayFast.packedGroup 6 0xc3c7dc92050ffa191ca448c530e9e51ac50c8bbc82e3019c099809f184d050e0b8806702fa33a2033c067035a05dc40981430056086c9ed846d18f5050e0b8867d002e04cc1078067035a05dc40981430aca508c10d818d0fb205cc969807d018235b20c6c8cf0dde183418189251631050e03381ad11fa04cc2908acb031a086c0d08c23033e050a0d0c17300cd067e19888fd0266096463980c0831b019c0d688fd026605dc40987d900fa07420a1c1710545019e6108aab02e219f400b814313a604cc0c6817710321fa46a3802300fa35a406080671acd06465c58aca831b00ac62b816682fb027c099414382e203ac0d68c6e8267050c09880f30d2e358402a8d65041e04cc78c4143828601546b04143828631b46b2817101d5050e0a185c71ac9050e32e81771026050c50c813102fa35840b1841482870dd40b88bb519c2008c0bb881d0efa206435e8343221e1fec18c9485092a130c17a81d50762272c0a1417d81c6358a0b8d43d01ef004c07b4163845614ba099cfdd082903de0998399107a03da099cbbd184e03dc0118133046e32b40b18fdb1ae20ab45a8416381ee006495b8d4d255617741f9836b21b9055e613823115622a74699809d0fbd03de009943d1ad631d461380f716a1054e015821b25d2508c97040eb868606b404a80eb194a00ac0b38bf4828346e43ab825281d70d0c0d6809519d60d0c04a81ad12fe009403ec5211596165c01980210c1209940dd8241070201f407840958282168433e85d706860504075809507c206b460b85a1025a45041f9851321f6148461440958cd20d0c0d6802501d61a0440987610bc219749de883b04360f840a98aa1137a1ab464f80b301a22ebc01d809482a703ac1f080eb0cfa0d0c0a083df0b4204b420283f306e64372075c02b04360d0c0a081ad0cd219740758681277a204c01d8c21033205f20a0c343035a0094334865d0d02204c3b08141277a20ec10d802b02a627ec55c86ad07c232dc068803b1acd054e1a18025277a086c01586090cfa19dc1f085df0af105061a181ad004a2084618410b8cfa0a8400b40fb84ea06ba07cc10b0c0d03b6009867d1432005a075c1ad14ce4ef452a40cd918e02aa02ec397011a0172064ca130fa901ee0b8807a818310f4620860d17b606645b280ad25f2363a055c013004902965eb812c811331ac5d994dd1ab501f614881de80db08e403e4069835604b201dc6950e0d007632e91ff02ed004e00e839b00d21a0c036801301d603b401d80890cee497c014862901561aa409a81e7038d02260348683003a004c01d839b00da1a9c0f381c7026a497c060401380260a5400e8089073601b400980a511a24f842449136818300a4055cc771e2a30a2052c01d0736497c01dc295002700741cd803b2276004ca3a40878d4e12d435240138592004a036c01d07363d9403680a5010e15fc2b688dc810f00747b2806d0c8a15dc0528089010e4f8c05780b50736050400940a581b203b4ab980cd06bd01b600e8295014a01b41cd80890d4a00ec329869f01260bdc7088489130d024e01d8f650992024c18e40a5a45e00ea036c39b00da3d94264857f0ada03c4049c0ab0c0d01a600e839b011219e454592b727fa02947b2803b046e2f6c0368c1b052a0e6c917804313fa02ac90881da803b007403480931e1a0296044894d06d60bf40fa409380d205dc04993fd0c46204c5458089003a102c0118695005602940ab8238814b297c32e87d480d31a0c044801d012602944108c7f19fe102c0348022814b024c00e8f0d014a00aa04bceb10335024e04b809315164ff453088328127024c044868301820f8400e40c19912063204bc089003a102c01186950cba10ac04b856f005203040bb88130fb21f549e6841529e63ffc67f40c18112007420580230d2a1a0c67e8cff2611025e33b86a5012e0e6406480c1144103269e393a3106e29fa060c6770d4a18940a940938126025e00e83e10529024e04480930cee05a435280fb285618443418cfd033d024e1c983450112024c1c9911c8127024c3298e1100560adca1540938ac20c4a00ec01d10d200aa00ec731003901b617d83c0803b0074049868318fe04b4044865d0d02206440a87e9018201b455c8aab1542019c4228abb0b2a2a62036c09701820074049868318fe1a0440983930e76022432e82950b2a53b46ff880f0faa01b42ab8275169630845d38bb681830074049868318fe1a04409874f012e02240608683071e43ca054cdfd0f8d025e00e80930d0636c43418c7f02622efc63b867f10261d3c9ee40939066024c0448096812707cc00e86790d462f6c9fe8a8b0cfa20cc68f80c714c20bec085810f052a18246c78a63077a4dd200ec089019203e40b192b71fb6064434e801d16ca0a540548453021620ca00ec1910d3a058c0bb88190d7a03e49fe8611005e00740468093047e00ac811848a832320f40b1c0f9019231040448ecb0c3a06441c9842b122a15bc0b1419181121a0c765861d29da03e430880c9032206840de81b7187d06f679383d6836f197413b8fd50c7a00a498441a18cfa3c9c0eb41918ff202243418c8901521eba0c6c029124233f498440f9819210f4620867702ae03e4352415797b6054c07893c7106e45b207cc39901121a0c0ab80f882d310f4620842b2b46) (q (ReplayFast.packedGroup 6 0xe61a8a01197635dc0418731024a008c69f8abd153a533c3d788231afe563c09a8002823332043588b5c820734fc2ac8c35046e040a05fcabd017e046208bc0e71aed042e3308a85021614740968cf50d2a447469f85550faa1ff408b8b5c82172af409384fd02160f844844127828a2af2085c6951a7e042c2aa8ee2824b03dc6d34119845a33d2086c6610eb9042e5038651029213b45388e9e8207408465d40f7940e066411b81692652008c64080191a7e01946bf89ab16b902be61a8d77046e32045e480af01270e4c92f842b188232442b7809281d3160c57a40bf817e008c2308193072e106c62d40bf9ab616f469f8c350aaa1a541cb90eb0eba1eec34f80bf0aba56a40bf8e6d1412071a05fc6a70ca6060a057c01916d62d72023cd4f1a6a1a4c2f080f3026235dc1948177002600a433393091bae204c40c8ceb1c2a054c9e287610fda1e3435e837b008e03a42d78d7302fe205c469812d074a045c6a284bd1bc61064188815e8123569c19783cf00af0f940c7403585d20bcc13740318232377a00ac51f28821604217812d002a48b449788230972024401b812500620f4401a80f7286e066413295770e5e015c0ba81350ab6292456585d909b2036c12e901b0c2202bc5cc8d0b0dd62b7c1ae84111f2638240058dce815f008c34a8d05017e04347d8810b1ec62b82048c7af015e15f42b78091005a1cba048d18b0afa15bca208015125e208c0578451286e049407b817526c2208c096831b0c2206ec2ec8a210122040c68586eb0822389c4654125a88210241e5821d23c5047e1e58113883e07ba086c695159a15549d6410b8d2a2c8459c85551f61040e439887b111618dc45240f7847200568c5933512f615bc28f9441002a4e8c07b85d91442134443440f78a3e02bea20842f12f5005628f8015015e044c2c040af802a079428f94370641005633880af05aa0054353856f1ee5005628f8ac70a3e510405794390ce219f407b810309a6445c085810d23160e5441082d52aea04b42ae80d904ea066430885ab0b6600b40ae947502ea049409a811f17320d7468586eb0822145c5b180150f662cba08fc0230d2a34140938e75023e2d0a093c0bf16b643b423b411f9cea049c59c410d820603dc0858821015e0b5426980db1fd60a7a085c10309a6147c0bc4103815e045207bc0af09a20452057c51f01ee0e743778671287215bc2b6810301b63dcca20914f286e55fc057933d032a0e3439781bf001d02be07b80af0dde19c4a1c856f0ada040c06d8f73115a510408585d9085e498a085c67123422d9438b410381e204342c040f7905a1602069c3cf26c1033666b8cd901ee2fbc0698ccd02062c6c1158163019a1ca40858ae504720c6c139828f00de40fc0968f090d12104c5b484012089042e0819329191627c42f28cdc81ef03dc069cbef0206335c08591a101a5042e66b812d02161554054410b99b2335c062865f18be50fc61b882510a61ff45c88cdd0f3e23c2081c103102633645f781631635040e0818cdf02ee023a081ccdf12e2336408183e10216204c0bb802503c60ebc2ad410b82060f8466c8bef12e21f642b292d317220ebc66e405ba3f645d410d805a82070f8466f8cd9035a05dc409874f0fb22fbc015821b29e903de1f08ccc81a72c6c066ccd90456041c0668cdf08720c9c0958c44819b041c66c80c50a3e033409a84fd09c21bfc2e38c44819b336411585cd020d031634a80a98332008a04fcd7f186a2af465d8c8f179102260448c1c811f19f4009802500ce06b4a80801680cf004c0338ceb0026019c62480eb0ab6004c0338c49127e03aa033c013004a04b40338bd51282027c632851309ca204c3a7808f0c1654049908cc5043601f4015408f98ca144c27288150332008c012865d0152023c2de884518b9023e5ea851309ca204c3a7808f198902a60cc80230d2a1974054409f98ee019e00980250bc204b40758669034e019c04f80c5074236c433f91851a26436c4098811103a01840e987610eb21df41be834d076e047c17282011d12040c39987350c62472c380818902a2034c1f7850e818b027c03380f3019a2efa04fc0130215019e00980eb004a54042ad40558ad6065c677402380460154011809f1ac1008e011840b00ce04cc09d80c5127e358a062c13300ce008c20580c5127e3582062c0c501ee04ec01293cf02ed04ee0339501026703dc00b412ba24605da062cc271ad603146b5812b22be309a095cc271ad604ac6998133004604ec5de8231097e23e4a288303285633a209dc12b2832008c205893f00cd04ce09580671b4e5062095c12b195a019c89d8bbd184e0ca4011840b1ad61b2ca7c80191ae2177c2e4412b9336019e0be80671ad604cc0b9806702fa27740958c53004601f40ab88c7177904ae0b9817d00ce2ac40b88661028604ac5de860b03422a7469988070276008a0d0c17d00ce04cc0b989dd00f905ce0b8817d00ce05cc63a832713ba2ac40a18133291235c42908d6b0256161c5de8d4d0cde067c54e8acb034204d478788eb195a1d3c1d08c2d0eee2bc20d0d56909c2260a0cfd4b31466414a0c8c4bf025906360c8801682e7019c0be89dd02e204cc0b981bb00fa2d945268d7116a235ac4f88cac82e7019c0be8b510046019c0be8d33097e2a740b886610286) (ReplayFast.packedGroup 6 0x9465f83291a56285c073839d007644ec0018d430aaa0b740c28b651abe00642718d90804b3a1c01480132912008c23b8025190e000c33093f91336350c30788450aaa1d743ed94b30f7604d4015803f087a51c400c403f872e2664354842b018500ae00980231336350c2aa83970aba357ca8895a88053004c6bd40258026136c01180250aaa266c6a140258026136ca448023072e39b40bf84770cf204343dd80130d4e4ec46af401d89da008a009c67d0026005c00e95010051007600e803f1a9e00a405f80470cfa015c01583e10bb605dc409874f011e00740128013007e286440e877d01e645d4096914100ce016c6d8846b19d635cc1f99455061e1d7c87d90c503aa22fc03d920b15b23c14739888504d2423202dc01d23f6016a033c03f008e05dc409874f005202fc50c80668057011c0bb88130e9e00a405f8a19007e00ac033c21b0335011e01f801301d6007463b403f817e00a400e8199008e019c01f802b07c608f2023c0bf0052182c34f83950332008c009808f02ee204c40a80550e9e27dc0dd802b1b86011a026cf0b22920132047c029011e02fc50c801d17ca1a5c4868a5502ee205432e824d181601f4614408f803a2f5400980ea80b732dc82b83f3193d015e4108028808f007432e8845193500462ef8010807f0f840474029807e02ac33c8013004a19f400b8055073a00a4023832f1b06297449f40478332008c89d80ab02ee2054408801d0cba00ec4228b65193634f46058d251a76027a014c029002600740558177103a1df440c86bd068619f404d8d7519d6277c187945529a21d7c31781d5020a185430b81590ede0ec41ba831f008d00fe0558177103a1df4409874f0026009400e867d0cba005c01f8d7519d62acca2a80e325d206d499481f0807f19f40098017005201540558177102619e40128199007e015c1f0860d0d3e177c043819900b603045ed80f127fa0bec180861105fe025416a82470a7212bc2db409585a23c2c0ff405b81ba02b4268824680af007432e8c89019100960098057003a28ac5a9802502ee204c32e805b1622066435a802280b7016c33e9329002d016e02b801d15da00ac681816680af00940bb8815003a19f432e80570026005c89d8b39108a02a202bc01d16a500960098025003a19f457f8017003a2c84a808094803b02fc00e82451645007600e80a7005205dc40987d900b64b4c2cd84770c7a190c11591290aaa02a45aa401d803a027402b802a814f00a46df409d82ee204c3ec810a80b700740d880bf073a016cabd8b2280b705dc40987d900ae052c0bb88130fb200740b18f6e80af540405f403b81b2055200ec01d265202fa00fc3df00ad0076053817710261f6404e801f0076570400e401f803e029c0bb88130e9e02cc8fd822b0ec202fc02d803b0fb2166c01185570b0e28b2059c01f016a08ac05f80a702ee204c01d80b32b8200740118557143d007600e80a6816b508c00f40b3873a02d40e687d9026a173c96980e88077007c01d80a702ee204c10d93da807702fc05980a702ee204c3ec803b013b19e404e403b817e004c00f805501da029c0bb88130e9e008c34a803b23f608ac62f807d082900ee00f80a702ee204c32e81630076287a076c0bf00260b3a074c22b1625007e009801f013501569d18e82803f029c0bb88130fb2042c00980bf02060e5408b80f7014e05dc409865d1d06007c72a828b0662165c10c81190c22132c1218023110e00ec52b401f87be02fc30680e9003e0ccc07684f500aa11747ef858f050e4b8c33c860282330a2c1b34117802603dc053817710261f6405f82cf0217086c2cf4103a23a02fa07bc0a702ee204c3ec814a81db007c32e8177102603b41ef88110f5a19f40118c690076317c1f084f1149e04b42c7851309c6295c2ea914123360fcc33c85331a3a3fa2074c3df1f39015600f860d08ba366402a8d8f015a115205fc013054502f62a68022813f199c2e5409da76e0f7c1f28b9d01d2166a018c031047238a2018cf0b02d6059411c8ed51e623de40188fee80c706640318661013a35ec4fa8bc5156e000c349858704624dac3f087dd1e9e1d0c0798807261606e41ef83e505660d6c5998275061a3844678409d8332018c3308013015605dc0b684ed0cf2204c40e88150daa1f643be802b07be0f945ce865b0b06166c5df8d75156633ac3498ffb0f8d020e2949436800735dc04f8abd0332008c0418d3f000633d461a90eb1402356c27180bd17921a542aa87c722fe04dc34d874300761ddc04e830d26d24ccc18c86af05da07f40f681eb045e55942218942817b066404f852104ca29240118d5b09c62af404190eb017a32ec37e855d2ac902f669f81990046155434a8c3521d60e54a09875d2af632043dd8d7f0c420c9c975853b015f2a1c00c409f8332008c0018c35034e042c2ad40839aee06746bb81990046356c2718521010632ec55e8199004643ac4f1857c810735dc2908a071596000c19a818c8007000c0418abd0ab635da041cd5b0106008c27180af197606042ab8d77034e02f40018a0700fa559404f855d276902f600180af022e2af405f92b706d6040c1e180bd1096020c61940bf9a7e000c5e48117157a027408c8c34815f000c5e483b3186a02bc11b8d3f19022d74358809d017d000e00180f71aed)))) (q (q (ReplayFast.packedGroup 6 0xc0538555016a1a542dc8094800302a4305808314320e544768123299e0dcc09e8000810702a4079406d810e1702011c155296e008a032c06d00c901fe10580aa80db020c1cb801f00fe08dc0a28b31038e3adc03693430a4a05d2041c07f0ed901b60a5806c80ff007c1cb808300fe536400b80919042004a041d13700c901fe00f860928fd018600f801701ce0182036c5df09aa057c11c905a80cb007c00b4061803e02b201ac695024d007e9fc8061003e0e5c736815102fe19e419780d7000600d42c38e93256e1a943f6855d0c221ff491f80e32a1a023a030c01f18020a2433c809080b70234808404d82061a4c27187c70fea02aa00fc04d00b60a2493a801e80b701341429275006a026c1cb805b00c205441c586530d490186354800304ea01842b78c95127d0186081805d8b0e1a4c32f87c713aa112c02e405b809a09d400180350b0e1a4c04d865f0c2217a43f787eb00b6054402e85550eb90176078876301d1016e00180350b0e013413a86110bd21fbc8bf809b072e0e2c192869f058a4212026c397071a0e240c581510cb2194c35380870e42170201ac2a1072e069c012860b11da02e450c828d00ba048c2eb93a31c8e019490583730002428c77c82eb04024824733804d00fe0342009c0130e620064001838f006a055c2e640358bae004c0018019008e057c11c806726720c2c03687e1146e1cb41de924504de497c53093fd02c5004e0018013006a00641c78205025d00d600c8585011e04bc05494cf004a02c403d8f8b2b3e157495b803e8027175c00c838f018e004c1c78003003216140af9339006a175c03687d90ffa08e406385cd00ce0c2ca6a8a3702da05ac04140358006016ca5780468027000c0af93390fae08e42c283b30c2202a49fe8ff5006a011c009807a806b000c0af93390fc21cb411c803500da058430c8f7d02d601840e98e39152e03f40bd40c78bae057c1404083810600640b980c70a5610fc0af82f902cd031e9179399248a031c29586de82e74914946412f81ce04bc02b41718b72000a0b6c19101d504be054874b0e6205c205ec0bd02aa04bcac341698e4e05d2040c08102a904a600e84fc8207155406540bf803a02f2049c057013602d40b680eb012602fc08181310d2e04a48f380a9030205a2081c16d01d6015c04d80b50d2e04a43dd802b0aba04c405481812b52040a049c09302da015c0b8c09b016a060407594cf08ee000c08184e3160505b6098809b016a1a5c015805701521cc40c080bf0206138c34d86fd0ed215740b4ca59256e02ca03bc40b00ed01ce205807280f3102c03c41198816046208bc40b022d04b61f9812c8047153c01141558aa6008a0a9c573004505460c980228077286401d40df8946037a09dc12f03b902de0b480b68257099c97241278cbe354a06bd0f70d6d034693a85fe819303fc06b40b79042324204dc395223a04c400180eb118e00940cc80230896026c00c86131d85026e07588c7004a0664011844b0006026c44888c7004a03ac0cc802321d64ee4081855d24b9026e2aa8093834a008a031c00321d64572015c127012600ac01280630136000c06489f100ad018e05b8062805700ac0318609128e01f205bc5570151024e01580632652024c00b402b824e000c1f0812d01a2006403186990332008c2ab80c10056015c2718231016e252c308832727fa00a2068c0d1024f018c0cc815281a3034401185570c1a04ec34f40d18332018e001816d003205540938063265205446e380ae80c705b400c8155024e0f8409593b7015a08c499c87e10eae47ec1a0815101a2018a0b6c00302da02b4093812b123a00940aa8587046216743f0875700c60d020b6c12726520544093812b02aa0ca448e8025015e27ac0014167a0ae40d42d2905e8027085401f40038026000a044c013011104f6009813c82c7004c0c3406d802601b2006c013001902c600980b08177004c05d4019802600620afc01310910566009954082af004c9f94155802630ba0a9c013153905460098cb48297004c6554149802634aa0a1c013173504ee0098a848267004c3a4412b80264faa093c013264d049600989ee8233004c28c41178026146a086c01318d5042e0098ca2820b004c6aa41038026307207bc01319e103c60098c6081db004c5d540eb80263042074c0131a51038e0098cd48197004c69c40c9802628ba061c013156d03060098a42817f004c5fc40b580262fa2059c01317b102be0098b56815b004c5e240ab802631f2053c013193902860098b8c813f004c4b3409d80262e0a04dc01314ed02560098b14811f004c59e407b80262d1a033c01316f1016e0098ada80af004c52d404780262bca01fc013160900ae0098aa68053004c53640258026000c5b080cb1af6004c0148cf908ee00940158cbf046e321ca6f801902d23242015c0130332009423b837523f61d4c3a687dd0f7602848b380ae8053004c6bd80130332008c015847700520094560855727fa1844a4486610076530c5e6403ba7fa2f6c0cc832f0cf22902015c0131af6004c64380030332008c0128ac10aae522423b86610d361d5c7f84029802635ec00981990046357c2718013004a2b040cc80230aae32fc0c084771a56198408686fd23ce157452c92b7190d00960098d7b0ab6004c0cc802308ee) (ReplayFast.packedGroup 6 0x202fc0350635014e01a8b1e80a31a24000404d8d1e0002023c5270001002e005805280830dbc000400b8002002c0028045008e0dbc00085d3008a1a1c0b080651f0a3ff407e81d3008238b40264041806a41ac18d804115ee0b1a020c03520d60c6c07e8ad92416017c028804100e61b0c36391f300ce0af415c869e80cf420c32c82a120c6570c0fe82ed2c2a09f413f8fcb0bc2151c2a58a6121fe4242032c0010ba60114343805f1c463da49c78451263e098c8228f911102434417080411d5201cc361814f2606128486483d92199018e27c931e80a340bc7119044808f002c0238051000209a42e9805d1f5e288c5ea4061806a0c6c11c904480a3011c134800b00c1011e00085d30016011c02880618b9e1ff431a405195de2bb44a79338808f014438e86c5008d014600081fb008201143448051046a0a8404c4051802a002c31a90ab0ffd002e000806104d603fc291806300f21b243da800b022e4162005c03500160a84028823114e5002e000806104d6001403181450a4616041f08cc101fe01e436191bf0d8a1c74338812b03f601048f98147060621cc11a800b1992101c34a81cb003a085c6d440638002011400292f703f2086c291806104d603fc03c836f0d8616048df92b90b42022c2e6813080c300140308001008a3da497b820d0c364e8c84986870035018607f800500a6017427c804d800201140b085d30d0e148c98f841f205e423c8448f850082140c026405d8b8e0002029d4070001002e59a94b304650016000800b0a465104000800b0a4613f47ae8045083e3d441b780050a0613fc789958d1ebd0016000803500160f8429184fd0ca2195432c83e30ba60174002804506de014c7a184371bce3d7408c87b50d922b9407282d31e65014e04693771c46014c734405d8002002c29184371bce03d401e8f5d00e61b243da8116801700040228f610d12046c02e8f51000e379c785914702ca3cac00280d91e26140c09484fd098e13c4707800b1e3d01768a08001023e3d8202bc03501990136039935f0231011e0208076808b26fc0004043a29e000200bc3952af6447427e86591fd6089c0ba801726860a1414c403f806e2ccc5c54011a552004200ac001002a04c200fc01f14dd00ee0678d0a806b50f4000402b80da1a9a014cb531a6a06447cf40258c9e194c8a5401980021a2c3398068802700540004011a2ae02fa001d17521561d4c3ff87dd0c5a166c308919e8003000c00880190026000401a802b080d000600083e10022004c8a085d5003200a4085812d1b6e19ac00180b50b0a197c01285a70fca1f643a787d5020200aa012c09f0002184c012807d01e500460088013006b44ec000401180020f8400880030052197c0158149100e1f749698024805300049948012802f19641c44013802e00043988029004a000c009947f005630da009c013071e00a401280010e62057c001936b0fc21d5c04b401380520094000873102be000c1f0936b0fc21d5c00986771a4608e42ef903d06820562014c00107c20044009401f87c626e2009c0130bae0004398815f047204c400c80030b0a0004398859d0fc21d5c1f091fb07be101482b812d011208dc085400d83460552000c00d003e00940018001015215540314001800203ac4f8808e803f04c4000800d004a02bc4f88002801b000c0068001003e04c2006c821001a540401490eb012500a6006800106520064a80802b015200ec194869700f619ac2718fbd0005007e6e080ae801b000400b800d0652024405680030d9600647ed807e801b024409840018002007c00680ed01d6023c01486430c8e51ac3a987dd1cf2000a014c0650056005c006808f01d603b411b804501e1003600b823700ca00ac0068047007e00a4a59838f015d00a634a80a9015d003600b8065006a003401486470d2600944108019007727840014029846e00a40af803a8053198411186af00560114014403b8cc201840608141013900360988017046e02cca1580350086031400c8e230492019401d8a0b001a365c03386af00ad010e33b8c41016e010c96b80f88077019c0998046806b0c0ca158142803f0004053801f016a028404a822322be000a00fc555010500060008025003e029c07986930152155405a81710129007e012809b003e1984015803528560c5401d80190626194c07d8e108077026c00f82fd2ac650ac18b81cf005619dc35386a51442079c0a98e4904ea01740014035804a013401d801f013600ac34980870136007c330802b0d261a6c3ab88070fe220943e188eb01e202ac225803512223b14308855d27720062055c0a901750136012803b016202e4082801f01361a4c33080b10172013405584e328ee06a406140ab805604d409485250296437c0d980c2809b007c04d802b0d26198441280b101721a6c3ab877d0f861e7c09a812501ee030c05592db07720eec09c8137074e0ea4188804d025214940a58471088a11240ad822100050136330804d1222162c2c6855f02b502e609a801f005602a4225800313aa09d4290956904ca196467d40b1803e026c015869301d203c433780cb033e000a01dc01f0136198401580250d2600ec40387dd0006167c11580ae810f52cc086403588963e9404d40018002021c30593f911da00640158eaf043600d400140878002)) (q (ReplayFast.packedGroup 5 0x25406e80d9006617040ae8155001e11ec0054019802203647d0400d80123fac306823900123fac304860d01b6004414d808909960032008c0091fd6025434e802f0066008441c8079006e2ccc595865b0022134403a8f070115004624481148013002412c8021006e00bc5ce809c8013002406c84f902d1003611c802f0066008441c809b010636f410c4009805e008401b93f71666002434f809100fd002e01981150f2e051400640098086022401980d902ba003c09a801300f200dc010802f27ee2ccc015800b1072036c004901b0c223db48ac8217015600449f280810046037c4da830303e220043a9401181ba036406d805b259d002e06e95f8800b001401d8b98800b2e24685800700d5000e3d78003000a01140b7800b02d6006403d81310cc2016400e806509f200b402b80550c1a215413c8325028a004419e87530fba279c974802900d100760028059008a002c0b5816f003201ec00181610082014c27c802d028a38b434f80572642007202bceb1006a018200ec1f101e601fc04d95310ea61d3c02a80a70d7a1ddc41c801d2035014e0028045001605ac0b78062803b184400e939b0dd5007602b886518c500466c68dbb000e36d2001c045000a05bc2c0800b02d6006403d80150cc204fc0a2804115fa014c5148b41064e23ac3a9874d0eae45fc3ce86bd0eb2443c0a68ad3010e0074008800319822cdc434847104a618b431a8d8d1b42126c17480c88007227403893290bb22d4c8d2800301e5021e34a855701462d4a040c081017901960058045000a05ac031c5d90031002e002804502d6002c0028063015a37ea031c00b00c6004c0368e7b00ca39f404380af1cde140c5a040658a022d02031c00b000a018c0548064815f12c49464065815a37ec0328e1c815b0584022406580da390c032808709664a32032ce7b1cde10fc28180650232041c3d88249045256fa054c00502d60112031c045000a05ac002800b008a3da40568e7f00f6019403180451c364e3c0058e5700da39ec1f0800506ae37ec05780e101b603bc12b94d71cde140c02c80a917464bf416a40af808a001427c8f3c815b011402080871c4500d601a94ba815700d46dc4055806a0152054c03515c9000610e8000814f044c00040a18276000204fd49d0001003e01a800e813b0b6c000409b9652000204cc0351bb9025e7848000812b00d49c94093aa5a0002048d5070001023e01a94b8811b478c000408ba8720002044d4410001021e8d180008107462c000407f806a0e7a03ec691000101ee343800080f319cc00040778ce20002036c523000101a601a8cea80cf00d419040658ba6) (q (ReplayFast.packedGroup 4 0x1600a805d00ee003ca988005009e0f9c00495ae800b017403b95310022003c0098047000200b404f809b104201541a880a70b2205d42e8801b026a3efc0a284f90c4e00244ad93af001a019c16a832501420014025833d02aa45fc0438a288023027c2ec800f80ba004c03b806d07c2024c21b800100aa007c019835102ea04d40a2800f01e63304810400f8026003c115845719320472007c05d002643cc03487530d7a01dc042400d905a01640058e2d01320b5437782170071002e03d8044800f014402240018002004c75840018472000400980348003002c000804700be411c82180cf000e01844118e288017000404f91410b664aa40464001813e10dc20f809f085e0114009803500be011c11c8eb1208e045c3da86c9208638a41f0809f008201849bc83dd1eae01cc27f803d00023b544808a0a80130f8402380088003412404b958d0002009a004c0d515960024006800b0251003600481110b020364084810f00de3fac235800d0d3a183400784fd039a194479f804d04720044758844680231ae4018808f1475003e00484f9001e05ac012804c801f00240b5807c801b022406c8009021200dc0888feb0916037402485810b8221dc2ec400b82d6010a004c0890bb20064004808900f201340458013001a0cc432c80111fd6) (ReplayFast.packedGroup 1 0x27c00280030002015400f8021007d000e003805d000201540028017026a4ca4005801309aa000c09880a501a60c940c881211a69)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35217 : (runProg 6 (evenMask 217) (s35217,get4 s35217 0) p35217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h80 h84 h90 h95 h98 h106 h107 h110 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R (R Z7421 u52 52) u80 80),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4685 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z5359 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2767 u125 125),(R Z6764 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4134 u84 84),(R Z7596 u28 28),(R Z190 u84 84)⟩,⟨Z1047,(R Z4985 u114 114),Z1047,Z1047⟩,⟨(R u98 Z1957 98),(R Z5497 u114 114),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6878,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4286 u48 48) u90 90),(R Z7844 u52 52),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5097 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R (R Z5673 u48 48) u107 107),Z2196,Z2196⟩,⟨Z3446,Z7017,Z3446,Z3446⟩⟩,⟨⟨Z609,Z4450,Z609,Z609⟩,⟨(R Z1472 u30 30),Z5218,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z5864,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7479 u80 80),(R u65 Z22 65)⟩,⟨Z873,(R Z4909 u84 84),Z873,Z873⟩,⟨(R u98 Z1848 98),(R (R Z5391 u90 90) u114 114),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2865 127),(R Z6790 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z269,(R (R Z4166 u84 84) u114 114),(R Z7641 u52 52),Z269⟩,⟨Z1076,(R (R Z5023 u107 107) u114 114),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5554 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3254 127),Z6896,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5121 u84 84) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5703,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3500,Z7064,Z3500,Z3500⟩⟩,⟨⟨Z649,(R Z4526 u48 48),Z649,Z649⟩,⟨Z1554,(R Z5252 u114 114),Z1554,Z1554⟩,⟨Z2613,Z6383,Z2613,Z2613⟩,⟨Z3679,Z7274,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R Z7513 u95 95),(R u1 Z38 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4933,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4203,Z7713,(R u7 Z302 7)⟩,⟨Z1108,Z5052,Z1108,Z1108⟩,⟨(R u56 Z2046 56),(R Z5589 u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3341,Z6931,Z3341,Z3341⟩⟩,⟨⟨(R u106 Z473 106),(R Z4348 u114 114),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5158 u48 48) u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2320,Z5745,Z2320,Z2320⟩,⟨Z3533,Z7112,Z3533,Z3533⟩⟩,⟨⟨Z684,(R Z4603 u107 107),Z684,Z684⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z5293 u48 48),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2656,Z6713,Z2656,Z2656⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4098 u114 114),(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z4957 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,Z5462,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R Z7759 u28 28),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5075 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z5625 u48 48),Z2083,Z2083⟩,⟨Z3386,Z6965,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z575 76),Z4407,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1388 u95 95),(R Z5188 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2423 u48 48),(R (R Z5817 u48 48) u114 114),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3591,(R Z7165 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4650 u48 48) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5332 u90 90),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2719,Z6735,Z2719,Z2719⟩,⟨Z3783,(R (R Z7360 u28 28) u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7439 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4695,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5366 u48 48) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2806 126),Z6768,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4139 u84 84),Z7613,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z4993 u107 107),Z1054,Z1054⟩,⟨(R u98 Z1969 98),Z5509,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3117,(R Z6883 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4290 u90 90) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R Z5104 u84 84),Z1193,Z1193⟩,⟨Z2206,(R Z5680 u48 48),Z2206,Z2206⟩,⟨Z3455,Z7026,Z3455,Z3455⟩⟩,⟨⟨Z625,Z4463,Z625,Z625⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5229 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u57 Z2518 57),(R Z5971 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7225 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7491 u28 28),(R u65 Z26 65)⟩,⟨Z878,(R (R Z4914 u48 48) u84 84),Z878,Z878⟩,⟨Z1852,(R (R (R Z5397 u48 48) u90 90) u114 114),Z1852,Z1852⟩,⟨(R Z2874 u120 120),Z6795,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z287,(R Z4171 u84 84),Z7673,Z287⟩,⟨Z1088,(R Z5029 u48 48),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5561,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z6900,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5130 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R Z5723 u107 107),Z2285,Z2285⟩,⟨Z3509,(R (R Z7073 u80 80) u95 95),Z3509,Z3509⟩⟩,⟨⟨Z653,(R Z4532 u114 114),Z653,Z653⟩,⟨Z1559,(R Z5261 u48 48),Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z6475,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R Z7288 u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u90 90),Z7519,(R u65 Z62 65)⟩,⟨Z926,(R Z4939 u90 90),Z926,Z926⟩,⟨Z1877,(R Z5437 u114 114),Z1877,Z1877⟩,⟨(R u57 Z2945 57),Z6818,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4219 u107 107),Z7718,(R u7 Z308 7)⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨Z2058,Z5594,Z2058,Z2058⟩,⟨Z3355,(R (R Z6937 u80 80) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z484 106),Z4354,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1358,(R (R Z5165 u48 48) u84 84),Z1358,Z1358⟩,⟨Z2336,(R Z5791 u107 107),Z2336,Z2336⟩,⟨Z3548,(R Z7132 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4615 u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1678 1),(R Z5301 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2661,Z6717,Z2661,Z2661⟩,⟨Z3750,Z7326,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,Z7581,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z4961,Z973,Z973⟩,⟨Z1923,(R Z5477 u107 107),Z1923,Z1923⟩,⟨(R u57 Z3022 57),(R Z6847 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4259 u90 90),(R (R Z7768 u28 28) u52 52),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z5630,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z582 76),Z4422,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1393 u95 95),(R Z5196 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 Z2430 127),(R Z5824 u114 114),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3596,(R Z7179 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R Z4655 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5338 u90 90),Z1765,Z1765⟩,⟨(R Z2741 u54 54),Z6744,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3789,(R Z7381 u52 52),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R (R Z7449 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5371 u90 90),Z1827,Z1827⟩,⟨Z2825,Z6775,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4147 u84 84),Z7624,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,Z4997,Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z5524,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3123 u122 122) u128 128),Z6887,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4295 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1202 56),(R (R Z5109 u84 84) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨Z3470,Z7042,Z3470,Z3470⟩⟩,⟨⟨Z632,(R Z4487 u48 48),Z632,Z632⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5238 u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2547 121),Z6029,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z7243,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7497,(R u65 Z30 65)⟩,⟨Z882,(R Z4921 u90 90),Z882,Z882⟩,⟨(R u98 Z1857 98),(R (R Z5403 u90 90) u114 114),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6800,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4182 u84 84),(R Z7693 u28 28),Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z5034,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5567 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4335 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5134 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z5728,Z2295,Z2295⟩,⟨Z3519,Z7084,Z3519,Z3519⟩⟩,⟨⟨Z659,Z4547,Z659,Z659⟩,⟨(R Z1579 u63 63),(R Z5280 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2644,(R (R Z6563 u28 28) u52 52),Z2644,Z2644⟩,⟨Z3725,(R (R Z7298 u80 80) u95 95),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R (R Z7537 u52 52) u95 95),(R u65 Z66 65)⟩,⟨Z941,(R Z4944 u90 90),Z941,Z941⟩,⟨Z1897,(R Z5447 u48 48),Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z6830 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4225 u48 48),Z7726,(R u7 Z316 7)⟩,⟨Z1119,(R Z5065 u84 84),Z1119,Z1119⟩,⟨Z2071,(R Z5601 u48 48),Z2071,Z2071⟩,⟨Z3373,(R Z6942 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),Z4370,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5797 u48 48) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,Z7153,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4627 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5318 u90 90) u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2665,Z6724,Z2665,Z2665⟩,⟨Z3756,(R Z7334 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4123 u84 84),Z7587,(R Z162 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4972 u48 48),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5483,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6865,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4266 u90 90),(R (R Z7780 u52 52) u95 95),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5636 u48 48),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3424,Z6988,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z592 76),(R Z4436 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),(R (R Z5201 u48 48) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 Z2441 127),Z5833,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3611,(R Z7198 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4666 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1771,(R Z5344 u90 90),Z1771,Z1771⟩,⟨Z2749,Z6750,Z2749,Z2749⟩,⟨Z3806,(R Z7404 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R (R Z7459 u52 52) u80 80) u95 95),(R u1 Z18 1)⟩,⟨Z859,(R Z4904 u84 84),Z859,Z859⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5385 u90 90) u107 107),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u56 Z2831 56),(R Z6782 u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z264,(R (R Z4162 u48 48) u84 84),(R Z7633 u28 28),Z264⟩,⟨Z1072,(R Z5006 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z5535 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3182 62),(R Z6891 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4300 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5116 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5693 u114 114),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3475,Z7056,Z3475,Z3475⟩⟩,⟨⟨Z641,Z4499,Z641,Z641⟩,⟨(R u126 Z1541 126),Z5243,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u114 114),(R Z6095 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3672,(R Z7250 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3947 u48 48),Z7505,(R u65 Z34 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4929,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1861,(R Z5410 u90 90),Z1861,Z1861⟩,⟨(R u57 Z2936 57),(R Z6804 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,Z4196,(R Z7698 u95 95),Z295⟩,⟨Z1104,(R Z5042 u114 114),Z1104,Z1104⟩,⟨Z2030,(R Z5573 u114 114),Z2030,Z2030⟩,⟨Z3328,(R Z6923 u95 95),Z3328,Z3328⟩⟩,⟨⟨Z457,(R Z4343 u48 48),Z457,Z457⟩,⟨(R Z1282 u90 90),(R (R Z5142 u84 84) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,(R Z5736 u48 48),Z2313,Z2313⟩,⟨Z3527,Z7100,Z3527,Z3527⟩⟩,⟨⟨Z670,(R (R Z4598 u107 107) u114 114),Z670,Z670⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2648,(R Z6667 u52 52),Z2648,Z2648⟩,⟨Z3732,Z7308,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4091,Z7557,(R u98 (R u65 Z70 65) 98)⟩,⟨Z958,(R Z4948 u90 90),Z958,Z958⟩,⟨Z1902,Z5456,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6835,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4229 u114 114),(R Z7749 u28 28),(R u71 Z320 71)⟩,⟨Z1125,(R Z5069 u84 84),Z1125,Z1125⟩,⟨(R Z2079 u120 120),(R (R Z5619 u107 107) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,Z6954,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z525 76),Z4392,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,(R (R Z5178 u84 84) u114 114),Z1376,Z1376⟩,⟨(R u62 Z2368 62),(R (R Z5803 u107 107) u114 114),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5325 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6728,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3776,Z7349,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4127 u84 84) u90 90),(R Z7592 u28 28),(R Z166 u12 12)⟩,⟨Z1038,Z4979,Z1038,Z1038⟩,⟨(R u98 Z1951 98),(R Z5489 u48 48),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6872 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4281 u90 90),(R Z7825 u52 52),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5648,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3430,(R (R Z6999 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z596 76),(R Z4443 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1461,(R Z5206 u90 90),Z1461,Z1461⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5845 u48 48),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3616,Z7204,Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z4675 u114 114),Z811,Z811⟩,⟨Z1790,(R Z5350 u90 90),Z1790,Z1790⟩,⟨Z2758,Z6757,Z2758,Z2758⟩,⟨Z3825,(R (R Z7413 u28 28) u80 80),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7427 u80 80),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4686 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R Z5361 u90 90),Z1814,Z1814⟩,⟨(R Z2769 u125 125),Z6765,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z194,(R Z4135 u84 84),(R Z7600 u95 95),Z194⟩,⟨Z1049,Z4986,Z1049,Z1049⟩,⟨(R u98 Z1962 98),Z5499,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6879 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4287 u48 48) u90 90),(R Z7851 u52 52),(R u7 Z342 7)⟩,⟨Z1182,(R Z5098 u84 84),Z1182,Z1182⟩,⟨Z2198,(R (R Z5674 u107 107) u114 114),Z2198,Z2198⟩,⟨Z3447,Z7018,Z3447,Z3447⟩⟩,⟨⟨Z615,Z4451,Z615,Z615⟩,⟨Z1479,Z5220,Z1479,Z1479⟩,⟨Z2507,Z5957,Z2507,Z2507⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7484 u52 52) u80 80),(R u65 Z23 65)⟩,⟨Z875,(R Z4910 u84 84),Z875,Z875⟩,⟨Z1849,(R Z5392 u90 90),Z1849,Z1849⟩,⟨(R u127 Z2866 127),(R (R Z6791 u52 52) u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z270,(R (R Z4167 u84 84) u114 114),(R (R Z7650 u28 28) u52 52),Z270⟩,⟨Z1077,(R Z5024 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5557 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6897,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4316,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5123 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 Z2282 106),(R (R Z5718 u48 48) u107 107),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3501,Z7065,Z3501,Z3501⟩⟩,⟨⟨Z650,(R Z4527 u48 48),Z650,Z650⟩,⟨Z1555,Z5256,Z1555,Z1555⟩,⟨Z2625,(R Z6395 u52 52),Z2625,Z2625⟩,⟨Z3689,(R Z7276 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4057 u90 90),Z7515,(R u1 Z40 1)⟩,⟨Z917,Z4935,Z917,Z917⟩,⟨Z1873,Z5431,Z1873,Z1873⟩,⟨(R u57 Z2942 57),Z6813,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4207,Z7714,(R u7 Z304 7)⟩,⟨Z1109,(R (R Z5057 u84 84) u90 90),Z1109,Z1109⟩,⟨(R u56 Z2049 56),Z5590,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3351,(R Z6932 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),Z4350,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1341,Z1341⟩,⟨Z2321,Z5748,Z2321,Z2321⟩,⟨Z3534,Z7123,Z3534,Z3534⟩⟩,⟨⟨Z695,(R Z4607 u107 107),Z695,Z695⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z5294 u48 48),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2657,Z6714,Z2657,Z2657⟩,⟨Z3739,(R Z7318 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4100 u114 114),Z7573,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z4958,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z5474 u48 48) u107 107),Z1919,Z1919⟩,⟨Z3018,(R Z6843 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R (R Z7761 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z5626 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z6966,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z576 76),Z4408,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1389 u95 95),(R Z5193 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z5819 u48 48),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4651 u48 48) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5333 u48 48) u90 90),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2735,(R Z6739 u95 95),Z2735,Z2735⟩,⟨Z3784,(R Z7364 u95 95),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R Z7440 u80 80),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4696,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5367 u90 90) u114 114),Z1818,Z1818⟩,⟨(R u126 Z2807 126),(R Z6769 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4140 u84 84),Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z4994,Z1056,Z1056⟩,⟨(R Z1974 u110 110),(R Z5512 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6884,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4291 u90 90) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1195 56),(R (R Z5106 u84 84) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2207,(R Z5681 u114 114),Z2207,Z2207⟩,⟨Z3456,(R Z7038 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z628,(R Z4478 u107 107),Z628,Z628⟩,⟨(R (R Z1496 u95 95) u125 125),Z5231,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u57 Z2524 57),Z5987,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,(R Z7238 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7492 u95 95),(R u65 Z27 65)⟩,⟨Z879,(R (R Z4915 u84 84) u114 114),Z879,Z879⟩,⟨Z1854,(R (R Z5398 u48 48) u90 90),Z1854,Z1854⟩,⟨(R u56 Z2888 56),(R Z6796 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z288,(R Z4172 u84 84),(R (R Z7688 u28 28) u95 95),Z288⟩,⟨(R Z1097 u30 30),(R Z5030 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2016 71),Z5562,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z6911,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5131 u48 48) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2286 76),(R Z5725 u48 48),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3512,(R Z7077 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z654,Z4534,Z654,Z654⟩,⟨Z1574,Z5266,Z1574,Z1574⟩,⟨Z2640,(R Z6487 u52 52),Z2640,Z2640⟩,⟨Z3696,(R Z7293 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R Z7520 u52 52),(R u65 Z63 65)⟩,⟨Z928,(R Z4940 u90 90),Z928,Z928⟩,⟨Z1879,Z5439,Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6819 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4220 u107 107),Z7723,(R u7 Z309 7)⟩,⟨Z1115,(R Z5061 u84 84),Z1115,Z1115⟩,⟨Z2061,Z5596,Z2061,Z2061⟩,⟨Z3357,(R Z6939 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z493,Z4356,Z493,Z493⟩,⟨Z1359,(R (R Z5166 u84 84) u114 114),Z1359,Z1359⟩,⟨Z2339,(R Z5792 u107 107),Z2339,Z2339⟩,⟨Z3550,(R Z7133 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z703 u110 110),(R Z4621 u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5305,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2662,Z6718,Z2662,Z2662⟩,⟨Z3752,Z7327,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,Z7583,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4962,Z976,Z976⟩,⟨Z1924,(R Z5479 u107 107),Z1924,Z1924⟩,⟨(R u57 Z3032 57),(R Z6849 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u90 90),(R Z7776 u95 95),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R (R Z5632 u48 48) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3415,Z6981,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z586 76),Z4423,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),(R Z5197 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2431,(R Z5826 u114 114),Z2431,Z2431⟩,⟨Z3606,Z7181,Z3606,Z3606⟩⟩,⟨⟨Z761,(R Z4658 u48 48),Z761,Z761⟩,⟨Z1767,(R Z5340 u90 90),Z1767,Z1767⟩,⟨(R Z2743 u54 54),Z6745,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3801,(R Z7393 u52 52),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5382 u90 90) u107 107),Z1836,Z1836⟩,⟨(R u56 Z2826 56),(R Z6777 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7625 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,Z4998,Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z5525 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6888,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4297 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1203,(R Z5111 u84 84),Z1203,Z1203⟩,⟨Z2250,(R (R Z5687 u48 48) u114 114),Z2250,Z2250⟩,⟨Z3471,Z7048,Z3471,Z3471⟩⟩,⟨⟨Z635,(R Z4490 u114 114),Z635,Z635⟩,⟨(R u126 Z1530 126),Z5239,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),Z6031,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),Z7498,(R u65 Z31 65)⟩,⟨Z885,Z4925,Z885,Z885⟩,⟨(R u98 Z1858 98),(R (R Z5404 u90 90) u114 114),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6801,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4183 u84 84),(R Z7694 u28 28),Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5036 u48 48) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5568 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨Z436,Z4339,Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5136 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2299,Z5730,Z2299,Z2299⟩,⟨Z3521,Z7090,Z3521,Z3521⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨Z1606,(R Z5283 u107 107),Z1606,Z1606⟩,⟨Z2645,(R (R Z6595 u52 52) u95 95),Z2645,Z2645⟩,⟨Z3727,(R Z7300 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,Z7547,(R u65 Z67 65)⟩,⟨Z942,(R (R Z4945 u48 48) u90 90),Z942,Z942⟩,⟨Z1898,(R Z5448 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4226 u48 48),(R Z7728 u52 52),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5066 u48 48) u84 84),Z1121,Z1121⟩,⟨Z2074,(R Z5602 u114 114),Z2074,Z2074⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩,⟨⟨(R Z518 u12 12),Z4371,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R (R (R Z5172 u48 48) u84 84) u114 114),Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5798 u48 48) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R Z4628 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5320 u48 48) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z6725,Z2700,Z2700⟩,⟨Z3757,Z7337,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4124 u84 84),(R (R Z7588 u28 28) u95 95),(R Z163 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4973 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1948 u54 54),Z5484,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u121 Z3046 121),(R Z6867 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R Z4278 u90 90) u107 107),(R Z7787 u95 95),Z334⟩,⟨(R u7 Z1148 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5639 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z6990 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4438,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5202 u90 90) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2443 127),(R (R Z5838 u48 48) u114 114),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3613,(R (R Z7200 u52 52) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z782 u48 48),(R Z4667 u48 48),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1773,(R (R Z5345 u48 48) u90 90),Z1773,Z1773⟩,⟨Z2751,Z6751,Z2751,Z2751⟩,⟨Z3822,(R Z7406 u80 80),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R Z7470 u80 80),(R u65 Z19 65)⟩,⟨Z864,(R (R Z4905 u84 84) u90 90),Z864,Z864⟩,⟨(R u98 Z1845 98),(R (R Z5386 u90 90) u107 107),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2851 u63 63),(R Z6786 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z265,(R (R Z4163 u48 48) u84 84),Z7636,Z265⟩,⟨Z1073,Z5008,Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R Z5536 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6892 u95 95),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5118 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z5694 u114 114),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3488,(R Z7059 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z644,Z4506,Z644,Z644⟩,⟨(R u126 Z1542 126),Z5245,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R Z6227 u52 52),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,⟨Z3674,(R (R Z7255 u28 28) u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u84 84),Z7508,Z35⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4930 u48 48),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1863,(R Z5413 u90 90),Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z6806,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,Z4199,(R Z7701 u95 95),Z296⟩,⟨Z1105,(R Z5043 u114 114),Z1105,Z1105⟩,⟨(R u56 Z2033 56),(R Z5575 u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3333,Z6925,Z3333,Z3333⟩⟩,⟨⟨(R Z461 u12 12),(R Z4345 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5144 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2316,(R Z5738 u114 114),Z2316,Z2316⟩,⟨Z3528,Z7102,Z3528,Z3528⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4599 u107 107) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5288,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6675,Z2649,Z2649⟩,⟨Z3733,Z7309,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4092,(R Z7559 u52 52),(R u98 (R u65 Z71 65) 98)⟩,⟨Z961,(R Z4950 u90 90),Z961,Z961⟩,⟨Z1903,(R Z5457 u48 48),Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6837 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4231 u114 114),(R Z7750 u28 28),(R u71 Z321 71)⟩,⟨Z1126,(R Z5071 u84 84),Z1126,Z1126⟩,⟨(R Z2080 u120 120),(R Z5620 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩,⟨⟨Z531,(R Z4394 u48 48),Z531,Z531⟩,⟨Z1377,(R (R Z5179 u84 84) u114 114),Z1377,Z1377⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z5805 u107 107) u114 114),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3574,(R Z7161 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z4643,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5328 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6731,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3778,(R (R Z7353 u28 28) u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4128 u84 84) u90 90),(R Z7593 u28 28),(R u76 Z178 76)⟩,⟨Z1041,Z4980,Z1041,Z1041⟩,⟨Z1953,(R Z5490 u48 48),Z1953,Z1953⟩,⟨(R u121 Z3059 121),Z6874,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R Z7828 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5094 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5655,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3441,(R Z7003 u95 95),Z3441,Z3441⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4446 u114 114),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1469 u30 30),(R Z5213 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5848 u48 48),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3617,Z7211,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),(R Z4676 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5355 u90 90),Z1791,Z1791⟩,⟨Z2761,Z6759,Z2761,Z2761⟩,⟨Z3826,(R Z7416 u80 80),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7428 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4687 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),(R (R Z5364 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2770 u125 125),Z6766,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4136 u84 84),(R Z7601 u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z4989,Z1051,Z1051⟩,⟨(R u98 Z1963 98),Z5501,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6880,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4288 u48 48) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1187,(R Z5100 u84 84),Z1187,Z1187⟩,⟨Z2200,(R Z5675 u107 107),Z2200,Z2200⟩,⟨Z3451,(R Z7020 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z620,Z4455,Z620,Z620⟩,⟨Z1481,Z5223,Z1481,Z1481⟩,⟨(R u57 Z2509 57),Z5959,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7222,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3874,Z7489,(R u65 Z24 65)⟩,⟨Z876,(R (R Z4912 u84 84) u107 107),Z876,Z876⟩,⟨Z1850,(R Z5393 u90 90),Z1850,Z1850⟩,⟨(R u127 Z2868 127),Z6793,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z271,(R (R Z4168 u84 84) u114 114),(R Z7654 u95 95),Z271⟩,⟨Z1079,(R Z5025 u107 107),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5559 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z6898,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4318,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5125 u84 84),Z1235,Z1235⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z5719 u107 107) u114 114),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3503,(R Z7068 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z651,(R Z4530 u114 114),Z651,Z651⟩,⟨Z1556,(R Z5259 u107 107),Z1556,Z1556⟩,⟨Z2632,Z6407,Z2632,Z2632⟩,⟨Z3690,Z7283,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u90 90),Z7517,(R u1 Z41 1)⟩,⟨Z919,(R Z4937 u90 90),Z919,Z919⟩,⟨Z1874,(R Z5434 u107 107),Z1874,Z1874⟩,⟨(R u57 Z2943 57),Z6814,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,(R Z7716 u52 52),(R u7 Z305 7)⟩,⟨Z1112,(R Z5058 u84 84),Z1112,Z1112⟩,⟨(R Z2052 u48 48),(R Z5591 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,(R Z6934 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4351,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1352,(R (R Z5160 u84 84) u107 107),Z1352,Z1352⟩,⟨Z2332,(R (R Z5789 u48 48) u107 107),Z2332,Z2332⟩,⟨Z3545,(R Z7126 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4608 u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1659,(R Z5296 u48 48),Z1659,Z1659⟩,⟨Z2658,Z6715,Z2658,Z2658⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z4959 u48 48),Z969,Z969⟩,⟨Z1920,(R (R Z5475 u107 107) u114 114),Z1920,Z1920⟩,⟨(R u57 Z3020 57),(R Z6844 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4254 u90 90),(R (R Z7764 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z5627,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z6975,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z580 76),Z4415,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1390 u95 95),(R Z5194 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5821 u48 48),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3594,Z7174,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4652 u48 48) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z5334 u90 90) u114 114),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2738,Z6741,Z2738,Z2738⟩,⟨Z3786,Z7377,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R (R Z7442 u52 52) u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4701,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5368 u90 90),Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R Z6770 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4142 u84 84),(R Z7616 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z4995 u48 48),Z1058,Z1058⟩,⟨Z1977,Z5513,Z1977,Z1977⟩,⟨(R (R Z3119 u122 122) u128 128),Z6885,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4292 u90 90) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),(R Z5107 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2209,Z5682,Z2209,Z2209⟩,⟨Z3458,Z7039,Z3458,Z3458⟩⟩,⟨⟨Z629,(R Z4479 u107 107),Z629,Z629⟩,⟨(R (R Z1497 u95 95) u125 125),Z5233,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u57 Z2525 57),Z6011,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3656,Z7241,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,Z7494,(R u65 Z28 65)⟩,⟨Z880,(R Z4917 u84 84),Z880,Z880⟩,⟨(R u98 Z1855 98),(R (R Z5399 u48 48) u90 90),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6797 u95 95),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4174 u84 84),(R Z7690 u28 28),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z5031,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5564,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z6913,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),Z4328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5132 u84 84) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),(R Z5726 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3515,(R Z7079 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z656,Z4535,Z656,Z656⟩,⟨(R Z1577 u63 63),(R (R Z5278 u48 48) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2642,Z6519,Z2642,Z2642⟩,⟨Z3716,(R Z7295 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R Z7527 u28 28),(R u65 Z64 65)⟩,⟨Z938,(R Z4941 u90 90),Z938,Z938⟩,⟨Z1893,(R Z5445 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z6823,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4223,Z7724,(R u7 Z314 7)⟩,⟨Z1116,(R Z5062 u84 84),Z1116,Z1116⟩,⟨Z2067,(R Z5599 u107 107),Z2067,Z2067⟩,⟨Z3359,(R Z6940 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5167 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5794 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3563,(R (R Z7135 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4623 u48 48),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5308,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2663,Z6719,Z2663,Z2663⟩,⟨Z3753,Z7332,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,Z7584,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4964,Z982,Z982⟩,⟨Z1926,(R Z5481 u48 48),Z1926,Z1926⟩,⟨(R u57 Z3033 57),(R Z6852 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4262 u90 90),(R Z7777 u95 95),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5633 u48 48),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3420,Z6985,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z587 76),(R Z4434 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1427,(R (R Z5199 u90 90) u107 107),Z1427,Z1427⟩,⟨(R u127 Z2435 127),Z5828,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3609,Z7184,Z3609,Z3609⟩⟩,⟨⟨Z772,(R Z4659 u48 48),Z772,Z772⟩,⟨Z1768,(R Z5341 u90 90),Z1768,Z1768⟩,⟨(R Z2744 u54 54),(R Z6746 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3803,(R Z7398 u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R (R Z7454 u80 80) u95 95),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u56 Z2828 56),(R Z6779 u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z247,(R Z4159 u84 84),(R Z7628 u52 52),Z247⟩,⟨Z1067,Z5000,Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z5526 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6889,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4298 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1210,(R Z5113 u84 84),Z1210,Z1210⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z5689 u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3472,Z7050,Z3472,Z3472⟩⟩,⟨⟨Z637,(R Z4491 u114 114),Z637,Z637⟩,⟨(R u126 Z1535 126),(R Z5240 u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z6047,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,(R Z7246 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3907,(R Z7499 u52 52),(R u65 Z32 65)⟩,⟨Z887,Z4926,Z887,Z887⟩,⟨(R u98 Z1859 98),(R (R Z5406 u90 90) u114 114),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6802,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4184 u84 84),(R (R Z7695 u28 28) u52 52),Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5038 u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5570 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨Z440,Z4340,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5140 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R (R Z5732 u48 48) u114 114),Z2304,Z2304⟩,⟨Z3522,(R Z7093 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z665,(R (R Z4594 u48 48) u107 107),Z665,Z665⟩,⟨Z1614,(R Z5285 u48 48),Z1614,Z1614⟩,⟨Z2646,Z6635,Z2646,Z2646⟩,⟨Z3729,(R Z7301 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4086 u107 107),Z7548,(R u98 (R u65 Z68 65) 98)⟩,⟨Z943,(R (R Z4946 u90 90) u114 114),Z943,Z943⟩,⟨Z1899,Z5450,Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4227 u48 48),(R Z7732 u52 52),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5067 u84 84) u114 114),Z1123,Z1123⟩,⟨(R Z2077 u120 120),Z5606,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,Z6948,Z3376,Z3376⟩⟩,⟨⟨Z519,(R Z4387 u107 107),Z519,Z519⟩,⟨Z1370,(R (R Z5174 u48 48) u84 84),Z1370,Z1370⟩,⟨(R u62 Z2356 62),(R (R Z5800 u48 48) u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3569,Z7155,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z5321 u90 90) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6726,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3763,Z7346,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4125 u84 84) u90 90),(R Z7590 u28 28),Z164⟩,⟨Z1023,Z4974,Z1023,Z1023⟩,⟨(R (R Z1949 u34 34) u54 54),Z5486,(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u121 Z3048 121),Z6869,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4279 u90 90) u107 107),(R (R Z7792 u52 52) u95 95),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5090 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5641 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z6994 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4439,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1447,(R Z5203 u90 90),Z1447,Z1447⟩,⟨(R Z2449 u107 107),(R (R Z5839 u48 48) u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,Z7202,Z3614,Z3614⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4668 u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1787,(R (R Z5346 u90 90) u114 114),Z1787,Z1787⟩,⟨Z2755,Z6753,Z2755,Z2755⟩,⟨Z3823,(R (R Z7409 u52 52) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7472 u52 52) u80 80),(R u65 Z20 65)⟩,⟨Z866,(R Z4906 u84 84),Z866,Z866⟩,⟨(R u98 Z1846 98),(R (R Z5388 u90 90) u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u127 Z2862 127),(R Z6788 u80 80),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z267,(R (R Z4164 u48 48) u84 84),Z7637,Z267⟩,⟨Z1074,Z5010,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5540,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3208 126),Z6894,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4306 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5119 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u106 Z2279 106),(R Z5696 u114 114),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩,⟨⟨Z646,Z4507,Z646,Z646⟩,⟨(R u126 Z1546 126),Z5250,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6245,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3675,(R (R Z7263 u52 52) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u84 84),(R Z7510 u52 52),(R u1 Z36 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4931 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1864,(R Z5424 u48 48),Z1864,Z1864⟩,⟨(R u57 Z2939 57),Z6807,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,Z4200,(R (R Z7703 u52 52) u95 95),Z297⟩,⟨Z1106,(R Z5045 u114 114),Z1106,Z1106⟩,⟨(R u56 Z2036 56),Z5579,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3335,Z6926,Z3335,Z3335⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4346 u114 114),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5146 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2318,(R Z5739 u114 114),Z2318,Z2318⟩,⟨Z3530,Z7104,Z3530,Z3530⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4600 u107 107) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,Z5290,Z1643,Z1643⟩,⟨Z2651,(R Z6683 u52 52),Z2651,Z2651⟩,⟨Z3735,(R Z7310 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4094 u48 48),(R Z7562 u52 52),Z88⟩,⟨(R Z964 u84 84),Z4954,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5458 u114 114),Z1905,Z1905⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6838,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4235,(R (R Z7752 u28 28) u52 52),(R u71 Z322 71)⟩,⟨Z1127,(R (R Z5073 u84 84) u90 90),Z1127,Z1127⟩,⟨(R Z2081 u120 120),(R Z5621 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,Z6959,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u107 107),(R Z4399 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,(R (R Z5181 u84 84) u114 114),Z1381,Z1381⟩,⟨Z2401,(R Z5809 u107 107),Z2401,Z2401⟩,⟨Z3579,Z7163,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5329 u90 90),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6732,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,(R Z7355 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4130 u84 84),(R Z7594 u28 28),(R u76 Z182 76)⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨Z1954,(R Z5492 u48 48),Z1954,Z1954⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4284 u90 90),(R Z7835 u52 52),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5095 u48 48) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5656 u48 48),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3443,(R Z7004 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4447 u114 114),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1470 u30 30),(R Z5215 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5855 u114 114),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3619,(R Z7213 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4678 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R (R Z5356 u48 48) u90 90),Z1794,Z1794⟩,⟨Z2764,Z6760,Z2764,Z2764⟩,⟨Z3827,(R Z7418 u80 80),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7437 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4688 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5365 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2771 u125 125),Z6767,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4138 u84 84),(R (R Z7603 u52 52) u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z4991,Z1053,Z1053⟩,⟨Z1966,Z5504,Z1966,Z1966⟩,⟨Z3106,(R Z6881 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4289 u90 90) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),(R Z5103 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2204,(R Z5678 u107 107),Z2204,Z2204⟩,⟨Z3454,Z7023,Z3454,Z3454⟩⟩,⟨⟨Z621,Z4462,Z621,Z621⟩,⟨Z1490,Z5227,Z1490,Z1490⟩,⟨(R u57 Z2512 57),(R Z5969 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z7490,(R u65 Z25 65)⟩,⟨Z877,(R Z4913 u84 84),Z877,Z877⟩,⟨Z1851,(R Z5395 u90 90),Z1851,Z1851⟩,⟨(R u127 Z2869 127),Z6794,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z272,(R Z4170 u84 84),Z7668,Z272⟩,⟨Z1082,(R Z5027 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z5560 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z6899 u52 52),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5129 u84 84) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5720 u107 107),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3505,(R Z7070 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z4531 u114 114),Z652,Z652⟩,⟨Z1558,Z5260,Z1558,Z1558⟩,⟨(R Z2634 u52 52),(R Z6443 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7285 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),Z7518,(R u1 Z43 1)⟩,⟨Z922,(R Z4938 u90 90),Z922,Z922⟩,⟨Z1876,Z5435,Z1876,Z1876⟩,⟨(R u57 Z2944 57),(R Z6816 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4218 u107 107),Z7717,(R u7 Z306 7)⟩,⟨Z1113,(R Z5059 u84 84),Z1113,Z1113⟩,⟨Z2057,(R Z5592 u114 114),Z2057,Z2057⟩,⟨Z3353,(R (R Z6936 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4352,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1353,(R (R Z5163 u84 84) u107 107),Z1353,Z1353⟩,⟨Z2334,(R (R Z5790 u107 107) u114 114),Z2334,Z2334⟩,⟨Z3547,(R Z7130 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4614 u107 107),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5298 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R Z6716 u80 80),Z2660,Z2660⟩,⟨Z3742,Z7325,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R Z7579 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z4960 u114 114),Z971,Z971⟩,⟨Z1921,(R Z5476 u107 107),Z1921,Z1921⟩,⟨(R u57 Z3021 57),(R (R Z6846 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4255 u90 90),(R Z7765 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z5628,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z581 76),Z4416,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1392 u95 95),(R Z5195 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2429,(R Z5823 u114 114),Z2429,Z2429⟩,⟨Z3595,(R Z7178 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),(R Z4654 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5336 u90 90),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨(R Z2740 u54 54),Z6743,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3787,Z7378,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7446 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5369 u90 90),Z1825,Z1825⟩,⟨(R (R Z2821 u114 114) u120 120),Z6772,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4144 u84 84),Z7623,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,(R Z4996 u114 114),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z5523 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6886 u80 80),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4294 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1200 56),(R (R Z5108 u48 48) u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2210,Z5683,Z2210,Z2210⟩,⟨Z3469,Z7040,Z3469,Z3469⟩⟩,⟨⟨Z631,(R Z4486 u48 48),Z631,Z631⟩,⟨(R Z1498 u125 125),Z5236,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2544 121),Z6015,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,Z7242,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7496,(R u65 Z29 65)⟩,⟨Z881,(R Z4919 u84 84),Z881,Z881⟩,⟨(R u98 Z1856 98),(R (R Z5401 u48 48) u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6799,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4176 u84 84),(R Z7691 u28 28),Z290⟩,⟨(R Z1099 u54 54),Z5032,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5566 u48 48) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z6915 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4334 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5133 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2288 76),Z5727,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3517,(R (R Z7080 u52 52) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z657,Z4539,Z657,Z657⟩,⟨(R Z1578 u63 63),(R (R Z5279 u107 107) u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2643,(R Z6527 u52 52),Z2643,Z2643⟩,⟨Z3722,(R (R Z7297 u28 28) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4068,(R (R Z7529 u28 28) u52 52),(R u98 (R u65 Z65 65) 98)⟩,⟨Z940,(R (R Z4943 u90 90) u107 107),Z940,Z940⟩,⟨Z1894,Z5446,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4224,(R Z7725 u52 52),(R u7 Z315 7)⟩,⟨Z1118,(R (R Z5064 u84 84) u107 107),Z1118,Z1118⟩,⟨Z2069,Z5600,Z2069,Z2069⟩,⟨Z3372,(R Z6941 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),Z4364,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5168 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5796 u48 48) u107 107) u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3564,(R (R Z7143 u52 52) u95 95),Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z4625 u114 114),Z705,Z705⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5315 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2664,Z6720,Z2664,Z2664⟩,⟨Z3754,(R Z7333 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R Z4122 u84 84),(R Z7586 u52 52),Z141⟩,⟨(R (R Z992 u28 28) u52 52),Z4967,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1928,(R Z5482 u114 114),Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z6864,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R Z7778 u95 95),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5634 u48 48),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3422,Z6986,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z588 76),(R Z4435 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),(R Z5200 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 Z2437 127),Z5830,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3610,(R Z7195 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z779 u12 12),(R Z4665 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1770,(R (R Z5343 u90 90) u107 107),Z1770,Z1770⟩,⟨Z2748,Z6748,Z2748,Z2748⟩,⟨Z3805,(R Z7400 u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R (R Z7456 u80 80) u95 95),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4716,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R (R Z5384 u90 90) u107 107) u114 114),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u56 Z2829 56),(R Z6780 u80 80),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z262,(R Z4160 u84 84),(R Z7632 u52 52),Z262⟩,⟨Z1070,(R Z5005 u48 48),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5530,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6890,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z387,(R Z4299 u90 90),Z387,Z387⟩,⟨Z1222,(R Z5115 u84 84),Z1222,Z1222⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),(R Z5691 u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨Z3473,Z7054,Z3473,Z3473⟩⟩,⟨⟨Z638,Z4495,Z638,Z638⟩,⟨(R u126 Z1536 126),(R Z5241 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),Z6049,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7247,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),(R Z7503 u95 95),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4928 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1860 98),(R Z5408 u90 90),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2934 57),Z6803,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z294,(R Z4191 u90 90),(R Z7696 u28 28),Z294⟩,⟨Z1103,(R Z5040 u48 48),Z1103,Z1103⟩,⟨Z2024,(R Z5572 u114 114),Z2024,Z2024⟩,⟨Z3326,(R Z6922 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z446,(R Z4342 u48 48),Z446,Z446⟩,⟨(R u121 Z1280 121),(R (R Z5141 u48 48) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z5734 u48 48),Z2310,Z2310⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z667,(R (R Z4595 u48 48) u107 107),Z667,Z667⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5286 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6647 u52 52),Z2647,Z2647⟩,⟨Z3730,Z7307,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4087 u107 107),(R Z7550 u52 52),(R u65 Z69 65)⟩,⟨Z954,(R Z4947 u90 90),Z954,Z954⟩,⟨Z1900,Z5452,Z1900,Z1900⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4228 u48 48),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u71 Z319 71)⟩,⟨Z1124,(R Z5068 u84 84),Z1124,Z1124⟩,⟨Z2078,(R (R Z5618 u48 48) u107 107),Z2078,Z2078⟩,⟨Z3378,Z6953,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z522 76),Z4391,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1375,(R (R Z5176 u48 48) u84 84),Z1375,Z1375⟩,⟨(R u62 Z2358 62),(R (R Z5802 u107 107) u114 114),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3570,(R Z7156 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),Z4635,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5323 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6727,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3775,Z7347,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4126 u84 84) u90 90),(R Z7591 u28 28),(R Z165 u12 12)⟩,⟨Z1032,Z4977,Z1032,Z1032⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z5488 u48 48) u114 114),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6870,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4280 u90 90) u107 107),Z7823,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5091 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5645,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3428,(R Z6997 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4442 u48 48),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1458,(R Z5204 u90 90),Z1458,Z1458⟩,⟨Z2485,(R (R Z5841 u48 48) u114 114),Z2485,Z2485⟩,⟨Z3615,Z7203,Z3615,Z3615⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4674 u114 114),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1788,(R Z5348 u90 90),Z1788,Z1788⟩,⟨Z2757,(R Z6755 u95 95),Z2757,Z2757⟩,⟨Z3824,(R Z7412 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7474 u80 80),(R u65 Z21 65)⟩,⟨Z869,(R Z4907 u84 84),Z869,Z869⟩,⟨(R u98 Z1847 98),(R (R Z5390 u48 48) u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2863,(R Z6789 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z268,(R (R Z4165 u84 84) u114 114),Z7639,Z268⟩,⟨Z1075,(R (R Z5022 u48 48) u107 107),Z1075,Z1075⟩,⟨(R u7 Z1996 7),(R (R Z5553 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z6895,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4307 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R (R Z5120 u48 48) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u106 Z2280 106),Z5700,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3498,Z7063,Z3498,Z3498⟩⟩,⟨⟨Z647,Z4524,Z647,Z647⟩,⟨(R Z1547 u90 90),(R Z5251 u48 48),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z6359,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,⟨Z3677,Z7273,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4932,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1869,(R Z5425 u114 114),Z1869,Z1869⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,Z4202,Z7712,Z298⟩,⟨Z1107,Z5049,Z1107,Z1107⟩,⟨(R u56 Z2042 56),Z5582,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3339,(R Z6930 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4347 u114 114),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1312 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2319,(R Z5741 u114 114),Z2319,Z2319⟩,⟨Z3531,(R Z7105 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z683,(R Z4602 u107 107),Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z5292 u48 48) u114 114),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2652,(R Z6711 u52 52),Z2652,Z2652⟩,⟨Z3737,Z7313,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4095 u48 48),(R Z7566 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z4955,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5460,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4239,(R (R Z7757 u28 28) u52 52),(R u71 Z324 71)⟩,⟨Z1128,(R (R Z5074 u84 84) u90 90),Z1128,Z1128⟩,⟨(R Z2082 u120 120),(R Z5623 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z574 76),Z4403,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R Z5185 u84 84),Z1387,Z1387⟩,⟨Z2412,(R Z5812 u107 107),Z2412,Z2412⟩,⟨Z3589,Z7164,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4649 u48 48) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R (R Z5331 u90 90) u107 107),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6733 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3782,(R Z7358 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4131 u84 84),(R (R Z7595 u28 28) u52 52),(R u76 Z185 76)⟩,⟨Z1046,(R Z4984 u48 48),Z1046,Z1046⟩,⟨(R u98 Z1956 98),(R Z5494 u114 114),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6876 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4285 u48 48) u90 90),Z7836,(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5096 u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z5657 u114 114),Z2194,Z2194⟩,⟨Z3445,Z7016,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4448 u114 114),Z599,Z599⟩,⟨(R Z1471 u30 30),(R Z5216 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5858 u114 114),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3620,Z7216,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z821 1),(R Z4679 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1797,(R (R Z5357 u90 90) u114 114),Z1797,Z1797⟩,⟨(R Z2766 u125 125),(R Z6762 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3828,(R Z7419 u80 80),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35217 ok35217)
