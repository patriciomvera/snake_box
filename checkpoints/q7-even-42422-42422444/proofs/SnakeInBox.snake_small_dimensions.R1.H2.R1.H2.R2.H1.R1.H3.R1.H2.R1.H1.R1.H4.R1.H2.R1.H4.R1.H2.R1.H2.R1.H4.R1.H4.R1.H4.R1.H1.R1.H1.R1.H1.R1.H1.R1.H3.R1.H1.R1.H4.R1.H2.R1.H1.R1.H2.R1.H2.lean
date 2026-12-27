import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38508 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 7674737340853250474026) (lf 90117)) (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 8412697198885266473044) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 6051225691885624573972) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 8781587036667273412678) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 17046683688) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 134704671064076) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 8781587009179482718228) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 1144030862645379156) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 8634058105779951190060) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701911) (lf 1103489672254357546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 14227767320) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 9150539933640156676168) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681093) (lf 7231799293808627335180) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244351) (lf 7231916400593078714404) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3359091) (lf 972886382974910512) (lf 1204359)) (node (lf 94569074278532) (lf 8486457122796149047324) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1035947767908483158) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 7231844334202947633172) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 105562176487464) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 1026943867054456872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098997070630109332) (lf 1103496267847827476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 208915397443676) (lf 7674566193072293806102) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 116558232961156) (lf 1117019160485757030) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341483) (lf 900825484362317888) (lf 12819341483) (lf 12819341483)) (node (lf 140202699612367) (lf 16443441336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162395) (lf 118759605092378) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 128649974693912) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 9371954905720602493000) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 828750301761896460) (lf 15504007335) (lf 15504007335)) (node (lf 3211591) (lf 8191210142822503530532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 936857586492899398) (lf 2483134469)) (node (lf 26940786663461) (lf 9150638988642703196188) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 8634103167064992415834) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 7231871355800711905300) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 9371810775139363586092) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554312) (lf 134702523695130) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243271870) (lf 6494019608349008805910) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1261025489527685140) (lf 1053928081825431576) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956079) (lf 8634031095177303195712) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025113761) (lf 118760544362566) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 972868789714862112) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293663) (lf 1144042956669141016) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 15033172054) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876169) (lf 972868788372684812) (lf 1876169) (lf 1876169)) (node (lf 3260753) (lf 828755801064947750) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899151889) (lf 136348502523915) (lf 972891881472655422) (lf 4899151889)) (node (lf 1417261) (lf 981890277923356712) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 9371981942711529554020) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 139649520484396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122060489244874) (lf 1103492970386636836) (lf 122060489244874) (lf 122060489244874)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1116987273641295896) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9150611986836148224064) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7674737335355692335136) (lf 3457325) (lf 3457325))) (node (node (lf 123705863938193) (lf 774704903586414620) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106405347394) (lf 139653010145376) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 129207851638955) (lf 972886380558991372) (lf 129207851638955) (lf 129207851638955)) (node (lf 3490139) (lf 972885282792177702) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 855785096081817648) (lf 155659)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 9371927890719907987540) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291535) (lf 828747003763834900) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 774704906874748956) (lf 8191291228506517274698) (lf 95118293082253)) (node (lf 95119232770189) (lf 1026937269984591912) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 675621316220600340) (lf 51132995624981) (lf 51132995624981)) (node (lf 25233924214) (lf 828747003898052630) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425491) (lf 136348770959446) (lf 5704425491) (lf 5704425491)) (node (lf 16577405079) (lf 8486511174787770613804) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451415) (lf 134702523875376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7305631313796454940698) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 15301640216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194305118384) (lf 1026930672914841672) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 6051225687487578062860) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 972874287541518372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408249) (lf 999917876343980080) (lf 1335435)) (node (lf 1026915284114751620) (lf 981870486714236956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173196812426) (lf 1026943867054456918) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773485231) (lf 8191075026037589147668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187975) (lf 1138728) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1035953265466703912) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1103469879702585366) (lf 47834326425623) (lf 47834326425623)) (node (lf 16376496316) (lf 6272631657866327261206) (lf 16376496316) (lf 16376496316))) (node (node (lf 47830433718291) (lf 1144042956669141003) (lf 47830433718291) (lf 47830433718291)) (node (lf 12752224426) (lf 8633977051981774651456) (lf 12752224426) (lf 12752224426)) (node (lf 1144037465621479582) (lf 118760007491646) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293467) (lf 6125057710773940551712) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 1026940568519524376) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 9371981927318366765128) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 7674566187574735667212) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 8191237164420267802660) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 936859785516154954) (lf 11074117765)) (node (lf 1333091880732508196) (lf 11543085096) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 9150621008329054142554) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 828755799856988180) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 900825483422728203) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8265042159511796252716) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007624) (lf 134702523744288) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162371) (lf 7231916392896497319958) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033204142090) (lf 105557411561496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11732696719620923834398) (lf 1116998268757917760) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709957996704) (lf 134704671572042) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 7305703374689027883040) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777233) (lf 900805692213231644) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 16643981398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 7231916387398939181068) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 972874287675736102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188989885655154692) (lf 9060024344) (lf 8191246189211708604484) (lf 1188989885655154692)) (node (lf 24741897609229) (lf 13422362664) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 9372063008604333998182) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 7674701299961603538964) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 14227767307) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 8486457131592242069548) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 1103478676869480486) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 8191237156723686408214) (lf 3260681) (lf 3260681))) (node (node (lf 10477894764999764770828) (lf 105558888153112) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 7231790286609372577804) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 999917875270238240) (lf 3244337) (lf 3244337))) (node (node (lf 1008894837821505680) (lf 8486276978811053899804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 139653278580836) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062978719843958954) (lf 1071975467966119948) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408225) (lf 972891879862042662) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3162479) (lf 118759605272624) (lf 548883)) (node (lf 6778298403) (lf 119857237147676) (lf 6778298403) (lf 6778298403)) (node (lf 14564335817) (lf 8486529211176512684116) (lf 14564335817) (lf 14564335817)) (node (lf 13503584176538181550126) (lf 7453178241490100633620) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 85770967367708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 125351037157416) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531270608053633044) (lf 1103472078591655956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 8191048005539336503318) (lf 16711884985) (lf 16711884985))) (node (node (lf 1946329093) (lf 1035947770123173978) (lf 1946329093) (lf 1946329093)) (node (lf 16577257623) (lf 9371972904725949218860) (lf 16577257623) (lf 16577257623)) (node (lf 105784551419033653416149022) (lf 1103496269726875696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7453223280784909303834) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1026937269984591896) (lf 2214846491) (lf 2214846491)) (node (lf 869298094524989600) (lf 8265123239698251857992) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808365639) (lf 7010456379322219577356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506497) (lf 891813892295540772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3506553) (lf 118760007991358) (lf 1597603)) (node (lf 56628003282983) (lf 9150566931048665137180) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 1117018059967332438) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 7231862348601457147924) (lf 1958097) (lf 1958097))) (node (node (lf 1302667) (lf 125353654517800) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1144040757645852712) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 134702523662358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 7674584207470803320854) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252047977422454807) (lf 864776894657298456) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12752076954) (lf 12885606464) (lf 12752076954) (lf 12752076954)) (node (lf 1843297) (lf 1103496271069052996) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7305649331493499338784) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 1026943867054456856) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 119860995244116) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 828752500785184780) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 8191246171619522560036) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 999913478834339920) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 1008900880973791272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 8486529217773582450784) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7305703368091958116372) (lf 811059) (lf 811059))) (node (node (lf 401425) (lf 1035933476472012864) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961290) (lf 118757994225696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 8191147084731138834454) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 125351036780568) (lf 10537361555) (lf 10537361555)) (node (lf 12953575583) (lf 8634058116775067467840) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 134705074339934) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 936849888300892192) (lf 3162411) (lf 3162411))) (node (node (lf 87045020344130017658339344) (lf 1008892084880736284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 47833655337027) (lf 126458467762266) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609002) (lf 891813890684928012) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 109960223064088) (lf 8781587035567761784900) (lf 221195)) (node (lf 59926672416781) (lf 14227767336) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 1103466580496564236) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 8191237155624174780436) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 15301640203) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 1008900880974135340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 1103490771497566246) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 8191246163922941165590) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875768844) (lf 1053947873035026456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1441187619047604256) (lf 123158724870216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930162274341) (lf 972858892767887372) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 7453232293481722200100) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453062800) (lf 105563585773596) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177349128326) (lf 136355146301546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 6493929535256949604372) (lf 7315742765) (lf 7315742765)) (node (lf 3539297) (lf 828759099868315690) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7674728336952530599984) (lf 1138821)) (node (lf 3020201989) (lf 128653330300956) (lf 3020201989) (lf 3020201989)) (node (lf 12175328513094792527882) (lf 9150621005030519259220) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 6051252713483388846100) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 1144000076319801372) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 1026940568519524392) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 134702523645972) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 828750302432985110) (lf 1007707) (lf 1007707))) (node (node (lf 117108525670533) (lf 1053965465221333003) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252279607446) (lf 9150638997438796218412) (lf 135252279607446) (lf 135252279607446)) (node (lf 140202833862875) (lf 134703329247300) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 972874286870429722) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1144030862041055256) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 9371927884122838220872) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 7674539165976971395084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195205) (lf 999900283352629284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3375485) (lf 118760410644548) (lf 172037)) (node (lf 1324114368627277863) (lf 8486529180390187106332) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 6375989323) (lf 8412724223781565628506) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 8191093040436098662420) (lf 1941681) (lf 1941681))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 1103496267982045206) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388927) (lf 7305658333195195957270) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619768341) (lf 85767678558232) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 126456722931776) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 999906877670932548) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244321) (lf 6494001599448057430048) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1035953265466703896) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 128657088397396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999717) (lf 972867688861040652) (lf 16711999717) (lf 16711999717)) (node (lf 3342667) (lf 8781587017975575740452) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 7674728344649111994430) (lf 1630343)) (node (lf 15772000427) (lf 1144008871808172072) (lf 15772000427) (lf 15772000427)) (node (lf 12396644407632502259728) (lf 9371981940512506298464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 855785094202769428) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 125355869110316) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 134702523777060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 118759605059606) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 94563771711512) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117039) (lf 9150593972437638709312) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035)) (node (lf 3326251) (lf 7305793446681575456800) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972785569808) (lf 1144000075715117084) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630687899719) (lf 125359358771296) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 999900281742016524) (lf 130307900137643) (lf 130307900137643)) (node (lf 3490135) (lf 1071957877524906022) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1269899) (lf 9060401176) (lf 8191264204709729747014) (lf 1269899)) (node (lf 11068532859376786292748) (lf 15301640232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 8781541973183208931348) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 1144008871808516140) (lf 20669939732) (lf 20669939732)) (node (lf 53332690034775) (lf 118758396878886) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 999917874599149590) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 981894675969933336) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421857) (lf 136352864600136) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134568224772871192612) (lf 6051207673089068548108) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506485) (lf 7231889378995314442276) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 1008922871206690900) (lf 5436416071) (lf 5436416071)) (node (lf 15906726061) (lf 7674521155976508391444) (lf 15906726061) (lf 15906726061)) (node (lf 3457381) (lf 891813892698193962) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 8781541985277836836906) (lf 155653)) (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 8486484175180238897236) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 6125012668180596998164) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887580933094851559428) (lf 136348502523928) (lf 999917877820375110) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 116554004594728) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 1103503963892465676) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 999917874464931860) (lf 2039929) (lf 2039929))) (node (node (lf 945840594210685075) (lf 119855827861590) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16577454265) (lf 9150566939844758159404) (lf 16577454265) (lf 16577454265)) (node (lf 53332690001951) (lf 1103496269324222506) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 828750302701420570) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 704536) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 9371900862525073948744) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 7305586270103599759372) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7305703376888051138596) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3506547) (lf 8781541988576371720240) (lf 1335431)) (node (lf 125355869642914) (lf 8634031075386093895708) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 1053962166686400598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718415) (lf 7305631310497920057364) (lf 17114718415) (lf 17114718415))) (node (node (lf 647215) (lf 109960223064104) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 1035951066443415592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9002984002601856041108) (lf 936830094608564244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 972865490508840982) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 1117019160754192486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341467) (lf 8265042170506912530496) (lf 12819341467) (lf 12819341467)) (node (lf 140202699612319) (lf 134705074077790) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 7674737332057157451802) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 136347495612440) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8634103157169387765832) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 7010483400919983849484) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 7305793448880598712356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 118760544862278) (lf 4630618117)) (node (lf 2751782949) (lf 9371999917527620468764) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 9150612001129799385178) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7305658332095684329492) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 94563771711499) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 109962706092076) (lf 12819243183) (lf 12819243183)) (node (lf 123159866671304) (lf 134704671178778) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204243140798) (lf 828755799991205910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 981890277923536960) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709622460577) (lf 1103503967784779846) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 8191102054232423186464) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732825) (lf 1144050653250650136) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276696404162) (lf 15301640278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711983305) (lf 828755799320117260) (lf 16711983305) (lf 16711983305)) (node (lf 3293521) (lf 972870989140803622) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4899282961) (lf 139647037456395) (lf 7453376426261984362564) (lf 4899282961)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 9150639028225121796196) (lf 15101206735) (lf 15101206735)) (node (lf 135256306630866) (lf 118759605043220) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 954857684774584364) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060489244826) (lf 1103496268921569316) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1144008871808172056) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 8634112159970596012096) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 972886381901168672) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454621) (lf 8043555121041219354652) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854519879) (lf 126459138850916) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1071986469458690250) (lf 972888579582279692) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3277151) (lf 8191237165519779430438) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 882806693846089776) (lf 286731)) (node (lf 1017906985415508131) (lf 9371846795140289593372) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 119311039013061) (lf 8412724220483030745172) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438291503) (lf 7010456383720266088468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049477) (lf 900805696441352220) (lf 999917878088810570) (lf 95118293049477)) (node (lf 130303739125925) (lf 1117009263874179112) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132995510293) (lf 693635714730115092) (lf 51132995510293) (lf 51132995510293)) (node (lf 3080313) (lf 7305604289999667413014) (lf 3080313) (lf 3080313))) (node (node (lf 1946361877) (lf 139647037456470) (lf 1946361877) (lf 1946361877)) (node (lf 12819161239) (lf 9150593961442522431532) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451407) (lf 1103489672657010736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 7674566195271317061658) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 15704342552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118368) (lf 1035937872303800392) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497435301) (lf 6125012663782550487052) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 8191147092427720228900) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1071975470382039088) (lf 1597579)) (node (lf 125355869642884) (lf 1116978477548617756) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 1053965465221333078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 6125057704176870785044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302673) (lf 9060401192) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1053967664244621352) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 6493992586751244533782) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 1144050653854679160) (lf 47830836387863) (lf 47830836387863)) (node (lf 12752224410) (lf 9150485886046581620800) (lf 12752224410) (lf 12752224410)) (node (lf 9371954918371161129118) (lf 1103512763341062206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 6493992592248802672672) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 1053962166686400536) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9150639012831959007304) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 972865489837752332) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 8781532974780047196196) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 999910180299456586) (lf 13221601413)) (node (lf 1400875) (lf 954857684640038952) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9150639022727563657306) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 972870987932844052) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 12885426187) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8412616112101741101100) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454554312) (lf 1103489671583268896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 327704) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1432213954964602910) (lf 8265123235300205346880) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123709555343520) (lf 134704671621200) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326247) (lf 972874287273082912) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 10469310492) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 17046683734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030211084363) (lf 7305703363693911605260) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188989886728896516) (lf 2684551179) (lf 8781541999571487998020) (lf 1188989886728896516)) (node (lf 59926403964941) (lf 1053952271081603112) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322158224) (lf 9372063010803357253738) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1106006) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 6510321755) (lf 134702523793446) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 8781532967083465801750) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875818004) (lf 981890277923356696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356162593) (lf 116561655005256) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 7305577262904345001996) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 1071975469308297248) (lf 3260721) (lf 3260721))) (node (node (lf 1008911880453079196) (lf 9150359765465805717532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 128658296356966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 5682272796012252938260) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3440993) (lf 8191291208715307974694) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3211631) (lf 1071957878195994672) (lf 548899)) (node (lf 3020234789) (lf 123155772080156) (lf 3020234789) (lf 3020234789)) (node (lf 972891882211819716) (lf 8634103163766457532500) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110621361574202983892762670) (lf 7674539170375017906196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 774704907479523466) (lf 981870489734168604) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 128649974693928) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200348022960848916) (lf 738671711003901972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521802424) (lf 6051252714582900473878) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704491029) (lf 1053962168632688730) (lf 5704491029) (lf 5704491029)) (node (lf 104465954029718) (lf 8634112148975479734316) (lf 104465954029718) (lf 104465954029718)) (node (lf 105785658228184424664121374) (lf 134704671359024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 972867689800564762) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1035944469373550616) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 8412697192288196706376) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7231817308207136849932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 909828290805055524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 891820490707484740) (lf 7158066364012550996100)) (node (lf 1324083581899038754) (lf 8412724189696705167388) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 6376005711) (lf 1144039658134208598) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 7305649324896429572116) (lf 1958065) (lf 1958065))) (node (node (lf 1433739) (lf 126452897726504) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1117021358502264872) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1103486372377247766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 972867689532129302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1252047977422446610) (lf 900805692213133336) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1581245) (lf 119859653066816) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 936856482887630916) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 972867690203217952) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 1035951066443415576) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 123159530176596) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143297191) (lf 7231862344203410636812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 972888581192892452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882795696851353733) (lf 3539327) (lf 122060287705182) (lf 882795696851353733)) (node (lf 11745468587) (lf 1026915279751708712) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987))) (node (node (lf 663569) (lf 1116998269764829248) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 11543429164) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 1103473179177041956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 139646432772120) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341567) (lf 9150566950839874437184) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 134706148081774) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 118759605141536) (lf 3195179) (lf 3195179))) (node (node (lf 87046200935750735069642768) (lf 1026906483658653724) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56629748359235) (lf 128657491050586) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261412394) (lf 909828289194442764) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359063) (lf 936849888703545382) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 109955994812427) (lf 999917877686157380) (lf 352267)) (node (lf 59926403915789) (lf 704552) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 1103469879031496716) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 7674737328758622568468) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 15435874315) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 1026915279752052780) (lf 417827) (lf 417827)) (node (lf 6510321693) (lf 1103492970520854566) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 972888580253368342) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 1116998268757737496) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 125357748158536) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603340847750594628) (lf 8191020978444014092300) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391797) (lf 972868789983297572) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 7822284264148849655836) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 139653681234026) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 828744804740546580) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 7305703380186586021930) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 972885283463266352) (lf 1204357)) (node (lf 6778363941) (lf 136349911810076) (lf 6778363941) (lf 6778363941)) (node (lf 12175328519692063694858) (lf 9371999948313946046548) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943791) (lf 6125039689778361270292) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 94567060045864) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1035947767908483112) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1103486372243030036) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 7010483406417541988374) (lf 1007725) (lf 1007725))) (node (node (lf 85771907383428) (lf 1144037459715145824) (lf 85771907383428) (lf 85771907383428)) (node (lf 135252682260630) (lf 9371999926323713490988) (lf 135252682260630) (lf 135252682260630)) (node (lf 123710025195679) (lf 134703463465030) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424537) (lf 882806692369694746) (lf 3424537) (lf 3424537))) (node (node (lf 4228112411) (lf 119852807929880) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 8412724213885960978504) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012120989734) (lf 972862191302819852) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227973) (lf 1071957877390688292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 3391869) (lf 999906881764573252) (lf 303109)) (node (lf 1324114368627269666) (lf 8634103132980131954716) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449731147) (lf 8634085152666482901082) (lf 7449731147) (lf 7449731147)) (node (lf 15906513073) (lf 8781388850795878055956) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 134704671146006) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310257855) (lf 7674593214670058078230) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1677910037) (lf 981870486713761816) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 128655746220096) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323032608) (lf 1103512763743715396) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277089) (lf 828753601639006240) (lf 3277089) (lf 3277089))) (node (node (lf 18144022470681) (lf 1053967664244621336) (lf 18144022470681) (lf 18144022470681)) (node (lf 125907571876035) (lf 136353669906516) (lf 125907571876035) (lf 125907571876035)) (node (lf 2040039) (lf 8781388846397831544844) (lf 2040039) (lf 2040039)) (node (lf 3178833) (lf 999917875538673700) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2751668229) (lf 1105931) (lf 972885284402790462) (lf 2751668229)) (node (lf 15772016811) (lf 900825483422728232) (lf 15772016811) (lf 15772016811)) (node (lf 1513254010252492816) (lf 9371999954911015813216) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007251) (lf 882806691967041556) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 109960223178824) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 126455380754476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 1103486373316771876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 999900282413105174) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 981879282806915096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564847) (lf 9371954901322555981888) (lf 1564847) (lf 1564847)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7674728328156437577760) (lf 3375405) (lf 3375405))) (node (node (lf 123705863954589) (lf 7379472334386467536924) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 126458870415456) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 7305766414088694906892) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359067) (lf 972881984257245222) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1400971) (lf 119855827861528) (lf 8781560015069509140550) (lf 1400971)) (node (lf 11068532857727317475340) (lf 15435874344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 1103490769752735756) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 972888580119150612) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 8265123224305089069100) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690034767) (lf 1103503965637296166) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 1071975468637208598) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 1053952271081603096) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 139651399532616) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603340847750348836) (lf 6272568601973985820684) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3522869) (lf 7453250307880231714852) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 8633941003393546321948) (lf 3422871587) (lf 3422871587)) (node (lf 5436416069) (lf 1026937269984608340) (lf 5436416069) (lf 5436416069)) (node (lf 1941733) (lf 972859992816402452) (lf 1941733) (lf 1941733)) (node (lf 3506533) (lf 936849888971980842) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 972888581595545642) (lf 286725)) (node (lf 11476983971) (lf 8043681221830785957916) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 8634058127770183745620) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076833871) (lf 6272586620770541846548) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887652990688889487364) (lf 139647037456408) (lf 1071975471858434118) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 981901273039798312) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 1103512759985618956) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 1071975468502990868) (lf 25233924214) (lf 25233924214))) (node (node (lf 1220629) (lf 125351037157387) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 9371927868729675431980) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701855) (lf 134704671309866) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 7010483408616565243930) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 14630469656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 981894675970048072) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676933) (lf 7674521151578461880332) (lf 15906676933) (lf 15906676933)) (node (lf 3309887) (lf 7453277329477995986980) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3252619) (lf 972888581998198832) (lf 1597575)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 1117012562409111638) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718383) (lf 7674566191972782178324) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593105864873607178) (lf 1105960) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8707709974640019669132) (lf 1117015860944044072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098995421161226388) (lf 134704671129620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007229) (lf 8191075027137100775446) (lf 2007229) (lf 2007229))) (node (node (lf 116558702747780) (lf 1144040758250029158) (lf 116558702747780) (lf 116558702747780)) (node (lf 12684976283) (lf 8412616123096857378880) (lf 12684976283) (lf 12684976283)) (node (lf 1144037465621479630) (lf 134706147819630) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244315) (lf 972886381498515482) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 139646433148952) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9150611991234194735176) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 7231844329804901122060) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 7674728330355460833316) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 999907981276201030) (lf 4630683653)) (node (lf 3288670247) (lf 9372062967922403770396) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 9371972930014716657754) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7674593213570546450452) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1026915282100977708) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007636) (lf 118757591572506) (lf 136354476007636) (lf 136354476007636)) (node (lf 140203706269886) (lf 972870988067061782) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10404098780955983101962) (lf 1144000075715018776) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1432179870104141854) (lf 1008911876090413120) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123709958062288) (lf 1103512763877933126) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 7305676353091263610912) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 774704900767809564) (lf 53328528777241) (lf 53328528777241)) (node (lf 954873085387358340) (lf 15435874390) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2040009) (lf 972870987395973132) (lf 2040009) (lf 2040009)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899282969) (lf 85770966892568) (lf 7674737355146901635140) (lf 4899282969)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 9371999957110039068772) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 999900282278887444) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 1117002668079775816) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 122060489179290) (lf 134704671260708) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 12885426200) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 9150639008433912496192) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 828743704692031500) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 8191246169420499304480) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454609) (lf 8264916049926136627228) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511682) (lf 128658162139236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071986469458690218) (lf 972891878117212172) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 891813893100847152) (lf 548875)) (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 8634085149367948017748) (lf 14027399365) (lf 14027399365)) (node (lf 13503516619794991923246) (lf 7231817312605183361044) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 10469212171) (lf 999917878491463760) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 1144030862041055272) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531274456545771588) (lf 1103469879568367636) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712130777) (lf 7674539171474529533974) (lf 16712130777) (lf 16712130777))) (node (node (lf 46731190542357) (lf 139646433148939) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577454247) (lf 9371954890327439704108) (lf 16577454247) (lf 16577454247)) (node (lf 69825364451359) (lf 1103490772168654896) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277077) (lf 972865490777276442) (lf 3277077) (lf 3277077))) (node (node (lf 846764701413179532) (lf 16643981336) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 869299194305052832) (lf 1053952271081717832) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003074083391570215076) (lf 6272586616372495335436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 855785095276511268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3449251) (lf 882809992917844030) (lf 1335443)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1117015860944044118) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 6493992585651732906004) (lf 1958125) (lf 1958125))) (node (node (lf 1433745) (lf 123154362794024) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 1103473178237517846) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826438225983) (lf 828752501456273430) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1252017190694215698) (lf 85764591550488) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 104466222497946) (lf 9371846814931498893376) (lf 104466222497946) (lf 104466222497946)) (node (lf 1144037465621381278) (lf 1103490773510832196) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391773) (lf 828752502127362080) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 1117012562409111576) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 9372062992111659581512) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 6125057699778824273932) (lf 15503777959) (lf 15503777959)) (node (lf 3490121) (lf 7674737337554715590692) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 1071967774337515594) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 94563771711528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 9371999951612480929882) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 828759098391920660) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 8633977040986658373676) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1103490771094913056) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 10671595675) (lf 116553870016536) (lf 10671595675) (lf 10671595675)) (node (lf 1581247) (lf 8412697187890150195264) (lf 1581247) (lf 1581247)) (node (lf 1859683) (lf 1103503968455868496) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 882806692772347936) (lf 3408169) (lf 3408169))) (node (node (lf 53328528744465) (lf 954848888546983964) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026937276696404100) (lf 123159932829786) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076604459) (lf 972874285930905612) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1188989886728962064) (lf 94567060045848) (lf 972891881875308612) (lf 1188989886728962064)) (node (lf 26941055082509) (lf 1117002666804314152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 16443441275) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7674728321559367811092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 9371900847131911159852) (lf 11879686289) (lf 11879686289)) (node (lf 6241869909) (lf 101166210834470) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875817996) (lf 1026926274868150296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 13422477384) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 7453151215494289850380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))) (node (node (lf 8265006124671624773776) (lf 9371720694350722990108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035937878814244998) (lf 136354877866086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 6051207677487115059220) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 999917875672891430) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 9518817198302440800260) (lf 3244399) (lf 972881984928333872) (lf 9518817198302440800260)) (node (lf 55528357437477) (lf 125354795368476) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 972862191839690772) (lf 16040943847) (lf 16040943847))) (node (node (lf 774704907278172292) (lf 1008892087498440732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 136347495612456) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531274456545656852) (lf 1103473178103300116) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1040507) (lf 6125039690877872898070) (lf 1040507) (lf 1040507))) (node (node (lf 83418980732527781374738436) (lf 1117012563415990362) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135252682408102) (lf 9150620983040286703660) (lf 135252682408102) (lf 135252682408102)) (node (lf 105785658223678075989245982) (lf 1103503966308384816) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1053958868151468056) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8634058121173113978952) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7305604284502109274124) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3187075) (lf 909834889216999492) (lf 1089541)) (node (lf 10847144907794660253730) (lf 8486511165991677591580) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7449747535) (lf 1144042956669141078) (lf 7449747535) (lf 7449747535)) (node (lf 16040730801) (lf 7674584206371291693076) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 126453166161960) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1144042956669141032) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 1103489670912180246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 828753600967917590) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546515) (lf 10469212184) (lf 10671546515) (lf 10671546515)) (node (lf 1548461) (lf 123158187999296) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348688) (lf 134704671522884) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178785) (lf 8191093047033168429088) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1117015860944044056) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 125358553464916) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 7305649320498383061004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 972891879727824932) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 9059893259) (lf 130856380727406) (lf 1237127)) (node (lf 129204361732267) (lf 1053936877918584872) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 9371972933313251541088) (lf 16040845519) (lf 16040845519)) (node (lf 13651140118577370775602) (lf 972874286467776532) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288604689) (lf 1144019867529101376) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 119858310889516) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357895706) (lf 1103475378200330276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 11543085080) (lf 14698127515) (lf 14698127515)) (node (lf 12953575583) (lf 8412724209487914467392) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 130856380227694) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 999900283084193824) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 1053928081825529884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 136354072559706) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288167125515646877738) (lf 936849886958714892) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408215) (lf 118759605190694) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 1105944) (lf 1071975471724216388) (lf 614411)) (node (lf 11068262641749675245580) (lf 14630469672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151171) (lf 1103472078054785036) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 972886381095862292) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422740499) (lf 15704342539) (lf 3422740499) (lf 3422740499)) (node (lf 417811) (lf 1053936877918928940) (lf 417811) (lf 417811)) (node (lf 6241820701) (lf 1103496269055787046) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 972891878788300822) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 13422362648) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421881) (lf 126457259802696) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603340847750594596) (lf 8781316788803793485836) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424565) (lf 8191102056431446442020) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 864776896133988380) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 139654620758136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 7231799298206673846292) (lf 1941739) (lf 1941739)) (node (lf 3391845) (lf 972874287944171562) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 8191237171017337569328) (lf 1335429)) (node (lf 6778298373) (lf 139648446742556) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385788735498) (lf 9372062998708729348180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718439) (lf 828750302298767380) (lf 17114718439) (lf 17114718439))) (node (node (lf 385035) (lf 94560953106443) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 1053962166686400552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 1103489670777962516) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 7231844335302459260950) (lf 1007709) (lf 1007709))) (node (node (lf 954848892909928580) (lf 1053967664244621323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 9372062976718496792620) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 134703731900490) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 891813891624452122) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 123151745466392) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8634085142770878251080) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 6051252709085342334988) (lf 16040911075) (lf 16040911075)) (node (lf 3342661) (lf 7674701308757696561188) (lf 3342661) (lf 3342661)))) (node (node (node (lf 565253) (lf 3416479) (lf 1071964475802632260) (lf 565253)) (node (lf 11745419427) (lf 9150611967044938924060) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 1712305) (lf 6494001592850987663380) (lf 1712305) (lf 1712305))) (node (node (lf 1433759) (lf 900814492534374444) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8633941012189639344172) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 1103503964563554326) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203773386943) (lf 972868789043773462) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214797335) (lf 1026906483658555416) (lf 2214797335) (lf 2214797335)) (node (lf 12684992669) (lf 136352327729216) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 1103496271203270726) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 7231871362397781671968) (lf 3326241) (lf 3326241))) (node (node (lf 35736342749213) (lf 1144039658134208536) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 139652204838996) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 828753600296828940) (lf 1892553) (lf 1892553)) (node (lf 3211601) (lf 1071975469576732708) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899282949) (lf 9060401163) (lf 7674737351848366751806) (lf 4899282949)) (node (lf 15771984035) (lf 12885426216) (lf 15771984035) (lf 15771984035)) (node (lf 1513262256791076880) (lf 9372063005305799114848) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 981894678989979720) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 128654404042796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7305766419586253045782) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1026915279751708696) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 8486529200181396406336) (lf 1564831) (lf 1564831)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 972885282389524512) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454623) (lf 94568469331996) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687948871) (lf 128657893703776) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962027) (lf 7305793435686459179020) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1663115) (lf 123154362794008) (lf 972891882009526342) (lf 1663115)) (node (lf 11068532859376786243596) (lf 15704342568) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 1103492968776024076) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 972891878654083092) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 17046683659) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 8412697176895033917484) (lf 20669825044) (lf 20669825044)) (node (lf 69825498701915) (lf 1103512761730449446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 8781650060673777647638) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 1117002666804314136) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 8486457146985404858440) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789637) (lf 6493929530858903093260) (lf 15369789637) (lf 15369789637)) (node (lf 3162431) (lf 972870989006585892) (lf 3162431) (lf 3162431))) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 1477224663142154308) (lf 1117009263874195540) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941677) (lf 8191029990041315360788) (lf 1941677) (lf 1941677)) (node (lf 3539301) (lf 972881984525680682) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 1071975469979385898) (lf 548869)) (node (lf 15235080355) (lf 8633977032190565351452) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 9150566961834990714964) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833839) (lf 6493947549655459119124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321394720901) (lf 85770966990876) (lf 8781650087062056714310) (lf 86321394720901)) (node (lf 103915460059301) (lf 1008922871206674472) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 1103464382010146836) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924214) (lf 5903651740395191353366) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946329107) (lf 136348502523990) (lf 1946329107) (lf 1946329107)) (node (lf 16577405095) (lf 8412724198492798189612) (lf 16577405095) (lf 16577405095)) (node (lf 52232909938767) (lf 1103512761998884906) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 7231844337501482516506) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228692) (lf 15033171992) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288670369) (lf 1008916274136924232) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676901) (lf 972859992279531532) (lf 15906676901) (lf 15906676901)) (node (lf 3326271) (lf 7674638258362913259556) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1204363) (lf 3375481) (lf 972891880533131312) (lf 1204363)) (node (lf 125355399856260) (lf 9371900838335818137628) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212746) (lf 1144034160575987798) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485263) (lf 972865490374623252) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187979) (lf 327691) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 1144037459110920232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098997070629994644) (lf 118757188919316) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1941693) (lf 6125057705276382412822) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 1117021358502264843) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 8486403099391829803072) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926708908190) (lf 134704671473726) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 999917874867585050) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 1008926169741606936) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 9150620998433449492552) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 7305631306099873546252) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 972885282657959972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1071965575314260038) (lf 10000375941)) (node (lf 3288670245) (lf 864785690750451752) (lf 3288670245) (lf 3288670245)) (node (lf 14966989007) (lf 8634112174264247173210) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 972868788909555732) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 900825487650652224) (lf 139277) (lf 139277)) (node (lf 11745452199) (lf 8043681230626878980140) (lf 11745452199) (lf 11745452199)) (node (lf 136354006204616) (lf 1103472079396962336) (lf 136354006204616) (lf 136354006204616)) (node (lf 1148553160883421374) (lf 828759098526138390) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590831888008332066826) (lf 94560953106456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719620923834398) (lf 1053947873035206720) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709958062240) (lf 1103496271471706186) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260711) (lf 7231916398394055458848) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732817) (lf 864776894657396764) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026930679425286276) (lf 15704342614) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136354878750920) (lf 828759097855049740) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375445) (lf 7305703377987562766374) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1188972293469110276) (lf 85771235328024) (lf 972886384317087812) (lf 1188972293469110276)) (node (lf 59926672416811) (lf 1144019866924613672) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027399313) (lf 9372063007504822370404) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 1071957876316946452) (lf 2007269) (lf 2007269))) (node (node (lf 936845490254913676) (lf 1144024265575612488) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12953460911) (lf 8412670155297269645356) (lf 12953460911) (lf 12953460911)) (node (lf 120410617757850) (lf 1103503965503078436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227913) (lf 972885281718435862) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 954868679756480536) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325151) (lf 9371999937318829768768) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 972891879459389472) (lf 3211569) (lf 3211569))) (node (node (lf 864779649745649808) (lf 8412490002516081475612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 136354743648356) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458493610) (lf 999917873928060940) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3342687) (lf 972886382303821862) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 936849889374634032) (lf 286739)) (node (lf 3020202019) (lf 10469687324) (lf 3020202019) (lf 3020202019)) (node (lf 14564270277) (lf 9150593983432754987092) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538449985582) (lf 7305604288900155785236) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 702640716170477700) (lf 954848891969896476) (lf 1071975472529522768) (lf 702640716170477700)) (node (lf 130303739125901) (lf 119852807929896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531274456545771540) (lf 720657312494387220) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130745) (lf 972862191973908502) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704458261) (lf 1026940571136852058) (lf 5704458261) (lf 5704458261)) (node (lf 16577454231) (lf 9150611975841031946284) (lf 16577454231) (lf 16577454231)) (node (lf 69825364418639) (lf 1103492971191943216) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 828752501724708890) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1144024264971305032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 882806693040783396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3473785) (lf 891817192172601406) (lf 1597587)) (node (lf 56627600613411) (lf 8634058096983858167836) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465227) (lf 1053967664244621398) (lf 5436465227) (lf 5436465227)) (node (lf 16040960177) (lf 828752501322055700) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695889) (lf 125351036780555) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1144039658134208552) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 1103478675795738646) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 7231862349700968775702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777031044749778962) (lf 774704900767711256) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12617859226) (lf 116561118134336) (lf 12617859226) (lf 12617859226)) (node (lf 1144036915530023070) (lf 1103492972534120516) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440925) (lf 7010501426313609642016) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 1144034160575987736) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 14227783764) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 6272631652368769122316) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 972886382169604132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 118761215950928) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 981879282806915112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 9372063002007264231514) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7231916391796985692180) (lf 811091) (lf 811091))) (node (node (lf 270353) (lf 1026926277217255488) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 9371846803936382615596) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 134704671227936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 972874286601994262) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 123151745089560) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 8486484164185122619456) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 1103512764549021776) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 891813892027105312) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293657) (lf 85767678656540) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 855785093665898508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 94560952975371) (lf 8191291225207982391364) (lf 106507)) (node (lf 59926672416805) (lf 1144024264971190312) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 972885281584218132) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 15033491552) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 981879282807259180) (lf 12953460881) (lf 12953460881)) (node (lf 6241869853) (lf 1103489671985922086) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 972886381230080022) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 1035933474257109016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 119860189937736) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 7305658340891777351716) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880453079184) (lf 7379562406379015110684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177416278150) (lf 139653412798566) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 6272568606372032331796) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 1071975469710950438) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 7305793455477668479024) (lf 1106053)) (node (lf 6778331173) (lf 126454307012636) (lf 6778331173) (lf 6778331173)) (node (lf 12175256455500754599946) (lf 9371972926716181774420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718443) (lf 8191048004439824875540) (lf 17114718443) (lf 17114718443))) (node (node (lf 253969) (lf 1053928081825431563) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 139646433148968) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 1103478675661520916) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 6493974572352735019030) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670547) (lf 1144034161180262490) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252682408086) (lf 9371981911925203976236) (lf 135252682408086) (lf 135252682408086)) (node (lf 123710025195727) (lf 134702926594110) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 972868789312208922) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1117009263874179096) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 9150566955237920948296) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 7453178237092054122508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178821) (lf 118759605174308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3219847) (lf 936856486981271620) (lf 106501)) (node (lf 1324114368224616482) (lf 9150593952646429409308) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5302214727) (lf 1144050653250650198) (lf 5302214727) (lf 5302214727)) (node (lf 1941713) (lf 972867689397911572) (lf 1941713) (lf 1941713))) (node (node (lf 1302663) (lf 128652189450280) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248573974) (lf 1103490770423824406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310388959) (lf 7231871356900223533078) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86871553228934) (lf 954848888546885656) (lf 86871553228934) (lf 86871553228934)) (node (lf 1548445) (lf 125357211287616) (lf 1548445) (lf 1548445)) (node (lf 1585320401457348640) (lf 118760410144836) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 8781388857392947822624) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 1144037459110920216) (lf 14966841503) (lf 14966841503)) (node (lf 11953868501719538221060) (lf 126458065109076) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892581) (lf 7453223273088327909388) (lf 1892581) (lf 1892581)) (node (lf 3293515) (lf 8191291207615796346916) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 85770966892555) (lf 7305793463174249873470) (lf 1368199)) (node (lf 11611234467) (lf 1116987273641295912) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8191147083631627206676) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 13422362635) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622121) (lf 123156845821996) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584816600607743361050) (lf 1103478676735262756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 954857684640038936) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 8486511185782886891584) (lf 17114341567) (lf 17114341567)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 7305766425083811184672) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919787536) (lf 1116978477548240924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 139652607492186) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176132714901618730) (lf 118759604977676) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155211) (lf 116557292929048) (lf 7674755370644922777670) (lf 1155211)) (node (lf 11068532859376786292772) (lf 15033172008) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 134702523580428) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 8191246162823429537812) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 20669939748) (lf 1116987273641639980) (lf 20669939748) (lf 20669939748)) (node (lf 1826911) (lf 134704671277094) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 109956934729752) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421873) (lf 128656283091016) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603336999258325028) (lf 5903633720499123699724) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 828755800930730020) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 981901273039814740) (lf 4899528773) (lf 4899528773)) (node (lf 15906726117) (lf 7305586274501646270484) (lf 15906726117) (lf 15906726117)) (node (lf 3424613) (lf 882806693443436586) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7674737344151785357360) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 8412670146501176623132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 1026940568519524438) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 7010483405318030360596) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 94567328481320) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 1117012562409111592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070630109380) (lf 891794098334777364) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 893021) (lf 7305631311597431685142) (lf 893021) (lf 893021))) (node (node (lf 116558702747794) (lf 1117018060974129252) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644571321) (lf 109964048269376) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862815) (lf 134704134553680) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522841) (lf 936849887898239002) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 125351037157400) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 9150593976835685220424) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 6125039685380314759180) (lf 15504007367) (lf 15504007367)) (node (lf 3162439) (lf 972881984123027492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 909835988728627270) (lf 1409392645)) (node (lf 1035923583015338118) (lf 9371972895929856196636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 8486529214475047567450) (lf 7449731143) (lf 7449731143)) (node (lf 130857723101360) (lf 828753600833699860) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695903) (lf 900814488306286603) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 1103512760656707606) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271902) (lf 8191102048734865047574) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214797333) (lf 1035913683047514136) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 134704671539270) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 7305658338692754096160) (lf 3195173) (lf 3195173))) (node (node (lf 53328528793625) (lf 1117021358502264856) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377215173) (lf 14630469718) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040037) (lf 7305658327697637818380) (lf 2040037) (lf 2040037)) (node (lf 3244369) (lf 8781650068370359042084) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2751668241) (lf 123154362793995) (lf 972886383914434622) (lf 2751668241)) (node (lf 8633859947400709554314) (lf 954868679756480552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502259728) (lf 9150621013826612281444) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1026930675263766600) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 136350985551916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410684874907) (lf 1103490771363348516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 972881983183503382) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1053936877918584856) (lf 18143888236565) (lf 18143888236565)) (node (lf 2089151) (lf 8634103152771341254720) (lf 2089151) (lf 2089151)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 8191237162221244547104) (lf 3440941) (lf 3440941))) (node (node (lf 106113677893777) (lf 7822194192156302082076) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664488512367419458) (lf 136354475212896) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407411765419) (lf 7674737324360576057356) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440987) (lf 7674728331454972461094) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155085) (lf 125353386082328) (lf 8191291226307494019142) (lf 1155085)) (node (lf 97318390292645) (lf 16643981352) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103496267310956556) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 8191291198819703324692) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 116557292945492) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 8486484153190006341676) (lf 12819308711) (lf 12819308711)) (node (lf 53332690001999) (lf 134702523826218) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 6051252716781923729434) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 1144024264971190296) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691323553) (lf 8634031099575349706824) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789605) (lf 828744804203675660) (lf 15369789605) (lf 15369789605)) (node (lf 3211583) (lf 828759099465662500) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 9371810766343270563868) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 8265123246295321624660) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 8781325800401094754324) (lf 15906676909) (lf 15906676909)) (node (lf 3359079) (lf 7305793452179133595690) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p38508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ba215c07d0855486602b82c10185485e1fd8458a423066c0389210a42b111c297521388aa14ba908c0f32315109e2218426a40f481c215520f806e0212381c0a50e0648363f2881b0c21436e12290daa41710bc1cc920987f20f8286dd0db227d446e052911b0df51bfe37f80a4a40f00940615145a28a029237fc6ff240b1b9c03552038b5a0fba900c54308d547fe202846a8e0b1c1405251fd8d5a0d2a8fdc13d025d47e62e6841ca3ef14cc85851f58dce1efa8d9c13d236547ce37d80a4a3e308ac11a51dba3b6029286dd0db05c147be298845ea3db0e7424e83c4a3d7013408d51e9848600ec03351e785d60e323b4c6e70ed1479609e80cf048a0ab48a651e386d60b828f0c53308bd477e3568610a29b45cc3f287490466003c002914ca2e71bac38b91728e831d0411c51dd8d5a0d228edc7010f0720643c151d984c20bc28a8c015014a454436651d78fca1d5a8eac0f723a701540da8136a397066c03891caa39b015407b91cc8f3720943cd51d184020a8a8e7c055239b069c09b47a98f121ea28e5c345028a1e143f287288db31b6405251c980920a248e3c20104411bf637e80a4a2a702948a98144a163029422f90b10df547168c781d0a3870dec18d51bf818e46fa8e0c683063d46fe0408069237b1b9c37951bb863e0c5a8dcc4eb08e613e426951b789f23152126c07304991d3e124874f105d46d616c8372a367033c0c981d1025a1c4c39c51b18b6e089a8d7c691063d46b63e287890df10fa602c8445073a0fa28d5c7570fca1bda8d4c0dd05260bc28b2c07701ba0a4c8b251a790561e3a4cac9950216043c5114995932a044c4a046d58fca1b528d2c68723471a84414883d10751d3e40f874ea34311c427686dea33f43b429b519d8cda1a1a3eec83d0fb91d5638987548fd71fac29b482b905a20aa8cdc70301494666232854a8f9320f43e4519783c60e32359c6750a021aca36dc6db0d4144de06d9136908f21244239122a32b11240615193814a45443a94751906a1d428c8c1f90b2608ea3a2c8250e89463e39c86e7904a1b9a8c1c245230546361b482e0a31702948b38132a313038c2a181eea30f01f4213516fa2421a1a048c07701211bc68b786f0a30b1d4c8b7d16f05b9460e01c8066a30320dc378513ba2760b72370c6e10d65451e32a91470fe54596024808ca2c320dc3a94741a2ca1d1236cc6fb106a1bba36bc7a9014a1b6438246cb8e821d2436586d70dc61e9c8b047a38dfe0292368c0a50df61bfc36586d10dc61e8c8b0d16100d545fe1ca80a507c21bfc8bec8250f4545ee3a487e50f4d45e60fc8234a2ef0e6425583e4a2eb03cc8b1517380ce000c096517181020b6c378916f906e1d9a8b6c07d22d7110c0615169a2ce02928b1d16301491c4e4128712a2cf1c4c8b2c8250dfd458e38090cd02591db636b876ca2c3001c1f0513780ee05f489b470f906a1c3a8afc03b019e04f48aec0672273029489c86e28e4f2064393515b80ee023a8a4d1490e8145660cc812ca2af20d43a04723906e1c8a8aac44d0a5d1e7e41a879ea2a71c8c8a8c8370df9453e39a81d2a28b4514381474781560bc238ac71510321d1a8a6c12d00ce452e3879149906a1b8a384c8370e11451e4248820a18301f486051458466450e36b8748a283212c404c83d101108ae3a480a50dae1c0a111c223003a08aa89fc1f9046544f616d913b814a1d9489cc8350df544de023808ca26b1274090513380ae0b340ff823ea263427c342512f80b20e741f6512d803e00c411046e1908e1b8441cc8390d41428633690a0a25718743605129840e198a36fc48f0f9e1a2436f8830a24f13cc0e28536a24b19bc34251238cda4422890c8290ee720f43b947eb8fd61b7636e882b0d09447e41586dd0f1e0db288ec2d306d9446e36587bb08b5446633b83d90961445e060852ca22b19ec332831d0d25444e1008049044944463c5910f839e0dba886c5f50d51442e0e5836ea2131a5435947cb905a1f2a883c6790d811c7636f871ca20b1f1c3edc8490fb5440e07082f08fa721243e95101a1f2198a3bac82d0ee943fe1c690fd85de0b9c06150fb8c5a1aa287cc02d005e15b287bc2090596097a87ac33b0d5143ce163825ea1e31a14877c53521db20ac41687eaa1d711bc24650e9803600bc1e250e7809e0f32872c32b065e01ec10082c904bd438e1a9832aa15f0e9485750e180fa112c1d2842aa1bf03dc08d50dd823600b411350db8e8220d43b250d9866a0cba86bc0ab015e149a3bec8350ef9435619c86a8a1a702bc05f81e8a1a301641f450cf8f4a433640c8714a197167c2d48662a19302d405d8032a18f1a843fb882d107d43161018662a187016422583e8a183113421550bf8d22132a85ec4550185120e07d8482a177111c85cc1ab0a4d42de217845ca16b03dc08e41f1815202dc0f641eb83e202ac0f550b38cca19e434950b1906a1eea857c07d0896108a294c07d073e42ba292c529017e1492857c44308451b6e41f86dd0eea20ec36d8829212942b619e86a8a1571a843ed8849107142a63438575214f20a43fac83d0fe9429613b86a10ec2207c42050a389d6134a850c6870d62427e413909d9092211a84dc6710d114266080815aa12f11ec23e8032a12b1a2432382f6a12713ac34c84f908e61342848c3d907f9) (ReplayFast.packedGroup 6 0xfaa988c4330fdd4bfe01b92fea61f01540d980c2a61b15040f7530b903a4c26016811aa60f0e0435452f1806e0fec97853058dda1f1422f53038c721aa2980c5bf063d4bfe0b08082a5fb011c04852c98bea4b2297dc5f525f3185c2f352f7866e0cba97ac4eb1041493602a924ca5e702f40f352f1a41201a2977c63b0d514bb615b87a2a5d7475c37b881ea5d3005c8ad52e7808e456a85fc543217d4b960cd8144a5c706a40f352e1867a17f415252df86a2030a96ec2c3036e48f285ec1b721794b6e1ca83dea5b3186406152d780a20f1296ac137005e4342969c1d325a3020c967d1810e6d4b3622883f0a17b0b4485e52cb88a20fba964c55d0bd14b1e38586f2a58b06cc90752c3a31e074a960c39d257f114486851ed809e47b295ec3c70062089a95dc44521a14ae620190d0a56f16941f852b58e2a08ea00ac12f219a0052959c44508d54ac631b86a88537060c354429985360a6435452af8b7e088a956c229255700c41e352a9800e0f7a953c6650d514a962558132a29f1fbc8a752a382ba046a950c7e50c1d4a7e1ce83f0a53b008c110475381a20aac0398265006e1d4a94dc04922b54a668628228a52f114c1ce83eaa52b0e541f0529382fa456a150c7930d410a7615086a705394a461ce840307914a3e0c0808ca51b036c048528b805a08a28c2c2ab23094a262c483c8a50f0fcc23546558fb21952942c0492507037c8ad52818b12088a93fc0df012149f61ce83c8a4f7011c04a52798bf20a8a93bc6a10f260dba93ac1810d5149ce1d183a10cc549c60ce87eea4b7019c8a59158a483012414d8090a47f10d422d523982ba456a919c2ab04c607dc8c2d185049d485e156824122e3032c020826d22e14846071846aa41f03dc09b52098dca460404151fb88120fba8fcc3f324c147ce07b91eaa3cb1aa42c3829b0445478e09e9158811f011c0be808ea3bf11048ef517180de45c28f0c06f248146fe03792388dc31a54370517781b248ca36bc4370dad436e15690daa2bf064c8af50dd81a6485a851c43323c1428615791e2909301d48fc484585724842421c43922ed210603791be907b013486e483b8326496a41bc059247d20d60c991fa905b064c8f248258862482240fc06f241d2076026822090371a5485045d78d2e175a2e9c6970ba5175634b85d48ba31a5c2e845cf8d2e173a26ac69909a9134634c84d0828b01c40a2408580de0212127c073049d051e0388146829701c40a5408180de020220cc075083105260388148882f01d420b441b80ea106a041c06f010509460398250883b01d420e46af8d2a1aba26bc69909ad134e34c84d290331a6485146b18d2a1ac235ac6950d69200e41688028faf20b43eb471b905a1c6a3fbc82d0fed204641e883a8ebb20f43ae472d907a1cb2367c8250d9d1c2e412870a8fdf20d48f946c9906a1b223d7c83510211e5641a87ae8f271e543c9477b8f2a1dea3b1c7950ec51cce3ca87328e3f1e5438f47ed8fde1fb23f0c7ef0fc11f663f787d88f9f1fbc3e747ad8fde1eb2398c7ef0e61203640f880c900b207c40247ab903e1eaa3fcc81f0ff11b4e42486d2900f212440347ff90921ffa3c4c78910391f9e3c487e68f8b1e243e2479d8f121e723f2c7e510351f8e40c87e28e77206439d46cd906e1b323ccc8370f311cfe41b873e8d432114350483f90861a8241dc83b0d41208e42086a0904320fc350465590461952369c8210ca9005636980148d9f1b3c00a46cd8d9a0052364c6c90029471606791c4a4df066c15a8344a2b303cc8ac526d832249b2901c445240546e634c91b88d671a5435950f780f643da879c07b21e5108e03e8422812b01dc04a442580fa1092214c07d085108fe02b823e84bf01ec12f44a18cd212821f5c05907d5023603b808c812701dc049413780aa04da2c6c6670b19129e33484a6894719a4251449f8cd2127a252c66909491a4e3328692a13301e484c415b80f2056a1f6c05907d90fbe02c83eea1870e9486151c5a38a019a936c07101da057c0a2526b8ad200ca3b0c81f0ec148a612291e2a30703448c1476786720a7a3abc2af01aa0dac16d4753849e1d4c3ab88370fca1d9c37b82db01020da491450bb8a8242ea047c07701b6023a934c7bb08b9476e284850723b60d2a933c1ab0a7e07a2932c53f03d50fc602c83f0a4c706ac29752618d22132292fc53f035614b292ec6170d891e163f2878495df140457747b98f121ee2390c8350e411d2603780cb04da010404046d5802a1b543a4525b81d604e40965259805e0f2a92bc079036248f292ac0f90065494e10b90a8a4a307fc927c2cf2463015c918524d834e030a925c031079549260559247815e14ba8c9d19304a14916165862aa48702f4297524184da032c89e4701888e18fa052c701014948fe0728445018548f6072923b888e030a91cc6d9010948de0618027026d1c3640c870ca46b098416e523387f2116a918c5a7047d48be1b481eea45b01cc8c5522b8f3e1b8a36bc0750dae482a3d0c7230f4148a60ae81e6884f01f4213520380ae101c90151f9873247e2913cc4d1876140461147418e82029289fc2b3227d48963dd845ea4471e843d8c8370f61488603d82bf01851bee05286fb106a1b8c035800523e1487e17680c2a43b03840f4521b80a20f1a8b3c0a522ce)) (q (ReplayFast.packedGroup 6 0x7baa5cc205050a17d487954b7815e02b435e862aa96b0e7c21154b38cfe1b02a58c2b101961e8aa57c4190c1a1f943db54ad899e052a8fec1a3057a47f28d5c2ab235552ae0cc80f3026552a60d0919aa94f0eb433154a589ba42baa51c2b30475528611a949fa93e1d2a3acc24f0eb2527e3c4860ca89b5134306549d878201342c6549b839e4e169c2868aa933113c2ed83ad0849525e9c18548a92b208c40685cea92704dc18d549186660caa9e6c3332799287ea48893d021e287aa48c10b02262642a47d199078d21de432811310ed223e085810f111d48de02a9236a91b015c11f80290185522e41487f50ae552262a8855517c5521e3169106a90b0ccc35454838c3a19f435f53bb876a4eec248864f0ca615e4a2882f8a7771f343e887f90ef64eeaa40c3b528ff15442b954418c8a191ca20547d8cfe51ee1ab86c2a32f1a9c8cb53c589e24f1297ec6a703124bf40c354798aba09542f2547789d613f4268525980364962a3ac04b012951ce81e83f7208d51c67e683f71f9d51be7e08fd10b9a3f628a4d14900d551b627991a4a8d71f4c259546989ea04349e4512b8cfa44aaa33c26d1b85519610a857aa7d74fac29b5463a15646e2a30c6712349368e2fa8da2a8bf1f3c246545d80ee009c00c807928b704840c554599c3a38240b08d64a2df45bc17c545780ee006403d802928ab089c15254538aea51463fc8776a89f04140c5544d8fca466aa25ce1902c235720b7c16f0d4151262a88574a88f01f403c851909c95116238848ea88701f403c943aa883123ca1fc2f9287b1dec3e8543b88f2139aa19c03700cd16762ce8662a5f34d1c1524f0590461fe42b94e1f803200a41134da380fa01ec97c4d919b2250cc70f81631b4536466c88f04a87313f42695437806e01a48de881e9b3305940af8d98a7674ecc24654358c2e18fa6c8ce0b02ca3642a19c15f02c2359a6d5c1631b5550c61638205047d50be8a5812ca85b0b04a10542b8c86193c25854298ee6204413982fca84f082433154258cc60824197542380e60aac8cd542183fe08faa0fd27f067a456a911c43707320f94911841ca83b07d4364541b81c20e1c178541988760e642c983e4a82f164c1f1541580ea10e43f74f8781a2034c7c3541381ba0a0c04854118b92097aa07c6730d615036070940b8352030aa04c0e1280f06ac06154059cc20fec72d540388a60fbaa00c5f50bc54ffe1b7878d0f1e1dcc4159094908f211c41353398aa242a2853d0a70d0d3bee2a885789d0b4fa40618079065d39ee99c83de9c9739ec725813b1df617347624e4b9c96173474253fd884617aa9fdc0e301b635ba9fcc03701054fde2678416a35709948d553f584ca4cf29f9c04d024146ae04091ab04994fc60cc80f302894fbe8fa845aa7db46f404053eb8fda20fa9f4c07b0592030a9f3c0eb01e635629f2c5fd01214f8e13281f904994f8602893df8b12089a9eec05100654f6e0fb826904994f662b293d78d02198a9dec44b277945a60c9916902614f562e893d3867e092c19453d1852e037404853cf8eea1e3a9e6c34d0651427e84f9108a797153c2ba53c988de123a9e2c46f27894f1e3f68850a78b1acc24787cb1099047e092801b023d4f0e28b8424a78311e424f53bf89764eb29dec3a507d505be399816ea7770bec3288578a77317ec35453b78cca0f3619e85fd0d510f0e1e1801f07994ed602883cca7671f3c41f53b189fa4ebe2758536a75b11e425053ab8bde4dba9d4c6510ae54e9e23c84a4a74b20e440385d2a747208c40685d48eb7201c3ad53a18ca60be29cfc25921b14e762ae85e2a737078c1c55399867e0caa9cbc731107d4e560aa84e289ab13f426a5393839e14ea9c8d39105f1157e2b0855f00654d9e2799366a723191c344538f88f2138290fc2e5243d4e3619a86a8a6bb13b49ae538b8c4a188c061938308d215229c4c62501854e1e3449385a34e0dba9c1c1e103b6030a9c0c11302dd4dfe19f836ea6fb09642f2537b8d421904344537984b20ca29bbc35326e54dd6175863ea6e7185c36053718402097a9b7c07500e64d7a9b6c82b10154dae0dc838ca6d31aec195536780e201bc0b6c1cb02d94d968dc93638dba1f7a9b0c44708d2030a9afc5510ba94d7623884d6a6b71e9c8be914326b31e8c0058234a6af01d421d87eea6ab01dc06d80c2a6a7006c1105351873a1004868534f8096456a9a6c04d044d48ae1f0922b00d548ee0d580e32475433e2558843219e04ca9a5c16501014d26157836b06894d1e3338226a68b158c2f15343855e4d061b5933fa3361e141a2533d8196010c8df533b807a0fdc1f09339a45601a299bd02120370fdc80d533589b64262967c081259e074a999c19f02594cc62c483c70796103c250532f819a010c042532d8dc601aa995c04b01214ca60d3837f03dd4c8e0d481ee8c5f18bc354526b836604da2b5c56b24d542262668526a0f3111c29645b18b6210cc21e90768b63422421890788b5f16bc2d886629de703849914e7b9cf604ec7795327852a1aa2992c3a9074e198a8a9c073056a454a8c9c073056a464a8a4d14904694c8e0239292a6430e14354531f888a0faa98ec75504a14c6e31186bea6330b0c070837f05e14c5e01b92d0a62b07d48f49313a29208ca826c4350862413481f85a50806) (q (ReplayFast.packedGroup 6 0x39d2740d41f256139a67298e3500b2015c721863d1c8a394271ace5307e639a4a698e349c8b09144564e3587ee0fe47368e452ace38d2722c0571c8a39fe12188ac9cd30fcc1fb83f900aa39fca7f8e611cfa1a4429f8e25019e53c465180571c8a01546fc887910aa220c1ec84a9095e0f54342882703fa1b4c15d82b91d0239a440d9570a9ff02ec05b805900ae015429e85411cde37ec713813d110253fc9d684a10a5e197c33085b50d7a0c6aa7fc0572512547c4344e7f80aa3a0c73f8dfd1ce2150ca7f958f804a005c1e385b711011b4e0c9919b228608ea0fec1fd03f61b4a729c5311ca556363d2917d219a1e8c004812eab17008400b86a90676046aac4c11b044e20742c390acab0f15442f785748f5b1eb441855858c721aa41c0831eab03008400b92b12aff046c19d831e9ca75504a8783f31ca61a2c414883110661dcc3f687930a7214d4279957f041a0bf2abfc0bb0152015cabd846b238955f63d88742aaef153c2b951c5819e015c02a8ef51fd23ed409e819300764714abb836d2af30ae48a6557780ae3fa402a882d1de9379602b8fe9055a090c02a8ef5016e02a409e8f6703d207bc0ae817d06d245c46f24e53aaee0fdc729950f29aa015c011957f124255e4ac0957d2b0716249a65581a0da18c483a557f80ae008c2db934d2afb22e4abdd57b0486091c7f4863d1f9155ee7b98fb5048a18f47c4557987e602ec05480570b2611ac7f45577aa1e535402c805720fa3f9c31e9021048a22e402c80571fce41f431e902100aa3bbc34588310fda20b429c557588d641f2ab8c6bd110953663b982fc9ca7543c1f980bb01520164729846b1ce5394ea8783f307ee534c73695711ca6536471a4e5380ae391402a8df929aa090caba8e5310b222e4345863310623a043f6843f0576457c29c557580ae3914121803b00aa37e4a6a957506d222e434588310fda14e429a94f1032613cc8e2557580ae391402a8df92ae620b47125573816e02a40f7557180ae39142c495611c6955be01280170cd2199c1e48c9caadb4104ab5c3f7206d4a260128017251153aea7494eaaad3060c04654dd80b2015c7e7863d29b9559e2c494d8a5d302a4974556582ca4b1a784c025002e4ee41e34d959b2a3c240b18da69b2b05940af8d94aac70f1c2c48faf2ac3090c452555f8ca6191c258555d910621e4338868b1052209c3b987d305f2194c258555b827a3d629dcc6672771556602c80551d3e04ec71155578cda1abaaaac24310d1554e14a82f0aaa35354260554f892e1302aa6c0bb004a54f2a94c399082d543eaa095292a1e53b633f94ecaa9720a4aa4c77305ed551e10d85f30af5551601280172a8716141e3554187e65354264553f816e02a40f7952ea58f020c9638114aa7b17d421254d5a9aa1a34348953b80ae015418c55398f921fa4a9bc4f10a6d48ae0098005245553d619b94f4aa6b00f403483b90f321b92a32c5f328c954ce1fd8ee2aa6301641fc83fb1cd554be02a950aaa5b0fe41fd9032aa571b8c3cf83deaa4f016c8a85525844e548e2ff86a8a9ab4454a6a551f9c8e090c71b54d7821e1252a6ad4d52a46535c2e28870a9af02dc05481ef002e008ca8e824329ae547aa6ad4d5222a02dc054805900ae005c01181ef07f2549c7f3952510d154a602c83f92105549e02c805507f23bbc09e8f62aa4b16fc12182271f5d548e2e288a2a6770e5499d48cf842e233aa8dc05900ae545e7b782471f8d53f644381cb1ec553ee3b482dca9ab5354a7d94fcaa1f02ec05b852ca9fb21a400b802329fa090c122950f29ae3ed2a87c017004618f42df82271f1153f62df951aa9f716fca8780b7015207bca8b94fb29aa005c01182272a3a547c02b8055048622b445094fd0a721fc43c9836f2a430cfc18d551f80aa3acc09e8f32aa3b015c02a8ebd027a3d02a87c31d2a1d546e4348057002e008c113887f042e3dcaa7dc0bb016e53eaa8bd50f063a535402a8ef9211a02dc05481ef1ed204f402b8fed2a2e21a2a8cc3d91165545e12295158c7a40a2a89c799076d543ea6a950eaa23171446d550f817602dc829869329f719e429654d5817602dca6a852d29f5542ea85950d827a04fc6f9550b9c3a04ec74c550984761c5409955078042005c090550582763b5aa7dc69129f602ec054846b20a1540e05b80a92a0307bc19d81e8a9ff04ec09e8e28a9f7535405d80b70a5a53eaa7ec8ad039e2282a7dc69108224142a7cc36d29ef1e4c42954f582aa061aa79c77305f153c609e813f1bf1535634894d4a9df09fc178488f86660e3243bc88f10ed23161098217118953b602b805506be0c6aa6ac5c5017602a42dd846b29a9539602c80551daa04f47a754d5816e02a402c904129aa07bca728881910221c41ec8878a9d7015c7e282471ed953a612282431efd539e1228868a9cb015476b813d1ea1538e02c94e184863e42a6fc3d9076a40caa6ec05929b7091480654d9802e008c11354d78b7e089aa6ac05700aa0d5c18954d3817602a423554d1821e4f2297cc6a525f1533e37487a507f20f7c0038068a69306549a446cb8d9608d2a66c6610415532e12f94c9866a0caaa63c1ad026d53160fa82bb0469530e22c9205a40a1efa251c01f004a00ac01890970945530686483eaa97f114c1f554bd8b5a5082a5dc0bf015e) (ReplayFast.packedGroup 6 0x12ac7204e6d87f20fdc455821f00b2015c02a956d1da63f34acd8e4f8c7a402a720c43d00ae0154ab78e6d1bea3904a6981a10a8618f47408e211c9e35a409e806f2b2922ae1f98025002e0f1c73a888187e616dc44080652a3222aa774c0b901524c1c99382f09ceb39d442f821f00b256447748e7300b201546fb94ff2a3d56863e2845ca9ff016473c869100aa37dc0d0843301a60fccad087a30e8a131c24b805900ae390c012801729fe4cc40328e332b4707d411955a18152016400b806f00e235ac707959f82ea456a73cc05700b2390c15682bb1ca218cc73c4ee99dd2217aac8c85f1e2e3ba402c854300aa37dc711813d10e955fe05b8021066e056a3d6c7ad07f939d61f98025002e39d41e2515f8ef60bf273ace7507e6217c10f805900aa127472e8df30956457c70e95718a86534a8afc0551be604f443c4e7d9cba0fe47304e7590be39d47748e609ceb0fe442f80591dd2397271ace7507ee39ba42fc21f1c6a55fc42f8e7c9bcb07d4120823290bf379402c8e6909ee0154011907d20423bbc1fd8433048a0ab483395831f5e1514ab88f630a66217c8af4de589ee015c02a802307ee0fe48368fe91dea409cac1959b1f6a15146f2557f843e13dc1f980551e2e567c1fb959d2b2255fc6fd5591843e567c25583f31c6a3c5c1fb95a12b46564472a55a387e60fdcace84f72afd5686ace84f700ae55fc723559f843e3c5c27b80591cea34fcabf559b887a0684255885d2b2b034412282ad0fde459c371800300cd564612288aa9e2f0fcca694f098d520e0c2a34e359c6a18f473ec0591cea0fe473e4e35843e13dc0118e351e1239fc2a295952aea015c02a8f1707f23bd4abd94fd895622aa78bc381017202a402c8e691f5e090c17888a1115a0cf4a7e4f0989ee0fcc05d80a92aea151c2354e7f80b2394e82183f9209d38d61f980592606550431e88b31b830fe41fb906c916734f4369c3fb1a59087e1f98e351cfe1b4cac883f907ee087c31e8f0920d9087eac88e351cfe1b4cacd821f2aea152a10fce350da65644acd83f700ae0154aba821f1eba3b9c7f0882d20351cfe0fc91f0843f38d436995912b36015c02a8023043e3b3c75e9583048a3acc1eb955d1b0e09b444d43d78042005c19e811a843f38d436995751ca60fcc02b8025002e008c1eb8fc91e96560c067813d03263e2401d824303ea47a437186e50dd21d4439f873b03a622cc130821f0ade0f1a459c0571f9255746e681611e320c947fa82b327b50f5e71a86d32aea394c02b802301a20f5c7a0951d2b06064c7b9803b048e019c374873b03a6075c1b58fdb066a0c8caae8f1702c237021ebc6d32b22091415683d68af717cc10d82fd28a215ea1ebc3f3004a005c1e386310b6e1624459885907ae164c7b5915f1f79566e1f983f72b3a4ac4acd559daa8234d2acdc3f707f20fcc01280171a9641b4accd5430d51564671a8e7f0da6564402c83f320fa0fec7849066ab2f0acc8bc559585222072ac8c6d300aa01647778e7f2b2215047b180571fce18f44169020a62b090c98a559385a60914a8d559180b2420aabfc5472aea4ac2a8ad5152119211e423919c9e13152c78495758042005c0bf811aaad309b489d4e818152005c740555d8152005cab4555b8326075aaa0c025002e19a433383c8a4d31fbc9345445a26a008400b86a90d2255fa89ac021002e44d2a15c0b90152008400b82f12b1644d63348120a0e350ac2ca506589da511269cc6a90c720d348cb4d3390aa220c43c88850ce24674413909d0fa6442435784b1057210d423b91628da739fc71a805900ae015436983fb07ee541c25d8d3320fe3f94776853f1ec2033c09e8193110621e433886851052209c3b9909d0fa6557c258847310f6146444291090572453412182fa9a67016402a853d0a863bc47b2813d2ab91b4e71a8e7f1ca634e429e853f226a550401080172a0e19a425d849d10f21b4c43fc6a9066e046a369c8830ce22154067805900ae015443f90651dca3f7c69983d907aa12a4342882703fa1b4c15d862d20e121fe2f6867107f21a1441488270fea1f4ca1585730bf621fa89ac0591dd23bda7adcf5107f23d3a77bcf5907f23d6a69ccd391dee0fe4774901da0de150c7af4ef780b241a4774c49d2a0d34e602c8021002e34e489a90689a73033caa083f300ae01541fc8ef72a0e12ec24e887910aa220c7748d391fc60f641ea867109521a1441381fd0da60ab47f5c63d20393ede012801707893bde067805700aa008400b906f1dee3fac24e8193251204747db815d258647a2aa0c021002e44d402c80552a820fe48348ee30a7e556aaa0d54120de3b9429f813d1eb5550629e85431dd204f47af4e7faa8239faaaac5b7079139fe73f8e531c6a0fe4aaa83f707f2015c8368fe10c7a391480d4e7faa8239fc1f980bb0152016483383fb2ae939fe7298e7f1c6955c605b80a900b207a40f7815d02fa0da490b8de0aaab015c01195832af622b2a98c64705f139fe1f98025002e0f1424e8e6900b2008cac18e7f1f5d39a602c80571fcd38d672983f300b2015c01280171c6a390c7348e732a6255541e385891cfe38caaaace3500b239a47398e751cee01546fb853f2a3f388c09e94ff80b254c402b8e4307e6009400b83c70b1255547194e6980b238d473b8e690a7a)))) (q (q (ReplayFast.packedGroup 6 0x13fe02b80591e7e07e415980c725d609321d8c21f00b201541458e9f01d6015c79f81052ab2460c15686e30ea21c3c9998f57076213fc6d38d95064e4f8c7a244ff843e0a2c02c83b102ba0414aac80571e7e460c375876d055a091406880a9002e48d404643b180b2015474f80eb020a556402b8f3f23061b8c37287092302034401c83f3022a12147db8f590762020c4558da71e8a4724798885b28390a2e10f803907e6016402b8055027e0a2c443881d09fe027c0c98eb91dda3b2c1fd9183048a3b8c37186e522ae1c247db8485022a003c11944ff843e04fc1f9805900ae015444a8fe51dda407c8c18245055a41f442c84fe912b087c09f80cf00720fcc02c805700aa0fec63d81d30e721b9c38580671cf233348c18eb9112a3f72666c05900aa405c7658895a51203ac444c485022920764448c7b110e207410f813f019e22540c981d30e721c4c41d4c7b8a62333244ac05900aa32dc9814889910e2074145821f00b2015477680eb11120da48d94889817202a417885fd00b234f435444ff832603ac09f80cf00721b8c37286e90e1e1fbc384873b106a04540e984850a6213fcaa84887843e05940ae80590152015400b888722b6360a443c15d043e059402c80a900ae005c443915b1b7d221e10f815d02ca207402c92e918f64c0c4168dca90fb460c1569138903b0a2c10f813f019e01640548017103a15242a5887d111205740af8895110e456c6ca489580b2377c76e8f2291130a2c40e8531043e04fc067803900b2015443288951dda22240c98e6a912b087c09f881d0516152c2a4886510fa14c4067803900b20154443888900ce1ba439d81d303260644745488986760cf405c80a91dd5221e27b805900ae0154abf8edd0a3236fc6c18dd103261a44699487d843e04fc0b2833710c92076145821f027e00e4082887d1112207403f81651da606147c18ccd00ae01647f288871bb6091473a8291203d2076145887d1112087c0828059103a06146ca8ddf199a225240ec8890d4a1a9c10f881d1bb633344568e79260e3ada6edc05900ae3f947918fad02be090c19b88869113016402b8edd1112377c6df8ccd1bb639146e54ddb80ae01646df86a50d4e02e40549307115a0bc412182911b6921f6145821f027e01648208ccd10f9222610f81651dba3b4c353813f007201647c18ccd066e0cd419288891bb640027c1c193019e02e405492cf112a39ac130833b1dd70bc473a8e789da7087c02c80551dda360c6668ed29dbb02a400b817b066a0232769c165066e22526edc26504d23b4a145c05900aa376c0c98191032a3a2c76e83231bb6064c02a8059196e087c09f81051e2e0a2c740818d10c9376e1f980bb0152376c2354ed38d4a016473a8e731f053ade05c80a92aa539e6ac980592a3637d61218f829bb7087c6ed87391bea1b9c02c80571cf233c47404e79827e033c8f48e8100b2005c011934719bd37d610f813f020a37d40c6828b10c937d610f813f019e00e439c86e700ce1cdc8c080590d4e1a946fa934b04c253747398e752b26546c8f48f829ceb005c94e4e73817202a4721d30705e137d602c80571b7e460c31e8dca9bb714c410f813f019e02e4054805903a6075c0b283691bea365414583350646376c1b582f11b950a2e02c821f1bea05947218de10a7a0a2a721c05918f61aa26fac15d25d13336299950e90ff059443f48ab80e607e4366487f8192020a436d3ad0789217e0b292d2903b005c011829904411d4e01f80c92ac90ff633084a4851718dc2a4421f90be0fcc02c805700aa37d41fe83fb043e3f3c7218eb91fca33c493085431e7e04f4958805700b233c435383d70ea65574a15886d1ede36fc1368fc6843f0ff401e8df510be087c02c828b103a22ac298854310fe065c6668e5d1a361aa47398021002e046a739c05500b23b5406780170046057419e8e6b0442538a666d44500b201546fb813d1cf2033c31e8e51048a453243fc0590042005c7118ccd10fd22ae05d881d01524a1a40ec28b07fa0fec6fa88ab10be01648208e7311661d4c7d68243103939ae09e92c300cd207602a80591dda21a409e8f612aea1aa23a9c69100460c7c86a881c85170ff41fd8df500b2008c7358e750ea607e40fa863720020a2c7d64e7580b218dc7394e6b87fa0fec45580590c6e55b23a9c85f07fa0fec6fa821f07e6016434886390c6e407c73582450ea539ae27b85490991377613680848ea702e405b80a900b2005c01186370bea17f4316954d04be024483b908120021d4c6ef43fd9bea22ac42f821f00b240cc7358d2d07fa47e473a8f592aea1aa402c80571fba18e480b82451bb90a2e145881c9bbb016402b8fdd017202dc0548017004618e42fa85fd0c5a553480b825f012241ac8318fff1bba07e43a9c5cd0ea539d627b81b90a910ff61f994d3115637d402c80551dc6217c2a18f59027a115c81983fd0d221eac4418e6d905e1a2a720c4ab10f137d61fc83f71156217c10f83f300aa37d489a8e410d2239b443c84ab2b023b92736c3f3043e217c45583f707f237d47208691099244d421e805700aa01940308e6d1dca3adc31885431d023bac74e8d810576164c0cb806f0e8139b603294fd043d39061fc83f71156217c1f980bb0152016402a956d1da639b4235813d0a863d326fac0551bea) (ReplayFast.packedGroup 6 0x550465a483b8a7a150c02a883b10aa06440ca81971d220c8c770485580aa3a940ce81a31d0e0c8c74d483b87ee00e429e854300aa0fcc02b883b1d3a3a5475288950c7a10f46bb8e9700de031c12282ad0dfa1fbc8c086e300ce559c749810b10b520ee1fb83f3027e20ec0548055002e507cac78d80907704fc06786a5007214c402a805702ca074c967873904c21b9c0338e731cea20ec12282471d4d20ee1fb83f300aa563c76443b187e60a2c14a853900aa07c410f810500720fe434883b11d4253c414a828b00aa0fe41f985392a8207c441d95851d9920ee14a805505160fe402b94e71d750ec634880552a82559c75895851d9a5514068805500ae3aec12180b701521aa41c181e7076205744438d848a7301541fb83f91dc90a561458059052a22041fb83f910aa21f429c8ef70a7e379c80e4539852a07c414583f707f2220442a869107e614e402b8fdf043e04ec41d9585203121f614a828b043e04ec1f98dca90ab0a541f99571043e04ec145829507e6372c10f813b10aa0a2c1fb8881052a03ac1f980570a6214f46ef80cf1bce3f8c41d887d1159379e10f813b1c820a2a6efc0571ebe3cf40d0843d095618f4aca8f469b97372c2644ddb87e6131a6e5ce4129a9372689886ae90bf00fc42f488185160fcc012801711020f1a39ec1d32b421cf26dfc53d2111369e26e815a9b37064c06a91669b0708842c64d338cd2199426048ad832603ac45687130e72074c0b2863d1b9121f62988193019e02a400b889510fa22b663d8fea90fb1c4c39c923903a520ee0c980cf01d6460c12282ad0dc61b9c3879157106a0f641ea93588a735504698429587e614e414583f907ee0a5402b959d043e04ec0f880b90a9620ec81386390d5221a4a0d82912af520ee02b8fe90276539a14ac21f027621e410f813b051620ec42a83f700ae0f5414a8fe10c7a3d7480d80cf032621f214ac28b07b2087c09d883b07e60fdcace8057052a551435488ad1e8218f47a59183048a0ab43719157047122b6082813b115a55fc9d6833710ed22b6082818510ca21b60b2815f1b3520ee29c83f305160fdcace821f027603ac0828541115a21b414a8879095620ea456c5390a82087c09d828b07ee015c7f090730c7a566c80d483b85160fe410f803900ae3fb46f3908b2a2a01bc1cc91830dc65074ab38fba8a73087c09d828b1c8214e410f813b29aa220a40ec245117114e61f980bb015211ac14583f907ee41b402b8fe9043e04141f980bb016e207425584af211a1a14293883110664eb43f6879325123ed412188ad00ae3fa47da82430a7214d427991c4903b087c09d88788a0f197c18d41f1843e07c409d850700aa3b62283c21f020a07c4a97828b07e601541fc95712a090a56aa280a9002e507c35441f183e20344063828b07f20fdc1f98295201e402c44a8dc6852b18f40f880cf018e0a2c1fc80a900b2005c68f8dd51eb618e43548295251d07c614583f900b2015c0f885072ada3f4c8f495671f29141e10f81f105160fdc02b85071f9a460c7274507843e00e40f880670c7a559ca7541f18dc61c3c372828b07f2087c02a8507103a20ec73f8ed701d607c429f8c7b20a107c610f828b07f2015476b80eb07e655043848039004a005c1e283c7090a161408a815d290a07c241dc507103a0fcc05d80a900aa20ec9008ed890770fcc05d80a924020a2c1f994d30a823904829481d8dc61c3c10f80551a6620747a9883b1db134ce10f80550dc61c3c14583f91ea220ec76b481d87e6550405d80a92a8a11ac374873b043e0154298853d0d52207474c8edb032e074c0b2815f1afe3b74744481d843e1b8c387828b01d620747aa8c7b834212ac097481d843e1b8c387883a8a0f0a2c1fb80571f9a0fe481b86eb0eda1b8c3d791570172016401186310c7a51cc805843f0b260ac412282dd22f2183413094111fed0a2e1f980bb015201641458507103a31eca969201208131ee40e821f00aa01642838ed50276015c7e7828b07e6005c01195712082034c63d86e323d24f7c7c84c7b8a0e087c02a80591daa0fcc63d8d1b0152005c39095450d520c8c19b83351e3a02349f881631ba1333619b86a898f7015402b831291570cfc189481d80b2410c283c507103a0a2a444c15d111121b6012801710da14a240ec81d07e6009400b83c70b1239e44524895aa823a02443c1f5055a216c37987450465216e13680808a0f0a2c10f850710b604ec43a485b80b20154a998eec8a0f18dc78b854107e6016442d95711e12141a42dc3f30cd242fc69f4507903a01641f9805700aa216c99b80d11a7e3bbc7f3813b01d6460c15686e30e1e1c84999905f29a61aa42a0832321063c940ce80710fde04bc283814a90b7150cab9481d870e18f48d783f300b2009400b8e692ac613fe83383fb20f90ec605b80a924ea079a145c21f00b2015c1458f4f1e7e0ec47a484ff103a0a4cab08f30903b02a400b809089ff016401c8da7018e13fc40e86f30105207627f80591b4e031c02a8e9f01d6015c79f81052ab200e41f986e70e1647a408a8f31090a4a2431e8f5907f63d8227fc0591b4e031c02a8e9f01d6015c79f81052ab202e40548d95103a3d5c0cf82b92666453438b82430f0a3cc41a2836905e2098413f84ff1e89207605c80a900b20dec1938f4523b2)) (q (ReplayFast.packedGroup 6 0x546aa97c50127d5547e1d2844b0849546e3e4848f02262864404935f142946460aa9190aa33056c1975105876a4412a8bc5ef10215456333938ca8ab005c0119454aa1f085ca82c6970aa217bc863d0c70ae9525634b85510bde5252a81c6310d7d53fe038806f11e650c42c98d8aa9fb079c2a454e78396070c4d854e3a6061a222eac6510ba9537603e9097093e12841cf81170065534e334938ca10f180c84354cf8cea14243704ec980fa00cc08d8ec8a17f42fc4fb54c78396250292ac07d093e12841cf9254a963140460f54af803e0e7ca5154ad90161fdca3f54a3894a522e07c811aa90307c447148c783e2231aa3cc02f003e0482a39c9c1021e51caa15c0252855468608791a0a8e751048d054458ce230ca9afc5ef26bd50f618f8cd8953b085c54e542b817610aaa0fc3ad08554e8e855935ca6c719f42da51bfa6c64be28bbc341237d203e339860323b2203c406833f22ed203e8ec880f0fc24e8c9ae5417862e50460d680fd02b541b634488290ee61f24836540d8ca6123a8c9c33f23261a229f6d54b0d154f966358c4b0d2a4d629f1c66d1c9d4f1e414868aa74b204441088290eea4e429d1c14329914e762848c2aa72f072c0b8536fa72e05c29b6c11305f94d6685592f8a10f1424843534b8482165a99ac665266319ec331508787b2421a994c77505f92fde27e850117ed4c9e089810f12894c0ea6c8828a5f311c4a3b52f188e251dc3369362a5d719e498d510588e244149ae52e9a13a1aca882d105091928be0898a2ea5a7498498d52cf8c06279a94ec113021e24c2947c36324e94a2606c911a8dbb1b741b951ab88de46aa943c01f044d49d636192618cae1aa291cc44f0c7d48ae237918285430a841b85201817a07ba876d0ed0d1547e61ec8594a3b3155430185d6a38b1acc9e39536a36712fc2a251ab8226460a8c9d1a722154646271865b2719460e33886dea2f319c436ec6dd0f1d44c689886b2a2ef213c35851538d4243cc3bd865105f145363ba82f8a27306940f350f7834a030a879c6972745436e9b6868aa19f19b485450bf838a25b2851ce611c3a14cc732488b83e2222a850c495211750f417e48d983e22362840c1cb02d541de33c86c283db06940f6506b8d2e17bc835506da742123a835c551274505be089816ea0cf1a54831c66d2349409e8d1868aa03b1a5c9d2501b81a6530a805c43b295d400602893309fff03249674ff78336454a7f5c19b2325217e064885e9fcb1a8c97c4fe381a6533a7efc0cb23553f7603794b085c303641704fc78342433a7dbc2b506953e1621a91768daf034c36b4f8381a2436a42ac5f910a93d7e07093289bbb01046ee4f5989e253427abc19d29593d262f794809e8f037c9f24f45887e505a79fc0cd01053cf6161940c9e6300fc9a544d589d61352792c0cd25e13c8e15a824c9e2f035c8514f0d81aa4282424c43710913c2615b9190908300dc4204d8580a236124e2c42f138914ae0d8852a9df706c46d343b181ba0ec243fc03f10fd3bd62fc94789ddb17bc77d4eeb81fa531a774c4f127913b9e06f941e903f031c40f4ee58666438a771c5f7273920ee2d0883a9dc306c499a4edd8bba43da76dc5d9051e3b32769c5fd0bea3b3476980af0126024474f801f08513b4e2fe85f51d9a461c2128e9f003e0252766ce9b1d720242765d187084a11e4764c39f09493aee8c3842507564e5275cc01d003e3ade12f80c108493ac635f86c50cbe0c9c2714ea78b261b2a750c15509c93a7e3538e9d82aa0cba74dc0ad015e097c01884249d33115416580c29d2f090c1228f849d2b11449a84e93843609ea748c4a51d1b041417e4e8b89721512744c1e30a913a1e0aa8d769d0317ec47885fd0bda01bc03988c10bea086c47a827b0eb64dba73fc4bb0d2539e63fb85749ce70d5ca594e6b842a17cc9e54e69805a006c1134e4fa6da1a22722d14b00d139061c388689beb037c049475784c61d5a365d22b0d95379e0fc94a29bbf01340914dab89da13d4508486d90da36ac7864c698cee19c433a8c689b970cbc13f90e49b930ed45344895806e22526c3c1f5057208ca6c2c27f1b03162410082249aef11e427145678ace00ca4f3c66d1b9127161cb8416915b1694a5f489b840a43ca44ac0c727da019a443d517048a37d2295c44d09ba14aa440c8810426085c4f34881938a086c4e9487d8bfa0bc2434c0e103ce0f34178485b80fa015418891290cc60eb4019485584b20a7a41dc65d0cb219848948539858208fa1d8c283052b012c046428ba1aa079a10fc66f0a9e522c34341f1817602a402a83f305160a541d883f91dea11ac02a83b100ae0a54145821f03e23af41fc8ef50c7a3b3c12285391df21504751813f10d114e627b854707e601541fc8ef507ee3b9caa28cbb09ee3c2402b8ebd0c7a3b3c12288951b0e02dc05486a92ace3acc13681e7067a226a1d8c29505160ec441d83f3017602a4012801707ee215423595990a7120ee0f883b1052a0a2c10f95030d4a1a9c02a810500ae00e41fc8f170a723aecab38eb104863a84a7880cf23d21b8c372918110763b347748e731b0a09849a5483ba2ae015402b8ebb03ea0ab411a83d31076361476e8e8d00e203b4a0e483b82ca216a1d8c29503e20a2c10f83f307620fdc43e86a7107521f6958885580aa) (q (ReplayFast.packedGroup 6 0x197c36155a58d1220bc4028594ab43153c33790a8a5d30cac344833f25d2209a2eac7731012175417c51f98aaa180c8fc511d8f261d8c3bd83732b4209f22e9c33f2239173e2f8866d0d1220a441988090f260dcc169863f0c02173c2e9865104c64fb2ad0c16505f9567628086e0ab371a0418c55998f2646d28e2c50123893bb607092f305e1122e34488290fea1dcc776848b05f9564e17e93bb0ef225fc5c787cf29a1563ea1f94d0aa83050c198536ba1fa4daaa20c66529094cc619f8328a19f19e435f4c199b0655020b7d55302dd2ba63fc947e8413044c27a906c82df05bcac78ae902de082460c8bbd15a22ee486793311775433e5da821b0aa21a7c8674c19ab1e3a7427a8a1d1432306450d93318cca521475b842507560eb49984c1989ea285433684f513ba086c2a8869f21512ba6a208bb9288205bc20a869715d216dc2df8bbd15a217c440888231052203473c919d18312ba6a20816f15d1564622b86010c7d2bae024809495d3564cac88415203a1a5c411880d1cf22ba4ac08c150b763042574caeb0b762ba2ac9d0c92b232bb460b958184365412a20c2091d3a510450c816f2b02563e6c184250cce521475b5585943a39e450b558184123a74a2095810d2e55c4411880d082a286c50e8e790b76285aac0ce9d0d2e516eab890269d3b0cdc74e5441a8b656042df9440ab0305bca2d9580a94f0eaca5355818226558e56e91b117ca54e65f9821b0d2a457e8af86a0a8b705bca2d85bf0b6e10548a69538962b2c7473c8b14aa731a5c56f8bf517da17c4411880d1cf1516e0b7945aa36711948d9545ba29a516c0899538aa833adc21255398d2e4074411880d0d421dec20a93e31cf2454ca8dcbe70b762f8a9f1c697203a1a843bd93e2a8b71a5c80e8823101a10545708adf1cf216ec56d53e397d2454e10d82fca1931a5c831901d8bde43226c1c031003e360a75bc0c1015e4b4a73cc5550c06173a104c16f082a092c75b8209203a454c73c535f9d6e3ae4766945a9cf31a7c5dc8ad1176a15449af821b1cf2202a8a9c16f203a4f8c27a951b22a6515450c53e38cca52149f1551b9436515619b815509c6196c3545153882a092c0b78ecd1d723adc104901d09ea454c9af880b1d9a3ae475b945b10561dd427a89dd043642528a9d45b1429407680e816f1d6e08245dc824b082a41ac5da501da03a546c8a9816f1d6e0824a2a8a18aa370554a42865b09c551561258415290a196c271815528a9454e80e816f1d6e08248a6915306664a9c5f851538496105434b811320d643248a954fd86660d3419551b197ca17cc56e50c98be22b6280ec16f1d6e082444d824b2a3e10549f190c929fa2fc4ab9906b21e6407451e854d0aaa18040aa91b118bd516e19b815528b553f6864816f27c63adc1048ecd04961054a8d94fd2a9628eaa8dc33702aa062c082906ca9fb10541259455a0d628528d8c5b50cbe138a864c16f27c6432459e816f21924f8c75b820923622fc29f1ce9b27c610941d592a7064a138a9f1c0c125a70bc491c51b182ba3a6c125841524ea4a9c19284e323620eac21280bf251f110ca7e5275a0d62f9a8d8c41520d654e2864c41502de092c75b820902ba044ca8d4eb7805a00bc75b42099d7208240188d83875a0e7c6c14209884a43241048201232316342e083c482df05bc19a9191236249d4947938d06c2196c271832725a64a6e94d8a0d09e62eca94dc4f109ea284a8d8d191066a05bc953841527c646c4a2a8bb917762cbc50683350d3e13cc5d98bbd271a199c1948bb5067e154494d919ca8ab0cd4953869f09e213d45098a19143a286c4f8938d0cda199c1948a15067e1544344929b905220cc40487930b9e0db430082d30c7e0a7c151846925354f8e8c8816f082a092c19a92a728aa2ee45dd8bbd271a199c5da93e326bd515619a92a709ea286450e8a1b271a19b43338a151c9e4d7a0b7c335254e554c0b78bb902de2eec9c686670d2e2ef45da85ef20c505beaa9816ea5a701f49698425004a030c90f846905464d542a4416fa32205bc50c9441822641b45f8514d822641b20b7d19102de1a5c9c686672ae2409c50d416f8d2e0cd4aa0807d229a4e3419786670286055c089906d2ae61a840b7873300fe05ac15194550372558a836d44120d9558e2a48443243d45368a68bdf0226558c5f0514d866a55048c891b1229a56028d8c2eb24720a7c1518425009200c48ad80ad01be4dd48d8862aab03286c50e866d0d12209c84e833506520cfc3598a0ea29b55048a68b3d2aff044cab18b3eaaf719b434b91a4a29b044c86c837102861f44840848f0e5e194c8a643718e661e4c0e5833521b20ca40a1833f02da0dc403f82d3054555d62f78bd8aae717bc5f355718bde2852ab7c603292955b61d6856caacf0dbc300833f0d895596405882b2249558e336906caa835454aa0556183961b7291cc44324715576240815909c5556610b93ca96c7110c212421f843e2d8aaa9c35f2aa319fc36153a1a742124aaa0c24b082a55045da906b1771550619a92a72a8154e60898bd917862fa40e58ee98a0254e477455418496464420a95412a9741ac50c811317e2546ea20868910521dcc9d0951aaa83092c8c884152a6754cc0898a14aa6754cc5f35537985e46ac51d5533a8821a244148bc308de) (ReplayFast.packedGroup 6 0x461c15085bb0bfa0304018825f0bf61a9c2f68415124e28f4a9b8abf1d621a5ca9b935917b5249e2fd86a70852461ca9b802f017e10543e8d35f17ad0a860b780f52a6e17ec2fe85ed082a0a845f98a39147e2f72150c41502de03d42f686a70bfa17ec15095370fa2249c5ea90ab25f22f7a493d5372af51f46a8d953720cd0a868c380c1017e10a4017803104be516c0ae951881eb05bc3e8842705424f8c07a954b1d12286207acb6101e91f4607a85bf02de0a8407a90e1230e10a42218031003e0e7c11385c517e62f4c5f2871f0fa2142427e8c2a8fa33ea48379069042e0fe4535471f876a2dda07ac16f101e03d2286c10f091d142e5808c411896086c33689ab021e538a07ac16f27c60a845168c3b153a11c4276816f084e10548318a41124e152474481b916ca26fc087848f0f8e1f443ed87930e3e1dec268837306de050417c85090a1a142c1a080f501a2462a831c66d2342262a54ecc3b1882312c33689ab021e1a244148773153a0bf261dcc4d18d613b4a394a398d2a28e45808c41189617cc83146db9472313458d8c6b0d3217cc10d86da947f4bc49f24a2d82de0a845164a3989da13c461d4a2d882a2f4c5ee8bf325e22fc2150c2a127c605bc20a90c92ac646fc213954b06663a248c38429203a030401885bb04be220451685510aea1fcc4039584945b28fc5168eb1147146fe20a9187085254dc0608eb7006216ec199825f237e5604570956f95aa3ac456d51bf866628f45f44eb18c0619cc758884b26621ac2864c2a116c319949c64abfaade2f4251ecbcf17b22f8c27e8eb1109656c2150c16f0542203ea8a9562854305bc407842727c646fc15045cf93d6560451e42a1882a461c21480c1247200c412f95b5054213b46d5854915aa2f540dc81e30b9e2cca150c2d32b6a43241508e8914350a8680e869714360cdc2a481b906520cfc1508b612b022afa8dfc16f237e56e2adec7f70f1d56ee2a882170ae946fe20a9187085202fc01791bf0d3e13b45ea8a75179e19b410b9338a37f0cd4add8bd52ae61a5c41f91bf24e956ee33690670bde2f3c8d08988ab7305bcadad5b52b6f13b45eb55b597ea204cad9c697204d4d7e409869726be20fc8dfc24b0fc254648df935c902717bc5f4480f82de204c4079562ab5b17c441f4eb18fba20249ae8eb123b1203e40995ad101e2f7c0b784150b6e2f5497c84fd0fc221445f695b18c0619cc357480fab6605bc20a85b7179a0cd45ed880f0c0656c2ad9c33502de105497885b7233a20a44048bd10c064764ad8d3d3103556b640995ad17e956be23893b2ab5b2f84ad684150b6e2fbc89288290fba424c5e555ad82de2f5aad4c14329f942ae2f786972155546e62184ed2a3530a62848c28ab4f097c9e64ae9ab022c12246cae90f9a1232409c81327c605bc20a918708520304018825f28b6569ca9b901d0d2e20e43ed92f926ba050c19783371425569ea9b901d20ce2f52a2dd187018210a4018825f2a6e407434b841517ae20e43ed8bf526ba516c8dfc14325ed204e0b78813082a54dc8df8bdf2ae61a5c9ac8bd4a37f54dc8df957520cd46fe33691bf179e17bc833553789da13c45e6481382de10548c3842d17ea2f844098be8a12b043c836481384c217bc278869720d62084a4a877510560adc89286111026458412681f72129516e34b8dab28b54f8e0b7953727c6558e6c18428a7c754dc9f1811309ea558aa06c5f3043620843ba87cb281a0beaaa5ceb7230d54de0ae816f066a461c21480bf005e0eb41cf95192a6e163413f9238aa6f05bc21493e3075a0eaca9b9539a66a2fc2a9bc41502de4f8c27a815d230e0cd4214802f017e546412586832a9654da758c24b1d6154ce7158e3b0b2638caa8dc69718a62c3c62185f126b1023606d808ca7c705740b791870852030405f8031005e056c9f1825f1d6e0ccc19753e382de10a41cf83ad005e461c05f84f502ba105419a9519049641ac9f1923904fe163493a85bb26be2f3c4078be2a7c710540ae9187085200bc05f83352a32092c1cf83ad247209fc2c6868309ea41ac0ae9532a6bf41ac5f44eb182860cba0b7d55327c62ee40b785fd26be4f8c7588a0ca23b35ac2558d729d63546c0b793e30bf62ed475885fd17764474ad58b2ea23b1544538821b0bda0b6488e87fd0ae9546e9f1816f0bf617b47588bb5177a19b475dc21b26713ac62fe8ad09d3f3a7c75d844f1d6150feaa685fd0d4e01f43628329089e189474d80c2a5d719e497586bf084a52641d58662a7c7554c0b785fd26be4f8c50c85fb0bfa17b427a8be5022654e456e4495a87e12529f1d5a702de17f49af93e3082a546cad485bb143556a62fd8a150436287433685fb142a15442f690a8aa3717ec50a85ed142e561440587f71cd6272a9f1d5a702de17ec2f693e32a36086c08984f50d2e457aa8dc4f50d2e1054411880d1cf24534a8d53e38bf617f408984f527c5569ead3816f0bfa4d7cad4954d0d4e1a8c2f689dd022613d434b955d082a41ac41f824b0e620cbc0a1816b1d722ae40e18954ab4f569c0b755a9882a56a4ad355aba79a0d3433d831d11360c52ad4c5fd15b62b844ee860309ea5252ad3c5fb0bfa2b6275cc68100fa53f49e684df1d72509c9ec8032a6bf4d7c74f4f818c723e02ad2c3d92b490d8e0ab836309c6))))) (q (q (q (ReplayFast.packedGroup 6 0x393c61e84ef146d393e27584f3146138c62c6827f0c7d29ae44d8328947b0cbc19582c904bd17562e78a6b0ba9204e5f084eb17ad1756aa985cf08520e7c1d58031230e110c06080f50cd217542a49063094a05cc19b86a90bfa097c97b45d58b9e10a41cf83ad07563ae407a8415102638c425281050bde1a5c334928f0baa28f42758bd715aa19b4584c21b29c528f65f0866d147a538c10d93d9161138c62f7856f0d2e393c94748138b9e3ae407a88131c612a8e59a84eb1665204e214839f0756129408283ad0d2e1054551928f21c2204c33690c90b6e2fa2409c5ed0d12538c414820d0ee61f742c682f910262f3c3299476a1c317b45f095750cda45dc2c64aa3873e0eac2528105075a19a420a8aa30bab17f42ea866b0cc517562528105066e1754a71824b041a4d641524aa3882a2a8c275816f179d2a8e34f8aa317b138c6214839f075600bc8c380bf0d2e03d420a8eaf066a54641258e3121c243cc32191a4a1c30cd420a9571143a16dc50b90e1224938c6718866d0ba94d7e336935ea6eb086c527535f8ce2309a7d5c6531f55175634f84a5020a1a242ea8828a6b30cdc2528177065d4a3e4108775094a0414a9891a49d73173c75c5063817e418a75cc429005e05741d5801f006250ac76480f49d5f10a401891870182097c01780bf015e546435392d28b9f3abc07a847909c6055c2e78669290a316420a8bf51d724a3c835824b27994be64108fab8eea1fdc17d8fab0af14a3e33494850bf62f9a75cc669290a17ecaa685fd0bda557474384151d624a3c5f38b7917924be475c8beca5f319d42a886031cf20f6440588030b293abe75785cea5e311e424f93ad237f0e7c8d9c04f078d3abe07a847909c6055c334948518b217ecaa685fd2aba3ae42f69489219246cc8df8be31d5e2b6a947c4651d1546fe2f684152aca39e28d9d0c929122fa45708eaf843642a262cc353287d173e07a8eaf0b9d30662fd8c18954f2d6427989fc954716dc55188290d1219b462c4aa38b6e1dcc40482fd154e39e4584821315452a9e5868213154d45de344820d260543863018829104e202484e91d927a6503a62cc66f18b143263368ed38cde2fba757c5fb183217eca6945cf81ea11e427181572aba3a1c86485cf21563ac22e7c0f51d0e3b4c86485cf21922cf407a84791d0e5574271815721564384864841517be17bc23c84e302861a5c75781cb102252543c69566a1c32f9c864ced301ea11e427181572aba3a1c87090c8a23f1554ad2510584262a82870c47921564384727ce710aa21a7c50786711c9d438673884f315ae086c4c38bc102164c0c84d4111839619b43448829106220cc39687ed0f2642040b685370a76442c08884330a0a03348bb50c99da64074ad950aba0c610940188025003e3b22831c0af251d3eae1d7810509493ea6a2982fc9ef30d6c1944ed38bfa534c07a4eb1943613cc5ef4eafaae61a5c408878d107e1fb439881cb2102042c29b89c30a0230c4a4a86ad06dd39c65ec84f31429393e92989ca9c632f842798a1c9b6711e461dc051009a129226ac4fd0fbe213426a8c2ba2462d960a1939882df17ec6c140f581ea05bc5dc480f8c0639e48a0940e82df05bc4078b6188520eac1d693348fa31f445d84abf8cca142a54ec5ef2b75203e407816f14d7461c21480c10886113c01895a7147f17f49ba480faaa6203a516d239124f0b4c88f8686901f05bc49385fb101d249e07a8b2f01ea2eec516816f124e03d42138415230e10a41d58bbd0cda28f45db854903721a24419879306e60b4c91c86a327b128f633685ef1c9e39e2516c0f5176926fe2f790a728fd249e0b780f5124e2ed24d5c47317f9249e5d887d12a0a085c53847d189d62eca246c3b509191c7e1da8f4928be1fea07ad55301e9142e2fe938c85434e3460c41098436085c52340f582de438407a85ed0d4e17f47408ed30bf6461c21480c1017e10b4221844f006200bc00f839f0452097c150850b2366048409b87d1124e2f9438f810904362c044af8af5021e142473841099c623de47d48fa31b663abc7d28fab0212043c15b80cd034212ac8b34927ab6e10545708be90436249c0a1818b264e564a493cbd7220a2dea3e8c16f01ea0a842858429003e00bc8c385bb236617f4060803104be17ec114839f017e3b4c35385ed082a1f4449381212a32062c0a18a2d1356086c2768b6f130a0ed44df4a2d945a28e62768bce945b1a5c41f88390fc2201c9ae8e79187d249e20a816f01ea1a9c2fe85fb230e030405f8429005e00c428585bb0fa2097cab747d1ab6e1f42285c0f502de17f4214801f0bf600bc76986a70bda10544938c3b0d2a28b42858dab132a503456e450b8d2a142c09084ed0316050c9d14a2d9882318c2769066937f043c718492782de03d435385fd0bf60a848c384430a9206e406084290062097c49384ed1b562f5456a8bcf1d12086c599933127fd249e0b780f50bda1a9c2fe8ed3230e0304214803104be007c01780bf082a249c4d5c6972a3204840c58143135620fca0687e1021e4d744c249ab8d2e4e8c56a492782de03d42f686a70bfa3b4c2fd91870d2e0304214803104be007c01780bf082a20fc3f095190242062c0a1935d179d0a8607a816f0bda10541508bf30d2a54dc5ee935917a50a860b780f50852) (ReplayFast.packedGroup 6 0x576e8bb86b2abb313c4087915eabaf0ebc2bc42fb84360bea577c4fd15dd266e27e8501133557562a885d08ebf086c3af827aa963564ca589482a84b509451e55d381ea1392a41c155066e4e5427391932905567660b8bfb0cea5672ae8c7630ff952c623c94b0980313c42758c00ab9f1a6434b8c40ab9b441c22a90768fbf1f7c2595547889a149aa1dc15528752c4eaa385730a9e2c4a80ed01d2361572e99283f0ab77007401695baab93061c0c495c7808e0482ad6c6972b594d963389364ab8b02fc2355599839e566435055c3889a461aae0c1cf27d556fe00e802d024156ee090928cab731a6434b8bd2a963055419b94b0ab6b123c83793eaab5f226cad3c2ff06515696a4184e6ab1f043cac754b1890228f400e94b0ab270d7c8405585815e14b2abdc81110961abaabac6950d2e31aaab9c44d084955be946801d147955b658c832b067e442432382f704262aca3cbc6c90f2e0ee2ab1c3372ac5559e27b86c2aa9b0cdcaa65537839e0dca3e8d5370fa155965dc85f115a1558e831814d02a2558a946c187251a062a1e2c01d00620f12ab1d3cd113619fc947554da0c605341af95532966552e3118526a87f199c2ad93d6a0ff1a5c83f537ba6f61deca1f82f6aa7313dcad8553197a617c456a543988e250e2a8dcbdd0be22b5aa8cc6990d2e3012a69c4f109da30f2a58c12128fd0db616c836ca95f07c443854a389d6301aa4ac079005228f2a49c13706255226264849ea9071134296547f866e514c19581a9030d51de0a88a3ca7c70cdc8318151066e418c9f1814d026d51ce58191b915ed517e1a9838aa8b71a6441c87db23722cc2a29c1870316036c0f7544f8d321a5c625537b90664deaa1fc64d0c8e4692a15c2bf04bd50360d89192a7cb0b2c36053e386be19fc535831a9dbb0ca476e8662a7b30e7c21253d58cce158433153d397e617c457053bf8d2e51829d2c5550c064f54a0753a397e217c456f5399866e4ee29acc1df07194cc62fd92a6a653050c19552eba9f21ac2947c34d292549d610982f6a37f1424aab5193836e0caa8bbc33f210143ce28089e6a1c3431411050ab8286135a840c67b1d5f0cdc757475fa6521d7a83fc6950d323132766cecd03150bee41088230eea1d8417d827b00fe513a837c1050372061a831c35f06553b2e1af83289d931a64ad74eb98f1a0dca5afc1cb16be05c2757c32b065205340a8889b29253a3627884eb180931662809126945b09b417e480d89e628623efc7d70fbd173e9d284d58c8219348b7421fa33a42a441486512a91044607a8669022250ac406811108520eb41d585cf2a7204448c3844f0886087c51f85fd0b9e2f7426a931b0d8a19ac19f8a2d167513562e7811117a6173c5f98415066a467441584d498af41bc1fb907e9613041455ed3030d15087e08885cf043e10a41d583ad2a71087e2e78111085205bc10f80f493431a648d2421fa36210a41cf83ab094a04145ee821f251e1a643208b011612310210fc4eb17a5044607a866908f2044410f84bb277e151424f8465157a46fa10fc0f50cd2142c23c84e302ae3a1c2e7821f290a316450c8add0cd252142fd8be504362fcc5f8898b0cda0a8608594e2843f03d4088847909c6055caae8e872155044607a86690222142cad580f50cd2044428592eb1d0e173c150847909c6050c8d88bdd043e2862399cb1b0be6319210fc4f3043e1a5441f87310e6626840858970934313cc0b581c512e11cce2798695107e1cc40e58c5727d6042c28089a0843f13cc5b38b1b18ca086c10f873318ad087e08589c0822303d42e7811117ba2fc4743821f1431360e74693ac843f11e427181570cd2521462c84f30cd252142f6821e8e671cbc39987750d42193417d421fa0ce2fca088c0f51d0e173c33481110542142c5f88bdd143246c4a41847909c6050c6c181051d961294227931b075e1b143359193043d0a862fd82a08223173c0888bf09b0713cc5af8c5716752d7e39787330eea1a8432682f8822303d42e784791d0e138c0a18bdd02222d7c4fd411188f2138c0a1811116752d7e50c811189e604445f94abd8bf6110c2128d83066a4ac210fcb5f157a17cc10f4c5789e64202088c66d0396419c344882910661cb43c9816d06e609c40884b61a9b2212a268c47309a1173e62b8b610b9d393e27e94b098bf13ac5e74c578b9e16ec2e785c501ea173c743847909c6317ca5785bf18ae0f1a62fc4790b7e528c62bc01d2ada4cd2407c21b15c1175610d821714a1173e07a86690b9e50ac2ea880d884e15242148031005e007c1d5839f1d92129419b81730d5217f451e45d5aaa6173c2ea8e3108520e7c1d5801f006250ac07a8415101a203ca6e84a5162a55cc727824b18ae41ac879855518bd393e19a85fd044e0a940bb92f69c632f542758bde962b1704264480f8b9e461c4068335085200bc05f85d5082a393ca8c824b24ea173c8c3844f0886203405f8429005e0cd4a8c85fd073e0eb4718480d8b9e175407a8b1508520eac0b79573230e030420a880f17ce19a49ec880c901f0eac018833704be19a420a880e98af16f4264480fa7b2203a58ac5cf0852461c01880c104be4f34757480d8d2e208c40695811629203e9988eb909d631744078c569d7331244078c4e94af086c10b8a56985b142427e8c2c9c9f)) (q (ReplayFast.packedGroup 6 0x1b6e9cc8aa305f6191463194b118ca19b46098337185e11bc28086db1026310236dc64505f64e646098c2f08de52c46328aa318c60cdc0aa832b067e471483791828c8b52c457282fb27320cdc322869f09d61b6c5818c45183e19b43448829104e202484e93a50d6630fc19f86811d5d1b6e27882fb27320cdc6008c1717f6055433692e88c8b52c457282fb27320cdc3228b03107e17c45888af315fa2bbc33686da907f2b9434b82fb273251845e14645a9622b9434b82fb27320cdc322883f0be22b9c5888af315fa11bc3368aef102520fe8d29067288919169cc82fb29620cdc0aa832b067e19142f88ae716222bcc9e2906f2389191619b815506560cfca58948308da0cbc9cc82fb0d2e20fcace87cf091e04140c38ecd037219147504ae5a7320bec5518be6949719b49298a4a8acf43f41c842fb85f62f7457285670cda17bc2a8925305f629da2b3c2fb27c62f822b2c5650acd2b9617d8aa317bd1f5e2f7884b0f171fd4a2443038cea11cc19f82ff06064424571884d0ee21e2c3eb8b5a8fc311cc41f94cf0fc20cfc99484d295c71f4c84e84730a1212cc88481272a412a7e2848af09387014495646db88e6204a17dc9c30db60bec9cc84eb0d32577457a91b128c1270e36d82fb153e270a409c8130d112a7e2f784eb20cd270e36d82fb0bde13ac34c8337153e270c275906302864d94526821726f52a7e2f795da9387518457c48139052209c3ee909d1856134a370ce6d0ae91b6e37082fb16961b6c3348b03135a204c9e694fd11360534947868113862c04623821b2b41270e336933904362a7a36dc6e105f62d2c36d8839279a53f444d814d251e1a044e18e8d160217cc83349c38cda270c54fcaef259e2bfa4e1c5ef1d7520e60aa94fc8dc30bec409866d0dc22c0c4e18b010bde154441c49c3843617cc40982fb0cda087a370c2fb102619b434a86e113862c0457285ef09e246924e1c7d10be64692370c2fb066e0554195833f0dc2270c27890670bde2bd42808846938719b48988ae28dc3055433683370be6086c37084f113862d042a8925314bd270e9ff906f29c51b862f981550cda1b8427b95d29073494c52748138db62c0ca9882fb27c641fc61386711026469240cd46b104d1f2e08294e28c8b13dc9f545d18fee1dd417e82f7020a1944aeb84a485f717442758699099a2d945518b1916960becab193cd29fa226c0a1814d251e197c32284fd107e1f84a3988190436193c32992f88c8b13ac34c9463186d0bee2e884eb0d3213345b28aa316320cdc41088390fb61f2c27e864504960bec0a194731032086c236864f1f550bee34c881110960cdc195833f299e442457b864705f51f2e55185d109d61a6458c87cb02862a8c2758699099a2c6441c87db2372553461b47cb866e418c1958b69067e1a843c9910f138517463e58b6515462c645a58b03189630942a88a9f0a0253f40a693cd0496226c94786811892180c2e895b0953f2a8c5b28b032ac6313a3e5ca9f02aa1f2a54fcb5316ca2a8c58c833706562a7c19f8c250a0219d471886e094d70d7c33f8a6a96a72d9455193e3189e2c0e0aa8a9f866e0cac33484791d0e520c35d9424935b17b4a4247cb95462c0c5a9944f16322a7c4d68e312b311cce2f787328db72d94a588aa30f9641fc60486db0bde5782604cc0915da560460d47cb96ca52c49cc8bbd09e21f2c58d87332bb51f2ea588bbd09e20cdc0aa832f04961a5c2f7882120d61f2c20a84e71d4211b427b95b496cb31ac5519399296255d46338c53182a318c58785f109e20cdc408884b2ada310c5b28c30aadb0cdc0aa832b067e1acc6185439913605349474c6b95462f7c5518b19296255d419b95e718d62c745818b6515ed31ae5518b19296255d4af284f110721f6c350877b1022212caf383372bd231ac62584fd2872050cab655e9abca13c4ac055e782aa0cdc51e801d06560cfc55194b12bca2fd49468105278a2f228a0c75d0f192c662f985ef163117468a085d0abcb2a8c5dd55e3a7322f62ad6d1ad08b11b1e0a1824b2b5a20e43f0880709a61b1c2e855e189e2409aaefc0d908b557762f995db84364deaae0c7950ddd39b63fc8e6ca95b52b4aea46c789ee180436355bb81b20ac489d54b1aa9a51de19b917982aa418a871c761049609da5e0c7d3104d2d168bc836e95d3189487e935901851f7e3ef84d295472ba49cc8bd915d22a8c5ee4a6b94d60c52551d5ab21c617bc574959321020cfc5518be1168a2b5c5e0821b0cea11cc28491091096213442987730fae1e4c5ad8986968b438c5748bcc95472a8c5a24b5b86de0bf409c84b296970cdc0169476968b2d6c5a594cf1689516e83b95cd0a4d481e03e9206a1c7055419b94b121c6516a574d5ab15d14dd610b9374981313c42758c08a8b70cdc0aa948308f245deadd8a3c95d352c49cc8ae918be564c5f48e4f203a2f0c33a91770dc12ba69cc95932962516c57454f984360b6413b545ba03a516c27594f909fa41fc80e881110965704aed4b6589d620e43ed881110961acc5b291b8abb7576c4c154f9a0fe5772a2dc337167e13f42758b310cea1b845b2945a95d3564ca588b3315d22efc56a9081067e29d435982d929f12ba64098ae9189957762758bcb131e13e4ae0464589fa13ac194832f067e050c37086451031) (q (ReplayFast.packedGroup 6 0x62407c93f2a04b17eca8a501f8ac239b2804c61b1f0218fa803c3d9186d40161de847b09493fd630a85e49fe313f456b4fef8be22cea75bceb727b13fae3568f8c9fbf01e403d832e9f872eec2788bde9cdb17ec7364fbd9d7618fa7d4cfa920b53df67f894671eed2d9e5b38be09d1b01f47464dcd9b723fd46e682691f1137162fd863e9b7336e4131826d1b8936e66dc82651ef93ece2788b2e9f57029c05982f09f5341cc35690748f17054c3c54f9382de109275dc0c11d753e0615f82c50bc93cfe8da8ae09dd302acae24ed39f2e375c13690109b9f40246e7826d1f193b36109848c8e8f02f43a34ec98c663b8a75dc0af05e13a8e0218f3e9d3f00b49a94e8d873e00ca742c39f2472108a736c01d0062464269ccd391c4e04f46fd47878c1e1e243c34e4b81d604ba6f4c16f0845378e17582a69a7304ec09f8ea28b6310e42d84c6b8c62152a127c5cd049d319e1d58422987b129432f847d212e07fc616c31924d60c52612cc2d184a140461e4c4b969629b2624c13f12e9311e80882451fa9310e166823e98630b443154c2f88a20faa210c4211dc530ae80c83f7203d309eab984e6829f053c2714c1d822e0544a3f4b6196c21ac260bc03900d1304e2e6900a96972d2ca748f6c98130c64603c0ff0cc53006336919d067e427a5ffc04b24fd2ff605680af0c552c165868b0509f22be25a5c24716952fee223846a914707c44514bf9859e08fa5fbc47909ce05dc9d64895912a514a4d3cbf7134d2da67ea82431f2d2d9e2788bbc9237246c48b84f912152d96239850922312d6e84b8033022e12825a9d03120220dac7a949a797f214245ff499b9336269c284899c935f26bc5a8c4f913492d2ea748fc4968f013c0904b03836a0c4a571c67b06292a8e07d8662947b043c77448958356061a405c1ef03091f5e0fc8fea8f1712042714733863e524a370c687233a3b4a322c5f92a2917462fc90ac8af30d3c96f4471802e009402c83cb08250c0e10d8fa8810f0bec19b84710cd234e4238901d010e4f8c181857916662b722bcc68b104e427441488090fea0cdca24821b15c219b49d28adb0d023abc19f910915aa1424569421f8436087a214c1f11179076e0aa84e6810f4f8c23882fb06062d2c80e80870ba206e40ed81370c8a2fc42a88a5708521284253865f075e3abc2bc833f0ffa1e4c1b78b3c88530bec0ed8531066e05740be817321ca0cac51e8f131b723acc1ad802300624fc457184290e563ed47d987c5019a42da322c2fb27c6021c2388669060617445a581db026e07840dc901d066e1aa40ae86e10942129c5a9865f08f60ebc9958693085218b431c908104460cfc19382ff0e6619143f987fd0f260dbc551473396062d1c5a885cd1f863fd46e282431c9609b444a46e18b7619a418185d116960cdc3548173239e19ec84090e5147a171434982ff00624ac4316863908520fb4370821b042e2922370cf731f7a3ecc7da8f131d663e247d782ad0b26066436b45d185f6151c2a58af508c614ba181c2fb066e11e40aa8a3d00622d92043d3e308e20bec19b84bb16322fc452b80871d5e197c34085d1101621345fa93a517d9021e23882fb16b62d4c193835b067e0cdc9f184bb02aa2fc452b814d292a12e4a408ae30f16063437087330a92021c27b852f089a42f45728b3d17ea1f5c5e4830313191f5e61286750fad1e2e17d8471097606e419f8a5716322fc459e836f0f161e323ebc7d722112d9674393c309cd2d6e23882fb0976041452b82fd0eee1fe45f88b1928912d4e19b956e96a33fbc81590071bd200ec0fa8fde968f40948028de3007607dc7ef4b039efa3ecc2e68fbc95db15142a5851d27052b967bb8f9b0b9a3e4a571c46308d23a12551cb4716a2122c5b34733831a0124370c18d24fe02449238548891719d4571447188e24f8c2458bb916061b843998a4b89da2f4a399d01d20cd1b863998ae51545122e9f184710bde292c58186e1091613b48338ae0891717bc582866d20ce4dd42454a4b8aa217bc9f184710dc2292c57646e188e215442f7821b0dc12d061af912a9667086c589d3ed0ca21b82578c35f29652a8eaed8b1a8c8b16ec589448d85b23e22238c471203a123419b864516062f54aba8bf515e22f22322d575066e2ff460e8b03154619146034b03866e05548bb448dab56123241fc4630a95123680e83371606055483f848d17a62ee45f98af1178d12365818155203a20fc2468baf09da3b241da85c516d91236581815520fe0cdc2468af10a1219d4840833f22122b4410d87d6891b11cc5818155177a56dc2e2848d16f520fe19b92a71762088c2e283c3107e2b545998a7526ea0b647c04b03866e45da57ac337029a464a578c4ed0c892b9eae8827c95cb31342768c1a8db71ec43de44718db611c4ac98aa397aa13b45dd49ab876a2de2363c3610c4a1b0233ec51d0d8911c680e84710cf22b7c36d8679289e19f45f688230ff239ac53f4471ab262b7c4d5959308e21a6480e833717e215448318ecb06be1b1a4d5c6db15aa56045e9483f876a2dba409d38b0d7d11c623889aa8fc30d849f283288db70bec28c8ea11d3e5152322c5090fc10bee17d95e305f64e6432286db09d613c46208b0318251b6e9cc82fb0c8a30bc9cc8aa305f6191463186710db62c0cae791b12349) (ReplayFast.packedGroup 6 0x2fea43cc0df0886456c00f842290cb04fc09e8df090c715742f248618c2e179242ec13d1d65207619f95668d67034403544b384864ba2247c5c5118d07f6a76805f80be07f4475848f0d0602dc02b8021251e0c7a247c8ef11f6426c413909d00ae015445586b28917158c7f141fd83fa23bc245890729aa123c4308021002e12f4090448b8916123e24781fd017602dc296805f11de12cc996881d10ae015c02a953b06fa0c6a42bc05510ae38a409e8dfc90af04ec09f8ea4903b23bc05b80a900aa07bc46981cf1c5204ec75244b389661a44a9f44b3863a54ea245c1fd11de008400b812109164cb425e88608917008400b848f0242046c05d80b70a5a017c47794d5125602dc02b805500423a1c947891511a60c6c245833f2221123e40e88ee83fb02ec05b852d11de12cc0fe848e903b220c47194d4891f01548c188e320a507f625980bb016e14b4477805900ae015440e869510ba19b48ce8827213a123c28086b321063fb477c8e83057212a475f80eb033e04ec09681fd2569123e42e881d233a20a43e488ef096602ec05b852d01520154431891b275a23fc27888791a72043c0f4848f02ba11b442b486383e2016402b805521063fb477c8e8313ce211c75f843f07c603ac0cf813b0f4a4334097485d903a12cc05d80b70a5a217448381f12a21217647780550a02535477c8e830276220a40ec4b3121623bc05b80a900aa221469c81b903de0c74495909b105220c43e487ed1eb224049d6891b275e245a259c021002e12cca8381f111ce221408d881d0b8a24aa40ec90b017602dc29688ef00aa426c4188e870fda246c48b8ef909d604f429b44b38042005c25981208a7713c483644b380be14ec48d94d50966241c02b80552a42211a259c53b123602ec05b852d096602ec05b852d29aa02a402b805520a6220c7f68ef9027a3da40f78387103a40a2259c021002e4a8c0108017023623bc02b8fed00aa3be442e813d019e064c43d8675108e0ae4259485d91de015c7f680551df202dc0548f6903de05cc1b48f27033203cc42e81470e52211c3c282b90689217633a84eb0fd514ee05d80b70a5a11e40108017272a046a02fc67f00bd14d632f8155272a0cdc9b4405f80be14d476880bb016e14b4a6a853b11de02a444181ef039e0c7c7aa453b91de234ca6a867911aa1404466453580be14d4466805f0a6a217447785010cfe235229ac85d0a6a19fc48d453590ba197c27b853511de073c0e5939510c914d642e84f711de14ec27985350cbe215a29ac8ef10ba140427b867f0a6a226242bd395112114ee33588ef0d1220cc3c9837310621fb429d80d906de0abc0d184330cbe13dc414872d10ae07c488d4857a6ce215a29ac65f272912ce34488310fda209c3e988290fba13ac2399365212614d42598071085e45d223bc0eb08ee12ca42ec85d016e017c34180570042211c19f873290bb217433f890a90bb017c05480b703de23bc33580bb00b2015c02a86810cfe249446a852d10c622140e781f11d4a3d0c7b286dd02520f6c09d824501a24ba455e41cd82aa06fe19b832a80bf23bc02f867f180206fc48589172b524d920dfcc011da223bc02f83690cd6224c42e890310f213ac344884713ce20c415e87ed0a6e14d40df81cd086a4cfa449cf6f0d02426c41887ed224e211c4f382bd06d219ac32b918f1222224c301833b221a244a8c7d09b10621fb489388270fa611cc9b284b30252472a7b7c87b108e4d9419f81432921300633f8c0111f53bf62ef8424980302ec05b867f0a5a197c2708ed100be195c0128c0106660ca421285d929093bc6319838c90af4e5442b4ed191de19fc475850111f50d1e3c183469d7f164c4f348199032426a490c0cf03a2247e8c78068923723bc48d850109fa240a430c1f110c1238e442850110f1017e33d805e90c3236c28088e680bf22e40f888e3120e218447780bb016e016400b80231d7e16f42e08921123e089c10b8ed1045e08c433f88830a5a4cb4094812b00be3ec2768c0bb016e016402b8f6f09563dd433f852c80bf0f6c1ee805f2a4d3afe47780bb016e016402b80550d0219fc490852d265a3afc7788593048a3bf43198ed0a65b24ac2808906a653016402b8fcf09563f5a97cc05700aa197418c52e98076507499652df866a4de21fec3fd0b193f8e2fc937c9b0f16cc5fc46d583ea1b546c34fb788623f8a170c2b105c139ee0cd8fb6827304e473d45b189ee16c27fac5f51fe94b3e2f795d490ab0cd442a4ddd81963772798c0c91e61477e15e91dea2f706549a1504d885e413275cc593283245ec11c4e7b8326392a516c3fb007a01a241ac13d1fc60fe486688350022000c73d42e985d209c634d827128523ae2174c81110421e343ba8a2d06e50b8e17482e301854ab602790e9023949ae2638d208acf43f42b386a70c7d46560719194a4a7042c8b752478c464e2290bc51d263548061c491c5858a50228dcc5190a9146c6199945ea327072c2798536a307398c09d8ed8a2ef40447cb8dd7242e3f5262dc07900fa139a626c439099e54a2405c07900ee029c058880a986b30d462d84f9189944c632f8102a1cb01e403d92f6964f2c9c3018b28a13f197418b50818e461b9283ac33b03c60632839cb6b09e22dc2837c44308d5307660e8032a0d702b49005031831a)))) (q (q (ReplayFast.packedGroup 6 0x20437786f50ea21cec0ea809f032a06440c98f5927b63b141938ede9b2304f476c47ad8f5a06e40ec849d0a9619a46fb47ad8f5a15b41a781b903b212742a581bb1bde364442e826d081a276a6c8cd9103b11eb60dc81d9093a0d3c2b6854b037619a43d68df786664bba3d6cdef07e60da429894850f5a217403280c90e9245c437a809f0e7607526f7c13d1d9d3646027930a8adb06ec2b68934994708fc18391288f5b013c2c592bc8adb06e40ec849d0cd2152c19d92b08a2343149a6434f8372076424e91d50a8d0766242853106d203241a7803f00fe41d40dd813f1272076439c87370dce1c2c8c08067022a02040778511128612ec88a45118ce21a148909274869f06e406481bb06d214c41a785490a9612e425d8e950a2200dc3d681910326328c775856d1bf1281677594fc8a2306e42a484f700fe41d41b489331406144450447df889a52d2288c671019201bc0dc8531027a1f7c0ea87350a2219c442389e7233a0af441387ef0fa610fc25b47df8ce206e40ca88470a23282c8dc8a0508e620621a7c1bb069e00dc28887df0322065c6ff8eeb1c2d1f7e06481bb006e0da429887ada5a20752288c369095a14f46f88dfa895b064c09e8920869f06e403f9075037614c4334834f1dd63c6425d84970a7a37fc2568eeb0f5a24e409e8dfd087a14443ef47ad87aa37bc3ef44ad9dd60fcc1f48457075e37dc73b813d1272250c25687ac869f0da406481bb0a6219a46c8834e9be314f40da84a108fa04da6f5c205246136460c8931703a925e68c093f88fbf06e470881b91c0d0d3e1f983e900fe41d4064806f03720da42988e0f1c2a14f470b8197087a075439a87ef069e38cc7058e0506660e2a1a7cf431bd612ac49c41bb837205740b08165069e25e40dd87df07e60d3c1f48f1302c205941b485310cd2125c29e8df11c1e385c0cb8e331bd612ac6c84e33836604dc180830b061e006c0178c090afa0f1a6f8c1651dd637c46ffc197032637f26f8ceeb07e60fa40ae81651bde37c46fe843d1bed37c61f9803707d205940ae80c906d204f40eb87390dce019c6f889829bdf3bac01b83f307d203241b485111bde04f40eb87390dce019c6f8c1af1eca13841cf8f27200237c42558e51048e38ca6f8ce57048e38e26f7c1af07e60da47b284e1073e160479390011be237b412391e11df237ba288c1af1dd60fcc064806f06d236446fe8f65099a138428885810fc63c9c0528df1055637be1588def0bbe37fa7b2c15b290a006c01795429b23032409e81d70e721c4c0984391899a056a1a7cf1302c21f7c1f981bb03720da4334849d0a8e06dc7938333290a0d3c1c895451b2201e49b04e8f87460f1a6c8c301019214c47478f590326075c39c86e71b211da63b482da9b23013c1f980370b0a36441e380312b053d6609e8e8e9e4f0ddc9774f198a8e3b842504f13837606e47898e078c7a0e3a702c2af05720ad47038e031c0a52e49834f13837219a40dd8e11923e223a6c8cf1919163c4a64fc3c7005e046a645c24700cd247e1c092ee8fbf1f7c24e804f06d214c40ae948b123d0ffe1ff83e8923f05840ae811b01ee247a644c399086e0f824d6c03700d1247e0648e8f006e064c09e891f03ad1f7e334948503761f7c250853d097226b42f6816720ce51f45bd47df837205940b0815d092e1f7c2a349ad82ca05840ae81b916f212ec4bcc54709421f7e7708e148b03110c9ec4579882a13820ddc1b90a9612e425d81bb16f206e42a585491d2a127425d81bb131a05840b28ca31dd604f4a78856d87f237da0ddc669290a26b40dc854b093a125c25c85491d2a05940b3816102ba01fc33487df12f232248dc851f0a3a06ec0ad80210af106ee7b281bb1d2a06e47078e131e86474c016802f1ed20d5c33f83050cc6507c6c88e030b0215b470882b90b1e1b5a644c5ed075e322432186470ce20be43bb87f90b0a15cc6194c898bda46924d2c01b1e4d25e6645813d1dd632223efc5ed02ca059c0dc8c9f295e1f7ca3089a48fbf13dc0b2816702c20574064807f03720da429891b90af2328c01b897700d225e433886e908e61f7c39d955a8af3147428f91b90d4e056c1a98f59005a0ca47b48079285615e27b4c02f003617dc1e34ca39c1e0fe47094c9f8d32328c64f83f912fe46e44bc4f65aa1a3bac70449ad82ce19a44d690669eb306c403c85ff1eca0f1c012802f1eb13d960d88079002e006c7acc15b0a2e0b8c2bcc0e70af20e327a1c13d1bd5363603980711b19160e2c182289e4f00bc1e34ef980e60aac131913c8f3b1e7437c4ed1867a17e49534a35946a24fc0e789f89d67514c0d381869d4b112c1d283f093eb003400991f092d325a40e781cb127125a64b481c513e93a0e41d942d0b1938a61cf957290c717dc4314c018882184a3b3c5fd0ecd24ae28c84e2924b0344a7d806a923710bc22d422980a208a2357c66f0c061aba48bc66109c6139c1d69572922b113421149138a1e0292488d2390c32178a3d6c7ad0d09242e19c91e6920f014474649038bfa521247fc1a500f2038c8b5489f80f601dc14e889e91f716b494f476f81b20b7422d87c50edd23be01c80ed02be033c475c147210201a2471c3072b95233603d82c70185226621b839907bd224e0768191028d0de61bc86a891230684952487b8a7a) (q (ReplayFast.packedGroup 6 0x32123a8c91b0b9a0a4e3de87b10831062617282eb0312033c0638cc7235231ca0c4c6670cca17f431e818918f20fcc31985c70ea20a4c66e8ce31db23da23a8c3f30cce19a412783c319b9093e1f9865904c209fc95185e51a62340469d83f9056e34b493e85ad2a3e1bbc6778d2f0ea207e41274c7983121b4c33482eb04c231c46098cfd199631e465f884102ba05946ef8c9c99fb09fc7f286670cd201441e54ca1809e048a642c39f0795320e1758c1283130624638c2eb0526304e332943c83130bac31e8c13007a1b4c3528669194231fc63a83fb04fe32fc7f280690dda1f1478b8c83190a115448d8c7d0846133426e8c71031206444778ddf18dd321691f8c8499431b4c333866505d6098465083f307f60fdc2e3863319c6353c69e858f04fe340c1a782b7125b547c4968d4699431994a1e803d0cd232fc03488410dca05740b291811bbe4cbc6504cbf8cd204fc9f9930a9827199418f8cc8925b0e5c60946d38cca0bac18f86d300360bb449680cf018e33249498c76925b0084013892d243e1b4c07c86671cd2336401d86a50cd20bb41758261197e047c0c4828321b132fe017801b085a199c334811f1de607bc0ae8c770a62118c0408d1f0df21f1422f83f307f60f2468c492d8da603dc6588021004e195c05f892d027a332479e8316925b02fc36980f7196203e46608021004e24b479e8cc9019e33f468c8cbf0dc61c3c8f14cfd8cce19a492c4cbf945a32d631e8d1e925b195c18b46d38042009c32b86650cb60bb417282eb063e24b408186d3018606bc18b46d38cb624b40818cbf05d6199418f86671cd2336431e8d1f01a603a4017801b0cd24cb41e486d2925b32fc33282eb063e199c7348cd9261603f40c381a71969061e66086670cd233240c3815f143e085c4964cb585d61a941768cb4997f0bac332831f26161a94176813b027e32c466480fd034e32d60f3818b05064bda583c1a723111b4e21686670cca0b4c31985c7160e1b4c37181d523d228b41fc8cef0b5a34b2369c6650cce171c2c7842d0cae1c3c3ca87af196a32fc369844b08a216b4679931b19f633bc4e283fb16da14245bd46d38b1e04b404f81a1033e18444238cfd07f21b4a67ec6670cca2e9410b8a6c997f163c69d8cfd267616b46a24cb5a2ae1c3c1219333298a565c69583271a0d2c1e2c78cbf196a2c1c51685ad0dc632b48ab824329894cb601d842d07e64c5e9f78068a617199418f8c98a6072534089892ca5d3346c2558d22a5c3114c1f852d1a35a116a95ed431285a0a9295ac3c31a613f96018801f1fc94aae76c84c71a694a961e18c789db3012c76c52a38cce19a41e1527d903e31e2925c669023e079c18f8cc9027e3262900c0d303aa28b466e4a6380220f7a510d0d9035e0ca24e8c93f021e28824a4c949129f253c0e781c5138d253e53181c313a125264a78949039624b28f3c23f063547860848a64a397007401883c8976f13d45db51c582264e428dcc07b10db01e4198485d90da21728d8c4b92331463e03b807b25c145d625c84a0a2e30ad48b1516b84d209947164eff86663f7a700d44b1c0136766ce8eff02c638626cfc1c3021638626cac1631b3d1eb66ca87aca28f1c9c0a5513d80f601e4893c35f066144860b081d2a22300ac00c83c6865b01ec03c833306591e8642187a11ead441610b9303233942b62fe92a6a14f0cec9dc5093866a0a0c161832f035e030a836c69f1c21414e03d807d259140a612c833510aa0a9406e915a820f0bd408382f89feb50c441d85e49edf13cc4084f198cce3c627b4c3f919bd3d963328669098d32de1fc8d3e960f2c1c65b8cb501a64cea7acc7f51e93552432885769e87137485c4f2781a603446884b07997218f465741fb83ea07ec17b423783ea090c11b45d58baa44145834f198526088a789c65105ed3c1e028924b044d2cce2f98b329e0709649e64edfa28e15ca76ec0d31459241e100890698b700ac62d4ed98cce19a493e4a25821e289262dc6670cd200641e549af8cb602d462d85269337266c4d789b69d8b1a0418d4ea784b209741124e77834a3b92728c3532b9a41dc88383331ca1395e7708edc9ca348048d84e3981120a9a719c66921590eae1d584d90855386e18a83190366302409b4e1786a60e2270ac01d2555384610b8b129c1f11548e24e0b806e1bfa179c2f305f1381e19b8328843f19b42f9821e9c0b19a43544e03a19e4b748834dff89fa555a4dfc66d137d37f68538f489bf3013c24f434f8ac63fd2114cdf904520d3a6fdc6152689061e35281869bf305941a74d8b82ca057c6c54df7887e3a9a6d2c0c700d536860ca80d70e09364e22283ee9b1f15140718546991713d4408491f923e058c0af8da4923f364c0b28f068f5b1eb46b5456d8ada357a42ecd711c2a0584713483d9c1a058471047ad9c460584707456d9c06058470d434f9b42057c6c7422982c63c0a0ecc03b1915075601d806883770da42988669019206ec0ec849d069e15b46c887ad06761aa4114885d107a0dec6f7874904da1bd437b873b0eda075404f82de907b076424e834f0ada1eb40dc86690676152c6c8891f071908a60dc804f0bfa08a22c5c2451d7908a62c582290062523a3d6c1d9093a0d3c2b681bb06d214c433487ad04c243542ff8df7107a21726fbc0c90082) (ReplayFast.packedGroup 6 0x358aa11c4ab07c5507e0d48d67057a06ac6b986ad088206946ac8071031e029438287830f1218442c794311cf63582a0ec63d1add238e0678d67017e31bc9fe8d5d048e358c6b286331aea50746b585ad11c550760c782bd087e50742558d73036235649f3807122c55076ac6916900e64ffe0068d6107ca163ca1853fd819e02f40ff94bd284235ac2c785a71aea10fc99d93e11ad14fae8f18d58a7cb07646ae53e38c6a358a9efc0d30dfd0eae26c93fd07554f762d382051ac207fc6ae80310052008c9708d6b095635cc6b88455217a1af40db91ef256b497c95a80e6a7b70abc15e8d631aea039422492189c0f20ec21880d307f2381c9ed8035007600f46ae8d6903fe4f7a703cc6f0dc61b9c3cf83e10b1e50c46b0830b0622198c6b392f70346066c6b98d591c0e3b829edc3f901a610c46ed8eeb1ab201c49ec858f0b4e0f846ba917d0616359c15e819b0f454f66a16927d1ab94f3e070924ca78b14fc07353c3885e0e5c20c53af855a4e2a9c8c6311add4e2e3198d62a653030405e86ab0d5a35cc994852ca7130b1c6b080730582358c1678d750552030405e80d9086a1c1437e87890e46183430885cd0d561ab46b68d730a5e133426e8d5927ce052a9bec19f26f21e8c8c58745001e08ea9bcc009001654229b4c2cd1a3a357a9b2c23b0e2a52aa9a1c193032a340216ec2ab04c60b728f7c0e51ade4d4c06280e11ab64d0c6af80ad23de35ac9b2823ea3df03846ad813d032601cc0728d6f018a02bc05583f9106a12ac0ea8d730dc61bb437387ef0f8a4bdc15b8d671aea1af48f7852ca6cb00c405783f0a6a710bc21893459ada3a946b55343827a0acc98a51f7886647da99fc4071add4ce60db86bd0bbe139c297532d87f235bc994c53d1ae14c6e0ca82af0fdd4bde03982b50f454ad622486bd0a7a14b2951d3fb08624a4e21784351ad635b46ba85a51d4949f6121926b9aca492e1828d5ea47f49cc9ee520580ae31bc0ec80671aba00d40ff803d006649cc6b451e98c6635d28d4cd5723333bac6ac4deb85520aac15682b11ac2357c6f58d74a2e3358c12380d9056250c416e82631ac1140e281845ea2934fec1fc82470076376a89cc37b1ac93f961938d609ed306a44344ef38f7e116a755c3871ac939b61ca8d689bb7034c0354d7d81b2117a6bcc2cb089e177c21280310a16097a3d7cd1d1abe03643d787bb102a45f43f2843f07f2117c281858f286250846b082cd2846359c6a7c19f1a8f355c67fc3051ac9140e1fc843f104a482c1f18cff1ada140c1208d728eb30adc3ac4d4584b2044469dc44d075534be17f8d648e7f01cc39f4d2b9ac20c9c6ac4ccb80a231bc0c78197032a064c0c88d731ace355c6ac84470a7a015403c80fd0a5a149c35d84db218a332a68ec0d905760914683c3f91bed340e2e4860c8fbf00040059148848310c43ef881522fa0f841c98013072a09046b447df85620364218860d0c22172435587df07c245f43df845f0a6214ac6ac819b033234066b3830b1aad1f7e1c9957284830ac421887df2ae6137426c85c91ab240040cd81991aba359c6ab830b1abe164c12094a099ff003415880d90862446a67ed4311ac1332e93980328b47164c1ca843f07c916762d1859c9983100c4564cbf86da4f3c93a47018186491c380931a996f17cc570422984525162510c3351441255e4ab826904c635f24abcd7904ca3aaa497d32713311b4e369810b021e277a369c957022624ba176c0d3240a246a103c031040e39b41e5424f8862116a0c4c4531b0e16cc01883f081eb1994175831f01e9061e039917081eb093c141807703121b4c332866905d603d40c3930b19fe473c65882ed18f3131469042ed8c7a04ec68f80d305da3482638ccb71a950bb629f8d2308660bb43718c7085db348c0d080eb00e61c3c3f78e4b18f60ad415982b72652346c68b8d2508a63cf20c3c17d18f103d665f824f03121b4c33482e505d6571c664930b027e061c07a854b2332151ca57925681eb19a4369824f2b8e0bac3328cc92616062465f853105060bb42fe863d0a92474c65881931bb604fc06781d50dd21bb439d87c503a6057407a4cbf9a4232d63328669098931c6333866903aa28b41f983c31a3103d632c8669269e456c68c801f0c7a18cc68f85e507f603d448d8d1c849f0bac65f824f196a0bb41758261108205743328669063e047c638930a996b32d4069824f0bfa1a940c4803b0cca19a417682eb04c20c7c65f8cc101021bcc373806b048633ac95e85bd24d53306332831f0cd20574925811f2616059409d8cc9034e32c265ac66505d60c7c65a4c8388821fba638c16502c6332489c8cc0960f34f4496c3f72569093e33283f30cd20bac18f926a8313199c33285fd18e2320c496845703120fcc1fd8633049e171a0c4cc7105d632fc4968c830cce387c0c486d305da0b94175826101a619943349437103e1be418f93f326161f1409d845b196210b4926492d960e320c13f8c710cce19942fe83f30b8e18f4319858f069e093c6818d4f07ee0adc4968d3c960f31c4583863d18fd2c1e17586d30312320c5838261018e50da583c6650cd20c7c9f9930b1a3e04ec6908b07196132fe332831f18ed3216332831f1a3903d6ab980f48ea30e5c3a84c79808e048a149c29308b531ce02586670cd2))) (q (ReplayFast.packedGroup 6 0x48c2051d4c911360cc204ec2a90042009c016812f1abe0ab41598d631ac20274051921f04bd028e6af82b31ac20ae46b38327013a0aec6ba812f014635cc35e9339090214ba051cd5f0566358415d8d750bbe35b42e482b91ace0c9c6ac80a301d2133c7ab872b0f72106a04ecd5f057635d42278d6d08a635ac1cc84551ae60acc6b082ad1ac60ae46b380a3013a03a419383211ab2133c7ab87250e561ee420e85c91b9635740fa803b0d9d47a60d183011acd46a60d0819d2351466609b8d56a2ff00c48a583eca2b3065c8fb514b881235c288dc5cd1ac13aae20392ba9cdb1aac3084e45857612ac2c9936499fb10d421f843b1ade35ac6b6807d106d16ce3558d5b032603140538d63059e04bc09e80e71aca0bfc6b393db06d60d243c085a70dce50849f24011833e034c09e85b31c8a1b8c373879f0e1e04b400480111c0e35d40c48d6b0862209497b858f19f939160698c6f145a35a4939806907e60fe46b585ad07d916ce0cf80d30002001c001803b025a357438c8713285a1ea42c788251ad616cc6ba8e07886a0af43d14da19ace21160cf8d570336466241dc12f026d1ace2c983e087570914359405380fa11343198d75108a356c6b58d6907e604bc6378da10b1e164c6af942d0582486441d8d5d00a650c411f8d61005a00c48f783ab10b6355a6d0c3950862034c99d83e1027a1ea46b28d571c0e3bac6af83011ab20aec6b380711b41211622b812f01c2104c29f8eab03dd1b4636881a3032e359c6ad9139058604bc63788688da30fe4069843f056e01cc05287ef0e0a433437187a9108a1b442c98d5f285a357401d806b27b2355c2558a6311211b4603982b7087e2114069919b22861c143d483f90da2508c6ab93d91e12357a422c0d30e0a1ea41fc812f0b1e1b44a118d57026e03fc93e943f1cd235721f4c3f522fd098e0398263227508c68a18de6825f04bc1f48d6f108a35ac05f83fb229504be1f48d6f025e2114949412fa236356c1f48d6f01a604bc0388001001235640d681af1aae359c09e8e45266504be0978d5f1cda35d49d78e6d1aea0fa46b780d3046204bc6af818f0df609149c54e6d87d235bc06988451ad604bc6af818f017e39b415d87a30dce28b48a5cd69073a4ae288dc3e91ade034c118812f1abe063c0d381a50352355c6ac93e71ace01c415c86fb22c609147368757a3d2358a118c58f108a35ac1f48d6f031e08c492d93bd1ada01d488d4231825e357c15c82311ace45648a58756a4b735c442284091ad521161f48d6f025e357c0c788451aae06cc0d681b5034e359c6ac8d731ab60ae403880d707f247da925c3f525b521161f48d6f086204bc6af818f108a356c06b924b095635cc0db81b11ace35649f382b900e204f48b1524b87d235bc4228d5b0862035c41a484587d235bc218812f1abe06940d581a91ab235cc6b380d3095621128efc43d249635aa1f4c12f1abe063c8ef8d67035206cc0d781b722b2356c6ab8d5927ce35cc067807124b64f746b5924b0c7a0fa46b18d69055a091401e915ca497110421c8d75249635b29eed1df1ace06bc6ac8071036e35cc0d98d5722b204bc6af818f087a12acaca9352a4b70fcc20684071ad235ac01e8e4518f5477e8ef9352a4970e9445651dfa3be355c0d38d5b019e06b46ac8071036a35cc0978d5f048a04bc6af82b9031e18c47868d7519061d928efd1df1cda47ee3188d74a3bf04bc6af91df048a4d4a8efc12f1abe063cabc80d126a5452e8a5806ca2b306a40d98d5b027a355a6c3c4051b25238e06881d88eaf06a40d981af1ab64fac6ab412f99fe04ba1f1c5ad047d04be1f18d751aae39b4097875687c7492c1f18d57025f04bc6b847579ab606a46b381ab1ae606946ac80bd07c608fc925858f1aea456438b87e523bd0f8e6ad81a9034a0814198412f87c6033c09e88e31aea492c0ff82051aba358401d80670dc61bac387876d025e1d5c6b3412f831e06bc9ee93e7025d238e09e943711c600ec9fe8d5c91c704f41f180cf031e238c0338009285d238e73683e3031e033c92d915d1ab20af40d78d6687c7351c05e88e31cda04f40328d751ab647ec0d281ab03fe50849f38d731b0e163c6b58891095610f438c87a907c54d4e31e8d6291c7063c05e943d284250c46ae91fb1ac2091c93e8d7500e60adc6b18d571aca0bfc31e88e31ade356c9a980d3034a4f9c8b1543d831e163c2d385ad1aea35ac21f943d1aae06cc0d681b5034e359c6ac8d731ab60af43568071019e1c0aa1ec5a71aea16b46b5843f287a35cc0db81ab11c6356aa1ecd6b095635d42c7818f02621c643d4942307ca018c006801122c6507e15e8d2f1acd492e05e92308eaf1d5c9c551fb9aba091c9c54e6d9ae239b4a0f8d5a9cdb04f46ab8d65249602fca1e813d1aae359434894451ad6033c0c781b31ace0af40d68d5900e202943f1919b0fca1e8c8be81b51ae61ab48fd8c010b9251241f9840f1cda0f82a24cd731ab2063c05f84c9098e14c46bb8513099e461c6b6544588124d4486884c7074e12928fdc58f0b2647ec6b5541fa87a069c0d281ab0352355c6ac8d731ace507c6af9425057a1ab4038818f017e1c144228789095618446b5858f23f550f66b89437887e10d421d8d6b1ade35b4a14c4052185507e09e8d5b283e509606880d3283a) (q (ReplayFast.packedGroup 6 0x1ca23a1c593048a05121f8c0d10136355c0d082371ad612ac0298d59013a00bc12281450b2635d41f8872980e601d46b08d6d089e177c0ac842a87e3026c6ab809d034208dc6b584ab01d2462a0a2d35b13ea0f92029c0530e8635d404d8d57033201c411b8d6b013a03a40108027025e0b140e48145018603840728d5b1ade04f42189162828b1d0c6ba809b1aae066403882371ad60274216844f08aa11243828d6d1ae635bc3d4839909560fe41ef40539ac60fc40298d5f046e35ac04d8d570042009c09787291ac605146b380d10e8635d404d8d57033201c411b8d6b013a03a40108027025e462c2558d731ae2115485e86bd256905161f880d100a6357c0a282371ad6026c6ab8021004e04bc394c42d0862030c9fd882d1ab50fc606887431aea014c6af809b1aae066411b8d6b013a03a4017812f01820b441658d671ac20fc4394814b087a10dc2668d731ada10ac314852e8e871d0c6b180d10ed51d0e3d080c1046e35ac0298d5f0136355c0cc80e9025e0afc6b081f91c8a3c243b58d731ae21d0c06987231ade36fc0a547a1846e35ac0298d5f0b26026c6ab80e90042009c097876b018a034c0618d6f088e110c6b987a11ad91dae11b8d6b087e026c6ab8199013a01c438287a92336450c0298d5f0b2603a48b185398e8208ec009806507c1040e11b8d6b0136355c0748021004e04bc06280d3018635bc22384431ae63f1c6b64053805a014c08180d10a72358a081c14302061dac16382cd058235846b387291ac51dae0298dca8e2b111c29e8526820708dc6b5809b1aae0084013812f085a10fc21e84311aea35cc6b782cf232a48f40618103090216cc92440539a5e50942c78d670b42169c11b8d6b1aea10fc04d81432262355c0cc8071013a03a400d8021004e00b40978c6f23361c148c587850f5212ac6b98d710e2a1dac6b1923d1ade4f5c18b90970d22482c2638d6d081e014a3b5cd670b4e35d411b8d6b087e051611b8d6b0136355c038819901d202748c58d71095635cc8cd87850dfa1c8c8bd8345028a356c1b4815d24c91ca611b8d6b0136355c038819901d202748c58d71095635cc8cd87850dfa1c8c972926f02ba45ec1b492651ab51c560cc82c7271235846b793291cf50f9e21a85a51ae908de04d8d57013a00bc38a842d08a2112c2228d731ada35bc0d0807501a61c143e2823707da0fcc48d42378e2a11446b9809b1aae10b40d084451ade034c04e844b1ada01d46b8919b2286163c1f38d650b5a1a446af84c71bce08e411b847d1ac209146ae84a51b0a358a38ac02f229643422d7c5af00d51bee12283ab0b5f001411945138e2a379a1f8c7290f0a475c392874503f23c8c11982d924dd026e01783f11aea1bec2d7809b07e235d41678d5f0a260b2c6b082c51ac61776122913e8a27026c1f88d75059e357c07e8d59059635840fc82c51ac6034428980c100e20274074802f0e861d148b087230f4609440a584370b92177237dc3f11aea03fc637859c87e3026c1f88d6301fa0b0c15f83308bbb13342158d6c87e349ac122802f07e210d421f8d6f1d5635aa1f8c0d10a2603f46ac8071013a026c060802f07e235ac2c9874087e30fc4868858f07e61bea289c09b018202b407e8d5901fe02740178021004e025c0ce8191033635cc6ad8d67217a3cf41668d751ac6357c12285131ad637dc68e83f3265a2fec6b7451398de432c1f8441b9ada163c7524309889a35b204dc09b1ace0c046b2409b81fa3564074809b06121c9c2898455089e106c6b94513813603fc637859d004e008409780c306121c9c04d81c901fa35640cd8cff1abe03a401785130fae17746b687b5218213340a545dd805e026c3eb92e11ad6072407e8d5900e202740cd8cff1abe03fc0138021025e030c28987050f720c243c1833f005a0e642ee94cb0c5635843558e7a8bbb04bc63785c9083a13343f186630bba1daa3f1c6b70a5d1f5e04d81c901fa356467f8d5f005e009c010812f0186144c184872701d235cc20d8d59084a1ed62e485df0ed71f5c6b045138a2635cc21e85afa5c235aa289c12f25c235ac2188d6f0a2610dc6b6451388d255cc30b852c8613026c0e480fd1ab2066c03880ff013a31bc0528309086210bc6b58d6d0b5e3a92184c02f01fe026c07e8d59033601c404e8cff1abe07240528027004204bc21680c3061235cc3b58d6f27f648f46ad92291ac50c266378433087a35ac2d7933f297d07260108027025e031406980c3089235ba04dc0fd1ab2066c19f8cff1abe02740748021004e00b40978d750612031406980c31ade111422384431ad635cc6b685930d5a133c04d88170f6a300442485c92996358204dc0d31ade111c6b984431ada133c04d87270fc6051c289815d0a6207248698d5a861335d47ab80fd1ab201c404e819b19fe357c8f787050f72466c3f29143005e0c246b98ea70b2635ac75283ed1d5635b42018d6f099e27146b44ea78d5a0cfc67f8d5f01fa02740168c010b92532c6f38d60861347bc01792cd1ad6359467f8d5f0b2603f46ac8071013a066c8cd9143067e03fc00d802d18de0c246f3823b0cc635840fa94cb1aba157475351ef887e10ec9a24f578d0203f419f80ff005a31bc331856329960cc26e5c02d047d106e7ab8d6c813b027420d941f1ae9106e04e82a9005a) (ReplayFast.packedGroup 6 0xb04a46863907c63aec19a92bc87c750c49e643a9a25208fa1acc2b10f45098e8e98d72846f10c41fa9294846335ac6af82ad01a610b468e8d75089e11546b68d7300ea0fe48d4822fa3361fbc8a186e30b5d08166ba84551ae6034c21681ff040a35746b082ab04c607b60d081a31a01061e8bf83e28137034c16682c7059e359c6b08d75033e01cc70340119aca07b46b182c1056a01cc0e49343019e015c09783050022355c6b7809b22d2061c9f3807924ae20dc88e409b81ca0b04097842d19fa486404d8d7483db0ad4125807303924d0c067805700260b4c0f682471aba4d040ff842d04620d64034822f1ad2014411b4359885a015c0098035007a35a411bce8d11f635b421b8d6a84631b8c3be9348845f0fcc1fb91df1ad635cc2d692ca83db358c6978d6710da07249a180d100264d243c087850dce45cc90283111aad072609e8d4682a73594008c30505fe0c1c6ab80111acd051612282ad01a2163c3ef83e70fdd04ce20393bd263e0ea431b85e2820715742c64101873a330204ec0131075016e0cb941480a7356c02d805327c5016e04d812f00b60b1491e409b802600a400c802b00fa35b421b8d6b0b4a101ca60405380ae014a02dcd5b1ac6016c216812f018620b46af85b326c210b4097852c80b70b3c029c82d1abd004e01782371ad6014c6ac8013085a10f421b81531ae5004e0298d590136355c04e80e90042009c09781031ae6004c02d81331aea1ca422a80c3020235bc9fd92571ab6358c09e8d9a820304040a28d5a820304cc6ba81031ae604046af82371ad6027401080271c1e0fe46b181c90f4e1ea48a186ed0df5072611b8d6b07f204cc6ba81031ae6004c22a80531ab200bc44c815387e235b20a2c05b020635cc0e48013046e35ac04d88351aad04ce0818d7300b6072400980531ab208dc6b5809b1aae00840998d6324ae35bc0a288351ab505160a2805b020635cc01080531ab204cc6b192571ade004c04d8d570202357c0e4809d046e35ac2c9937d1ace009ca04837f07f2113475d8f45048635b43d38d5d0fca09fc88d860c828b016c0818d730042014c6ac81331ac6495c6b782371ad604046af81c9013a341a099c2371ad604046af8593020635cc02d81c90026026c6ab809d0042009c12281450326356c91d8d1d1add016e00981011abe08dc6b5809b1aae027402d813302a635d42c9937d1ace0b0c1648d631ac209149b495971ade1d2c3d494190b4635b42948d688267004c0808d5f046e35ac04d8d5701d2025c0688d63058a0afc0998d751ac21c5c2c9823082a7004c04d8d57013a03a416882cb1ace35840cf922c80b7004c0818d7300a6356404d8d57013a03a426e8d6d00ea016c0a98d7505a2359c0cf918a82a7016c0298d59020635cc26e8d6d099a004c0808d5f046e35ac04d8d57013a164c9be92231ace17341648d6080b7004c0818d730136355c074809701a2358c16282bf026635d46b087110f621f5a009c1011abe040c6b982371ad604bc6b8801301a603440e48d6f1ac6030429e82c5057e149c6ba8d610b26379cabe87d6802708dc6b5809b1aae35c40808d5f020635cc0298d590042009c0098193033e356c6b3853f0f4235d402d923b1ade34746b1940906fe52ea02dc53f015a030492f90b906b2054c0f64013846e35ac04d8d570202357c04e80e9002635d439487a30dfa458c37387450a720f641ed85af0202357c074822f00b61b3229cc09b1aae027407491630f461d148be81011abe08dc29c8d6a802717740808d5f020635cc0298d59046e35ac04e80210b261ed43d1874122fa1d14122823b1ac6004c92b83e107f235ba3dac2371ad604046af85930c02040c6b980531ab200bc0108027025e01cc03a88f31ac235b422684dd0856030c92485e126c517760808d5f020635cc0298d59046e35ac017812f0182177403980751ac235b416584dd085635d429785e10b264d8c47945dd8f6a358c0808d5f013a1e8c3a287e31aea0b2c2ee8d608fc708dc6b5809d0b26091411c47b58202357c11b8d6b013a0b1415f8d751ac2164c1a4c0730456379a080c1031ae604041638d61059e35d4039809d0582358c068809b1aae0b346b3819f0e0a1ee43eb919b0f0a030409787b51ab60dac0cf852f0d560d223ebc0531ab208dc6b584cd09ba21246b647b582020b1c6b08073013a0b046b180d10136355c1668d67033e1c143dc82cf1aea03040818d7300a6356411b8d6b1ae214fc3b590b91ada1334424410180a63564080802d18de08fc2d093d68f43115435e925e8ed711347a14513889a0fc626e842283930084013812f018a034c06184471add040e0e48d5f07e20b3404d8d57034208dc6b584ab00a6356404e80e90206462c0398fe4820700b408143f18392357c01683f101a2358c16081038206163c11f43f19ace0fc411b8d6b01d2026c6ab81a1095602748c587291aea0c5c33f86ad12190fc611b8d6b01d2026c6ab88910e321ea438981c91abe0684255809d07e2462c97b93fe87e3014c6ac810118de03446b182c11946163c08141c987e2358c11b8d6b039235d42c985130136355c0d084ab013a03a408193792315144e11b8d6b0136355c07482bf1ac2144c44841c987e2358c04d8d57034208dc6b584ab013a03a416281c923161ca60298d59005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35842e680111abe02840fb82ad048a527cacb4239839235b403a8205013635ac0ec82318b1e364a102c0a103ee00446af82ad048a03443a041ed9ace111409781a3032a35cc6ad92cb0a8244ac29641d981360b720e4c09b030f35ac20390c2814335c404d8d6b00b204bca1b8d75014235cc21984391ade35b4202916d0c424ef2050d4371aea026c6b58e951ad202846b78405028b1694a0140a1807a028404d8d6b03ee00446af8245085e0fec6ed8d6d0dc60514752409b802604bc04d80a1030d026e0ec809b1ade07dc06880111abe0ab412281c90c6235d436583f71ad208e43a5878903da07e475c8d6d1a0616020fcc013025e04ac8cc41ed8022357c04d8d6f039207dc12282ad04721d2c3c481d901a218c46ba86cb07ee35a46b88013025e4c546ae8ccb1ab604dc6ab81a11ae6111c736925e83b3004c0978187826e061a0e4c59323f5061e04d8d6f23f6061c2c781f70022357c6ab809b1ade0ab412280d1025e37dc21f874303e21cfc2558d711ac235cc29e84470a5a4fa4895418783ee00446af82ad048a03440c38d750b2610fc4798740830f4e4404dc3cf03ee00446af82ad048a03440978d1d04620fe42188d750136358403d82cb018601546ab818710b208ba0c3c19f0392359a04dc0111abe07dc1228d1d1aea0f3c11880130136359c16881870392355c98780791ab2067413141c998de06646ac862d06461aa20c3c0111abe07e4039843103ee0ab412280d12289026e0088d5f03f201cc21881f7055a09140688845228900460fb80d1030e0aa416782c7059a35d46b08d6700e607646b78435013635ac1fc82051aba07fc3d780110b1e184430686ad0b9a35cc6b693e104820fa46b4401183ee061c16781d905a600446b28d710d2237142e3409b802207646b78187058e35841678d75018207dc06888fb0b5a35a49de83471ad900460c382cf1aea07dc0ec8d6f058e358403982cd1ace0aa405980d107e608146ae801107e610d406881c903fe015c0098035007a00cc6b483bb044d00460fb914b1ad607b46b48d65030e0b3c6ba82c71ac20b346b383f303b235bc21a80c1079e0e542098011060a0c1c6ad8d57013645f41ef84ab1ae61b0492f41d983b210446b842dd880e35aa102c03b048e01ac375876d05b907b61238d5d03fe4f820ecc187058e35841668d670022356c6b28d710d22150c26441c99a9e1bfa0c3c05703ee03440978c6f030e35bc8b68d6d00ea07646b581c9086e0e6412386311aba35946ba942105fe0c1418382b10b1e16846b38d570cc6067c3d1917d07c2210c1f983f71ae635c46b4932d0d22553a0ecc1871ade015c0978445018600ac2d68407263d07260c38d6f00ae04bc20a81c91ae6111c46680c31ac218c46ba85cd0c6218dc2f388b68393061c6b781f70c6235c46ba81ed056210dc03a80d10f4645f40e488431a8d072615880d126ae1d94371812f0b1e50846ae81d9040a07246ad4205856246348c4418783ee04bc63781871ad610c4102858f0b4e16ac2d08d7505620b9c1a482471aba35943d782ff060a18443068d671aae17243568663033e35cc36b8d6d089a1364903434981a20f8c01a8007007a00ec4128d691aba1e9c2c481ff0eda48d411242e788620fe406886e30dda1e7c3e28502840b061c6b581f705a604bca108d5d0076091c1f186eb0eda45c411f8205291907de6b181f705ce357c16081878b5a061a173d3531ade358c0fb8059025e0fc41738435085e35d46b682c500fa030a173cd6305ce0f9c6b082b326a635bc069834907e20f9c6b081f91aca358c0fb805905ce04bc0508da105860dec061863305e201f46ba82611ada17343ac43f187ce35841598d6526a635bc0698d6303ee0b9c21684510896114c6b98d6d1aea0fc48f481a11aad0fc62e6807328990f9e1f38d65048635749a98d6f01a6358c0fb8059025e48841f88d8508a2112c229838706f635a46b98d6d1aea356c6b383fb00ea0aec0ca91f687cf4d4c6b780d31ac607dc02c82e7025e359429c922107ce10b4228844b08a635746b98d6d1aea07d403a94c50576450c2d191f08a7335949a98d6f01a6358c0fb805905ce04bc6b080730566565c3a291430b3e14e4061842d08a2466c6b985a3a3d252a46ab45399ac201f445a85391ad9167e6b0807301a60b141618d751ace368470345398b3e16942f58d750b9a22da1f3d3531ade358c0fb8059025e48846c2844b1ad235b4176c03d05d907de31e8d6b05ce35bc06983f9086207dc6b6920b22fa3bca0fbc1f7025e01f490c8d5f1ade35ac3198d7505760f9c1218d5d0a720bac73a90fc8a7318cc6ba8d6f05760f9c1218d5d0c7231bc1f88d610da235cc3548291044644b4431957287e30afca7743e781a6341a184c1531ab507de6b58c6f03ee3aec31c83e683ef18e413082e7085a31bc319863d1aea35bc3548281052235846ae81f70da21d646b985cd06110f9e9838d6487c70fe46ed42ed87f60bb2173d41d05ce31bc1f182bf10fa0bc414086a887c7034c3198d7507c6357c2c98d6b0b1e452c9de8d6d1ac20d1c8978d68868f10ec1fd875085cf0f8c6af858f0c6618f41738d751ade0aec2c98d6b2296034c0978cfd06d20f9c9de84511ada35cc03a91391ace1ab40d1834701490f9e02c80c300560faa1f1c58f025e) (ReplayFast.packedGroup 6 0x73c4fd4853a98e25c23cbc5fd1c6515662a785590f2d212620488ac908b18747394843a33e426a1c5c3d9071520ee73595bd236920dea7b9108906b12ec09b80f701fe12822c0d3c10b024e3a094c12b02524542416c6672a45208e19f95508023112400847ff89ea043491547e386ca52ca3efcee119451f5e6d9929883f30ce40fc47b58fea1f242ba869f279109ae13582731eed1ebe2aa86030b2d1e9e2628465098d1e8624e90e68f3b150c90846d78dae255c6bd478984ba082a3c0c04f093a43a4090477d886a4a223b5c31706320b341d447599e7604f475a4389871251ea081c5f702051d5e10b86a08ea30ccc70b474380860edc3ce80828d43208c35087f90ef61d0a3a5c5f304361fd43b987439e2615d23a0c85322111cfe19b818c8e5743f400447298446089c2fe91d08e3b2d4c8bb47178326074a37dc13f11dd1bd6085810f13e50e2e33b87d30ffe41c21c4c38b0712383c36046cb8d9629e236bc07f12ae3aa41368ec08da34c9486846cd815a4bca365cdc914e119ae4e881130216264a324c0db012517ae30b8e728bbb110c21145cd88724fda2d9c3e3086254aa2d7c04d0092062a2d5c245055a45722d2c8210c9215ca2d1d24518620ca22d0c339030d167e07c815a8b37011c9414539a64a0fb2281c5bb0991122e22794b48837309462e42e7842e0b9c17e43f187e2091c1218f3887e33cac1228f2887d317f497e43e795ce15d2152c5f904b20cd415243cfa9fa4f341a680fd28620c6a1ddc61509150d6630d92d886931924854434783864e12168d35f05a219ac184c35f0d810b9ea28857685bb1a2c0a0871d10610b469af86710cde187461042c7805e007c08d426380fa1134a0342419dae04ec730423b894a131211cc1b12a8d08de32f8316846b2fe42f2422f87b2166a102c33b273507e6175838883ef19ec0faceeb062d07b62fa8ee31d1e178a0e4cd911ea5061e2fe8e0482a706dc296412f8bf209642f440a1a9a6528c607409d866e381204dc65d0629014e1898eeb0661004e21981a30fdd0046168940a801703541ac400986760e32003c433019a133c0a3872b0e4e1ee437a8417000e020a002c0d72621000e00180051abe0ab415d8756800b00146ad80030022029c0978d2f1ace0abc9ed8d6302a635ba002c003002203846f58d628007004400192a30006002c00880e7000a35b40048186800b02746ab843b08720012005c003001235ac00880af015a04bc0728cfd1ade35d42178d6d074a4ada004c09d1aae0044218843f087a35bc9fd80059aea014c6b940038012000c6978d5e800700146ae81f500064c4c0028d5d0076000c04e8d570022031405780671ae204f46ad93fb03b20f8c0058d68800b000c04e8d57002202a4009809b027a356c9fd80a10dc607646b480050e961d148a187a9039201cc03a8d61120e35b20e4c011013a355c09e8d5b27f607646b48d71018a1e8ca5481f91ae63a546b583f925520f8a002c003002202746ab809b027a356c9fd80a10dc607646b48051046607646b480110152029c00981f3000a00cc1f1839d1ad50286004809d1aae000c00880c522ae07243f78199227e34aa04dc003001202746ab81c9013606646ac80a10dc6455c89f8fe48143004404e8d570326356c9fd81a11ae60314516806d1ad20fe46b58e951ae1026e04d8d63000602746ab8011018a02bc3f787a322ba56543718745000a01b411a83f307b2163c1f78d6a8137000c00481c9013a355c00880e11ab6064c0728d6f018a02bc3f7915d0dc600f404d806c8007002404e8d57002203141228d6301ca03846b78d5b027a064c0e487ef0dc602840019162839301cc0388d2a8143004406280af145a01a404dcd6907f235c4005d3511ad500266b380090016357a007c53f0ed5002e00580711ab201d46b680731ac200440578c6f28621684340866309be319a005c09d1aae067c00880c5015a1fbc3d186e322fa026c005800f1ac635a40ec82471aba52f4a108d6b0b1e08da04dc011018a35bc9fd80e51ab645ec6b1400f813a355c0cf8011018a1fbc37180af0152029c0098c6f08ae002c6b180e71aca0c1c0078d5d229223ec6b5400f83fe48fa005c01101c20c22004c09d1aae359c0cf8011018a02bc0059579262a09146ae8d6301ca35bc00487ef0f46458c37187450006003c5168069047635a41fc858f253e35aa004c01101ca35bc04e8d57018a01cc0048d61025a36148668d690dd228b2005c09d1aae359c0cf8011018a02bc6b8813d1ab64fec0708d63048a026c6b493511ad60fe4117800100164c4c1d5409b807a07641fd86ff0dc6002c8ab82328023026c6b580a1002211448d48d728023028404d8d6b00b200446af81f7025e02746ab819f0342064c6b38d731ab64fa46b08d711f0614fc91740a1839235bc050809b1ad607dc0088d5f055a091406881ed1ad200f41fd86ff0fbe01d420d41ed8142026c6b581f70022357c156824501a20e740f687a300ea35b4102858f0fbe08c61f990c2840b026c6b580751ada112c94f41ed813635ac0f690d103da026c6b5844b1ada01d41f6858f040907b60fb80111abe09140e48d6f0dce07646b4809b1ad610046b841d9807a0fec6ed41c98c62076404d8d6b046207246b68d75013635ac222812f00b2076411c81ed27d2)) (q (ReplayFast.packedGroup 6 0x8405c81c887af0fdc7b042f1879a024202cc8d903e2236c00680a900b201540108017024207f44639183021e078c93386888173078c08d400d801a46bc178842910ea003405c80b7048a090c46a8c131c820f5a214c89110ea02e405b805719ee54747b98869048e3f22178c02305e2005c113800d0b860c7a1ebc1fd05e218f42e091b108e10bc60fe80b9016e0bc41eb80f50c7a21a42a543d785e2224443a800d0042008c214813b07ae235472a91eb269a17fc18f43d785e221d402b824519ee391c2fe83d70d5110a602b80550b163b3a178c89110ea123c05c80a900aa0bc421482d91bde3d2c46888d291ab21d402b8f8904863f22469c875091e10a416c80a901720bc40f880170046089446f82151f11234605b80a903ce0cdc0069331063d22e62e294ae912352bc2e288908757455c37183aa914713342114891863e003243ac875117217144514875a38200322ffc33d0bfe4a9a02fc09700d1003643a88d1016e0154010801700be121409091832a1654fc8c4800c8d1337cc72e84ab1cc9003602a80170042121409091832a1614fc02b810f001a38fa02fd4ed112223dc468848f00aa1a2446981c90972017a469c0550372015c189833f2b3643249c3848e8d13015c02a8021002e0484480950b0cda06e434488330f264dfc18948d191a22244a4094af03e2015c02a875929ca0c4cacd94ed067e23844738593103523464489481091e06e402a805706260cfc0f88b4511b5233e24e8b46918f0154a8594ae9123015c02a889125f24cd2455c8cf1f21228625f81fc891f231c24785bd11a1123e247805900ae22ac46988a11f223db4467c5931f35228646385c1119e2282469c0170046387446348ab80aa123c02b88ab0c0253b4469881b11a9234e46385c511a5399e7c582451ee915662ab8558891f123c18f4e5f88f2426272cc0fd035a4a3a724d431062939167bf86911f11389634f90a09c030d7c9b94d9d9b3a38026d4cda902c605847124da98006057c6d44e3380f243da6cecd9d02ca057c6c44dc79c66375406c8dc69c67032c066900e9c13382422e4d979b2e408c15b8ff29b2f0aac158900298cf01bc03a8d9689b313642268c6698ab14cc62a4e1d8b82089a70bc42f08b238268d680848eff425c2524481833639ec3bf8723029111fe240847f0065381e5068a1b141e36aca304dfb886210d4217907a9bd710d422f4ddf81f6377a6f3c54b03561512241c49b090500463618547002215126f1cddf19421632097c12f089e3f8a6e5c049044d3726234863e9b8b0c1c3314dc1912642046bd4dbf866a096493c4c4d889e3bf20ecc07b1d310036732800d1b820762159c07124e10766730843307e639740698e6305663934122840f1cb64fbc0ec42b381a610cc1f9845b0f7e1ef43dd917d0f620acc2558df3239e009c07e8e0900e206743f782a905764f3c733844f189a397a159c3f325b6103c72d400d9cca398421983f31c3a428c06b84590f7e1ef438987b12302003415482b3055a0aec7248e4d1cce36fc72e8dc91b8a38ba6e4c20104fe097c45a85c91cbe0e6420c4dc58076090c80d4dbf8576399c15c8e59056639242298dbf064e38226dfc2b31c9201ec15c8e59055a39341548e1d1b7e4c3c06e92ff000536fe70e91e31be5003673090a31cca10cc1f98e1d01ae11643dd87bf22fa065c62a87ef1cbe00346df8e670d6639746e0c4091cc536fe0398e49193235e262ac42f01ae016c9124c29985231525c7c4fd09f22e3a6d2c35306660ca26d0c111271d36465dd84f51435361620f8d849b1b45ac0014d858a2e13926bdc039019e04fc0334c6380e60aac3d143e78be60b6410a83e696332c6458785f118c535d605780bf03cd35ce36885b49ae319cc27e91089adf1dcc0b64d6d86e61b743c6864729e51fa636187ed09ee464a0b6c7e90f1a073c887881d0a6d01fe03f816c9ad7113c2114d69848a1b2a513c36f234e4672497d327125e042c5134d67804e046a6b2c02f003e048a6b1c547034e28926b0c2e50c7d0b3611b82cd1121357e0288589252135760639432944b363c0f38546932f265c0858a24932f265c08989429ab703240424d59a13a503a6abc5ef17e5353e50e82091779351e4d284a49a5f0ae415a8fc09a57526427044b188e614242584bc18ce211cc27c8685178212c268ecc25189d264e0c889928023038c00848cd834623323d7c6730f5d1bee0c886fa9a0f0cec9ac4d0383564c32680c4352bbd24462fa8910810f15bc0434cff89ea4e020b6c4f302d933f621b952893eb10144fa48598cb22162665c4312495160e14491128407080c2c149ad818e26b23b3c2eb0ecd26be05889ae998300dc6d2489382be224a430c5f510c128b62fe8a2c98df17d46fd4c5d80de3632610c0df269d303e21a95ba980317ec8c84b91885a41325c2c5f31d251d7e2f9875e96a744d4ac54ae78bea4022516c3391bc527ee2f794ac86c7148c1b149f5888a1e724f9cb85173214045c849d181b6567a11cc4dd0471264e064912092af046c08f804f2781241e21c8533138a1b6c86e48fb80960e7c1e348ef819655a2466c2bd23b922de0d793e886ef0ddc35448b58596177c9b848918cbe0c62381c1a30d5a1c0a27fcdc109fd21f6a96904090db12ec2a248598cba14e2429c853038a) (q (ReplayFast.packedGroup 6 0x525a2b2c00d0ac91cae006872a86b300341ac48a5801a45b2380c00d0e01228600690928abf00342af4895801a380a171c00d05c5224600688fe8acf00342b3488b801a491a442c00d1c1d220e0068c1c90ef00347464875801a30f2438c00d16b5204e006881290cb00345744861801a495242bc00d2441214e0069408902b003490f47ff801a4d523f5c00d27051b7e00693608d77003485e46b7801a4b72359c00d21f9030e00680c2806700340194689801a425a326c6171fc6096432e92fb21b208e435f458b86c641cc5b98b6d0c9a0cdc19a8b79140213542c5464da0e601645bc9461091e135412c8eca8bff19fc1af9553039a552c360436386c6044c27a8b7312ea2db42ff864b842e29a21b1cb7306c6192c1b08a031266043c2ff82171391192e33286138a6a2dca2c5c059102220844148775238914d619b83cd221a021a1b1c36306c214d44be8933022648ac4bb45358c260d8e19b945d06c625d45bc858b21290d8e00685190a6a0d8c409461396f228043ff8b6c8bff422ca6845db83860dca2e1c00d15d9162e2768b6e8a4316ec26a8ac310421fdc5ba8e6b0d9655da26ac5f31585123e2f78b7686c313d450041fd801a19fc36183671025076e30b8519076e076c92e865f10c20c9c49541f18be617bc5664121a5f607c4430405980b21a545bd40b9878252742524095812a51d4024810280b3016434b80b916fe1a743268b8d2b1e25ea05cc0b90cf2380205cd55303fa146427b869701722eac02c8b7f0b16044c0828121140e06e4a7a40b986c2157402c869d0d2e190434a80b90c2e16dc4308ee30982430c6aa8d41087e50c467c82bb0b26184c5d38b8b16fa2054342917d10521acc3e4839521d502e61b0855d01710d8602c83610982123c08283c31a6e13545c089ab1749123e1b08059091e13046538c6d221a14848958321069d148630b8d551b4607f42918521259635042e192fb09ba449a2e1c00d087e1a6412d83250642030c6628d29018a01c40cd80ed057a451c052448f83fa185c36286bf0cbe195c271832322190d860fe80b903b71464330865d09c2176c1db40b983fa146430b85f50d8a21841db832124c101660fe866908f2076c25280b900360f0402c848f0cf20d8c1b0813706be4cd418d909f0ac6328a247c1fd03b64eb4264856903f902e62ff805903fa076c33f848e80b31a5c4bd81fd03b602e432585c30cf201640858a07066e055444a8e868c9707f40ed93ad0976170a2ffc1fd08f219a42ff81fd0cd211e40ed84a5275a0f1c1cf83a3271e146426486790cc518ee2ae88608c5b13dc6d045c38d2e2e8c5d586690d3a1a6c28595db1599123e0068479094a510c334900507824f54019866302b2245a0edc1fd03b6123c33c8105017225d458f869d0c9a0be43b9816d16e1016605c869d0d2e1934594897b00b22e72247c6790976123a0edc1fd03b615a628c955283b700340ed81fd08f219a4264849f009e170c19b81551d0e15a4a6e45c383fa11e426481db0cd202e434b81eb19a2170c97885ff8aba19fc33141db83fa11e49c781db09ce14640ac84c912ad15ae006856a8b87214c5ce458b8d3a1a5c34d85cf175515a6195832f0d76509a247c00d0a32511c00883b78a321afa1c0c2390bc507f633f81fc86c30d8431486c083fb1a6434b8e01172907c62b489148173003405c81f10a321a6434b8b950a3a147c1a9832d0666369412d80c303ca43fa0f8c69903e21a5c5ca80b903fa197435b8ee5047250020fec69903e21a5c9bb8b9483e302e41a9832d0666148429181f1001a43f430b85f5071a484431f41f1801a02e4291852109ee0d4c19683330d3a1a5c3208b9d03922eac9b587ea839300341a9832d063a3942090c69d0d2e2e744218b8c81772dac0898a0081730d4c05b86970d3249745ca40b7a8f6195c32f83530d8a0ccc1948d7909c102a628c854680b335bc17c4057834a05cc0f3405586fe3da200bcc07026d00360068017063a015400b88b9017207f202ac1f103fa005c25d88a100b221c2012c395076d008e320864b0dbd005e45280a9290253b400b4021867220b200bc48f015204840fe81f111ce236c84d88290ee602ec05b805700aa162c18980250a5e073401181f1001a008400b888b0236042c17e91050392084c46f8381105a22f2012c00d004619a40f88021002e009446e85090b86222c08d810b10ae0e1c0e445c3801a0cec0f185490d5218ec0044025801a19a405d8025271e54f4a42458b869a0032090c8d903e2003426388db213620a43e49469111604840f181fc824301540108017024234e2247c0a9295d10a68668fb68047005c0118429044111c688682fa870717e42f240a983fa003402b805508ca02a419c82eb0bfa38142148b5321aa072432b88770636078c744833f06ae0fc427b848f08e1072602b81c90486091c71e40a981520e0c00b80210236008c110800d0b8218e4462858b10ee32449838e2e8b170034334932123610e0e00b80210152046c011822108ca003405d80b729d6170446281c910ee19a48d884b9275a3a2c1c1852f0d5218b473940a9801a02a4010801703c646c4090809120e9123e02b805510ca04f41228cac88e3220c42388848853003419c801700464d1ca9241c980ae38ac1228e2c8173003400b80552306) (ReplayFast.packedGroup 6 0xfe47ca45a98b521b42363c6c713e62e3c5d04e55807200dc0014e51819e075a43ec87d2a5a55aa727d2cb2806433a71ed03907ee410a5cecf9504863f4a168c8d905a22e7471e8e4f23f213bc50e4e3d9c7a2efa5cecb9d142d393e5eb8b6f23f22f4259ccb3f16622c7c8fc8b389ae735cc5064e4193ba13bc56a42d18ce20b4471ec4ef141d37ce34f91b505b237ca71cc479184e0e7c2734a1389de284a2b2c56527ad38ce338911e8c9f4f0408283af275245ba2d2c687105220ac3fa85a48927193c2494e1d8be2409a707c5fd28ad380e8c788151c72030a6a0c69f1a810ff635383fc8aa31a5c2a88ede8c0b1a5c3024df98d2e545a6fbc4dd03624552613c479184e35da6f9c167042609f26f7c5db1a6f042c12382fc92cf1a2c4198793236a084c09f8abc8deb04fc8da4119a53a1bd44b341178232045c2af4c8b848a34da2d9c5ef2b6504361ca85b28047043427a8023191537ae36687fe9adf13d449a46058be23dba1eec5550c0a0f742ca4b559ade2842519ca3329ce42fc5aa4dcb874e127a3efc35d0fbd12c606c8dea890719d425843498c820d22103c1ff040d0e861d084829a07038c6814c6780e2319a18ec3271cad07de18e81f69b4b1a5493b437189e60dc22d5c0d10b551df6158877c914301dc45045b387f216ca1a4c69b0691368e06a931a800b065c0024207803a081a003c19d000d36562fc902898bb0aec6fb45738be653e22a9d4ff18b90ece1d985530ae5362e0d287fe946727dc49e81cf146519f632f867c9aff409c011951898bf317c5ec4d79876a2602477c06f11dd20364068bdc96b72d6c5384c07980e28526a0cdab1a8235ce2778bb09aab35544e54d6f89d6284a6aac4ef14e92ede5db8a169a8f286427a8bb89a831a747034d37855a24925bece4f16f934ae0ab84e68adb15b46c58d951e0134a651c8bb4995b32b45da4cf9943a13d45de4cd1965e13d44f84cc594ee13cc4e54cad89ea2852381c4410e0531ae53884f5139531962f88a7c987b072c8da43b78cba0eda614cac30be22dda60ed2490a91301e2778bce8a3317c450c43b78cc2146469583b6905b0cf44164bdb90c64b24313842297570b8c0f2833907192e9e024804d03192e961b28625296515e673c84f70af12e6e32e86610cce1dac07b8137017a06cc5cd4ba3a64215225cfc51b0a912e762778bd0846b50c411a4b9b8ac208fc04d49b3946a070c0e589b2972b2f6c34f946d142d2e4eab98110971b14048c94b8b8cfe3b2c44d8956918b19fc1b388c497131804a59481da32620748854b878062007c1124b81a862508414f4237846e0ea25becc2918712dae33084e0968b226c5a24b5b89e229da5a9c0ab2b092d16a7e8157251d11861b3836508c12ca633484790cc52c969ce922688c3118423380c296470d6c1ae80c290c32b1c4304b21873a22b257ac52d0362139a576c13d1dad2ba618a81f583ea028a151c29f1b960a8a565c0f50e8d123e2478b72958f37e42504a07a206152a501c66d09d613f487847d788f21f5a4e4c4450da126ae0db80c292f751f422a8e7292ef0d34a0b94fc92af0d7caa9831b0a3e3bac09b8331005a532a499c4f5235524ae33484b9275a255c07c8aa30ac6245a48ac3371203418c1af88ff9dd60c6a3ebc6690fad23de34a869718c923860e588df8a02210a46cc8d914010d861b08b6a8d8f27cc27e8509170d168605b8b7a8013078c004436398d6441a05bc0b70cf20d8c363835f2aa644ac9b985a10c261f7c1af86790cd2516c23c933521f204dc18d8ca3062d1f7e0da81b101460c6a309c35f0cf219a425d851f216620d418d87df01451686a43809c8b17504418d43818cd2142a150c353066619fca3e8e571ce505b630b85f526e6497432e8381065502de0b683630cd20ccc1a982a1016e11c433f947d1ce6395ca7e40b786a60cb419986690d5202dc77285a10b16465c84c815b0b3e351a2d0c3530666147c73b86c50c5e0e32150c3630b4205b20f8c669290905b64ba8613054207c45d28b9f09e62e7c59580590cfe0d7c0b693730bde2eaa0f8c2a10c26057446a8613054207c459181c511ed07c630981c305420d8c33f835f2aa64dcc27b88ff11be238419a81f091ff2e6c4218b8891ef2c8c590884309ee554a46fc8e10bda3812150c61306c6237c27782a103b62e5a150c3630cd2142c30988df09de076c5c98ac705a20a820edc1db11cf14646d048df86c6184c33488df0a162de44738b21156e19c4150c21b0541239e26a88e180b2070c408927710520cfc84d912522562e2a46fc3630c2619a402c8b25174a2e240e186712136469436e88290ee6042c17e850b04de2b2a238c6690f2e0cdc23848dd867e526a309ca0106c619a430948db8fe6201c967401180221afa46cc4ef16dd235650084f316e1234e0c6804b27a123466bf8ead04d23b0a463cec7048e3ab2462c51f0d8505b6408816c90cb012c1e3477f9dd63aca33ec6611ae519361a9832d06662bd4432458b85de162a1e7c0b70cfe53f4a3e83cf0a3e056a2c5c6b3111619f205bc519016d0d8e1b18b6a8a4316ec5ba436386c6162c5b9907300b2148402c864d091e1d5c534400d801a1dfa0ecc00d03b122f60068e3288ff003423f4011801a004245bc00d116d0e26006838884c7003413148b9801a)))) (q (q (ReplayFast.packedGroup 6 0x211c0298ac30c020cfc12d83130dbe049c07b863f1d0e12dc8818ebf045227a2098c02302060ef41e0855d16521abc12680950b922b4c133802d03e61e2412e811b06220c34431863302623df44da8d8c84cf15748298ad321921a14414875d012a17dc019823502b255745e584f70bee279c4238601067e218c189824b01ee37c49d6863f0a7e0b4c11482770426273a096c755025904c656986d71b9e3df40cf8131056a4c72126c55d0046040c1de90c90d0a20cc3c988270fa642744148773077e17dc80486af0f5e0934016847d046a099c1c586b502b25574273826b089a14b40a98b0284d755740ac80950aba414c2fb851b10b6218c794826b0c6618c4073853f1bad1ad608190091ede3dfc5a58601150246fc53a438ba0121574011905302060ef4864868510521dcc41987930d5e1a0c3d782670bee0934016823508fa0efc41387d3213a025478488c702b2557427384f700a60c8462683131e4204d442d4053a13a218c0298601067e1ad41c5485b805a08d412d8321189a1b7c189863f024e03dc42d8a06918f040c8048f6f1efe2d2c3008a59237e293a42dc4f70a7e12dc1148a0107b2285a133cb3104ce29344f08def12b1099e53989671305093680480230aba414c08183bd0782432434286af0d0620a43b980950bee0efc78486670066046c0f9878904ba17a443186190c6618c4a5a84791e562ca442d8531061a0cc477d85490372099c517809510c618c43198dc70c02008c08183bf0aba432480485f71e12290c9c286dd055e09346e18ffb1ff23ddc02084311c110936864868510661e4c2e4900900e609348c291d71e7e231c4f3850f2951290e7c18a4684cf2cc436e8a4304ce3df2521ca4d13c234dc4ac4a2f84d623446e884ab1bb11ebe2fb8e048e3b07ac7a9448b8bd2122c43146afa012470234ec67f066a0d7c7248eca899715a46a043c5a29a2862011c023066a199ca918023878a1a0c011929b098a1c74813811f0d2e26546534023878a1a0c38e80230d3a351c5db8d410d1615a4414882f104e33e44048805213a180c3d78e790d5e206c116841509ee0cfc6b984e50cbe23fa011c3c50e3a419c81384cb0d161a5c2b488291486306c01189c08e3b1a7cab29095229a24d2265cd7f204e1a6434b8a2f2a310f168048683078a07ac2fb85c1063e132c7a943c58b82025438e835b06ba0d7c19f8103078a157482985f720121a0c18f82351d8a24445a580c308d2372407386010372206c9c28a669d8b17dc333863310c60c84354471da0121a0c08190e9078a4ab404a855d0bee0c7c11a831329261d1c0d381ad098e217438e4eb387b2221a08bc661022e129272cc6610ed538a69e694fd286250441894b9b89ce38a42714b17913639647624af99d662e6c1fe494598523f1a1c5caf9162e0e2c567456d8ada251450550118216263a780c40f1e0131966328a48a01317ec803c66729092b961098ae49caf077472b4de78c7e152c6f381e583ca0d62761d5b91d862042802c10b12a9400e0668e089fe7040c7f2cd9500960a927e3c05911aa409a7dbc1b10185281e31e8f81140d3dbe3198f7e9ea73d4c7b789489e431324790458b8b1653227d6d4312b4d35ce8ce8827213a19b48338d731a8e2edca9c84e09f1711bc4e74f83963e01944b24f7f9dc617dc7b5863f1d7652d27b7cf970486091c7ea90110c663fd24a2c06512893cfe50e8f3f167e070c4c74f3f9e7e2cfa7b5c6310a523b8a7b4c5f314913d8631884fe9ebb372406148198ce2206244fc0771cea373444f49fd929227f228cc51913b93d5e22484470d893c860f58fd51ea6375c82a90431e4205842c98a34944309dc8a0836c91b7236cac346299442056a2d7c5af2519189e314862701853d2e2788ad09c0717f47014f458bea50d27a1ca1b09de2f52711c215218d30ae7118c2a9e7b27ac2798b0a975b401c5d645798af256c25edc67f062e474c361491f97b60e7c964483d923e20f40014f39aa061522795d3a7275a103c2644dab9b2a011c1524d73a34a36ac6b943e380760f8a745ce8b06553ca61ac85e4996f32dc5f44f238be62772789c643218d3bde2a7859696b31c840a54a378be62b5a4b9cb5912e6073c51b4bfd97fa3722627c6950d32313a62ec5f3157127f67a58f6b1e823d8c7ae80d107ee31724b9c97316b227f21ebcef707f60f5a6b2c49d1ac93c269de92970bc526d609d86d6928726d44a14e65a71e266a6b2cd651cc93c06206854a9d733ae482d4efd81ce030a779c6952af53b7e5da85f315a1135626a8b72982b3b7c60a83b517cd3b7e1da8bba9d9f17cc4c44b59838a070c5ac4ec789e224da4dac9b5039625ca761c4ef1d8313cc5e6496f936625ba75cc3f720bd31168db8c449a3b17641974c25ab4a138a20dcc250836347427c8c369d6717ec2c64ea9876a2eca753c5890b8d3a661fb8fac9d2712749564e219c420fdc1fd905c9c4341641fc90569c1b1eb41fb891f000638840b08e0c9d1f4ef4a5f8ee29c470fec1fc90169c4338841fb8e229d1b00bc1e4455b8ab62e6a6cec24318b915862fd85610b1915b66ce82430ad93a2e77583129d0f3f3c1fc8fd29cf717942f3807d0ad539d673a8243048a3e2273acfc9048e3dca736cfb507f23eba732c04f0791395e0f2888a97430f0c27f49f39f22) (q (ReplayFast.packedGroup 6 0xa8615094fc86ab19fc48a405585860152164c0dd11410ae636985f3143d05b61fb8d34801300240b682b592f639cc326947c84a738445998a4882db00240b68767145a0d4c129890b1cee1ffc3118f57147d05b615a82b90012008c199835302da40747088cc5166629349df8a548573002401182b528fa39cc33f868306664f34a7e831d0cd2047c50f84c519490ad6004835322560f3a004c35500122a040118be91aae3842004c55305720efc2fe800905d64674413909d10521fd433682b508e221542d882c917a62a7453a45b18fea16c44c391a1179916c66068a9d150d15b6689824719c9154e1df82b90bfa0024175919d104e427401182b508e2154c1648bce8aa719b46058c39234226c2296c2591b2a3f946d5801b274e18a49cf43bf877e0ae43b38a2d04a60d34a7e890b21a6362a1dfc2b90ece0efc516448b9c2231ac83343bf85d617f4129834d29fa242c4e881a50ffe006c91c815b0a16145c32d84e086ab0ae4175885485a3503429642c99bfe564450140098ece0bac19c8009067e0b241aa88471c0613dc2318e888573008c15c82d1196e2ccc7088a58860f0d2478991a485a30ae40118307043e19a4524833305a23842183c2b90046087c183906d1c22008c76f909512a90cee76f91050226277215cc02305722fa2049d4751bea192493d8093274e307215cc02305721a0424580230aa619a419d910d077d122e56c8681233a20a43ee87730cda1a54245856d234a301c59493cd29fa05642b18b448adb1a0434f901d04ce158c637841524ea194c59494fd21562f3a245c48b14f10efe9e694fd02a250e215cc02315b215b415c85b1077e11c215cc02315b215b48ce88290ee619b434a85b10d120ae48d284b914f2301c1098d828d13099c50a821305fa170e08589888b63008c1cd456d804629e424585538aa6419c41c8d288aa71a7c76f90951311122e8ce88290ee619b434a8cad234a3b7c50a821326d90efe0f191b087371a0c2e3438b96662b82183ca79043e2922168d10d20390ae67388810856b0554a2a84f7108e0cfc0df42799d522f62135ca1f04361b4a133cf6914f109467678954849b2f3c2f98ad484670cdc535422f866e3b2a011c5b70045083e86b81d8841719fc7004023a732008a0fac8130dbe170a098d1cd23a6151a081c8ff065501060668e168047010408180230d0617040fa820b099211e49d693c1158e09ac08d40418d1620cc3c988310fda040c020867f20121a0c0fa812d0be204c418f869c826308ac09889dc83eb010408190090d062e9433f835f12ae0c7c0fa4103808219fc011866720a6040c2ae83c10cc62ca4344825d123d082eadc868b204e083c4144131903a546a096c8330f2620c43f68bdd1676207450c40418046170402090090d0604b40988bcb04160ebc5f08bef16f60f645e0822f17ad082e864868510621fb45e588330f2620bc40287ab10522fcc5f08bef167e23f450e8b7b0c0a155484883d91c66464c88595610b32068c1228c0e8263008c09690c90d0a20bc40285c10bf6010480486670d06142c70293d30262082c83f8bf305a24692105c04100460ef45c983c10bf63814333850b025a432434288290ee64024a218479184e09ac6d08d2b064a157c019851704162ca411e8311060e52343158bfd2206099c08d950b13822b944a94131863e2be2096d025201201042e08131025908be26493c0826319743338683045e245c7758130845f432434288270fa620bc402822f04f2419a117cc29049a08ca096d009008217048648685105e2014414822f0d2a20cc3c9875d04a2251415a9067101a33145ca91f9025a2b4a15ad51b18ca093456e8c3d1431094601185c10bf616341e0900900824324342882f100a209c414822f10661e4c3e9875d0d063adc18f825120ce09e423c8e39271e09ac775811b094214fca858955126a37cc4a5427985a208cc46c426b82b238e2128c685105e2014614824d14fa2b744b3898a849b17c456991f915b508ce5f58bd316ca2f1a117d0c916722cea115cfef1571083e7618b5482630c7c72c40419fe60102096cdf3141d014e2ae85f709150106011810321921a141df85f720121a0c35787af00a60104264871c80a720a43b980952012157401181030bee0efc7848f6f1ed63dfc7428dc70c0217a4a1883251696319c5348a811d0e279c40d82b903f608cc2d881a304550106011810307821abc04a855d0b922ca40298041005a07cc3c4825d02360c44186886311a218cc7be8dcf1b1a0ad4128819f136a03ac096404180a604c40118103077e0f0480486af0f5e09342ae9053077a432404a85f7006608d40ac955d0a36010410786330c620d649e28ed2841f414c2fb886304b60c8436f83130c7e03dc88182290ada2762020c51b09ee05646c280e90d0a209c3e988290eba17dc4f388470c020af419f88630626092c12d812701ee37c491b84b710324eb431f80c5087e154c1cd853f05a608a413b8279008208bc1a1820f22a108be58f83d913f1014e098900900461abc2ae8103077a0f048648685105e201441487730bee0efc78482671586014c3c4825d045a218c300822f15b5014e2ae90530bee00cc11a81592aba146c029426792c62b0452c89ed038634dc36e405389ee432434288270fa6025482985f713ce) (ReplayFast.packedGroup 6 0x27e6343919d0cde2ea24f8c31f10f927a60b785dd084627a422780af018217ec3338e430c7d27a62fd9399062650444f4832a93db18cc13f886293d7394c5bc49e9815e030419992d293cb395403449e193c219fc9b949e39cea29fa4f0c667022211342858f92859f0b3c2d38ca2939301d421b87a285b70ab46f240d581aa09b43a481c305b5093e3e2824e821304248f0821315750efe51a83bf038a2d5a129c797139215bc80e8252939319a44e0c337221925a64b48b7d186526d69cc82228eb71d6c96746db93421b6c4e249b38cfe14ba4d0c42f21b9093e1fa824e93171c3c3cf84ab087a298c63d45af853216ba4b4cb7d188923fe4b4899c8da31b444e488fe930f0b6451048958c6a22524c0d4a716c525de86b8bfa92c339d44fe495380363a323c4c78914c9251e6f08faf04da40824a2c2c3220d234646883f90f5924ce78f83f91e39249e220843f2089247e33f8357062924560378e0a8d6b197c35a490b9f9e10f47eb462b8bbe18aa47fc4510a91237e6c983ef28063ef241ec83d0f5a0fd4468cda91e1636a46cc8e12918f310c5fc9106914350c4621832890b7216c62b421189fa084242dc3f907f641a240cc67f0cce15f440c48558e8e3aec29742078bf63a0c103823e908719ec73f482388f219a46d990e0822f15f408b481d83fe08d240cc4970cc5169634085a48d3b2d0434e4813954a13cc4eb480d9c521a044bb47af843657623d5c0b716591e2652f83b514b51d9e616913328420c5c05e81368eab13cc76342378cf6199411b83128e3f1a54a97471d8436085c4a34703805a2f6a378c9eb0216258236ec01721f204da0fbc34d03ee53f236bceeb18491ad63308e1a8c8717cc321464d88de1c7a321c21b218d19067a58ad68c5b3e8c1fc8fa48a1f19fc287462986be4b7a2e9cbc907b22fb22e1cb550c523b022d9c67f06be2ba22d2d59b01ee30b2296c0bd017e18aa287c35f062913be07b95c882db05b469f44cb80624a1a245c1551a3a50ea1dbc56f0717088c00443478be6388a152c4fd054a134a19dc5f30436429216ecb3316350b2610b89d4854f0a9c27584ef13c90a9e57d84f313c50a960af93b084cf4dd458942118a0228a20f2c1dd03c9076e9e58d590fe5050e252804d01974a2c08d407f8012008c0658b37142a050c5ec81cb1ce201fc5f48bc310864e1427b882280ff002401180cb166e28540a18bd91ce219b483395610bda01fc56c82d914f1050e0658023028632b460381db0196008c0a18cad180e0024341866d233a209c84e826704222f92133c1430046032c0048b37142a4674419879310521d742e98ad91be629e20a1c023019628540a185c30b9d050e01180cb142a050c152866905b9050e2f680230196099c5f48a15054a381419a8142854b45345da42678046032c50a9067233a20a43b98bc312662ed433482dd054a2b6415382fd0426099a153c0230b85084631695b122122f8c19f8681063e2ba20edc1db17d1050e3558640825b27c4abf8b2e81970b24065812d1c22050c6628e110b4a173c1d78105274e56e4108414381962ccc09682c90a5a1ad456b84f30b4a173c1d78105274e0d1a096c0cb0012008c2f685ef067640745ee8b3b143204b403fc1cb066a19b48ce8a272ac220a419f82d30e5a5324153814300fd0cee16485f30d3e002406580230a5a190435a8c5d146e072c46f8ad2842346943388a72825b2fcc33f8bc7025a426a065c2c90cd2002401180cb06760b7459982110cfe0edcadc90270a163902108ce1116662cfc50e8ae11796263c338909b091620a441982f50fea1cb43c982108677032c164833b0a5a0e2a245d01122dd0e2e599838b0cfe0edc1a3cad30ce21b5a19dc0230a5a1902065c2c90cd2008c06582dd16660e0419d42119626084410e8b330386042c1a38373067e0344a64814302d201bc40f86f30dce1b3c1d9806a8677419c8368a4885bb142c80e40cba33a209c3e988290fea19b4164800901960cec296848b16662c4c32688c1043a084425c8ad31586255480283b303860d1c9298d6d05ba0d0406881290a1e0f54aaf448b96662ae2065c2c900121a7c2f9833b0a5a31748ce88330f2620a43b9872d12aa40140e1910505fa05c45138373043a032c04283410de10cee29686b485930b2494d833b0b66190c50c433b8676082c6a7433b85924a6c19d42c98d06122c16484cb19f10b2624582c90d061b7450e8a190ad21a5c2f78e068dbb1b7470885cf022629c236ec5ef0c872ee44998bc689170b24321869f0915190e8ce88290f921dcc83385ef177215c450c42c985922ccc15286888593008c19d82a50c821ad459985cf02262b42152c2a51b2a4e7c96f88550592006c0d7815b025e145c20f8b6a8c83082c65b433b8012008c3369067233a17cc41987930c82190c2e9833b04cd174e96f85d310a915c608982fd0ae24e82321cb2f0226441452e4641801227c44ee92df10aa0cfc49343b78cd211e41db86628b4b169432186411e091b5e5998e4113422b5235acb3313b91abe6b789808c9f35e44ba464da33a20a43fa864d0c9e4eb2344cad109ea2772326d19d20ce20a43a58e408c9312845638c9f093d0f7633b83dc8c5313ac509431d864a0c722d8c0a71755154e15e8702879f035c8ac42718d3e09c21dfc3691365))) (q (ReplayFast.packedGroup 6 0x3f4c2198a2d018a0ac425887bb0fde0acc144c1a1107100161938fcf1fae28b406a8fd301ba036c7e28f3b000a3f4403a82891fb20ac41e742899fa20e6406d8f3b01ba3f1406a8fd31fae28b4300828d05123f32146c433007a268480d87bf0f7a3154123879b0f620aac1dc88db27850a267e8807501b63cec06e8fc501aa3f4c5168289101a3f02144c04b01ba03547e9828d07260a246c0439396960f8c7b6428d8dda1f14146400581aa3f4c2198a2d018a001422f428d945a03547e98433147d001606d8f3b01aa3f4c2198a2d018a1efc3dd917d000a03747e280d51fa602bc67582af05620aac7e58fd91f82177c2128e9b0726529c14688250d72163c2d143279fae28bc1938fd1074a26ac6de80dd147926ae7eb89ab145d28f651e8fc493570c9c7e8809f145a03145218fc501c23cec4d58e3f027e059496189ac94870e9451ec2b105563f646268fc0935703547e98433145a03149828a2d015628f44d6432781aa3f4c2198a2d0156290c3df87bd0dce1ec48c083271f8a03740708dbd1e7621fc4d589ac947b483c3ac432781aa3f4c15782b105563f2c7ec8fc1147a271426783271e29290e51680d51fa628fe0628458945f03547e98fd7086628bc6de80dd01b63f145218f3b01aa3f4c2198a2d018a1eec002c001056628fc3ac40018f7e1eec3738005000201a2521ca2d01aa35f47e94a2f81aa3f4c7eb8433145a03140378a2f1d6a06848584a2f81aa3f4c7eb8433018a28bc1598a3f9dd63c5251ec1011f9928d601b8fc500de03547e98433145a0314020845904ca1eec7e082b300263c541938fca945f28b406a8fd3018a4892516ca2d1fa9228671f88a11fa128b651680af145e4d447e64a2f81aa0fec7e94a2d81aa3a1a2cec5df1a761674a5b48a182ba058478a80f91b4d035606a843f8c623f6221dc8b51f81037e0a28fd881ab037c6de803701c63cec06288a101aa3f5c21d9471087e01a44a6c759027e475471f443f88763f3c21f80d51fae03947e282b101be36f403780e31e760314371894d0fde064478a443b9faa03547eb853d01ca3f1415880af0156101496590d10e2a430c5a9858f072613347e886ab0876105c3dbd20d0f6d03560718f3b032e037c6de8441018a03947e282b111423f347ee86e7015628b4a3880d51d564cf4130912c945b3cec50ec9ad130f1d6409f8986929b1b948c086e301ca3f1406f8dbd006e01bc0718f3b018a25346d18fcb010a09941938fc0929b10fc21d8fcf294a3f42450cfd507fe3f3c21f80e51f8a0ac406f8dbd00de038c79d80c50816228437e9181129a03524d5c759130f483c71f494d80a216241e38b8704c23cc471f85cd893a173206ac06f0fde1d9437e9181006e3f145a58f6d01aa4572450c0e31e7606440c988399e2a3bac75a48179e9e064c76a47d1ab7a39aa278c2d904261a7c41488330eba1dcc278827c8c8319045ad82130c82205c4a68b5b0fa24a6c34f833702aa0734197833f0496261a40bc7d110724a6a320d29b114219047e187d128ee07345b3833f108e13dc9ca88171d4125be0aa939e929b3ecc59a48cd836a41e2450c641276e4a6a278d27505fa0bd43c9836d236a04fc0ca875309e2217a44dc02f134a4e9c21143bf939a042c4a64355877e25ba117c35f0cfe08bc1aa93731135205e6a28e9c89271f3c249480d85560f3a3c3c0cf229d1e0e85385c68e57043c71293ba8c332e8405b460f8b8216dc4fc860d9852468a2f1cc4714d1178618f8e628b9b16241e1452b94fe084c56f441f872e1734ae08082868b111c4d5433b8d223bba0f8c01d2611055e03992ec829b3d8c1fc8f6681431334292409b9e0640241118009029a4f3412d94fd06660d342fa809b0bbe17ac0f880a11e06402411181f714520cec0ab8e05023e265c71d433b99b61aa2177c63f11220e320abc5c903be055a0f8ceff0666503429586b31eb9077e15e844123fa1ab43c3415799ce1aa20a6c0a1279a026c2f08f03201217d4a7e834d066607dc488841f101a50441c38a2e81434f3404d85df0bc23c0c80482230bd617d412d825d04963bfca7e834d066607dc2e48369107205340f88157085a2444225844d08860b4c0048e89189e28a405081df068a0bbc7df8fb906763cda1a2cf2f1f423e7419dc53316160cec62942ef857a0bbc40b8783068a23340ca8f3485df0af4307860d0d5a163c7d888a10b263dd20efd41b19b252120abc72b03be030a04dceff29fa0d3404d814d02ae18641ac86b31a0d055e19993cd04ba31bc450834d145a17d42f1865d1439026e19993cd04ba31bc450834d02ae197450e809a82af0ccc9e6825d18de22847819009044617d477f94fd03ee178c30c82ef02ae3814359811f001228a44cb8e2b1c5a091453f42ef86664f3412e8c6f11423c0c80485eb1dfe0d340fb82ef069a0ccc30c93cd04b653f445e8ef0945f088c702811f001226344cb8a291bda04f470c42ef84460bbc924838d03ca002420d8a7f1452399a516c34d06663a2a514ca57155a084c5874a27801229fa510c1cf147914363b987c90a1915c627a8570943b0ccc509450d85f2194c2864a139f5a040a4fec5bf0b8227f4501c02316f127f62e085bf16f215fc2c4820d0b8227849cc85b70bf627e44148773204a05bc5c982fd103a04144f493a70175) (q (ReplayFast.packedGroup 6 0x2d2c7fb80551f95020e06984312985009600381491e76009402bc08f1c7d00960a48f3b02763ad40d38fd5004a3f348e7802f08123bac78a8ceb0d6a0fec86192d507da2db47e88451287e3f5c27480b7099e2e6428086da804b33ac7ea84010365001e0128fcd000e02fc7ea9351004a3f3406a8fd51d6a052479d800703563f5c22b8fcf1d0e12ac2078b6c800f3f5404180d51d6a052479d800519d604ec71f8055000e079c02b817f0655001e67581491e7600947e6808301aa3ad409d8e3f00aa12740278007040a0492003c08302923cec06a8eb519d600140128fcd027638fc02a8fcb033e36f406681e902ba05cc87a8f1501e6062c7eb8433000e3fdc7e88fc10bb20a1417d418b819a01bc0028e951f9e10c47fb8fc103b23f6415e86d927f1035604180251f9a36f4066845702923cec0028ceb034e473409b8eeb1c7e00b401380e91e2a058c1328e8705122db47ea828d098e132429f8fd7000e06747e881c11fb2062c187867f1f96035435682bf2996282c2ec809c83170c541bf81e7066e062a146c1a7026e00bc00d868d15c630247af857d106a0f22144c025020304047e6426582923cec8e68e3f1b7a3bac78a8163034e04dc07480251f9a09942008fd484cb4b048618fd7000e3f420e0c2c5089e4932041cfd5004a3f3422b8ceb01060fcc74381b3873a0fb406fc6b52195020e06f815d1b7a00dc7e280831eda2d2c3a491bd1bb5020e0128fcd01063f441cf828c8107037c0ae8dbd006e10bc041412b81ee233a06fc0251f9a037c080c40f1fa9037e7ea8005004a3f340a48f3b19d6037c5a585891aca38fc09d8eb5034e079c481822281bf052479d800524ce3f5c21980251f9a3f146de806f08ae037c74381011fb20ac40958c0f11de09847b68589138504ae0ce828881bf00dc06693ef1bb5020e06692d1010500961fd8dbd02923cec675802501be02c40598055065a21a206fc1491e7606cc06680df04c24b4499740df82923cec0d980cd01be05749688ea281bf052479d8ceb00aa3f2c0d980cd1dda116c3dd87c501be07741c281b3019a01bc67586b30c5e3f6415e87ef0026067c0cd8fd71d6a3c5428b941081bf052479d8eed070a33ac02a8fcb00de48740c78705057a18bc7ec40259b7a3f1406f879b1f8a36f401280df8de61ecc3df881f1bba340413082651eda3f647e08201116a0b2c12f8fd10b924f0a012cfc5008601bc0a48f3b22fa1b9c6608b4b048e070471f804d052600947e791cd1d6a3f54204812b0efa037a095c12b16d9009671f81491e760e5421883e1004a332c1dc8677090a153c08e91cd0f6a05cc75a88011e2a06643be8ef6852738fc01780e901ee03e475a8fd51e2a06643be8fd910923f3c1ca843107c2009466583b90cee156477b87b5100107060a48f3b19d604ec7ea8eb503823f3c20491cf005e03fc86583ec83830e541dc856f1cd2473a0dfd1cf1d6906ce21a84331fb222147eb4149837204fc3ac8e3f1faa03dc1498fd7029204dc77585a5017e3c5494f8ea507de3f347e88405099e241c7e9414983723f5409f8e3f0eb203dc0678fcf02923c540e081b3023e121424e8fcd28e20e5408d80471b7a05843a141b3836606fa0e0c1b9130d05260dc8eeb0eb103567e08d2f01a9036e07b88cf1f9a00dc1f9947107f6430c7e992bb1dd63f441638f1502ba107a06ac07123b601c40a484810e4e244a020d5ad1d4500167ea80db1b7a01047e7800503823cec06a8fd3086228b406292d1014e02bc05688530a7e00dc062808302ba07ac3a8925e83db3d1492f41c19b7a00dc06a8fd3086228b406282b30de61ecc3df84590a62435c26680c5015621fc0418cfd1141036e0208fcf000a28b406a8fd3018a037406d8293064e3f340e0839300d200e471f840f0b99070606a8fd3000a01047e780db05260c9c7e68431145a031437186eb0dda1db43e2845f0a62012c06d8f3b01ba3f1406a8fd3086228b406280af0156029c207838f1f960f8c7ec856703823f4447d8589004616fc62541c185621e7c20a8c8926ae07b42c781c105c22c9c3d5858916950f8e35e8b52871f0cfc1b58da3071e2322193cfcf145a031401e80690dc61bb437387c501aa3f4c06d8f3b01ba3f142188a2d018a33ac48d845f1fa214c411c8f1500e206446d1800b18c63f2c7ec859d1f810a4e4a68f3a808300140578ceb081216a49654005815e33ac0028fd500823f3c204814507de19f4865404180823f5a146c589081e486a020c0411fa202ac05680af01aa3f4c2998f3b0ffe36f403780e11f8a10cc516828d04c209b41328f6d1f8222d49b88fd90b920ac43be8f850a0a4a843e1428d815602b405780d51fa614cc79d87ff1b7a10cc51680c525a2207a020c0d51fa614cc79d80e11f8a02ac05680af0ffe36f42198a2d0732010440f86f30dde45f43ca889909f2105a020c0d51fa628b406280ad04c209b41328f6d1f824dc42e48292800b03547e98fd7086628b40028dbd064e3cec0708fc5006e0a347e88a3500820b5480d428d806e03847e2828d01aa3f4c2198a2d018a116480d87bd1696460440f826104ca10ea1d2d1cd1d690c9e06a8fd3086628b406282b30f7e1162159c1b9145a02ac159428d9fb20a347e280e11e7628b406a8fd301563c5c3df82b38dce2872146c06f01aa) (ReplayFast.packedGroup 6 0x21e46108df5003e1374a3884251fae262c75a81ad114a096419a8f78824b110c0028125082211aa092c0070a6214f40e981971fad047606780251c7e00e40038d7b00d251c41cf852909be40040a440fb804a38fc0038f1501da057c0c88039019e047439c87370dce1c8c034814701f651c208ec0cf004a38fc01c8f150322057c2218007000a074c298846b07e601a437380251c7e1c9493640fb899a14a2047cfd3011e0e7420190c31fa243442288fd700ea22b47ec842d225e163c06980251c7e00e429880071abe154c85b8fcb0f7e1ef4373918100ce2d2c07d8dbd0096555207dc0251c7e400c43f826126323cea06dc0251c7e001c0da81ab03623ad479d8f1502be1c5a047cfd51f9a14c47e9800700863f44036c4092185010e76e91f5134100967ea80fb01b600948f68fcc804b009408e8dbd006e031c0378531000e01b47e985430a7a3cec7eb8197011e3f4421c8397024a3c540bf8e5100861ecc3dc86e70df205f438240439fa2010c6758417083213342cf81af1f960dac7e2863528de0c94977417f818e00dc0cb80070e721cdc39a86e7230250540becd5d1ab60b540b0c63d1f8904960b0841e811f03ec06d90c280db036c07d806d085e023a08ec00500864b9a07dcfcf01f63f4c743843100da3f340698043004a14c40038005269e36f498289ac81f7036c02180fb1d263f3207dc0250a863cec29e8fd7032e033c48580db1f9e14c400383f7007a01a437186e90dce262c39d8eb51ca203dc09b92c510e623147e587a3068225fa06dc025008612e408f406d804a14c400380fa808733ac0218dbd000a011c1784043804a05740218fcd023a3cec06d8fd3024a01b206dc17d1e2a05e40218fcd1faa127420580da82fb047479d80431f9a0094298800713261ce437389ad07e61e047ea41258a96152474a8e86823b05740b98f15074a047406386ef27f1036e9dc83c281073f641588fc48087031c0128fd501b63ad4021815d0a62001c7928fd30a863cec0c98fff0c7a020c7e240db9faa00940ae8531000e03dc8e98fd71e4a3f4c2a18f3b032e074c39c86e701b626b208ec72127e1025e4d680c724110096092815d004a025c1f98007023a36f431e8fc50106210208ec125023a00920a4c63d169504760238f4719d60a6a036c0d7000e0522000cf17032e035c00387bf0f820004373873b135a01b40ea8e511b7a0b5c7b691651f8900960128fd481f73b7437687c521b90356002800b055e3f6435d8fca804b3f4c07d8125000e04747e68025000a05747928dbd030605dc06a84c4823b103c04b40fb9fa6025c1f98025000e001407d8fcd009e10047e7817d24ce047485a8fd701d23ad4255842918f505f67e980d3000e05740be8dbd029326b44bc86e481f7009408f800702ba05f407d4125804a047a07dcf251b7903561f492a6812f3f542618025804a3f52047d0c31fa1009624e8fcd004a3f4c2428007011e0fcc2048fcf072a00f404b8edc811f12747e680251fa61214003808f1f9e430c7e8809f87f600f476e8397012d023e24e8fcd004a3f4c1fa808e812f544c372408f800e25d2012c005004a025c04792b308d62fec2248fd7271e3f54a3886c7219e132204bc005088611ac047c4111fa90206003852513363f5a012c49d1fa9001e7ea80251b7a031c03780071fa6052479d80050a8602040f49267031e06a40d38fd71f963ad404783f3080a102c7e7890b1f9a12ac1ca83df22fa1e8c15e82af1fb218d47e2408f82923cec00280071fa6150c0408ee903d102060ae80251b7a00dc063806f000e3f4c0a48f3b0c6218f47ec8fc50562020c04086ef0dee1db416f83692312340c0c78c831fad02361ff8fce8107098413689b51ed9015e08f811b01f6127a012c1491e7600940c080071fa633ac9584025800e3f4c0a48f3b000a00940f485431fa900960a48f3b034e3ad409d8056800f020c00381491e760354092808d000a020c0a48f3b01aa04940f3808f012e027c1b48ceb000e00947e7826105160a6414b8fc516961da41c94125804a3f3c0a48f3b034e3ad40d58fd70956020c22b8e871faa04ec71f811f09722db2047c0d50106001c0a48f3b03ba023c046d137011a38fc00d813b026e3ad2047cceb000a052479d8007010603540ee80d306d200947e7843105320a2c7b6828f052e023a06ac1491e76001404181e9034e3ad40d481eb000e04ec71f81f9226d020e0128fcf0862001c22b81491e760014675815d02fa05d471f8f1501da3a1c09d80391d6a3f540d3808303de05fc06a81251fae062c35a8ae30475062e09281a7030205f47af8137123e1ad43c584a5021e269c8f28b4b151904960d391d301fe247c092417f82923cec00281a703de06740cd8fd71f96474c1ab80ff024b1b5c29240d586d2034c0388ceb01aa0de49908fcb1f8a3fdc1578fc127be2d2c2c4858281ab012c00292411eda4cac9e8828f011f3f145a58ef91f81020e00381491e763f5406981751e2a06040128fcf08620014675853f1fae1aa40ce80831f9a012c92093d101220e4c7e2828f0dce318c7e04083800e052479d81751e2a05f471f8fd50a7e3f5c2988039004a115c7438fcf0106023c7e884cf0db5023e0a48f3b000e33ac0c086a901a605f471f81751e2a03b40ae80251f9e10c476d85af1f82))))) (q (q (q (ReplayFast.packedGroup 6 0xcc7eb81a118f60054388871903e61ec43d4841907ca1724a37860722ce03440638fc51b7a0a0ca154033801e3cec0028032808b3ad40008fd11f9e10dc0078f3b09563f5c7ea81ab0a7e011474383d9217641e426686ab0c6201b467e87b71fb101160128e3f007200047e88fcf086e001c0228fd301a64c5a02dcedd01a6023a022c00f1e7600142088032807f1e943d490cd0dda017c72540338a822fea007c00f00663f4c29980d700023f4421c819700ea49a4019803f1b7a01147e6805b001e3f4c29980d700023f4421c8197000e020c0468b211fb20ac415b8fc51f820ec40ae873c811b00cc74386e700663f4c06b80251c7e001c60b40838066003c7e9853301ae00047e887bf216d016e080804580023f4400780331fa614cc00380428067003c0cb80011fa2009471f800700663f34022806d1faa016c1f98405011a3f3a02dc06d001e00047e880251c7e020c6de80c910fe016c37740838066020c7e7947100da009471f80331f9a0114007819700023f44003808d819e27243738068810733ac95d801f1e8e3b9c354406d8c7a18c40414033801e065c0128e3f000e00cc0368eb5011a04e438990cd0e721ba4052809903a2036c6bd40a5801e01b475a808d004a38fc07580011fa210e40cb8075000e033c8b3408d89560232036cceb014a3c5403684cd28220cdc958406d80da029478a80cf006600047e8800f0872065c03a800707fe3f3c07883d901de1e1c8cd85010fca18c43088fd881e3029478a80ef00023f441cc80cf001e10e40cb807513921bf4382917d0f621f9c1f2841d0a2a180c21f40ef835a01e400282a9018611247ec82b102c1029606780251c7e00cc0008fd1001e10e40cb8075000e133c6e088930e4e1c84052873503a2036e16b816080db00cc0368f1500f2036c0d680011fa2003c21c8197004a38fc00380050072033c03486e30dd21e7c3ca805b0e760aa40e980c3089211147ec8fcf0732226464484f90c0e107206dc00f004a38fc0038eb50072033c03486e313160232036c00f00023f440128e3f099e1bea019c0251c7e05740b28c211b79003e7ea8fd7001e00cc0368e8681ab3c346d1876480db3f5c036800510f500ce7eb806d000a21ec00380251c7e3f5c01c80cf00d21b8c39086e701f6003c7e7803f1b7a012c0198eb5032603540d880da80673f5c07d803f1b7a012c03b806d16da003c7e780011fa210dc1cc8007004a38fc01c80cf00d21b8c3cf83e10cee1b9c03a800519d633b40da80d50322065478a8fcb01fa1aec1878fd924e6164401981f30d9203bc078865508ed035603b80011fa210dc03a80050fde0aa406a80c31f8a11547ec815728263f0201fc0251c7e059401f40fb800a03ec223806d023a11aa07dc0011fa2003c7e7839900da3f3408e80fb0f7a3f4c06b891a823b3f340008fd1000e14c429e80431fa503ee0128e3f008a00047e88005012e2fec7e940978f321ec44e283b9099a15bc05b852480db103c2088fcd001e3f3c0038fd301ae3b7412786ec801f00047e88007000a3a547e6800f1fa6035c03683f31dba023e37687c5123501b60028025001e3a5422890d1074e01b4252808e80db4b2c2dd806c81232bd4292406d88a243441d380251d2a1294260400f88a214f48ff4001804a38fc7ea800f1e7600046de8165007e50a40008dbd001e3cec0128e3f02ca00fc07d8fd48003003c79d80971f9a001c0368fd301ae0244225844d1f9e3f5c0b183f5032e14cc0e9815d000102460be806d1fa6003c79d80251c7e04740488fcf215e529426686fb1e2902460368fd3012e3f340be800f1e76009471f80071dba1b8c39080910a6208e406dd26d1e290246003806d1fa6025c7e68edd0dd21cec218817d001e3cec06b807d004a38fc00280db01860aa40bf8f1509ba144c2979187003e0eb43138fe3012105fe038819102be1e1a0bec00f1e7601b47e980d7012e3f340038fd7032e14cc0b181d302ba0fec0004163812e3f3400387390dce3b7208ec0971f9a0fcc1fa90c31f9d01b60078f3b1faa50a407d400f9faa04747ea8fd3001e01b20a3c4cd0855003e00380971f9a3b7437380d3001e36f47ea8005028e3ad48e78149034e006c78a807102c606740cd8fd71f961134131836524bd058e218807d000a1e8c15480c3089e3f640ab82b11f82504c7e2414788623f540928007012e3f3476e86e30e1e1b9c069800518f63f5c29f823904c63c54154807103321e8a092c0251c7e03a407581be801f025c092806f1faa009471f800702923ad4075800f1fae06840a388910552058c7e7890b0956031c8b34163a8523f520a3cfd502923ad40078fd7004a38fc07580971f9a001c7e9814700db01b47e7414787ea10c463d84ab0e321ea496d40979faa009471f8007012e36f40be8fcf028e3f4c01f80cd02ca058c79d8f151d0e279437181491d6a262c0078fd6829303f48e741479faa05f4221840b028d025e7ea840f000a4cac81288fa807f3f540128e3f007e001c0a4809682fb100486141499fa6001c7928fcd019a0fcc7438231073a2e449fc86f90f8a11742988503225d051e07d879d1e7504960128e3f1e2a058c0038fcd1e4a3f4c7ea811d888610443ce40fb81f63f3c22180251c7e001c00280cf023a1b8c374873b024a05740b28dbd22b6) (ReplayFast.packedGroup 6 0x82078c51d0a3e1aca06fc6670a1618042fd863f01b6118c92186010bf637242df863f0a7a118c2db800501860d140d8833100864dc408e40db8a3e2e9436f400f8bf6401c007402190fa30a446c906716f5003e00786310a82150c01085c10b1216dc2df80050bf6199c8128ccd225a4c7c06d80f101bd03be6688689236a31aa06fc5c100b22de404a860f0b02236206dc35f0d89003e01085fb01b618fc92885bf001e0c7c287400f8bf6036c31f85b7001d02569cc85c10129036e01093b905224e64776409586c2183c5bc40218b7e0082041c67325d5014e3398677186d0086029802127324094776405380420e149dc40499fd63e62022d013048e3e6a010d0090bf6199c66685fb004218fc2318dc90b6e1b340f388bd0352069c18f8313008750c41984021804617ec3338ccd0b6e003c312831f0042158411f80de804316dc00785c1252e0084234831f0156010c29f89ea808717045128819098d00862db800f118a079a007c0050bf64e645fe852d03cd00162ae9053001e2444010805300920114021800515ce2e7c77e40058042014c3338045221a1574028863110c60c8477189fd08d2010c6d9800f0b6e16fc9cc804d0092007c00d85c112220fbc82984c70a8e00148e98e0d1a7224d2021c053004201146d98667221a1574028808d2732013400785c10b6e24441f780830c62150c2a088631dc60c844fe8043125e38d2041c053004201146d985fb0aba16fc00785b7103a170448883ef20a618fc0f284c7063e03f42f140458bf6157401080530b7e023400785b7103a191400f801b0b82244482984231dc618c4022926303ca1514263831f239e03e418940458aba00840298051003e003c48884231dc618c432280830b7e02342db804d009217041f7905301ce0d6407785490c62039c300939920a615bc27b80050d76279c04a8b6d008a2b3a04acc2b07ae20f4710836b13fd0236333863b0c2e3b8c4f083212219020e2df85c102022de2029c0210b7e007400785c10b6e15742fd80230b1a08d41e084c713c501166348a69140227e44198793105e201458f8b7b11ae2dd416c836d236a279c02285db0682071c1e795352031008632280210b7e17042ae85fb00a627f42f491c71405014e32285bf001e014c9cc80950bf618fc010855d12221704829808301b6378c04684c70a8902367a286bb01ce497c0f280bb0bc1020e19f85bf001e3d149cc80950bf618fc2ae8ae70b6e24442e090530cce03e427b81b70d7614bc073847924be07949e0831f010616240468b4a81f317ec702800f0aba24441908323259235dc6f440538c8a00842ae85fb0c62218c77191c713fa05bc60083211c09008607d80f90a7a008400785c10b6e157448883ef0b7e402407e40218b7e003c07d80f90a7a4e642fd863f0a7e16dc2ae9053004616340109025012a039c1ac851b00a650c406f40218b7e003c2db802317da15742fd858d01f603e429e939915ce14fc2e0891107de414c33384c71d260ef424b8ca32602008404a80e7000a2344092c9d700da221a07cc5bf001e17042db855d12220fbc82980f90c6215240f280fd004604064c6806514fd03f62c489f081f3199c886800f0aba24442fd88631dc618fc07c8667221a218c07e8287238d03f6210855d0cce44344318c01064a35da07dc0fd001e157448890530cce44340808d8f0a8a18c44318125117a03ec21084e31aee11fc1008c0081f718c477180fb10c5049608085450c62096c431410181fa16fc00785c10b6e157448883ef20a617ec2a08de7063e394a07ec00f0b6e152c3188863286211a42a385bf0aba244482985fb01fa146c0618ef50202162408ec02313c504062ae91c70b1903f63188ee310c6199c88680fb8aba17ec07ccf6b08461634143816e81e30c7c71e400f8b82003c76482eb20a617ec33385b70c7a18cc7fa8377174627a4226851b0d65003e76490c30bf603c42df85b70c663fd407c802317da0c7c00780a514fd03e6319886313da471a078cec90bf616fc2ae8f810c7a18cc7f19103140e152426c80b9098d03be1a8888e81bf2d2c53f40db803600bc74f8c0081932fb454a83d914d9031e5918330814b090c4554099901e2abc1098b10802b1c7400a4097910217540e58108811f1a94197408d861a0ea2041ca6d108e29ba040c1cb270a1a2c19f87e91061011e02380f902ee046a036ca2b07b2282202fc05f07b225f40e18b2a80bf268c0e18b4880b73aec3a38856808b0f6c2ab859480873ae47d483f721061ab4842403f848a404a012c403225d00564ae821312a1001e71782471c9900160d8851306b23b8a000cfd5001e0fcc00280011fa2001c20284011fa6016c7e6400f802a3f4c002800f1e7627d47ea401580023f4400a8fcd072e009471f8039000e034c1fd8edd008654d437186e50a6215bc3ca8097016e27145c78fd6802b00148978ceb01bd001601f8015001e3cec0d38005140a079a01fc00f1e7600540d380011fa2009471f800702ba00e47ea91cf024a052407f8f15007e14fc2a18fd71fa63a1c0ce84cf01a623aa01fc00f1e7600140f7891f184a0202019c4550d7a30c200aceb51f9e00047e880251c7e001c01c8045002a00fc44c4015808a009471f80391d6a03ac0008fd11f9e0e6421b8075000e0fcc74386311fb2)) (q (ReplayFast.packedGroup 6 0x1b04161863e82c30b144a2415782e6047a0aac3b50e5505262fe82228017002c0ba8d748273153c32141318fa20db202bc057094d049655f8954823b1994481411b842e0bf417384930ef1045e3fa82171e91040608783be81fb287c1f983b50c9e042c50640fb9696252a07cc04f058e046c8d9857d154500462dd80f91aaa004454085c514f629d45348a7308e6142488c87d50fb2000c4288a792b621d2c53e8ed11491004645484bb0cf2004428f8ba503e903e625d847901f615bc07c85c50c9103e607c847909764f040aa8b9a81f7000c53c40f9813a0cdc245400b834a002a064c65d019103c63388dfc81df03dc09840df80f6227a06bc5ef0aa1033633f89568193196472c40b9867a380a059c0ab0b6102a6279826d04de2d7a04ac63112ee1afa049d09b16d901b601d83ab05b5017e320914d1765014ead78102808b2c249d34041841a01fa007c0cd008100368458490801705d46f54007863e16ca002c3352749000e00780030b7e170400280a90016131a002c0070b7e17045bc80070b7e16dc2e980070b7e2fd400280070b7e2fc4333850b0b6e001c2df8bed00a615543018595100a213c40088090006003400293a30af1003600180070b7e198423c800d0bf61634002902527324e8c1d78d9108da55d406b400d800611e49cc86671bbe003414c8aea801b000c2df85c108f2131c2c4800f0b82199c32f86d1000e16fc9cc85471dc22de47068a1a800f4e64333850b0b6e00340038697000a1a0c00190090ad2025402290c9004616dc34b820d0d0a20a441788330eba20143c9805f19f2204202fc697234a31ac3448cd101de2edc16c827d23f2059c5074045800a003400385f12aca008610489dc801b008c0018db308f2001400684a5058e046c0ac8c26801b1624011400b8006001447340078006001400388e70006001c23c8023041a16dc2c490c90f961292003c005004608343338d470a164dec1e295648007008400785470b8216fc26385b70b7e1704010800f000a17ec33385490a8e364c21386310c7a000c702800d0016011402f84a5000e11b432f81271dd60c7c79c878321aa024c3d6806d17da28245208a31148a421c515406da1921a1450088270fa612d449c8065139d017e2c480230093221c53f4007800e1292005c001207e3d3c8229047201a01d421c81970016091406a86e7205e35ec72e849d258a000481f8f4f208a40348198ed5102e01d421c803d027a16aa022c00d0b6e008400785490b82364c001863d0b7e01144438a27063d00362fd85b70042003c2a485c11b26000c2a3863d0c62001421385bf0cce50c46cb9399001a12742cd80491ba240fc7a790451ff240348198439032e4fd2006c5bf001e00842db93990bf615242e080031c0a151c07c800d0046162403684a4801b364c333800d07fa26342be84972a160c44331400d8b12508494284a5017a42643d68a1a800716fc06f800f004216dc02f8003001a4324011820d0d0a20a43b98e9100db197c23e8766801b16fc00780210b6e00349cc85fb0a92381400185c117da01b44c680b32a160ff47759285045102ce2fd86670ab61634a4e81ff0a16088202fc67f1e7100360018021001e152431e85b70b82364c2df85fb0cce003400c80b3004616345f680c9022e04941f8948500bd02ce00685bf0bf6199c2bf80b900921ad2006c0030042003c2a4846908c616fc2fd8667001a03c40148027016202cc91b8e052b12129435a8007800e141a078c00d0006199c07c88752732046c2858e9e81bf17ec3338049a90a0c7a022c5bf0bf6199c18f939923d6435474f400d8006008400785490c7a16dc2df85c10bf6008c06f85610b1a03242af800d0cba2d2c07b8e050636001e1ba831e8007008400785470a9218f42db85c10b7e16241e0849d00462fb406493b91dce001c1f893991436017c0dd8003027e2632003c3c10042003c2a485b70b8216fc2c4802317da4ee477380c90c7a151c24e84970afa18c43339431053a37140038663008a16fc2c485b7019220641869399175a012410986f081af4ecc5dd4021a04a16fc804802109ee035c59e80f10d7a2f540028bc9274617ec333847314fe2b7c29582d9199a3d0c50d80fb05fa042c4c640fb8eee1dc43b087db04ee134c125954081e32bc406bc00500424e8c80480d709ee17ec42a93991e8616dc53f8bed00a602d4296863f0a7a40ac59e82d91de62c7205ad213242a18fa010c0050bf616dc804802110aa02d4078863e816b00140109249004602d42319215017a06c49b880c68043001480485b700461a0c05a85fb0a3a147c06d8ba50186508407d94b7004218fa07dce9f0e6503c62969212816b02d405880790a5e3b942e085bf0b6e006401490251f56088406f40d781ae02d4058913d0a5d037e0598029047e00ac05a90d10046248c48488bb1d66239206bc0f90c02037c01090090b7e17ec07885b717da170400295c3001e4b2c07d854b01ae164c0008e830582206410340d78c0217ec2db8bed001e0014333853120823d3c81f8dfb167a333403a80d717e2286c30381bd24d103ee06f9009204a215207cd009260103c631e80de8043170401185fb0cce008414886a88043008475d874713660c2429740218b6e008c8968c2f01e2008c2c4863d0cce17ec87a8005260e) (q (ReplayFast.packedGroup 6 0x2b404a857f26e2199caa9835f0cc6136c1984095815a01242e080030b7e16dc80f8023047e29fc260831f16d101262e082650b7e19fc804808d0bf6000c2db88df0092071c41180950c7e098c2648f6084c7098c04e85c2838f17ec02485bf000616343309488809302348048c190bf616dc46f85bf04ca19fc00183c11d4e008c5f6826704ea51d493f932b17ee012471890d704c6071c36142758b6e17ec46f8ea700462de45f68adf17920f644a3404980462de40248af7152a3b345a4404987b20122133c5bf00061322132c67f201202342fd80030c66306475d87470d821afc29384791c0a0c8c273426396da0164614946116f1096e33884b684ab2084833869705ba23da127c681013653f41a68b17279902ee1a5878501750356111807e8017002c06a423b8016453a118c00b0aa504a600581288027002c009422980161b52113c00b0dfd084600584b28403002c6cd41c9801652a20d7c00b22c5061e00587048307002c37e414f80161e8a05dc00b233502de00586ce8127002c89d404d8c9607240268669221a053c4148092809b013459980b7233a20a40c194d9021e02ec56285d10136304a05bc56f016e2e0c0878abc829f5364085833714010136026856f07350136106856f039217d41a78c6f0c2a08042658223044e0a1c12a827f009a061c31f8dc90bba2294354851b0cb6053c27180bb035e0bbc98541c9a78e060e3fa95870e965364566810f066a061c5bf415f8006171a090c5f30d4101ee2b7807b044616ec9ba81210d56072403d8fab112a01bc0af89f3112a1a44736415f8d5601bc1f98e4e82431aac03783f30b7601ec9ba812102be393c2b782230392391410881831f5d084603d856f0d56088c9ba8e4500de0fcc2dd812102be393c0e486911f22060e1ec8a8f05b22d0a0afc6ab00f6293c037806512b504862dd81c900f615bc5a78aff0436088c54d82d91c8904760d781b120ed0446348887c80f701ec355811d022201bc2b785bb07e6393c34883810c3101ee355806f0ade0fcc03d80db8c62433a03dc97701b601ec03b8e1f0305044685981110c62441c86781b70e29044609085bb06ce0442090c66502be185c7a290cf02420a04886415f8ade057c355806f07e615bc1e185bb1c9e2efc5d894df17a1057e355806f0b760fcc33c90b30cca12ec3cb86dd1c9e07ac43e83f3134a03e40ad8e7d2a163d6c499815f1275083e9e58bd083bb0bf434f87770ff25562037cbd700de077405b82078b8a2f520eec5c10b7e2e5a037c1dd201201bc15a8bcf0cfe0d5c5d285eb108a081c19c82eb0b1617f45c0420796660a9c527950f160107760ee8b6f0b82082c80e8267179d0776341831f0d39044633c8703118e0c52059c10f0a1901d6ae4811e80e7111c7db406f918a39cc1ab947d12f619fc19993cd01361f840ec80b31715011e96f8259067e0dc43a0400b801601bc41486870cde23cc2db8047001601bc41486870ce22ccc4824047801601bc41486870ce2230c0238629001601bc414919d0d0e19c448640718b120112037c1110fba1dcc3ae807100ea01bc039820f0422077410682fd05ee041432993a7118209ec10388ec83bb083c005875d00de01cc0ee4211841e002c3ae806f00e608440eec02303ba23c2108c3af041a3d642c488f0841f011c08883350bf23812088c11111d1081e34f84d68223044403a80710fba4d74396804700de23b467f896f111904461078111118208343ae820700de01cc13a82d9114d083e478875d00de01cc0eecb851181011e47a80470016436c9d540478016081c0ee804712524674414872d123a000c48c93672732225a0eec00b21b6011c0ee88f30b6e23c20eec07500e6476447e404786be083c5a088f3008e20a4404800b040e19fc001955129661f7c30085ff03ba225c040891883bb01d403981dc841f2d0447980471052202403a8073123a15541af8b890bad081e4659009040e01d4037809b279a160c11184cb172631f448142078012002a0eec5550bad0446011800a808f1a2c005c229001608c447c886f113a01942e288be801723e42df800b0436084c457400b91f2093c2dd8231044623e433d8665041e01c403a806f00e623cc0058daf1b6e3624a188dad008e36ec2c98db50b8a4ef2023c5df063a0442005c231044608ec103807100ea01cc12d81dd1e223dec023800b2862367c7b8886b04223a5a0eec231041e08ec6fa81dc84b7171447c41dd80de01cc47d93bd03ba21cc5b9810b0ebd093e2df88f88477083c4464231957e23e2114c2071195083e10788f8844319ec509421181ba016a107c3370cca083a103c20711f1083e74086a8840f3a04a204205839e4ec20fcce1114a107d61e8900a83d311e4a4140198032359a0f2cc3b044d077631683fb1d3107562f28d6b0bd1074e4b98942838f0bfc72941c58a9e0d1a0e0cc990d5106fe2ea8015038a22020decee1158e522c25041bba8a255da0d9c21315b105262c3814883530fb489784a282ff085c0bf419d8b7e0f0a0c7ce6927e5062e83e908f0b263fa20c1c63d05390606001822282ff084c579417d8cfe0cd4831835f1d96554c0d8820f0d8105be2e1817d233a20a40b7817f20ce17c4592417f953e2bea0bed07f160a387461a416f8422140427e8aef0c0a308a0b1c88b0186) (ReplayFast.packedGroup 6 0x2ccc04940b98172091c1228cd28173003c66b824319d101a600786670d4a1a8c0ff82a30445003e00780b92186199c33285c701ea31bc034800f009a199c332866915a22b7c56c8add01e22b4a05cc00f009a199c334863d01720f0c45940b98c7a003c02686670cd20fe449640698cce09841118068811700f401d8cdc80d301a431e800f009a199c334808b18fe0fec952408b801e199c33285c70cd2022c67180b90b5a3b6467a8d3104861b2a05cc00f009a199c3348b068117003c02686650cd20fe41fd808b098e34fa045c00f0cca19a495540698c7a022c1308069057e199c33286691a42506c2a5864118da339413990271451022e0078f6480d3003c332866900d209a42638ce480d3003c3328669098e3412007c00f0d4a3f7a007c6670cae1a9433286690d4601a4007811f0116057c1c3837f03820c5c4cb8257026d022e0708acb03cd003e007806880eb00ec1f984090822103c29f810d1a36347c68c8d230956034c1ca8cb1042203a48e7400f80ea057407083f30cca2b2c18f81ef0c6634940078c771e32304c69084090822346c68f80d31b3a000416080f52205003e332831f1a4214c41f984090822103c29f89271a3e003c68c40758cca19a41c3825880d301a4045815d07e60b4c32b866500ea0c7c1b4837b0172331c66d819501fa0544490822d00720c6c0978c9081fb331c09a8186817301a43328667042a022c332807500120c7a03ac66700ea336407a801481171a943348f19206101d603a827e80d319a408f83f305a6199c3328069045a022c4a580b9143e085c0a840b9929619944c6822d05a6199c35286690d4632340e0930b060a0da40a88c87042e00ec25682091321022e334811f0d4a1a8c0458c8d038204f41828c86811704ec09f808b199101a6334811f07e61a9433286a30172263407e85311e02040c64681c1193a033c01e8069063e1ba41b4837b0e76075c0ca8c9a820719a402f8667143e24bc10f80f50da503f633486650cae1a942628d21063e0dec08140b98cd2047c33280fd01721314667813f194903f632b86652a16470c18f40b98cd2047c31e854b081215243338665036a474c13f802d00364d1c18f80fd08aa0b8c0048997017103f6334811f0cce196432b86650b6a03d400480fc825f1a943348eeb09dd01d666486a50cd21a8c097813f035a070407b807484ff332435286a3025e04fc90781c084b3078c63c415f817e02f432b838706fe4f3c18b4135998e1a94334813f02be32440d6813500e9085607a8a28830f057c09f920f192106063d4818682bf199c334813f027a321c0c78caa825f04bc6584151931a252c3a7868a821b104420784091a36347c0868d18825f04f466440fd97da28a44cb9532817328a4648408b860a32a202cc5f30f5d013602685bb16ea022c19a80588117013404592a680b301342df80b916e6016453484d50ead02e605c804d0cca142c56140b994d201342df8b731cd61ff43bd821505fa1d8c3c9808b28824a9c19b80b913de312441d40b981160134a208df3163d022e353804d011615bc2d080b9163e01342fa8b7701fa180c29040fd8d4e17d45bb80fd1586086c53482d9025e191c975833f0652092c3ad8572825f0b6435385ed197e0bdc19f877721c60ca207ec6a7215a013205cc1f70099022e9988b728113022404592df16464e7c09781510ad501365bc80b9009a000c05cc0fd16e602e441688d502bd02e605c815f05f623520afcb790172057c02c860d0d15057e07e902516e503f65bc80b90d1620a42b78059091e2044320847111a902e65bc80b901fa026c345882b00b20604410825909aa0eec0af425989aa28045b88b790d1620cc2fa825906e22c7a0c0cb7916e641b453440fd96f202e402680fd0d16209c84e8ac30b422dc496f83bb12de0cfc5ba8d7116dd01365b9804d12e903f634588290e962dca05ccb790d1620cc3c980b900064e645348a0116e2402461e8b1e817302349cc800316f240945648acf13b613cc8048ab711c22db2040c11f1f1e03f4717405f8172190434588290ee61f2402f80810302044c2b885ce830302e40be805f0416190413f86970592060213fc0b902fa017c105868b1052190440885ef1431020602f820b0d1620a40be80b90c8202046fc8a2280bf017c13ed0250129017e105868b105205f405c864100bd020602980b90cfe02045d9405f80be28ec34b95711021017e02980b90cfe017c104808181022cba13dc68b1052190440881818d364dea0bec20b030202e419e917902f9060617d80b983021a2c414827b174a231433f921700060cf405c83cd1c1e03d43f580c3174e0224394427b84fa1fd400185690416407413d95b9102109ee5258a3904f6561a13ec0030ad23b7c13e88110d322ec213ecd290e962b420c0c07f030244f42fe8ba50cfe485c4628569102a030c6e4861d00fe50841af858a84f734a4276937484ef43bc3454275a1da14da12bce690011014e1a991b9066619fc13a86c101364f34480805304ae493a13ac67f0711099e320915e84cb051431f4263859648e431540498f2e01220e3c69925e9048610d812082c72e9433f80c30e0225ec75d4095800619fc046866705f60a8489e955306be1f7ca59888b0c46435c2fd80030b82025423581630a460d9c3614095811a)))) (q (q (ReplayFast.packedGroup 6 0xc7c68f8d091a2e0004664842f048a002a01dc65b006600dc2738013001e1a8c31f8455007a01a403686670cca19a40d590b924c614fc35e841318b6395c01d40378026003c351863f08aa00f4019806900da0fcc332866900fa00dc03586250d7a148c2b480c3018a01cc3ff84c51a9633dc6898d3f1a4e32046618245055a10c40cd891480e7003c01e806b0d4618fc009807d08aa00dc2918625018615a403686650cd2039c63984c5082501ae00786a30c7e00f401985bd04c6023a01dd2590e6500de03e8013001e1a8c31f865700d200dc9249213036a1aec18d40378026003c351863f00661a9435e832a8067004c01984dd089a06c401e800f0d4608e405a84651e8a461a019c013036201b401e800f0d4601cc01b803b0c7e104c0ec803301ce004c29f8cb4806701cc019803d006e022c01d86a3001e18fc300806901720fcc793806b0dda1f1403a801308aa0b2c0d887ff04c213dc4a5809301f900ee01e8073002606c432b803a806700f40398037002606c432b80330077111c23384650c6222dc360907880674724036803d0026003c351863f082611540ec80e703da004c3338e69007a474c00786a30c7e195c03485bd00660c6a01bc6670cd23c1c03480b9075e01cc125803d0b7a004c00786690d46103431f860108aa00dc068805f248900de00786a3007a103431f860100d202e403683f3002613dc01b8d0d19e2337c156803b124a09840494037801e00f42068f450b92004c0d880730d4618fc0ec8f2701a601a405c803d07e6004c0708037073203c201bc037007631d2078c43700d61b8c3ca9249099a1072070c069017200f41f9800f1a1e33cc6708c7d055a00ec136892481a7003c01e840d1e8a004c0d880730d4618fc0ec840f009627442a58b5281a3199c3328ab313f62ab2039c013007a19642de86a50d4617a40398033065101ce00981b100f200f400786a30c7e119c03987e3007a003c351863f08ca41e40094091807a119400984470d4a0b42034c03d01a211942338013001e196432b86a50d46034c2de94310bca01a414f89af01c202f40db86c1012103860b19078812300f406884650026111c32d823f00622d8c04840d38c620346036803d07e6004c27b800f0cce1a9433486a30c7e16f4928860117f250c414f801d006207cc0498ce319ae337c7c38cd519b210c4155830505fe32ac66d819f18c645f437383cb011633749008ccb072a04a2049c6670cca19a4514805f012501b601e840700d9024e4f3809880eb00f41f9800f00ea342c6458cee80eb003c793803d07e603c46458cf3123633d2036c03d001e100c20485bd1e4e1a8c31f83f30cce03840c48ea50996022c05c806b0dda1f1401e83f31a96246c6a4403d802601b401e8075258234d203ac013001e1a8c699853d04c900f60368013001e1994334809300ea00f4689407580da01d4049c00f0d46099203ac6690cce19940268c1500be004c036809308a2196c861853d012101b6026801309ee199c3328669078605b403683fb07ee305469e853d0c8209dc13c406d809a199c33483c302da004c3328103007b14f426040138cce19a401e804d00da004c1e1816c802701d4036803d0026024e3338669078634d49018d6919ed01d6036800f1a2500f600986650cd21e9c00986311aa2024c69f843d00ea349c0d1800f1a260abc06883f30026354c2de823101a6164c01e8cf7044e50c403480f480eb024c00983f300ea003c08686311aa2344c69f8d53088203441588301197612ac0d0818125b5043600980d3881a34d2049c407002501d600986650cd21e9c690406d8026199433487a68027003c79380930cce195c332865b0026344c69085451a96354465d8301060a10cc7758d270d8633dc27181a3055e106c4b4824501a5004e0078f27021a0fcc04986650cd21314298854900da32c46578cb9197a0c7c219837d08be32cc3dd82af002501b63328669098a003c2de83f30d4618fc33391cd239e00b47348bf90172252c036810103c60c7c6098075000101b60078c91192e01b464a410d801e1a8c31f8145009a199433484c718e1040e69683f91a6103c60078d1105da343a049c00f0d4618fc07892510126040c3328bc88207049c300866900be040c40d8bca8207195ca904093801e1a8c31f866701e2132c070822304c249440498d4d1a2a350c67d82ad07f210c4122876e81270684255809281c3114c95b4093801e34f46868cf101c210cc1568245012503c600786a30c7e180433386a50cca19a408180f10172169ca188189053e0434514805f0132279c25582471a19043667384ab19bd03c63328a7f0cce049c07886650b8e01fc334805f001e1a8c31f8601021a29dc8798a80821b19942a2854903c6102418f92e881e3003c351863f0c02199c33286690c2a187430f85bd0c42169c02680f111622ab45448aaf21e6082455088b913a503c6332866901e22a2c45d8ab30c9a190427a88b913ad03c632b866906360cfc40d8a8d01e22ad2081c00f0d4618fc33386650cd2040c30a861d0b7a169c02680b915222a545418a93152e0ed44df410394e6003c33286670b8e1a8c31f86a5017250c40c4829f01ea103c0818ce319ce335c66a8cdf19ba3c9c0d0843318c645f466541038cce05fa07ac00f0ad903860078f2681a7) (q (ReplayFast.packedGroup 6 0x2b60108b3315ad021e0108b3315ae01042b782510082021c004868b10661e4c41887ed18ba4e4ca4d9537039e081406c82af04ea068c27d80ba810f00842b781cd146e317446e82508083008434588291666419c40883070d320834004807f28ee07344b18b0d11ba2b02010c021066e03840434021804202b423c856f00fe36cc02080cb22e902b6004869916661a2c41487730ade01fc720820d10220bf4128810b006502a641387d3213a20a43ee91bf0a1202a415e912280431a2c414874b00fe08341a4856f0d12008476f9026815311cc241911903ea1342042c0091fe22c12040c08105d22d7a040c69f04e24e5c39787310eea1e4417e80a906e50196a7a800880bb0ebc08b874d042e0174056808080bb0134032805d130502063188f9a80bb085c02683ff1f223e5c031805d00ca02042b783d507a20214756812b1c5e030c06b818323021c2443f8db1184222241e140d7832e06540c88f991f1a3c3c03c80d6818701347cb812b1c5e018c0768f0f00f2030c0cb81951f323e3406bc30b0d6e2d2a061c183230221fc6d88c2102f6024a042c3ff042e3e441d78193095612bc25481831f321ec48c0853d035e03a417a80eb01e6035c2bd8e2f1e1e1064042849d194205dc11c8dd2815b0ac415d82488103013403283af022e20a43458217131a020479686911e65020604083af022e20a4345898d222a085c31e81251f120b644b2408181c6150c26484c3092e0204a80809281031a3434880bd0c7a16ec0868b4a805740ec81a84cf1e35007e05684bf009a036c0a18111015a12ec0a284bf257e51e400f80310a3e147496a92cb005614fc03d86910b7216b4a85822501f500ae0a1814501b602b425f804d0222020401592be810305840a2851f0a3a030c06e8143015a14fc06d84bf009a12ec08892bf005e51e408e8185015a12ec0a284bf0286036c0268111257e51e4965807b0d2216e4a0282230101051605684bf0976067405690cf01b612fc0268691028a21f2040c26b0101050e05684bf0976067206dc0db0159037e2be8068815b037c4628679015a20d409b8017003600bc2be83ca815b056c1af910720ee42cc05685a7028650c47708330815b0d7c8838633015a057c73a415b815a0d7c88388c502be058c31981e11cea441cae685a702b5058e1af8362815b0d7c88390b301be15a433c894b015a34e41d08143063502b62df835f220e037c2e28163015a0784883907701be16ec30b86130785058e46291111115056e463823d2919037e2e2804d02be42cc33c88c5174a16ec90b8e4f02aa3d8431e8469220e030c17f80de823b15a408e873f02b5057e03d92ae82030404981415589fe104c02640db8a7a036a0a8c0912365052e0e68008801f003c2e84143801e0b3a0a0c00f21f504d600786b4825f003c4c04129801e4402093c00f0db9043600783a88207003ca5340fd801e14e207cc00f0ac901560078054802f003c00b40f5801e14d2078c00f0799039e007876a81c3003c88640d3801e1442068c00f199903360078aa28173003c9c640b7801e44a205ac00f2649024e00792b08123003c939406f801e4312034c00f0cc5016600786a8809318c42ee8ee2808311e403f89c3028500de43e804c801300240fb8036807b0fb40128dca806f00dc530806f009a01944b54037809226140208531006e00f434a80590be6024c29886950c82566454240418092024400485bb130a00f401b85f30436002405a8041016e055403440b7980639ac5424041801e01043f987fd213a201c3bd82fd021e300c19b93a5221a301205ac009006e086c2b78261007a1a5425d85bb0b8a088c0268121016a1ff43bd82fd020a06a4736863d091a004205ac0090b76086c2f9820e812300dc4c2803d0d2a17cc10d80911766024e2388040812312140878266811f0194026406f8b8a002201ec009007a2f5a024c08f179d00260208bd500122f5c037817d00921e5c049866f0122243c57e868b174a20a4417882710561dcc40287d30416093462095cf1042155462f88c503fa14744d48c1f09ee030c1ec8e3322320f7423a80c50b32557c12d860703f60bdc10c8128812701040048bd717aa05f4129804100122f5c5ea817d00922d0461f4091808200245eb8bd504a605f2004cbd5006e087c5ea8091006e09842e4800900820bec0018b4d1352259c54c4037806e2b52048c091001e14d4020409180824e64620800f1382010201bc00f079a0102004c09b17aa00dc34588290fea0024106958717a500de01b808fa732010201bcbd5006e0e2a045c1210a9e20ec0b383e680db0ed40264041930a2844036868b10521dcc085804105f901b60368207009901f60a0806100fa02dc1d9869f02e205ac042819916b21bba03ec6f30e4a207c0b48199029501ee007850a80eb474c6b14073801e03e2036c06514e901ae03280698b8a013201ec5bf0d5601ec03789a900ca2a6201dc00f120500162f78004806f40945e740339e462852009c05f04160d7caa894b30cfe1f7c311807f0026149c007850b0fad004e1af912b174a082ca1080cc801f195c0078013006618c436040338122003a009c013007a003c23289af088e11840a9400f8066004c00786a30cb618fc01b84e700761af40db9212807700ec01b800f0cca1a941c68069190a) (ReplayFast.packedGroup 6 0x10425d853f02ae04840464041810a036c7a8803b01ba090482784c303d652ec24c804102e6045c04440dd810a000c06d8f51034e3bac09b802d004e006c01780ff209e037425d888303d50376001867b00d2036c7a8803b098614fc0048121218605342be895281b700ec09f8aed209e398409580f7006e474c8618eeb241e048405f803328f2434206ac0030d2203cc07c8f4c811700ec047406b810a35d40d580ac808f1a54045401f94e2011c5d980030b8a01ac04780030b7e007c4c8899901f60492023c003010a01ac5d78b2f0a62072c01d811f03d6130c71380230b7e24bc08886750e3e14042f785ed0572011c4ca406b8d5e000c0358c6a81973e3c1d780d50196361c7ca40d980da046a06bc02b011903567c880f91f1d03361e1903b011e1b2a054d335000502160fb800280bf110c0a3402b80be00aa03fc0cd168d01460288b51136d0146284805080fb472c01b4071833a000a02fc0f902c5014627e899c809318c400940458b76000a01dc5c5000500d62df80028027000c88a81eb12c1000e03d803b00e2004c0018023009202140a2803b00fe017c06c8051171a1fc43c991b50089004e074807b010a004c01a80fb00f900ee011803a81370284828403b828a00d401d809b020e004a04dc5b72012026c01d80a901aa004c06d803b01ae153c2ba87fd0ef602140a280dc82d702f488b416985ea08a2020c49902e604840204167824203840b1d0451e3a133c81f416181960384819412d825a396a0afd02d01f240ba0add1b3093d05660d28390829b40dc07c904081bb03748a94145a73203a20a1c547107e02b2090c121209104e681e80f9208d02ee2a780bb027105063278988825b03e472e4121a0a2133c78f411d8042128208bc1ab2111041e042804901f71a54090404d87a6013207cc3f7009903861fc804c81970fec026406180c20132031c0630099030e1ec804c815b1334297400989c60022046c4e5001102262738008810f01dc044407d8046012201ac087011a02b406184cd288611e4028868100d250fc2b189170026036c49581591dd6013407c8035019601c403e833f2375032e056807b049d01f608581c306de1e343c787f50e5a1dcc38d9153020e0bcc03e40bb8d3e0c0a056c0870006035c009854f00f61a7c0428051043615d43fe877b01c2454a04bce451f2238bc7568f2d1f3210f407584ab0401008e03d822f00450256026822303d627cc04b8f5a8047008c03d80951682171caa9835f15e218c4011820b00f602545d2867f1682001c72780fb0d22143c0518ee10219008e105807b012a2d0400385c501ae008c00980d5022e52cc7399505067e02ec05681310195045e03d80950b8a0354009820b00462e9433f8b410c02236c125811706be554c19887df1dc204a40868732822f0ccc0a040fb809a171c88a81eb044603ec0a64111823e07ac5198a1f1c4d03ee0df8e6c81e73d3c3488f6280df088c02687a12a1600544f9405380de0792003c01f0416014c00340e981ea004a070c10b01b5037608580508103072c040401380262f9a06dc0131319036600981d281af004c5f640d5802628a2065c0131025030e0098f428177004c79e40ad80262a9a054c013163102360098d90810f004c758408580262b7a03fc013179101c60098b3c80bf004c5ef40518026286a024c01317e901160098a7e8047004c5f8402188f20022009c021066e038400940218026008419a80e08043035401190090092000c320807f225a1a0c009808d0042011409682d90176000c1f98e8f25ae130499b863d02a901260018023008a084c34588290ee60bf4082868300be01fc896801300421704747804d0aba17dc341900903aa471c028804913e1008e001807f041a004c010808d0dc220a43b982fd0da608340108013011a1b84414877305fa041489686830b823a3c011805f962a4eb2011c5c1009a0234896855d0bee07540428525238e0f04024885a804300842db80130bea088c068807e8043004c2fc834f01e20164143807e802700848048071004602a401090250026546c29d81130a31004e010902500e2008c3458013015208acab285c1009a021c9e9951b0d3e20c43f6816f0012464c02f8a0e80e34e64010402380424e6405480210046083413d937b00e2170a054c0030041021e0108023041a01c202fc827213a20a43ee805f0151008603d802101a9017e28484d10b9646fa010c05f233a20ac03d80d10bda004c02280210716095459b84f115b1017e0108be90027014c02f80130f2e1a0c18f8232802709f40094045815a030c04a80c3010e14c406582fb008a2ad452c89d90c0a4f1a065c0ad011a032c0228087009a02b42e4939913b21a2c8048023105e20c44198a67041a16dc54b88050fda1e4c9f6910b156243248c9865107b2077c2ca40cb8b8202b2022c0ad204a0112061d025015901160569399139619b4056808709e6008c106868b105220c43b987dd0fda0824a7182f714e2194c02282a5001101160568023041a041489684792002011205dc5c10099021e04380ad804229e2043c00314ed008603d83b7004101062708008806735dc004402180422ccc01980410d3e07e2020c64109d613cc00489dd28ee07a2019c56f1666010404380ad0d1620c43f6801300662b841288c5915a5))) (q (ReplayFast.packedGroup 6 0x14f431b863108c6016407880cb027205e400a809901ae033445186ad0012057c62181348003006c06d812b006a05d401783c301b6006c000894b025600dc2a1813f01a9000600d80db02560114090801d1dd60094000943101fa00dc29e86370c62118c06b8103025e228c2f286610011000600080250036036c0958045006a05d45a581490996088c1f6812301e218c401f866a804b006c06d812b02ea01c2000c01d0036036c0958045006a05d431e86390002054c0bb8141026d000600d863d01b604ac022803502ea048407882e50cd6000411f80fd00f9000600d863d007218cc06d812b008a00040b0885900550006000801b01b604ac022803502ea00949da80a4803b0114082801d005e0324015801b02ea011406d812b01e219ac497943100e200dc31881390706180c4ca401d805e006c06d812b02ea00b42a1801c805f006c06d812b008a048407e402d806a088c00d80db025601140ba950b002a0f0c065402b824204d4034401b808a006a00ec071006d006e01d801b1dd2019c00d801d01b6130c24b81210ade014c01687a1028a00aca85402d80ba252a015c9a5026d007606d801b1b0e130c033856f003a3bac46680330056110c0168137241e226a016c0db0036361c00e88cd1dd6130c019802b015641ba00ec01d0242039a00ec01d003618dc06d8d870986198423d847d004204d4050823f046a00bc166401d803618c431b80db1b0e130c090801d005a00c461680b7286208f424b80211cf6024c050802f02e60c8c02f802a805f3bac09b802b017e051a00dc0db09860484017801b005a00c41f68c2d006e125c086402f81b6130c033856f024202f4060817f02d60fbc01b87a1092e014c0178eeb024e06142fa861b1ac20212017c0db0ade00dc3d082a900de542c17280971295006e090823f063208fc00d813501b6130c033856f02423bac04f802f02520fb42fa939f013a021204fceeb026e474c05f803307de00dc43b81668037048400d8c2c80cf00d401d80e901b6130c2428067133e26f44d880c30a02252c08b9045218600946c9904b2076027c01c411781b6130c09080a102d64b2c010810d00a65384000406780ce023c540406780ce023c08b406781b6130c090811b014205ac010810d062a019c77580e6823703a408d814d011e2a420a6c5010299046e08d8f55039e05360478aa0823705341f7808f208a030c54840e981b62f1462880e918c226e45108c110236061e0478aa8830b00e40b08185001223ec0b3414192a600da091c037297e18fa04bc217012d00fe000803f0b26536a06dc12101b5039683080e120bd015e0728031030e007401a819108e20f1c02b40e581ca02bc018804507d6061c01a8191239605543188195066a0cdc09080db02460bfc0cb4029805a00a400e856b04ba1792091c035239602bc018804507d6061c0aa86310322065419b833501ca048c02181968247061c01a91cb032a0cdc09080db005a0074091833504460c940cc94cd060a05020ccc195066e02bc018804507d600d48e58155066a061c31881910242039405b81978446004a0cac0af006201141f580352396024c0aa40e5815e00c402283eb01ca055401a8e14828334e400a81411f4d064e01a82230046014400a8fba832311a42a5400381c2000a0c3c031015e434401a8186831342340709082830f038c70a815480ff439c2be807e81e7011401e4095807203747da400381e6000a042c0850129025e04b800280eb021403a41838442000a0c0c08525c505fe042906a80230044001405b810a016a0bec33b000505ee042878882ef021446f41759086000a0b9c23700050466042811882e30214519416f810a28920b6c86d0005059604286cc82c702144a44109810a04220aec085129d056e0428d0282af021475d4153810a1d1a0a6c085297505160429188825712fc00141258d1e000a090c67b0005046e25e8002822f02145324115810a2cba088c085138d041e04289f681ff02140f340fb810a07aa07bc08512d903b6042893081d702144b840e9810a2d7206ec6910005036e349800281a7021452340cf803e2732062c0851661026e0429322811b00840ad811c8073000c2e2803880cf0024044844d02a501060118a808073413c00185bf00ce40dc01c80410281019e001819d0073011406d80370006021425d8485011a3984020868d0072019ca5d81eb20d6057404d8f1f01da0454383870d0e421ba406293f11dad031604281eb101641aca5d8041034e4f3c3bf8017201e0cf410188e31f29026e0ae848500823bac0ba88bd1dae375406280eb258d019e0018085008a036c82084bb00823d44033815d11fe030c1aa406780063d440468e61007212ec242804100ce3c7c07681150e0e1c8444980230135019e00180410976011406d90411ea2034c046848501ba033c73080391dd605ec76b8059006a03ac0c988d311f6045480790490e161c344e487390dd2074416b806681bb3d4473080411baa059406981851dd63b5c075875281a7021447f80c3127d026e02080510135023600180410f0240dc04685bf02810236001804112960234346849901b616e42d680d31739036e00190c3097601049658e4f1cca4142046c781006d010601d80dd0482413c02090c30f020532020c00301b63d4406e8241209e) (q (ReplayFast.packedGroup 6 0x47c004801f00da000400f8113000900260018045142d001e0018007008a26e2003c003011e01145544005805a39ba001c07b0002000c0028007006a00345294007800600d4003803b011e2572003c001001a001600180050082008c01a808b137900160018005006a29e2002c035000a002408780068013000c4c440078012000c002800b067e001c00181b28017002c33980830d620b64425884d12ba1dcc401810f05f20bf4328934a8013001400586730006002419f8035021203dc0878b60801300d40018109000a03dc087800785fa1de43e79065029500160018001006a2ed2001c0010ade001c0048011000a3b7caac87f3213a201c001833701a24e942fa8bb8800b00040038005003e2832002c001000e0454004800b000a17bc5dc92df010e36fc19f82d301050016000800700120044aac87f3001e4274403800517710046000800714e10026003800100462ef2003c0090046043c4c7801100161a54003821701a217b40ed86a1067e13b40a540118012044c08789348013001c004803b01b1002610b81dc800f252c08780090d3e00ec03695770ff61f3c0038653092100264a58023150200ec087800b0ce6153c03694d70f9a1f1c3fc8805213a15dc2ca8597043a013424a81690d61001e036849100721252001c001001a006a000c03b005a008c0018001000e038c00a811d004a07842384007805a000c00080570156004400380170012127c238866108fa004a00bc0030002004401680570032048424d804f012221c40144011805a000c00080af0156008c090811d0942050c0568661002e34e4028801c800700b40794001800602740008011004218dc0044021824216140a84011866e02740168121094e0634048858510c90006001809d0bda0cdc011802d024206e402280010066052419f835b0136015401084a70122161470a83c700f617d40258e7504be2a040088dcd1b4a034a010c09d005a18dc00a40038242009c0f88003008a060407f8165034e479a001c027005a000c015803101de3bac86f91f306625324027805b00920022001c027020a00b401b8021005e002400183af093600d40b1817101521534173402f806e008401381f10052198423e849b0027397c8f5863d005a01143188637002600bc11a80a2805304840168073093d0086011802d02de050c0de80210052022201bc02703e2048405e835d0636011411f4027805a0474013803d034a3bac0de80371a7201ec0c9403d804e0d74090803d008a069c021831a807b00b4253802706ba53249408295003202fc063805b094211f401e803100ea217401a88811e6639d40b1403d86ba048418d80450085009e01684a108fa0474011813701fe34e40a18051014200760c486370172064a00cc02d00f2009c03b80a70162439409b801901fe34e442e8866800f001c01680ab015e363c0568021003a127a01bc02d094211f408e81bd02b2151a014c021005a127c090839f01be023200ac045007a0074004400b807601ec01f802d0b1e180400580350bea0054111803700523eba01bc02d0b1e18042c980c301c203e47b980951f4e50c47fa8bff1f1236e44ac400b811e180401f807b0b1e002c014c5f5024204cc05a863f02ae0faa005c06100f600d41118121005a180c304860b0ce6002c029802f005600a42c980f91d7a3f8409d80471c8d00a61118faf1fce00dc08495a3027a450c1b781c9106d002e01f85f50c0201ec01a8223005a1824305858f0d560cfc356800b1f5e420c0848343029e1d14ad18fe72862179c6fb833080170cfc016858f0c02164c06180e100523fb40c5863d02b63f240058f40805300a4a188033046a179c19883370cc221840068a4c80a700b42c780e520be3e7c31e8593202a3f6c91994311ff9011e00e807e807f00ec01f807b00a6180c0908695006a011c5558a550176042c75789d4808f023c01fc60300f61824305869501d6252c4af8035137600fc73585f3008e20ec05d834300c61fdc4a0823b037204140e3806480a7180c19f8a7d007600d403d808f007f03ac4dd813112bd00e634f8489090e06ec17c40018306000201bc17d000100ce7d6800080630c14000402f85fe0002016c0dd000100ae1808000803b00d400e402581f601ac0b6401d8002049424d91b3074601a200dc01f13bd000e0018f66801b00ac0038025003a006c130811f006a00ec111802d019e2a0434a800d09ea070c017803104de09b49b740318002037471b400d93a622040368f8b001900be27a81c306e602cc3c6402d8076023c012402b804a007400d811f0c8203ec01a802d005e09840df802a805f098411182131c3100b613082230c8205746478e19110202042ea402b81f609841118c931c3205c42f9915e804b00ec015894b003600d4012402b803e24da012c21305fa1ddc3fc8025127a01b4a32402589ea03644c4401d8036045400e894b01da13d401d80d9006a03da00ec01b022a098400e811109ea00ec01a810902f6428200ec01b042600ec17e87790f9e0454062846f28d200340368035020d006e08c80450cd600d400d8101143e39ac3fe87930de9006e0808023006a24bc50f8695026220ec0e2854f06861d5442f83e68013000406e81548003008c06d801b025605d401a8045005e0004012812d006e047cadf9479031e) (ReplayFast.packedGroup 0 0x3b006a011400180f50001000e00181871371000600080070786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38508 : (runProg 6 (evenMask 217) (s38508,get4 s38508 0) p38508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h102 h107 h110 h116 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38508 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,Z7668,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4991 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z5762,Z1846,Z1846⟩,⟨Z2825,Z7054,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4030 u76 76),Z7826,Z268⟩,⟨Z1104,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R Z6086 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7166,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4586,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),Z5288,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2407,Z6462,Z2407,Z2407⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩,⟨⟨Z692,(R (R (R Z4849 u38 38) u76 76) u102 102),Z692,Z692⟩,⟨Z1643,Z5670,Z1643,Z1643⟩,⟨Z2592,Z6909,Z2592,Z2592⟩,⟨Z3609,Z7514,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R Z7714 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5016,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z5791 u107 107),Z1914,Z1914⟩,⟨(R u120 Z2858 120),Z7074,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4138 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,(R Z5172 u84 84),Z1125,Z1125⟩,⟨(R Z2185 u110 110),Z6150,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7197,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4702,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1475 93),(R Z5589 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2441,(R (R Z6554 u28 28) u44 44),Z2441,Z2441⟩,⟨Z3441,(R (R Z7358 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4872 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5692,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),(R Z6936 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3644,Z7536,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7749 u28 28),(R u1 Z41 1)⟩,⟨Z971,Z5052,Z971,Z971⟩,⟨(R u7 Z1997 7),Z5824,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),Z7099,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4211 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5246,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2289 u107 107),(R Z6254 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7227,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4747 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1562,Z5613,Z1562,Z1562⟩,⟨Z2489,(R Z6639 u44 44),Z2489,Z2489⟩,⟨Z3498,(R Z7419 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z768,(R Z4900 u76 76),Z768,Z768⟩,⟨Z1758,(R (R (R Z5718 u38 38) u102 102) u107 107),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6967 u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3692,(R Z7568 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3967,(R Z7787 u44 44),(R u4 Z159 4)⟩,⟨Z1076,(R Z5119 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2062 120),Z5856,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R (R Z5267 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6378,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4782 u76 76),Z654,Z654⟩,⟨(R u93 Z1594 93),Z5641,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7469,Z3531,Z3531⟩⟩,⟨⟨Z799,(R Z4928 u107 107),Z799,Z799⟩,⟨(R Z1788 u3 3),(R (R Z5737 u38 38) u102 102),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2764,(R Z7018 u44 44),Z2764,Z2764⟩,⟨Z3739,(R Z7608 u44 44),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7688 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1852 116),Z5767,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2842,(R Z7058 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z287,Z4054,Z7834,Z287⟩,⟨Z1108,(R Z5151 u84 84),Z1108,Z1108⟩,⟨Z2143,Z6103,Z2143,Z2143⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7178 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4616 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1377 91),Z5293,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2413,(R Z6494 u28 28),Z2413,Z2413⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4853 u38 38) u76 76) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1654 u128 128),(R Z5674 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2602 116),Z6918,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,(R Z7518 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7727 u44 44),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5021 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u102 102),(R Z5796 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2866,Z7079,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4148 u38 38) u84 84) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5178 u84 84),Z1129,Z1129⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7203,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z497,Z4719,Z497,Z497⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5594,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R Z2450 u107 107),(R Z6587 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3447,Z7398,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R Z4877 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5701,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z6941,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3651,Z7543,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5062 u38 38) u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z5830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),(R Z7108 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4423,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5251,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6310 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4755 u76 76) u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1578 u27 27),(R Z5623 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6658 u44 44),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3505,Z7437,Z3505,Z3505⟩⟩,⟨⟨Z773,(R Z4909 u84 84),Z773,Z773⟩,⟨Z1762,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1762,Z1762⟩,⟨Z2719,Z6984,Z2719,Z2719⟩,⟨Z3708,(R Z7584 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z3978 u76 76) u84 84),Z7800,(R u4 (R Z163 u3 3) 4)⟩,⟨Z1082,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1082,Z1082⟩,⟨(R u120 Z2076 120),Z5868,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7140,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4515 u38 38) u102 102),Z387,Z387⟩,⟨Z1222,Z5272,Z1222,Z1222⟩,⟨(R Z2347 u125 125),Z6406,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,Z7269,Z3355,Z3355⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4829 u76 76) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,Z5652,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6893,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,(R Z7483 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R Z806 u76 76),Z4932,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),(R (R Z5742 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u125 125),(R Z7033 u44 44),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3759,(R Z7623 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R (R Z7693 u28 28) u44 44),(R u1 Z16 1)⟩,⟨(R u26 Z873 26),(R (R Z5004 u38 38) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1861 116),Z5774,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2850 u56 56),Z7062,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4086 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,(R (R Z5159 u84 84) u107 107),Z1113,Z1113⟩,⟨(R (R Z2160 u44 44) u58 58),Z6114,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u116 Z3117 116),Z7185,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u26 Z457 26),Z4630,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u91 Z1387 91),Z5302,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2423,Z6514,Z2423,Z2423⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4862 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u128 128),Z5680,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2625,Z6923,Z2625,Z2625⟩,⟨Z3618,(R Z7524 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R (R Z7737 u28 28) u44 44),(R u65 Z33 65)⟩,⟨Z924,Z5034,Z924,Z924⟩,⟨(R u7 Z1984 7),(R Z5805 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7087,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5186 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),(R Z6194 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),Z7210,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4738 u76 76),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2454,Z6610,Z2454,Z2454⟩,⟨Z3456,Z7404,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z4883 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R (R Z5709 u38 38) u102 102),Z1714,Z1714⟩,⟨Z2656,(R Z6949 u28 28),Z2656,Z2656⟩,⟨Z3663,Z7549,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),(R Z5066 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),Z5838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7121,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4450,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2316,(R Z6335 u44 44),Z2316,Z2316⟩,⟨Z3322,Z7245,Z3322,Z3322⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4762 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1582 93),Z5628,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2512 57),(R Z6690 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7448 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z779,(R Z4914 u84 84),Z779,Z779⟩,⟨Z1767,(R (R Z5727 u38 38) u102 102),Z1767,Z1767⟩,⟨Z2741,(R Z6994 u28 28),Z2741,Z2741⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),Z7811,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1092,Z1092⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z7149,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4531 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u84 84),(R Z5278 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2360 62),Z6422,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7275,Z3373,Z3373⟩⟩,⟨⟨(R Z678 u30 30),(R Z4834 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5656 u38 38) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2579,(R Z6897 u44 44),Z2579,Z2579⟩,⟨Z3563,Z7495,Z3563,Z3563⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4980 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u107 107),(R (R Z5748 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2781 62),Z7042,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3764,(R Z7633 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7707,(R u65 Z20 65)⟩,⟨(R u26 Z881 26),(R (R Z5008 u38 38) u102 102),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1894 u38 38),Z5781,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2854 120),Z7068,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R Z5166 u84 84),Z1119,Z1119⟩,⟨Z2166,(R Z6130 u28 28),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z484,Z4659,Z484,Z484⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5308,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2430,(R Z6538 u28 28),Z2430,Z2430⟩,⟨Z3430,(R Z7349 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R Z4867 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5686,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z6927,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3633,(R Z7528 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R (R Z7744 u28 28) u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z942 u3 3) u27 27),Z5042,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u7 Z1992 7),Z5817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7092,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,Z6214,Z2279,Z2279⟩,⟨Z3255,Z7220,Z3255,Z3255⟩⟩,⟨⟨Z547,(R (R Z4742 u76 76) u107 107),Z547,Z547⟩,⟨(R u126 Z1541 126),(R (R Z5603 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6619,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3471,Z7412,Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4889 u76 76),Z758,Z758⟩,⟨(R Z1735 u38 38),(R (R Z5713 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2694 116),(R Z6955 u44 44),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3670,Z7560,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),Z7771,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5072 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2052 u38 38),Z5846,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2951 121),(R Z7128 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5262 u38 38) u102 102),Z1193,Z1193⟩,⟨Z2332,(R Z6362 u28 28),Z2332,Z2332⟩,⟨Z3328,(R (R Z7253 u28 28) u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4775 u76 76) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1588,Z5636,Z1588,Z1588⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3525,Z7461,Z3525,Z3525⟩⟩,⟨⟨Z784,(R Z4920 u84 84),Z784,Z784⟩,⟨Z1773,(R (R Z5732 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2755,(R Z6998 u28 28),Z2755,Z2755⟩,⟨Z3722,(R Z7596 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4014 u76 76) u107 107),Z7820,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z7157,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4547 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5284 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z6435 u44 44),Z2402,Z2402⟩,⟨Z3380,(R Z7287 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z684,(R Z4841 u76 76),Z684,Z684⟩,⟨Z1635,(R (R Z5661 u38 38) u102 102),Z1635,Z1635⟩,⟨(R Z2585 u58 58),Z6903,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3569,Z7504,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),(R Z5754 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u126 Z2807 126),Z7048,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3780,(R Z7645 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,Z7672,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),Z5763,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2836,Z7055,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u38 38),(R Z4042 u76 76),(R Z7827 u44 44),(R Z269 u38 38)⟩,⟨Z1105,(R (R Z5148 u84 84) u107 107),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z6090,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,(R Z7167 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z436 u89 89),(R Z4590 u107 107),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1374 91),Z5290,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2408,Z6474,Z2408,Z2408⟩,⟨Z3388,(R Z7297 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z695,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z695,Z695⟩,⟨Z1644,Z5671,Z1644,Z1644⟩,⟨Z2596,Z6910,Z2596,Z2596⟩,⟨Z3610,Z7515,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,Z7717,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5017,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R Z5792 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2859 120),Z7075,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,(R Z5173 u84 84),Z1126,Z1126⟩,⟨Z2186,Z6151,Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z7198 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4704,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1476 93),Z5591,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2443,(R Z6558 u28 28),Z2443,Z2443⟩,⟨Z3443,Z7378,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4874 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5694,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),Z6937,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3645,Z7539,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R Z7750 u28 28) u44 44),(R u1 Z42 1)⟩,⟨(R u4 Z973 4),Z5053,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2007 71),Z5826,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7100,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4219 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6278 u44 44),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7228 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4749 u76 76),Z599,Z599⟩,⟨Z1563,(R Z5617 u107 107),Z1563,Z1563⟩,⟨Z2498,Z6642,Z2498,Z2498⟩,⟨Z3500,Z7420,Z3500,Z3500⟩⟩,⟨⟨Z770,(R Z4903 u76 76),Z770,Z770⟩,⟨(R Z1759 u102 102),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2706 116),(R Z6972 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3694,(R Z7574 u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3971,Z7797,(R u4 Z160 4)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R u120 Z2064 120),Z5858,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z7133 u28 28) u44 44),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R Z5268 u107 107),Z1210,Z1210⟩,⟨(R (R Z2344 u110 110) u125 125),Z6382,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4783 u76 76),Z657,Z657⟩,⟨(R u93 Z1595 93),Z5643,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z7470 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z800,Z4929,Z800,Z800⟩,⟨(R Z1790 u3 3),(R (R Z5738 u38 38) u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2766 u125 125),(R Z7023 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3754,Z7609,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R Z7689 u28 28),(R u1 Z13 1)⟩,⟨(R Z859 u89 89),Z5001,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1855,Z5768,Z1855,Z1855⟩,⟨Z2843,Z7059,Z2843,Z2843⟩⟩,⟨⟨Z290,Z4074,(R Z7837 u44 44),Z290⟩,⟨Z1109,(R Z5155 u84 84),Z1109,Z1109⟩,⟨Z2154,Z6107,Z2154,Z2154⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7181,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4618 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1384 91),Z5296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,Z6502,Z2415,Z2415⟩,⟨Z3415,Z7302,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4855 u38 38) u76 76) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1655 u128 128),(R Z5675 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2605,Z6919,Z2605,Z2605⟩,⟨Z3614,Z7519,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7729 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5027 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,(R Z5798 u107 107),Z1923,Z1923⟩,⟨Z2877,Z7082,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5179 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨Z500,Z4730,Z500,Z500⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5596,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2451,Z6598,Z2451,Z2451⟩,⟨Z3449,Z7400,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R Z4879 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5703,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),(R Z6942 u44 44),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3656,Z7545,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7756 u28 28),(R u65 Z68 65)⟩,⟨Z1023,(R Z5063 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),(R Z7114 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4427 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2294 u76 76),Z6318,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5625,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6674 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3506,(R Z7440 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R (R Z4910 u38 38) u84 84) u102 102),Z774,Z774⟩,⟨(R Z1763 u102 102),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2722,Z6985,Z2722,Z2722⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z3979 u76 76) u84 84),Z7802,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1086,(R Z5134 u84 84),Z1086,Z1086⟩,⟨(R Z2078 u102 102),Z5871,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),Z5275,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2351 62),(R Z6410 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z7271,Z3357,Z3357⟩⟩,⟨⟨(R Z675 u30 30),(R Z4830 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1614,(R (R Z5653 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6894,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,(R Z7485 u44 44),Z3548,Z3548⟩⟩,⟨⟨(R Z807 u76 76),Z4935,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1814,(R (R Z5743 u38 38) u102 102),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7037,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3760,Z7624,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R Z7696 u28 28),(R u1 Z17 1)⟩,⟨(R u26 Z875 26),(R (R Z5005 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1866 u68 68),Z5775,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2851,Z7063,Z2851,Z2851⟩⟩,⟨⟨(R Z297 u102 102),Z4090,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R (R Z5161 u84 84) u107 107),Z1114,Z1114⟩,⟨(R Z2161 u58 58),Z6115,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3120 u128 128),Z7188,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u26 Z459 26),Z4634,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5303,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2425,(R Z6518 u44 44),Z2425,Z2425⟩,⟨Z3425,(R Z7316 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4863 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5681,Z1659,Z1659⟩,⟨Z2632,Z6924,Z2632,Z2632⟩,⟨Z3619,(R Z7525 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7741 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z938 u3 3) u27 27),Z5036,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u7 Z1986 7),(R Z5806 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7088,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5188 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6198,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),(R Z7211 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4739 u76 76),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5600 u38 38) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2463,Z6611,Z2463,Z2463⟩,⟨Z3458,(R Z7407 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z4884 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,(R (R Z5710 u38 38) u102 102),Z1715,Z1715⟩,⟨Z2658,Z6951,Z2658,Z2658⟩,⟨Z3665,(R Z7553 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3886,(R (R Z7763 u28 28) u44 44),(R Z87 u68 68)⟩,⟨(R u93 Z1051 93),(R Z5067 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),Z5841,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7123,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4462,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1182,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1182,Z1182⟩,⟨Z2318,Z6350,Z2318,Z2318⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z632,(R (R Z4767 u76 76) u84 84),Z632,Z632⟩,⟨(R u93 Z1583 93),Z5630,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2515 57),(R Z6698 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,(R (R Z7449 u28 28) u44 44),Z3519,Z3519⟩⟩,⟨⟨Z780,(R Z4915 u84 84),Z780,Z780⟩,⟨Z1768,(R (R Z5728 u38 38) u102 102),Z1768,Z1768⟩,⟨Z2743,(R Z6995 u28 28),Z2743,Z2743⟩,⟨Z3716,(R Z7592 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4003 u76 76),(R Z7812 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7153,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4535 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5279 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2364 62),Z6426,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7279 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z679,(R Z4836 u76 76),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5657 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6898,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3564,(R Z7497 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z811,Z4981,Z811,Z811⟩,⟨Z1818,(R (R Z5749 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R Z7043 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,Z7636,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7708 u44 44),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),(R (R Z5010 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1895 u38 38),Z5785,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2855 120),Z7069,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4122 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5167 u84 84),Z1121,Z1121⟩,⟨Z2171,Z6134,Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z7193,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4670,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5309,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2431,(R Z6542 u28 28),Z2431,Z2431⟩,⟨Z3434,(R Z7354 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4868 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z5687,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2638 u52 52),(R Z6928 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3635,(R Z7530 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R Z7745 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z943 u3 3) u27 27),Z5043,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1993 7),Z5819,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2920 120),Z7094,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z6218 u44 44),Z2280,Z2280⟩,⟨Z3256,Z7222,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z548 4),(R Z4743 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u126 Z1542 126),(R (R Z5604 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6626,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3472,(R Z7413 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z759,(R Z4890 u76 76),Z759,Z759⟩,⟨Z1741,(R (R Z5715 u38 38) u102 102),Z1741,Z1741⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6958,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3689,(R Z7561 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3931 u38 38) u102 102),(R Z7772 u44 44),(R u4 Z155 4)⟩,⟨(R u93 Z1064 93),(R Z5115 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5849,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2952 121),(R Z7129 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5263 u38 38) u102 102),Z1203,Z1203⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,⟨Z3331,(R Z7254 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z647,(R Z4776 u76 76),Z647,Z647⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5637,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z7463,Z3527,Z3527⟩⟩,⟨⟨Z788,Z4925,Z788,Z788⟩,⟨Z1779,(R (R Z5733 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2757,Z7002,Z2757,Z2757⟩,⟨Z3733,(R Z7601 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),Z7822,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),Z6074,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7159 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4550 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5285,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2403,Z6438,Z2403,Z2403⟩,⟨Z3382,(R Z7289 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z686,(R Z4845 u76 76),Z686,Z686⟩,⟨Z1637,(R (R Z5662 u38 38) u102 102),Z1637,Z1637⟩,⟨(R (R Z2586 u52 52) u58 58),Z6905,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3570,Z7506,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),Z4987,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1831 4),(R Z5755 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7049 u44 44),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3782,(R Z7647 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R Z7674 u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4994,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,Z5764,Z1849,Z1849⟩,⟨Z2837,Z7056,Z2837,Z2837⟩⟩,⟨⟨(R Z270 u38 38),(R Z4046 u76 76),(R Z7829 u44 44),(R Z270 u38 38)⟩,⟨Z1106,(R Z5149 u84 84),Z1106,Z1106⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7169 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4599 u107 107),Z440,Z440⟩,⟨(R u91 Z1375 91),Z5291,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2411,(R Z6478 u44 44),Z2411,Z2411⟩,⟨Z3390,Z7298,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4851 u38 38) u76 76) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R Z5672 u107 107),Z1646,Z1646⟩,⟨(R u116 Z2598 116),Z6912,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3611,Z7516,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7719 u44 44),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5019,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5794 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2860 120),Z7077,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1127,(R Z5176 u84 84),Z1127,Z1127⟩,⟨(R Z2187 u110 110),(R Z6154 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3206 126),Z7199,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4706,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1481 93),Z5592,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2448 u107 107),(R Z6566 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3445,(R Z7379 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4875 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5696,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z6938,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3647,Z7541,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7751 u28 28),(R u1 Z44 1)⟩,⟨(R u4 Z976 4),Z5056,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2010 71),Z5827,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7102,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R u71 Z1165 71),Z5248,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6279 u44 44),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7234 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4750 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5618 u107 107),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6650,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3501,Z7427,Z3501,Z3501⟩⟩,⟨⟨Z771,(R Z4904 u84 84),Z771,Z771⟩,⟨(R Z1760 u102 102),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6978 u44 44),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z3974 u76 76),Z7798,(R u4 Z161 4)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R u120 Z2073 120),Z5859,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4508,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1212 120),Z5269,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6386 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨Z663,(R (R (R Z4827 u38 38) u76 76) u102 102),Z663,Z663⟩,⟨(R u91 Z1597 91),Z5648,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2547 121),(R Z6891 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z7471,Z3545,Z3545⟩⟩,⟨⟨Z804,Z4930,Z804,Z804⟩,⟨(R Z1791 u3 3),(R (R Z5739 u38 38) u102 102),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2767 u125 125),(R Z7027 u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5002 u38 38) u102 102),Z864,Z864⟩,⟨(R u116 Z1856 116),Z5770,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2848 u56 56),Z7060,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R (R Z4079 u38 38) u102 102),(R Z7843 u44 44),Z294⟩,⟨Z1110,(R Z5156 u84 84),Z1110,Z1110⟩,⟨(R (R Z2157 u44 44) u58 58),Z6110,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u116 Z3105 116),Z7183,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z453,(R Z4619 u107 107),Z453,Z453⟩,⟨(R u91 Z1385 91),Z5297,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2417,Z6506,Z2417,Z2417⟩,⟨Z3417,(R Z7303 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4857 u38 38) u76 76) u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1656 u128 128),(R Z5676 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2611,Z6920,Z2611,Z2611⟩,⟨Z3615,(R Z7522 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7733 u28 28),(R u65 Z31 65)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1977,(R Z5800 u107 107),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7084,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4162 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,Z6182,Z2208,Z2208⟩,⟨Z3231,(R Z7205 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4733 u76 76) u84 84),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5597,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2452 u107 107),Z6602,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3452,(R Z7401 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R Z4881 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5707,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z6946,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3658,Z7547,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R Z7758 u28 28),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R (R Z5064 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),Z5834,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),(R Z7118 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z5254,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4758 u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5626,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2507,Z6678,Z2507,Z2507⟩,⟨Z3509,(R Z7445 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z776,(R Z4911 u84 84),Z776,Z776⟩,⟨(R Z1764 u102 102),(R (R Z5725 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2735,(R Z6988 u44 44),Z2735,Z2735⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z3982 u76 76),(R Z7808 u44 44),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1088,(R Z5136 u84 84),Z1088,Z1088⟩,⟨Z2083,(R Z5939 u44 44),Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7147,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4523 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),Z5276,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2354 62),(R Z6411 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z7273,Z3359,Z3359⟩⟩,⟨⟨(R Z676 u30 30),(R Z4832 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5654 u38 38) u102 102) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6895,Z2556,Z2556⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z808,Z4936,Z808,Z808⟩,⟨(R Z1815 u107 107),(R (R Z5745 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z7039,Z2772,Z2772⟩,⟨Z3762,(R Z7627 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3821,(R Z7701 u44 44),(R (R u1 Z18 1) u3 3)⟩,⟨Z877,(R (R Z5006 u38 38) u102 102),Z877,Z877⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u120 Z2852 120),(R Z7064 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4094,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1116,(R (R Z5163 u84 84) u107 107),Z1116,Z1116⟩,⟨(R (R Z2162 u44 44) u58 58),Z6118,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7189,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z462,Z4642,Z462,Z462⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5305,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2427,Z6522,Z2427,Z2427⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4864 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5683,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z6925,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7742 u28 28),Z35⟩,⟨(R Z940 u3 3),Z5037,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1987 7),(R Z5813 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2914 120),Z7090,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5189 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z6202,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),(R Z7217 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5601 u38 38) u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6614 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3469,Z7408,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R Z4887 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R (R Z5711 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2665,Z6952,Z2665,Z2665⟩,⟨Z3666,(R Z7557 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3895 u76 76),(R (R Z7765 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z5069 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z5842,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7124 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4466,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1183,(R (R Z5260 u38 38) u102 102),Z1183,Z1183⟩,⟨Z2319,Z6354,Z2319,Z2319⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u91 Z1585 91),Z5632,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2518 57),(R Z6699 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7450 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z782,(R Z4917 u84 84),Z782,Z782⟩,⟨Z1770,(R (R Z5730 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2744,(R Z6996 u28 28),Z2744,Z2744⟩,⟨Z3718,(R (R Z7593 u28 28) u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z7814 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5140 u38 38) u84 84) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3030 57),(R Z7154 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4539 u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5281 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2367 62),Z6430,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,(R Z7283 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z680,(R (R (R Z4838 u38 38) u76 76) u102 102),Z680,Z680⟩,⟨Z1633,(R (R Z5658 u38 38) u102 102),Z1633,Z1633⟩,⟨(R (R Z2582 u52 52) u58 58),Z6900,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3566,Z7498,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4982 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R Z5752 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7045,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3776,(R Z7639 u44 44),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7709,(R u65 Z22 65)⟩,⟨(R u26 Z884 26),(R (R Z5011 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1897,Z5788,Z1897,Z1897⟩,⟨(R u120 Z2856 120),(R Z7072 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4123 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,(R Z5168 u84 84),Z1123,Z1123⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨(R u62 Z3182 62),Z7194,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4679,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1427 91),Z5312,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,(R Z6546 u28 28),Z2435,Z2435⟩,⟨Z3437,(R Z7355 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4869 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5689,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z6932,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3641,Z7534,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R Z7747 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),Z5045,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7096,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4206,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5243,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,Z6222,Z2282,Z2282⟩,⟨Z3257,(R Z7223 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z551 4),(R Z4745 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u126 Z1546 126),(R (R Z5606 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,Z6634,Z2485,Z2485⟩,⟨Z3475,Z7415,Z3475,Z3475⟩⟩,⟨⟨Z761,(R Z4893 u76 76),Z761,Z761⟩,⟨Z1746,(R (R Z5716 u38 38) u102 102),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3690,(R Z7563 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3939 u107 107),Z7777,(R u4 Z157 4)⟩,⟨(R u93 Z1067 93),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5852,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4482,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R Z5264 u38 38) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3333,Z7258,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4778 u76 76),Z652,Z652⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5638,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,(R Z7464 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z794,(R (R Z4926 u38 38) u102 102),Z794,Z794⟩,⟨Z1782,(R (R Z5734 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2758,Z7009,Z2758,Z2758⟩,⟨Z3735,Z7605,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4022 u76 76),(R Z7823 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z6078,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R Z7163 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4551 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5286,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2404,Z6446,Z2404,Z2404⟩,⟨Z3384,Z7291,Z3384,Z3384⟩⟩,⟨⟨Z689,(R Z4847 u76 76),Z689,Z689⟩,⟨Z1638,Z5667,Z1638,Z1638⟩,⟨(R u116 Z2589 116),Z6906,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3606,(R Z7508 u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5759 u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7050,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3783,(R Z7656 u44 44),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R Z7684 u44 44),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4998,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1850 116),Z5766,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2838,Z7057,Z2838,Z2838⟩⟩,⟨⟨Z284,(R Z4050 u84 84),Z7831,Z284⟩,⟨Z1107,(R Z5150 u84 84),Z1107,Z1107⟩,⟨Z2141,Z6102,Z2141,Z2141⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7173,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4614 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1376 91),Z5292,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2412,Z6490,Z2412,Z2412⟩,⟨Z3412,Z7299,Z3412,Z3412⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4852 u38 38) u76 76) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1649,(R Z5673 u107 107),Z1649,Z1649⟩,⟨(R u116 Z2599 116),(R Z6913 u44 44),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3612,Z7517,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7723 u44 44),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5020,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u102 102),(R Z5795 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2865,(R Z7078 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,(R Z5177 u84 84),Z1128,Z1128⟩,⟨(R Z2188 u110 110),(R Z6155 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3208 126),Z7202,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4715,Z493,Z493⟩,⟨(R u93 Z1487 93),Z5593,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2449 u107 107),(R Z6586 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,(R Z7392 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R Z4876 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z6939,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3649,(R Z7542 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨(R u4 Z982 4),(R Z5060 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2012 71),Z5828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z7103 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4422,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1167 71),Z5250,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6294,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3263 u125 125),(R Z7238 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z621,(R (R Z4751 u76 76) u84 84),Z621,Z621⟩,⟨(R Z1577 u29 29),(R Z5621 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6654,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3503,Z7436,Z3503,Z3503⟩⟩,⟨⟨Z772,(R Z4908 u84 84),Z772,Z772⟩,⟨(R Z1761 u102 102),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6982 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3707,Z7581,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z3976 u76 76),(R Z7799 u44 44),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1080,(R Z5126 u84 84),Z1080,Z1080⟩,⟨(R u120 Z2075 120),Z5862,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4510,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u120 Z1217 120),Z5271,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6390,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3353,(R Z7268 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z667,(R Z4828 u76 76),Z667,Z667⟩,⟨(R u91 Z1598 91),Z5649,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z7479 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R Z805 u76 76),Z4931,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1797,(R (R Z5741 u38 38) u102 102),Z1797,Z1797⟩,⟨(R Z2769 u125 125),(R Z7031 u44 44),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3757,(R Z7614 u44 44),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z869 26),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u116 Z1858 116),Z5772,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2849 u56 56),Z7061,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4082,(R Z7845 u44 44),(R Z295 u102 102)⟩,⟨Z1112,(R (R Z5157 u84 84) u107 107),Z1112,Z1112⟩,⟨(R (R Z2159 u44 44) u58 58),Z6111,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u116 Z3106 116),(R Z7184 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u26 Z456 26),Z4628,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u91 Z1386 91),Z5301,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2418,Z6510,Z2418,Z2418⟩,⟨Z3422,(R Z7310 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z705,(R (R (R Z4858 u38 38) u76 76) u102 102),Z705,Z705⟩,⟨(R Z1657 u128 128),(R Z5679 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,⟨Z3616,(R Z7523 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7734 u28 28),(R u65 Z32 65)⟩,⟨Z921,Z5032,Z921,Z921⟩,⟨(R u7 Z1981 7),(R Z5803 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2908 120),(R Z7085 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4167 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5182 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6190,Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z7207,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4734 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5598 u38 38) u102 102),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R Z2453 u107 107),Z6606,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3454,Z7402,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R Z4882 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1712,Z1712⟩,⟨Z2651,Z6947,Z2651,Z2651⟩,⟨Z3661,(R Z7548 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R (R Z7759 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1046,(R Z5065 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5837,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7120,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4446,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1174 71),Z5257,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z6334 u44 44),Z2310,Z2310⟩,⟨Z3321,(R Z7244 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z629,(R (R Z4761 u76 76) u84 84),Z629,Z629⟩,⟨(R u93 Z1581 93),Z5627,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2509 57),Z6686,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R Z7446 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z777,(R (R Z4912 u84 84) u107 107),Z777,Z777⟩,⟨Z1765,(R (R Z5726 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2740,(R Z6992 u28 28),Z2740,Z2740⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3983 u76 76),Z7809,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z5137 u84 84),Z1089,Z1089⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z7148 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4526 u38 38) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1228 120),(R Z5277 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2358 62),Z6418,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R Z7274 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R Z677 u30 30),(R Z4833 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5655 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,⟨Z3551,Z7494,Z3551,Z3551⟩⟩,⟨⟨(R Z809 u76 76),Z4979,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u107 107),(R (R Z5746 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),Z7041,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z7629 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,Z7705,(R u65 Z19 65)⟩,⟨(R u26 Z879 26),(R (R Z5007 u38 38) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1893 u38 38),Z5778,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2853 120),Z7065,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4107,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R (R Z5164 u84 84) u107 107),Z1118,Z1118⟩,⟨Z2164,Z6126,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7191,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z473,Z4646,Z473,Z473⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5306,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2429,(R Z6534 u28 28),Z2429,Z2429⟩,⟨Z3428,(R Z7328 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4866 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5685,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z6926,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3632,(R (R Z7527 u28 28) u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R Z7743 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z941 u3 3) u27 27),Z5040,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u7 Z1990 7),(R Z5816 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7091 u44 44),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4176 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u44 44),Z6206,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3254,Z7219,Z3254,Z3254⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4741 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5602 u38 38) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6615 u44 44),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3470,Z7410,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R Z4888 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u38 38),(R (R Z5712 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6953,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3668,Z7558,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3899,Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5071 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7125,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4471 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1187,(R (R Z5261 u38 38) u102 102),Z1187,Z1187⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z641 93),(R Z4774 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u91 Z1586 91),Z5633,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩,⟨⟨Z783,(R Z4919 u84 84),Z783,Z783⟩,⟨Z1771,(R (R Z5731 u38 38) u102 102),Z1771,Z1771⟩,⟨Z2745,(R (R Z6997 u28 28) u44 44),Z2745,Z2745⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u76 76),Z7818,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),(R Z6062 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z7155,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4546 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5283 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6434 u44 44),Z2401,Z2401⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z4840 u76 76) u107 107),Z683,Z683⟩,⟨Z1634,(R (R Z5659 u38 38) u102 102),Z1634,Z1634⟩,⟨(R (R Z2584 u52 52) u58 58),Z6902,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R Z7502 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),(R Z5753 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u126 Z2803 126),Z7046,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3778,(R Z7644 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7713,(R u65 Z23 65)⟩,⟨Z887,Z5015,Z887,Z887⟩,⟨Z1911,(R Z5790 u107 107),Z1911,Z1911⟩,⟨(R u120 Z2857 120),Z7073,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4124 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1124,(R Z5170 u84 84),Z1124,Z1124⟩,⟨(R Z2183 u110 110),Z6143,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 Z3191 62),Z7195,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4686,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5587 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2437,(R Z6550 u28 28),Z2437,Z2437⟩,⟨Z3439,(R Z7357 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4870 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5691,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z6933,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3642,(R Z7535 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7748 u28 28),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z5046,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z5823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7097 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4207,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,Z6230,Z2285,Z2285⟩,⟨(R (R Z3258 u125 125) u128 128),Z7224,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4746 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R (R Z5607 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2487,(R Z6638 u44 44),Z2487,Z2487⟩,⟨Z3489,Z7416,Z3489,Z3489⟩⟩,⟨⟨Z765,(R Z4899 u76 76),Z765,Z765⟩,⟨Z1752,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6964,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3691,Z7565,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3947,(R Z7778 u44 44),(R u4 Z158 4)⟩,⟨Z1072,(R Z5117 u84 84),Z1072,Z1072⟩,⟨(R Z2055 u56 56),Z5855,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4490,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R (R Z5266 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3337,(R Z7261 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z653,(R Z4780 u76 76),Z653,Z653⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5639,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z7465,Z3530,Z3530⟩⟩,⟨⟨Z798,Z4927,Z798,Z798⟩,⟨(R Z1787 u3 3),(R (R Z5736 u38 38) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2761,Z7017,Z2761,Z2761⟩,⟨Z3737,Z7607,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z247,(R Z4026 u76 76),Z7824,Z247⟩,⟨Z1103,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7164,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4554 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z5287,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2406,(R Z6454 u28 28),Z2406,Z2406⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩,⟨⟨Z690,(R Z4848 u76 76),Z690,Z690⟩,⟨Z1640,Z5668,Z1640,Z1640⟩,⟨(R u116 Z2590 116),(R Z6907 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3608,(R Z7512 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),Z4990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z5761,Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z7052,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3784,Z7660,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38508 ok38508)
