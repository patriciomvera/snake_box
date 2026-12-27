import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s12977 : Store4 := (node (node (node (node (node (lf 155653) (lf 9076653869361651925158) (lf 136904835801273) (lf 134702523777060)) (node (lf 5436088337) (lf 1035941177416278210) (lf 3359031) (lf 118756383260680)) (node (lf 18143888236565) (lf 16711885013) (lf 94568469331996) (lf 118759605223466)) (node (lf 10994736874783114616866) (lf 136904835899593) (lf 125356540198966) (lf 10994736874783114616866))) (node (node (lf 2483101701) (lf 105565935550638) (lf 3449251) (lf 134704671309866)) (node (lf 14161191059) (lf 128106595147973) (lf 3293511) (lf 8559955859918876213260)) (node (lf 12819112095) (lf 15504023779) (lf 9150638988642703196188) (lf 127557845844072)) (node (lf 103915460059277) (lf 7315693613) (lf 1103469878763061256) (lf 103915460059277))) (node (node (lf 145136608681988) (lf 869298094524989600) (lf 3260687) (lf 134703462613062)) (node (lf 152835740327954) (lf 15772246211) (lf 3391851) (lf 882786896194338836)) (node (lf 11476967587) (lf 128108474425541) (lf 125357211287616) (lf 11476967587)) (node (lf 7449468967) (lf 1900720) (lf 134702926233612) (lf 7449468967))) (node (node (lf 1302673) (lf 13490495683) (lf 3227943) (lf 7305649318299359805448)) (node (lf 12416458889) (lf 14295916691) (lf 3473785) (lf 104465954013220)) (node (lf 1026915284114751620) (lf 9076870068535266394310) (lf 136354877866086) (lf 1026915284114751620)) (node (lf 11879686289) (lf 2007269) (lf 1103475377260806166) (lf 11879686289)))) (node (node (node (lf 548899) (lf 9076653868811560468630) (lf 1121530463204868280) (lf 134701180911652)) (node (lf 11879456909) (lf 1646665) (lf 3359035) (lf 5903624713299868942348)) (node (lf 103914654638235) (lf 1720474) (lf 126454307012636) (lf 108864403341382)) (node (lf 1053937981860438178) (lf 61030211084331) (lf 8412670166292385923136) (lf 1053937981860438178))) (node (node (lf 4630683653) (lf 105015575691422) (lf 3211529) (lf 134703329247300)) (node (lf 1220629) (lf 128106595147913) (lf 3244363) (lf 828759097855049740)) (node (lf 1318945) (lf 15772475619) (lf 1409068) (lf 1044943977952641094)) (node (lf 103915460010125) (lf 7449927727) (lf 134702523547656) (lf 103915460010125))) (node (node (lf 145140366835721) (lf 5570601027) (lf 3211543) (lf 16443441232)) (node (lf 100615985488019) (lf 13557596300) (lf 3285391) (lf 972867689532129302)) (node (lf 15235080355) (lf 1099004218327990436) (lf 1638472) (lf 15235080355)) (node (lf 16040468655) (lf 2023669) (lf 134704671064076) (lf 16040468655))) (node (node (lf 1695903) (lf 15369576645) (lf 3195179) (lf 104465953783816)) (node (lf 828750302433935496) (lf 51132995625029) (lf 3375485) (lf 828755801064947750)) (node (lf 1324087980348203042) (lf 9076870068535266164902) (lf 8412535047308448284716) (lf 1324087980348203042)) (node (lf 12282388627) (lf 8121147447) (lf 134704671146006) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 16711688377) (lf 1999036) (lf 134702523793446)) (node (lf 1204243) (lf 44535120453641) (lf 3375425) (lf 6493920523659648335884)) (node (lf 103914654638221) (lf 761885) (lf 8633850931400998748188) (lf 891820490707484740)) (node (lf 1417261) (lf 13355938164155175485482) (lf 8634103152771341254720) (lf 1417261))) (node (node (lf 13221568645) (lf 175926222913568) (lf 3326217) (lf 134705745166440)) (node (lf 10537312389) (lf 1044953874296258756) (lf 3490133) (lf 972886380558991372)) (node (lf 12953329821) (lf 15772442787) (lf 136350985551916) (lf 972886384317087812)) (node (lf 846771849111306380) (lf 16040943791) (lf 134704671031304) (lf 846771849111306380))) (node (node (lf 1206980094371930116) (lf 14161584323) (lf 3195163) (lf 134706148081774)) (node (lf 14563942551) (lf 13893198023) (lf 3359091) (lf 972867690203217952)) (node (lf 6778298403) (lf 61029942616103) (lf 136353669906516) (lf 6778298403)) (node (lf 12819226791) (lf 2023651) (lf 1103475377126588436) (lf 12819226791))) (node (node (lf 1140957193) (lf 15369543813) (lf 3309873) (lf 118759604944904)) (node (lf 972878685320413320) (lf 1531274456545771540) (lf 3473789) (lf 882806693175001126)) (node (lf 127005875298467) (lf 66527500755017) (lf 8633941012189639344172) (lf 127005875298467)) (node (lf 20669825044) (lf 16712130791) (lf 1103472079396962336) (lf 20669825044)))) (node (node (node (lf 106663500726404) (lf 21072527386) (lf 3195139) (lf 1103512761730449446)) (node (lf 1812127763) (lf 57729259970569) (lf 3547567) (lf 7305577262904345001996)) (node (lf 846763051944411276) (lf 1859683) (lf 7822284264148849655836) (lf 118760544862278)) (node (lf 97318390292645) (lf 130857655943338) (lf 1103458883646619656) (lf 97318390292645))) (node (node (lf 11074183301) (lf 106115288670369) (lf 3293453) (lf 1103490773510832196)) (node (lf 954848892909928580) (lf 22146539586) (lf 3391845) (lf 104465953882132)) (node (lf 2617548835) (lf 57731139018789) (lf 126456051843126) (lf 1044953874094161990)) (node (lf 3288719399) (lf 16040927409) (lf 1103464381473275916) (lf 3288719399))) (node (node (lf 11610988677) (lf 15235342531) (lf 3195173) (lf 828750301493461000)) (node (lf 14563942549) (lf 1728595) (lf 3375481) (lf 101165807829024)) (node (lf 125905692565667) (lf 131407277777063) (lf 2031736) (lf 125905692565667)) (node (lf 1369121227842879504) (lf 1859763) (lf 134704671129620) (lf 1369121227842879504))) (node (node (lf 2214731785) (lf 1468229558448218178) (lf 3424565) (lf 118760007598088)) (node (lf 10537361555) (lf 1098997070630109332) (lf 3383707) (lf 118759605190694)) (node (lf 126456052433063) (lf 16712016103) (lf 8412580088802280210486) (lf 126456052433063)) (node (lf 105015777091751) (lf 206716307161192) (lf 134702926397472) (lf 105015777091751))))) (node (node (node (node (lf 286725) (lf 9076653869361651925142) (lf 1121531563521933528) (lf 134702926430244)) (node (lf 5436219409) (lf 126457260597442) (lf 3408183) (lf 1044953869933412360)) (node (lf 15944730714125) (lf 16711885001) (lf 100066027552796) (lf 118760007876650)) (node (lf 96218878664867) (lf 16712016073) (lf 128655075131446) (lf 96218878664867))) (node (node (lf 4630585349) (lf 105565935550622) (lf 3547567) (lf 1103509463463952426)) (node (lf 10403111059) (lf 110514274869385) (lf 3342663) (lf 8781316788803793485836)) (node (lf 10671579287) (lf 15772459235) (lf 100067101294636) (lf 118760410693700)) (node (lf 103915728511141) (lf 1639370194860933164) (lf 1103472077786349576) (lf 103915728511141))) (node (node (lf 1188989885118226436) (lf 1597507) (lf 3293455) (lf 134704671539270)) (node (lf 10671546515) (lf 1925323) (lf 3457387) (lf 891794095449096212)) (node (lf 12013838499) (lf 128108474179749) (lf 126456722931776) (lf 12013838499)) (node (lf 11879702699) (lf 974931) (lf 1103489670241091596) (lf 11879702699))) (node (node (lf 1433745) (lf 14295802051) (lf 3260711) (lf 972867688592605192)) (node (lf 14563942537) (lf 1728707) (lf 3539321) (lf 101166076264484)) (node (lf 125355399856260) (lf 9076870068535266394278) (lf 136355146301546) (lf 125355399856260)) (node (lf 12953460881) (lf 2007253) (lf 134702523662358) (lf 12953460881)))) (node (node (node (lf 1161964990027153412) (lf 12953526455) (lf 893021) (lf 134704671260708)) (node (lf 10805715081) (lf 44535120453701) (lf 3391803) (lf 6051198665889813790732)) (node (lf 86322065875085) (lf 1654938) (lf 128653330300956) (lf 12752191568)) (node (lf 128654538801323) (lf 61030076604459) (lf 125357211287616) (lf 128654538801323))) (node (node (lf 9463472261) (lf 1581121) (lf 3227913) (lf 134703463465030)) (node (lf 5704491029) (lf 128107668906181) (lf 3178833) (lf 104465953816588)) (node (lf 4362346525) (lf 15504007363) (lf 125355869110316) (lf 14497071184)) (node (lf 846773498580123812) (lf 1648378493627318318) (lf 1103489669972656136) (lf 846773498580123812))) (node (node (lf 109960827576452) (lf 5033746499) (lf 3227927) (lf 134705744511056)) (node (lf 100066162565266) (lf 1654924) (lf 3309935) (lf 828753600967917590)) (node (lf 15235113123) (lf 1099005867796758692) (lf 1736788) (lf 15235113123)) (node (lf 11745452199) (lf 2007267) (lf 1103512759985618956) (lf 11745452199))) (node (node (lf 1695919) (lf 13490495621) (lf 3326251) (lf 882806691161735176)) (node (lf 972865490509791368) (lf 51132995624981) (lf 3391869) (lf 972870989140803622)) (node (lf 1324114368627269666) (lf 9076870067985174806694) (lf 7379562415175108132908) (lf 1324114368627269666)) (node (lf 2523172) (lf 974951) (lf 1103509462121775126) (lf 2523172)))) (node (node (node (lf 1335443) (lf 136352328261814) (lf 25636552814) (lf 1103490771497566246)) (node (lf 1543675923) (lf 57729259986953) (lf 3408193) (lf 828743704692031500)) (node (lf 103914386137229) (lf 6241820701) (lf 7084369465202851627036) (lf 107764488208452)) (node (lf 26941055131685) (lf 131407411765419) (lf 128657088397396) (lf 26941055131685))) (node (node (lf 10000375941) (lf 106115691389105) (lf 3178765) (lf 134706147819630)) (node (lf 14295474325) (lf 972888033719779464) (lf 3539285) (lf 118756651696140)) (node (lf 106113677893777) (lf 1876069) (lf 116560447045686) (lf 118760409792580)) (node (lf 846773498580074636) (lf 16040911055) (lf 1103509461182251016) (lf 846773498580074636))) (node (node (lf 1206988890464952324) (lf 15235326147) (lf 3375389) (lf 5460866824533992112136)) (node (lf 12416376969) (lf 16040714443) (lf 3391859) (lf 828753601639006240)) (node (lf 6778363941) (lf 57731273252903) (lf 1867876) (lf 6778363941)) (node (lf 16040452263) (lf 2023635) (lf 134702523645972) (lf 16040452263))) (node (node (lf 2214731789) (lf 8412670170696942895236) (lf 3326257) (lf 1044936277747367944)) (node (lf 1269787) (lf 1531274456545656852) (lf 3506557) (lf 891813892429758502)) (node (lf 100067236438178) (lf 1621353597059760200) (lf 8634031084182186917932) (lf 100067236438178)) (node (lf 1499191) (lf 16712130743) (lf 1103473178908606496) (lf 1499191)))) (node (node (node (lf 1089541) (lf 12953559213) (lf 3260675) (lf 1103489672254357546)) (node (lf 10134659219) (lf 57729796874249) (lf 3162439) (lf 7453151215494289850380)) (node (lf 846764701413179532) (lf 6913040483) (lf 105563585773596) (lf 1044943977549987910)) (node (lf 103915728511147) (lf 129207784521898) (lf 1103463281693196296) (lf 103915728511147))) (node (node (lf 13221666949) (lf 869299194305118368) (lf 3162383) (lf 134703328395332)) (node (lf 152835740327954) (lf 181426532737090) (lf 3424613) (lf 101165002522644)) (node (lf 2885984291) (lf 13134568226422340206660) (lf 128655075131446) (lf 1071975471858434118)) (node (lf 7449485359) (lf 1949928) (lf 1103469879031496716) (lf 7449485359))) (node (node (lf 11611119757) (lf 15235375299) (lf 3227941) (lf 972865489569316872)) (node (lf 12416360585) (lf 5704933443) (lf 3408249) (lf 118760007794720)) (node (lf 125905692565637) (lf 128108608413863) (lf 126459138850916) (lf 125905692565637)) (node (lf 11879702701) (lf 1728691) (lf 1103509461987557396) (lf 11879702701))) (node (node (lf 3288473609) (lf 179227241021511) (lf 3473717) (lf 1044939576282251272)) (node (lf 10671579283) (lf 1098995421161226388) (lf 3408255) (lf 1044936279760633894)) (node (lf 1035927981531652258) (lf 15638257865) (lf 116560447045686) (lf 1035927981531652258)) (node (lf 105015777091735) (lf 206716307161192) (lf 134700912476192) (lf 105015777091735))))) (node (node (node (node (lf 548869) (lf 9076626847213796245654) (lf 1121531563521933496) (lf 1103489671851704356)) (node (lf 9731940489) (lf 126457663258823) (lf 3424567) (lf 1071975467697684488)) (node (lf 18143888187405) (lf 136354006204616) (lf 1277980) (lf 104465954111536)) (node (lf 129204227498147) (lf 1117020816129425608) (lf 136351656640566) (lf 129204227498147))) (node (node (lf 1409392645) (lf 105565935485086) (lf 3383707) (lf 1103512761998884906)) (node (lf 14161240211) (lf 128107668906183) (lf 3424585) (lf 972867688861040652)) (node (lf 12819095707) (lf 15369789635) (lf 105564659515436) (lf 108864402489414)) (node (lf 97318390243469) (lf 1957999) (lf 1103473177297993736) (lf 97318390243469))) (node (node (lf 1188989885118226436) (lf 4765294659) (lf 3326223) (lf 1103509465343000646)) (node (lf 12282159251) (lf 13624713357) (lf 3342701) (lf 118757188567060)) (node (lf 11476983971) (lf 1099005867797004484) (lf 128655746220096) (lf 11476983971)) (node (lf 11879702695) (lf 811091) (lf 1103490769752735756) (lf 11879702695))) (node (node (lf 1695889) (lf 15369543875) (lf 3309863) (lf 828753600028393480)) (node (lf 14564139169) (lf 1728659) (lf 3187075) (lf 972886382169604132)) (node (lf 125355869642884) (lf 8781695141208057757862) (lf 7822239236948668891180) (lf 125355869642884)) (node (lf 864788446912544912) (lf 991351) (lf 134702926315542) (lf 864788446912544912)))) (node (node (node (lf 1204357) (lf 136902151184567) (lf 25502253148) (lf 1103509463061299236)) (node (lf 11879456905) (lf 40136939708425) (lf 3522875) (lf 6124985642184786214924)) (node (lf 103914386186389) (lf 14094516378) (lf 136349911810076) (lf 14497071288)) (node (lf 128654404575394) (lf 13355938164705535475754) (lf 128655746220096) (lf 128654404575394))) (node (node (lf 10000343173) (lf 21475369008) (lf 3260681) (lf 16443179088)) (node (lf 14295408787) (lf 128106595131529) (lf 3244369) (lf 101164465651724)) (node (lf 1297071879269613584) (lf 15504007331) (lf 126455380754476) (lf 127556100358224)) (node (lf 792728653582860428) (lf 16040943847) (lf 1103490769484300296) (lf 792728653582860428))) (node (node (lf 1155085) (lf 13356277955) (lf 3277079) (lf 134706147213392)) (node (lf 14563860629) (lf 13557596300) (lf 3342703) (lf 101165136740374)) (node (lf 8338730055520019054755) (lf 1892455) (lf 125358553464916) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 2007251) (lf 1103472078591655956) (lf 12819226795))) (node (node (lf 113261375897744) (lf 15369674949) (lf 3178801) (lf 891813890416492552)) (node (lf 972878685320429716) (lf 46734814781461) (lf 3416479) (lf 828759099599880230)) (node (lf 1324114369164140578) (lf 1908841) (lf 7822284272944942678060) (lf 1324114369164140578)) (node (lf 2523156) (lf 974903) (lf 1103473178505953306) (lf 2523156)))) (node (node (node (lf 1597587) (lf 2572330) (lf 3162371) (lf 134701315129382)) (node (lf 1812111379) (lf 57729796874309) (lf 3440961) (lf 855765302456254476)) (node (lf 846764701413228692) (lf 761889) (lf 7822239228152575868956) (lf 118760410644548)) (node (lf 26941055082509) (lf 130857656139978) (lf 9150639019429028773972) (lf 26941055082509))) (node (node (lf 11074117765) (lf 106115691323553) (lf 3195149) (lf 16443228240)) (node (lf 14295408773) (lf 1044953874296258696) (lf 3318163) (lf 1071975467966119948)) (node (lf 864779649745649808) (lf 59930430971973) (lf 1490998) (lf 1044953873959944260)) (node (lf 1433647) (lf 16040911023) (lf 1103512759717183496) (lf 1433647))) (node (node (lf 10537279629) (lf 13624729795) (lf 3490077) (lf 972854494452875272)) (node (lf 14563860617) (lf 16040714439) (lf 3424627) (lf 104465953980448)) (node (lf 6778298373) (lf 61029808136231) (lf 1884262) (lf 6778298373)) (node (lf 16040583343) (lf 2023603) (lf 134702926299156) (lf 16040583343))) (node (node (lf 3288473613) (lf 1630279) (lf 3375413) (lf 891817188951375880)) (node (lf 155033018785810) (lf 119311307415701) (lf 3539325) (lf 909828290939273254)) (node (lf 126455515504802) (lf 15638257893) (lf 136350985551916) (lf 126455515504802)) (node (lf 170432221601830) (lf 16577781943) (lf 1103475377931894816) (lf 170432221601830)))) (node (node (node (lf 872488965) (lf 12953559197) (lf 3285391) (lf 1103490771766001706)) (node (lf 10403094675) (lf 99135754491495030974873608) (lf 3227975) (lf 666609716033650700)) (node (lf 10805829787) (lf 7181475939) (lf 8412580074508629049372) (lf 14497022032)) (node (lf 97318390292621) (lf 7315742821) (lf 1103464381204840456) (lf 97318390292621))) (node (node (lf 13221798021) (lf 869299194305052832) (lf 3211535) (lf 134704671522884)) (node (lf 18656452626) (lf 1695947) (lf 3457381) (lf 118759605043220)) (node (lf 2886000675) (lf 13134568226422340206628) (lf 116561118134336) (lf 127557845188688)) (node (lf 3154468903) (lf 1949872) (lf 1103473177566429196) (lf 3154468903))) (node (node (lf 774704907479523460) (lf 1613893) (lf 3162407) (lf 8560009900915381501960)) (node (lf 14563844233) (lf 1745107) (lf 3424633) (lf 972886381901168672)) (node (lf 94569074278532) (lf 135805726941383) (lf 128658162139236) (lf 94569074278532)) (node (lf 12953460911) (lf 1108019663920054450) (lf 1103472078725873686) (lf 12953460911))) (node (node (lf 5435957257) (lf 127007486173379) (lf 3506485) (lf 972885280778911752)) (node (lf 86871888846994) (lf 1098997070629994644) (lf 3441023) (lf 1071957877524906022)) (node (lf 1400875) (lf 16712016101) (lf 8412670160794827784246) (lf 1400875)) (node (lf 101717107859607) (lf 25233924214) (lf 134704671227936) (lf 101717107859607))))) (node (node (node (node (lf 548883) (lf 9076653869361651826838) (lf 1121531563521802424) (lf 1103490771363348516)) (node (lf 10805715085) (lf 126457663250626) (lf 3522871) (lf 5534689831825006821388)) (node (lf 10478164982626875768844) (lf 1720522) (lf 125354795368476) (lf 101166881570864)) (node (lf 95669055742114) (lf 1925227) (lf 116561118134336) (lf 95669055742114))) (node (node (lf 2483134469) (lf 864796144030826654) (lf 3178761) (lf 16443228344)) (node (lf 7748434236364146507923) (lf 119310502125705) (lf 3162443) (lf 828753600296828940)) (node (lf 12819095703) (lf 15369789603) (lf 116559775957036) (lf 118760544911430)) (node (lf 103915728511117) (lf 7449960551) (lf 1103475376321282056) (lf 103915728511117))) (node (node (lf 145140366778372) (lf 5033730115) (lf 3162391) (lf 1103512763877933126)) (node (lf 12282224791) (lf 1654980) (lf 3162479) (lf 1044916484390387732)) (node (lf 12013854883) (lf 1099005867797004452) (lf 136352327729216) (lf 12013854883)) (node (lf 12819243183) (lf 203417570787410) (lf 134699570298892) (lf 12819243183))) (node (node (lf 1433759) (lf 14295834821) (lf 3326247) (lf 855775197792616456)) (node (lf 14564139145) (lf 1744981) (lf 3219847) (lf 118758262308900)) (node (lf 56628540137507) (lf 9076843046387410583718) (lf 100067101294636) (lf 56628540137507)) (node (lf 12282388643) (lf 8121147495) (lf 134700241387542) (lf 12282388643)))) (node (node (node (lf 1335429) (lf 16711622839) (lf 2007229) (lf 1103475378334548006)) (node (lf 11879587985) (lf 57729796874311) (lf 3350935) (lf 6272559594774731063308)) (node (lf 103914386186381) (lf 761941) (lf 7084324429206577840156) (lf 127556101013608)) (node (lf 128654538793122) (lf 13355929156955920744490) (lf 136352327729216) (lf 128654538793122))) (node (node (lf 11074084997) (lf 21475368992) (lf 3293449) (lf 16443441336)) (node (lf 117108525670547) (lf 128107668906121) (lf 3342673) (lf 118759604977676)) (node (lf 10805829789) (lf 15772442819) (lf 128654404042796) (lf 127557845893224)) (node (lf 846773498580123788) (lf 16040943823) (lf 134699301863432) (lf 846773498580123788))) (node (node (lf 9887652997286160605188) (lf 13624713411) (lf 3326231) (lf 134705745428584)) (node (lf 12416458903) (lf 1605772) (lf 3482023) (lf 104465953931290)) (node (lf 1351717) (lf 61029942616135) (lf 128657088397396) (lf 1351717)) (node (lf 16040452267) (lf 2007219) (lf 1103473178103300116) (lf 16040452267))) (node (node (lf 1187857) (lf 14295801989) (lf 3211569) (lf 101164197216264)) (node (lf 972878685320429704) (lf 1531274456545771588) (lf 3441021) (lf 104465954029606)) (node (lf 10847144912193109418018) (lf 66527500755045) (lf 8412580083304722071596) (lf 10847144912193109418018)) (node (lf 20669825044) (lf 7986798647) (lf 134702523695130) (lf 20669825044)))) (node (node (node (lf 1597603) (lf 2572314) (lf 3187075) (lf 134704671277094)) (node (lf 5570207763) (lf 44535120437257) (lf 3522881) (lf 7231790286609372577804)) (node (lf 846764701413228684) (lf 663585) (lf 100066027552796) (lf 108863999836230)) (node (lf 59926672416805) (lf 130857656139946) (lf 136354877866086) (lf 59926672416805))) (node (node (lf 13221601413) (lf 106115557171377) (lf 3244301) (lf 16443441342)) (node (lf 117108525670533) (lf 1663051) (lf 3514795) (lf 828753600833699860)) (node (lf 1335331) (lf 59930430971941) (lf 125356540198966) (lf 118760544010310)) (node (lf 3288719403) (lf 1076488969238724782) (lf 1103463281961631756) (lf 3288719403))) (node (node (lf 10537246853) (lf 14161600707) (lf 3244321) (lf 666607517010395144)) (node (lf 14564139159) (lf 184723389874192) (lf 3252619) (lf 891813892027105312)) (node (lf 10773348923200854310916) (lf 131407277777095) (lf 1917034) (lf 10773348923200854310916)) (node (lf 1450033) (lf 1859795) (lf 134700107169812) (lf 1450033))) (node (node (lf 5435957261) (lf 179225227747394) (lf 3391797) (lf 104462732099592)) (node (lf 10671595675) (lf 1098997070630109380) (lf 3359103) (lf 101166210482214)) (node (lf 126456052375714) (lf 136904835916005) (lf 8634112148975479734316) (lf 126456052375714)) (node (lf 170432221601814) (lf 2039929) (lf 134702523744288) (lf 170432221601814)))) (node (node (node (lf 1409359877) (lf 12684992669) (lf 3318163) (lf 134701583564842)) (node (lf 12013707411) (lf 119310502125765) (lf 3260743) (lf 972858892767887372)) (node (lf 10805829783) (lf 7181492323) (lf 8634112140179386712092) (lf 127555697705040)) (node (lf 95119232770189) (lf 7315742765) (lf 1103466580228128776) (lf 95119232770189))) (node (node (lf 1122313) (lf 869299194036617376) (lf 3244303) (lf 1103509465208782916)) (node (lf 18656706583) (lf 1663171) (lf 3228009) (lf 118760007696404)) (node (lf 11208532131) (lf 13134568224772871192612) (lf 1572928) (lf 130856380121168)) (node (lf 7449468971) (lf 15973810352) (lf 134702523580428) (lf 7449468971))) (node (node (lf 18119770128) (lf 55531042054213) (lf 3211559) (lf 6125057697579801018376)) (node (lf 14564139157) (lf 14295916739) (lf 3449251) (lf 118757993873440)) (node (lf 125355869642914) (lf 131407143297191) (lf 136354743648356) (lf 125355869642914)) (node (lf 12953460909) (lf 2040053) (lf 1103473178237517846) (lf 12953460909))) (node (node (lf 3288604689) (lf 113263121064130) (lf 3522869) (lf 972886380290555912)) (node (lf 1286173) (lf 14564368585) (lf 3539327) (lf 101166478917674)) (node (lf 7181017131) (lf 15638241481) (lf 8634031089679745056822) (lf 7181017131)) (node (lf 7010591510958326464662) (lf 136905775456441) (lf 1103509462792863776) (lf 7010591510958326464662))))))
set_option maxRecDepth 524288 in
private def p12977 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x210626d847703d520fe18e833c85e30bc441ec1ed096711fc259483788fe20da41dc01d00861ebc3e54839826208ea177c4b105dd20de27183f8906b072c0a281749067071441944e9873e05fc2748489042920ce09f8174906304e420a482f811e0484036482d85aa0a12415c74d07f120a618e833e904f021c34e4825871611b2411c1c703c91f063e082d6904300f41a18162903700f400c41238246028c065479b85a2206a05fc79b017d207e02d811a903b071c114448785ba121a40dc255050113ae23f81ea896312c4275481985ba0be240bc2dd05f520561bf83449027016c167481185ba09b417d480f89b62012406c26d0691202e191839490130b0c1834807874a0eea402c3e507f907360e682249007136c1fe4801816e0bea3ffc327064a00623fec2dd060d1f3e0ed87ce89bb137411744538912114a3fdc1df07791d3e0e6874e8ff3127421f47f7810e01b23fac00d02b91fce126829f04fd1fc601280730fda1fbe3ed844708651fb6082804e8fd70ca41ca47e980460a343f3c2790fa2010a3f2c34f07551f8e046875980621d62052c0fd014a0c1a12cc4270085095e12c825707b91f861498353008e1e240b547df838e023c11a81e482d304e43dc878902d108de11b84108f3f007414b879e8f7f07240f2479f899e010a1d7c3af00d913e600e804089eb005c0b144f383d611dc249822c801702f4264800a89e3018c030822489df0f7c20844ed849a0a1a273c24d05011396122827889bf0b5403644d7849a0a841394111806a021c0d4811100b91356126827289a31034129c497045d0946129825107b911b60db8193027611b40c044cf885210d4028446382221042103c78708c6132404c41ff83fe0f5410344cd8f3e09e2263c4df09a9129626f84a4890b137c24244c389da134225fc4d7097d116e26b845a896f13943df441589ca1052253c4e5098d126627284a6892f126424b448d8932123223fc49908fd12c625b84b088ab12dc22a44bd899e130a247c4cf09790f1e27c83c68747123c1d144cb891e1332257c48f095d12d625a84ca8833139c20c445989ce1162206c4f5081913ae279840c89a313ac20644c589e2103220dc4ef08190f1e26883c6874713141d1400b8836002a20cc4190015105620a800a825b01e40964099813202ea1a3c3e1068d100e1ef840285f30f8c17c434b87c20d2a1a4c3e106910bf61f182fc85ef0f8c17b42fb87c60bea202c3df0809101e1ef84068ee70fc43b9475f84aa1d7a3adc02f0eb504b609680408fbb086c0d547db812602ea3ecc13f02c11f5e017804a88830dec025405f8882017a3eac2a900951f4e0c881d88fa3126c2134787837a1e1a21dc1c300d9011602f843b09ca109c02280030f791f3e0f0806c8897017c22580bc8f9b071403647cb803a014a067c209019e08023e4c1c507791f1e12587c5852209e23e1c00500851116222805e8f8310ac25647bf8876017a3dec16502d5134e27684d3078d1eee0ef823c8f2b1e5402447b9804201023dbc1c9076d1ed60af8163028206ba251c48f09451ece0a0815c88af07241dd412d88ae04b2226c13f08991ec6038804f00861ebe21584368f5b071c11247ab80b606c2245c4ed09151ea604481a503c9137626e84948f4f07140b943fb87f6103426d84ed09d51e1602f878500851e960e287808f4708a43ccc1c70f311e861f283fa8f3307541de44dd89be1372221c44300bd1d3e092822888d3075c1de443d8302017c21e846882df04f41aa816e88c3135c230445788ae10ae26b842a891313e4244446f80d208a2236c46908de076221ac4e70869119623681d888bb0f1c206874f09a1107e03a819503b1105e22e8465082e107c21384a10f3110fe21f805e8f331e64022449d89ae12723cfc465096a12823cec43508df139c237479b8896017a20ec41d00bd112e22584d7087d107620e844088e3107c2384799800a09e2223c4e5088d1e5e020879580be1e163c28426889b07440fc8172883b107422680ba8f131e2422e479389ca1172228c4e708a1126e272849a887b139c21e47918242071c3c7c23504491e3603081e48f17111c3c4c4e5084d130627684c082cb119402f841f0885057e0af800f02c91e1e09e816888db017c236878589ca10ea3c1c06100c608a23c0c13f02e51dfe1f284130e8e0fe227bc24d0505109620984f7084a13a6274840c84470db41dd42218446019c110448787c6099c17b44238846121a0a3c14702920f723bec25d059d1dd63ba848888ef13b423b442189ba108424a822c8ef70f7c1078406841b0fcc1ef820d080d1dce1ef877289231244240c4f909011dbe181876e8ef30e0c1dd447988f208bc21084948eef13dc27c84748ec307b4206876108f1135626a83c68eeb13e426c477386f2100a3b8c08f03c91dbe1ef838308051db626f84788ed7078c0ee806c8ed3072c0c4476785860b1a1a2c3e106891d961f681f48ec71a04147867e893f127c264c4c9089912ee20684bb0ec3137c277475f85a209fa204c3df08111d7603381348eb702340254759855a012a3abc40d045a13ac27684928eab087c2084753879a1d4610e84108e9f13e4274474d89b612e627684b88e970d7c3a0474988261d1e26c874589f213da3a1c3e907f90b8616f82e100311d060a281cb02f5) (ReplayFast.packedGroup 6 0x4241e0836d02120ef41d2877e8213043c4058055021a0424087880b0fea0eea084c10903ae0db44424109821e202c02a8109021b0b2c45d88d504e2057409f813706ea050c3ad847904ca0c8446f83e106ca104447b830911a6222c0bf810d04260d7418286f90d5e1c6438086bd0ce206f401287e082ff234c10983050e41042602a82cb021e201426d84c11016237c2b588230f1a015415b825b11e205fc397808f0f9a0f8416784b308220d0c08488ab0612217400c417f86e215142a1817f063d1cbe39780e50e1d23c6087882311f522ae07c88aa91bf070c0c5456b80d615aa405c2c310160ee4191834711e2215601e83448f1b019c3c6482389e2208a3fac8550f7d15ae03281e482870f640a188de88f3004c3fa4325849e006202ac055021f0874421405580aa043c16e88d6840311e40f541118402035c10440558ad6016c08788d507c20c9402a82c7057a23cc0f28411038e044447dc3050db523ce18288f311f30ef40ea83b691e7118c36d4325821e0c941a4832700ae00641eb80f9061115ae02d810f06460d2416188f286e30dc42b541f787da07da479c32310160e6c0a088f2864b016c087832481ef03dc18448f787a6237247ac3f503d20f721b8c3710a6119b6147829b0cd90dc61b8852c91e70e6c1d8818691e30c8c1cd87b3068d043e162810e83d3079c0f4410f87c21044087830a91df031407541e983d20062476c1d302e91d261f28748818f031c07848eb81ee04bc08a40c78426031c07540a180b60b2a04fc09f01420f72201c303080523a6090822491cf0f843aa47778eee22b2455c2e5061121160a988aa871f05f415b838e844f071c11344fd89fa22b202fc1bf00bd0cb6422833c86570cac19648e584c60bea45fc8bf06791d361ce874c88f711ec27544c787da131a471c08305ad20fe04181bb08c9200e1f488028ae70e841ce85728e9b0fe43a6883e91c30fc41bc84048237015c08d48af870622ba41cc21110711dde3bb81ea871b0c741c648df868a00f40ae47498e920ff2457c303115d12ce02b84b290ff0af41634325802e0044192887e8db71b6c18b872a915f084420442d985b222ba46ec36706c6236e16a827e89ff13fc45648af915e0bea46cc3c30aed0da61b487a08f6f1edc1dd477b87e60c043bd476d8eda07ba46bc0b305f52356190837506890d963af83648adf0e742b7485f80fe217a469c3f51115108621083f891a30e94234482b873a20ac19f423183ae08c2292c1530a4912ee25d833e9007134c40148cf870610222b7c39f0add23361e483cb06c1115e22b88b6907b0e0c181840885e720f417948298622130a22bc45707811ede3db83c088f70c741f681eb08f611d424783c705d220a2464c3f31191232e4208742915304ac4544231825208c2464c20f0809211e0558313108d22e61f388b8918f075c1df48c586f60eea461c15303d523061be83ba84b7005c008825a89d713ac206425b84b6093c43f484785e2211a45fc74d0f4122f624081f491770c841ba834691730dbc1fc44b189620bca45bc2d3076d22d61ce84c29167039410248b180d2089a400c26f1001228609588a0843303cc10c48af815207b2409c269102522b61f684128eeb1e843ba8214908f211c1fe48ab90821e82454c47903d91ce61bb83210e71196620086588e730fc41b0436986d2136a39bc7370e71229e008816287230df41a3431f863e0e9c1c848a5807a0b3a451c8470e85228626e8742913f047403644b384e20b3a0f8c2f3096607c244ec1450396063a2ffc5ff062e192a44dc64911330c5c2fe4897842618ba1e1c36f0785013e03f804e8f17023c3c5487b804e21ea417c1c7105d1fb601287ec8f3f01dc3cf416f837e05ba3d8c01d0f61223e01e888e80a300940284829873a20a23eac08d0fa91f2e03887ca810b00ac042441786aa105a44ac1cf00d9224e0e281789123004c00681628fcf05e40e987c88f1708e409a47638f16010a20bc7e7082d00e601c80b88e6f1cdc3b147398d061cde39b8738911f06641a1814102c1223616e830891170f74128832d865a006215cc24705711da60a2876891130cbc16083948a0314040a98506910f00dc02e43c387ce0c6c1e183f890b30d5442c404f820a013a22dc1b90f2d10de21b845b02ad217e09c885e910b10843d0488387c60c12440c07f089521fe0ae8348832b08cc113404f832a013a028c10500e6014243ec3d705f521ee0ca805290f305fc10a4877908e0fe243ac427008121ce148871c8e6f0a44149873c827b04f43de473185221cca33fc67f0e620a5c39b47398e6e0a6c39c4871863a0e7419e486f86420d1a1b4c47703e10d961b483d106c921b6146871290d70b0c1ca4869908e1e82433c7110cd91f9e00480030fcd219610d81df04811c4614882970e211fa612287e8908b21140f544ff845a125c27f4863843e016c0d9481f843e207a430c32106cd217e0dc87bc882f105c0b5485d87ae0f6c0a6485b827221660e0816a90af0b54140485580ca018c1db4085810a012a429c18108d6132c1d543c589ba1e821e1c4db09720cea19fc31d06750bc61e182f085db0f14176833e90a30b0c166484f843e016c0d7484d8dd21bd41c586fc9097130c40748498986136c3d0484789b611dc0f64845891e11ea421c3e10821)) (q (ReplayFast.packedGroup 6 0x4bc0f98051033a028c01083e10bc217442fa87db00f213242168043051205fc1c2835b0c3e0a4430e412f81760394028805b0f16048431b40bb8176076c0ef8135025e08943134135817607840ef81350242189a05dc5f700f2028c0288021008210c425780bb0c5218b416b82890522135431540bb8c5a0a5c16b4051814600840ef8051017601f40218427088e06c42df83df04260c940f985b70b92035c3ed85b8864b037c2e441b1817601f4028864681771814028c40f0146053c0d8809d07c20f7c0c8828902fe0ee41c2834d0176171c32684350c2a0d6c0a281cb0c8207cc146863b0c920b2c192803b0bae18b40fe80e50bce01442fd443590b610d422f40bb87be0f84144817f070a0ee4051807d052202ec3dc81910f5d02ee1a685cb0b8a0d6c2de87b90f12216a051c5bb0176184c303807d0b7618f405185c30f820992051c5bb0176181c31e807d07c20f8c01e8163027e16f405185cb0776135c16b85c5095a0d5424e842b0b831f0c3e240a38b760b2c05182d3105e170231ec607032201f441d46078c7a181a323c191107518f605d85bb0c25181e2dd86058b8e06443f74033806602e22ddc1a50177028c0ed818b0c05028e0ed81df014601e403885f10f5216ea051c0a301760a2430381a50c0a182426a87d08c0f0a24309860905220b2c3af86068c270a2441182ce8177076c0ef8191017618243d4883b0b8d02ee05d8191062e20ec2dd411588560122061c03b017102ee05181a50c0a00dc04e83e30f82010c00f85cd00b602e2051c0230efa06943048297023d0276051809d079a0c22051c0bb0186034406b80a30bee04542f785d302021412061c3e11122030c05d86130c7a18242e6801f0c8e0f7c441463d818602ec30983df07c618f418280c30042191e144811e8c7b030c04880bb0c26179c31e8427088e02f231ec7b90185184e03e80790bf6039431640bb81860f84448809103be182c010811d03e603142f480bb099210b4309804300fa1922309c0c3002a00341f083e3051209cc31e82970c9104761ef889681870f84448800d002607840ed81df023a012c14480c307721f541bd82af0fc605d415b809107be084c07080d303e619242f486510c2e17f40e0808108390ade30086290c6618ac3088245056d030e0f0800d023a012c0ef83cb07920f7c0ed83bb0c260ecc03680c30e020d9c32382a7112d1c06061801307920f3c3d387010f96080c070889a8f97004c3d381f90c5d1c0606183c9079e0f3407380dd04060494053464787920f3c1e68701040a049406d80a68c27077c0ed811d00260f241e781750c2618fc062820501ce193a309c55503b6004c0ba81df023a0f241e786130c8a191c06280e70409191e0ed801302ea1554309864306a6185a322c3df042618ac1a986108c270eec00a828785aa0a1a227c0d30c5d063e0c7835106a6191a0c7c619069e184a08ec5af031e19140ef81e10ec603142ce81f3012202ec22784af05ae01dc2cc85b100b6036408e45ab81ca16c20c7c64503be00343b180c5002a0f841e483cf07be0f8c144818f04e60e142d5828b0b5a16c41ad88b28ec70f7c10985a88c8b0c5c2d0439380fa047e3e08042823b0f3c1e68135023e0474053417f83c20a240c7864502fe192c31d864105261fd42d7417f8f960e4c322818f0512103c1dd85af0c761d8c26a81b102fe0b2a3e5c18f0c9519160c786450532192a322c18f072616ba31fc3df042618c221ac4350f950e4e0c7864901ce18b20c7c18f052a0a5c32785b301ce18c20c7c289031e02141c984d50c7e0a6c2d544d5806e13521c9c645051e0a6c2d6418f87760a241f0840f07c6076c41b8823059606c41c9824f04e6003c0c7417f87260f2c1e4824d09aa215c007817e906f18fc14d85ab0c7a039c314482387c20f8c01e82778596093c1394007800e09da405c5250a811fe604687f58062012a1eac00f002e09ca1b0c3d507b20d823f7c07110750bd617a82728fdb09b41b847eb85c60c1a28cc3110a311f86193815910191e3e1f0878e8c8b16cc322864a8f5f1ebc3e5476385320a6c149863b0ec619023e8c2910c0d1916148864486c71f341b1416d827205b23ddc3e9106e07aa27ac03d09ea09ca3c7c1a502bd0aa620782a90faa02140d74763807a1352397c7d1008d1c8603e826489770e7425d44d587c20f8c26a470187ea082235ec3e308211abe1d687ea822b103c08a44bd86a612f22bac0710085157e0e7818e8a63157c0a985308ac700840214117843a045a0e5c145039605ca2a8c2d104aa0a1a25ec7f904f200243de436585860c3219ec31d091e12f41b2833c8497086c3dd40fd823a03f20c5c1210f1d03d61258276812b025407a414b8316061c0a5839480a31fbc02844e980f21f6c00f8762856f04e415b44cd815607b223cc0f3042d11460a78368876b11dc16c83c684b30084418825886cb0d940a7817d03550e360ef83c086e321f41a4404f804a013a166c05b05990d961ce838c867f0e7419f435d80ea21ea18fc0730fd90ade1aa84cd10b1099614b80230085096e228842882ff22741b183ad076a063a02ac8e700a9050e0d881b303b6063a084c19304590156084805504da0b3a084c109028615d40bf830f0aa105fe274856282870154087c2c3059504361d287488213) (ReplayFast.packedGroup 6 0x114350811d01021a341ad817281031a740408691023a02440b4813d0876047c16a868b0d4604e40e087bc827b1a74040869101221a3c0de813c823f1a7434880450d420494329888f0d2e008c08f411d82e205a43e6868d0d32011435083b90d461a740e081250ca6020408e41718d3216dc0bf81710ad505fe02286a1024a194c2db83b90d461a74208819b04861a3a0b8c2370d2505b6148816c823f0a5c1c940918d3a0114350811f07721a8c048868d03820494329808102e2070c0f281990d1600843cb41718102011435083b90d46024434683550d320d340bf879b0d360494329868f02e213dc34b417f808a0a9c3504171848e0e2c15d84a90856099208fc17f0d2902461a68172808b01141a6827b008a05a41a883530d461a640e484de808b06d43518091008a1a32048c209036a0db40b487cd023e1a641b0869d024a194c14980910b6e0204128868b0f4a04fc1fa81fb0d2e064c01184a3086205b208fc09104fa047c00d801902e2065208fc1250ca61a7414d8081023d0826104827b82e61a320a3c14702e909460928653052600840218427093609ea104c1b50d46011609280450ca506d6092865302d2072434e81b500d902ee34d87c7094610c405d41b585a61a6c16a86990f8e128c218829b010202ee09280ba83270a2c2724145810204fc0a2868b0d1e06dc0c9418b8d22098416a82d10d461a6c0ba813f028a1a2c412868e825f04bc12841738412224a08ac2610229027619183488123062c04e868702e6024422541a586be0efa0c5c0810d3905ce0c581b5002605cc104818a8183030424f80f483171a3434e81b90d221a540da818b034904be00b828705061a8c154868d054e051434781bf027e1a2c04086a1025e194c01082a285530a9c3508045025e194a022c35100890a9e152869e832b05a43498695038e0652023c4670f26128c2138279000a011a121c291010206fc25b842704860a9c1aa868d1066158c34542a7837e020422284a3096e109c14885c08487020422284a3096e109c148834d0b81064e0c9846482d31a7412181a4810301f4040816885470a6c3c2426180fe01ec0b4c1690d11095603d87b884a30d6c0ba424382421a52104c2090d2508963de84b7000621d2022c1c10d3a0a6c03e8044824f049c065420983f21a520b2c1b702c9081e24d81350e961d0434c834d06b209ec14986a083fb1a4c226868a83f7094440d41b18d2607f4343412f825e069618b868882d7022c413865302d600840b6417f84661a4a0b7c2d5077505b603e804282d70a440b4c12f0ca505960c981d882af0a4413d414d837e214a09ac1f90d2504be0708692824b1a7c0738692823b0a4420b40bb8092194a051c34f051e028c13c849d0175028e14780a3017712b447140a3848a1a5c00480050376020c05181d903220d3c147842b08c212fc021816b06e6194c346833300621f6434581930d1e1da41c387e5094e12ac47140a3851e11cc25788e2813b1a4c06b869e80bf017c398867c80bf0a2c1468680806701fc236402b806600ac02f85a10b5600cc2d4805f8056017c07080e70bf9017e01585f701c618ba015c1df005607cc019876300be0472015c03300560c5c2d7402b80be00aa04cc031059d017e0738051862e18b2015c62f07be077c015821303f218da015c0330056169430b80e70c2100ae019802b00a2017c06b85a880bf00cc2d8405180560354227402b832200ac02f80510132039c2f187f101ba039c2e9409981ce16fa028c05f0056077c0c883c9079e047402880db0409017e015803307920f3c0ef81910ec616742cc82050fe204d42cd40518b9217a43f885d8805700cc1e483cf03be014402f802b040a1d8c04282a70c5d00ae1e783cb034a06740a683c907be077c1098209077600cc0ce809d05aa1f3c092802b0b3a169c103859e805700ac04282a300320954163405f80a205fc1e783cb034a06740a68033013a077c02f80990146169c2d785ad037a020425e40a380560214073801904c20ac204cc5b30c4617ac32580db037a020405d85da80bf0f241e58367079e081431f86450a71014602883b9034a067401983c9079e077c1028763010a1f8c0518289056d0146028819d0772017c019812f0fc6028c04c412f825e04d606f85b0814700ac154409980be0f841e583c907be0dac1c28099025e0abc051412f8b3a16bc2cd80810177024c20e40a38c42190c324816f0102059204cc0db01be0aca028c3b9006616d404282af0ca100ce04e83df03be028c028819d0176084c0f9813503f207ec097807901320ee4019816900bf06f40e08624806701e430780330c32132402f4099825e01e405d81df07be084c09a81fb03f207cc028819d0146008404e819102fe158c2138429088e1e4c22c803302d205b40e0834d02721e1c0ab862306a60ce4312861d0c360b54276403387c6177c3ed80990b9e17b40858032825f02ec0ef83df042604d40fc812f03e601440ce80a30bea17cc0de816900fa17ea09ac12f0bf202ec31b80d70bca02ec31b80df0baa01e4051813502760f3c1e481df07be02ec109863701ae08240f98051004202741f080930fb611242648419085a090c021828902fe0e140b8835b003200dc31a8265052218e209ac3cf0792077c1ef80bb042618dc06b820901be))) (q (q (ReplayFast.packedGroup 6 0x1d7c07a41b78e3221cc33841998de60a4437b411d8e6a1ccc14d867c81df198c37382910dc900ee01d8272803b03bc11d4001803e0074000410984b6047207ac0f5021221b4337411d8ce61c7c148871a82131c44145866a820301ac23740b38cba196432d40ad842e04040f640a18142160c05680a101660424086811d0f42136c245830f10f2159208ec26507ee0b52084c10d04da02d40a7826706d102d63f68287101902ce05980a1021a1e8426d848b04fa21e42b440b3815a0284086840b059a047408487a109c6125c26d8477016602d209ec14f03d504763d084db098212e4205826505a609a2084c7a109b6130425c840b0af20c4418e88bf067e09ec28940ad815a042405080550af6211c28b40b583f607aa056c10d01420424424839f0ace043413687e1023a02a405680b50ffe1144406411d827a0dc2084c0a1021a21241ce85808143028408e83e9021a0fe426d847709c6125c24581090a890476050811d0a8a2284285411d87d2043408e83f909b6138c23b8497040d04f60ad81b6823b02842c6405587ee015409e811d064e12cc16a815c81430fa4050810d07f2138c24b84d90e8a08f2050c0a1021a06641f483f909b611dc28d84cd0b0d06660cc810d07d20fe415884da833304341f483f909b607f40cc4287816a02b43ff4199833222d42c488470a39028614380a107ee0152143c0a1023a053c46540a185b20b7c08683e907f2136c23b82bb0b120a1c0f5856f029e028215dc3e907f2136c2608477073a0aec14382be85bf02a445142d983fa02cc40841fd821a07f42c5410983d6042429742cd859a140a16ac81300a90b4e18e88bf04f60cfa158c47703d60ac40f6411d86fe0472166c31110910afe2c488c30ad90aee1ce874d063a20ac13dc14f04ba09ea15bc39f10510ac60a780a90fd9028610f80a085530b7c47242a7873a11ea151c07b08b50a1e18783fa82db0ddc0b6427d908a159a13dc1cf071e0b320fec7a109b611dc25c831d03fa0cfa137c31d10560ba41e34269861e15f2077c0ef0136049a133c0a9102d026e078809b01dd08a62a0836f0a8504ce031806100ca04cc114800484cb0c3c188851480f301e43a14261828a15bc2c8425b8cda19bc149871684af11d4240876480f3138c24b8079074a231c116425381b2037c11d425187420e742bb40818102051a0a5c14b0731091e1ce852e84870f8c16e83dc84470eb41dd410d821a088a0d4c02b0f1903e607c81a8847b22b4468822c832b04ac0ca4237873a0cf2118c489042e03cc446422586220fea0abc31b07ce055a104c0630eb907ee0a781fa840f07ac0f6814f015207ea0fec25d05b2200a0fdc81f0462218a0e7c21f0f550296052830a806708b411780330429028602d886303b6078440f8119113e0af40504109821208520e1c3f1080d07061eb880880eb01d435680830d5101d603a80770e0d06f62078240836f0b8417d41b585ca0b8c00c40958072030c1a44041812a096c02041b1866206141cb41a985ca029a03cc7430e8e22b2020c01f00f201020d2c2cb110e0b1a0d1c1a30781012617f8048825f04bc11741a1834206a41a482c5073504ee1ae879d083d02e60ba8835038a06b200ac015002202e201ec03d0686135a09cc13b02721baa0cfc07109f1014e039805283330c3c28c419589ba2012080c101045d064e17f818d8ebe1ff20c5c0ad016a00620c4c2bf0fd502de1e580b6830f077c3ee417f803a15d204ac101012905ee3af82ca82e70e541cd82d51129017e02f867e81eb219c38b40b787a20f6407a40af816e02bc1954171870209a41a283d1080505b61f8873910c221bc0e9878082d70bfc2434169843a1af20b0c4b50755055e1e1825d1172136c1da84d8828b0e741d085708283157c0d6413d84d2205209ac03b05e904be24881f4824b01141eb8364823f212c40284e3062a094a04ec841100900163b58004806b0b74404401b8646011404e8851028200d40cf801a823b09a41a5411584361af207ac2570505030600b8187031a073c44440bb86620112051c3b1075d024613782fa81030f4c1ed820280bb0c4c05582f28093099c17e404585860e6a00dc05d00c61d9c0c44005843a08f2000c0010d120c5c34e4001800a000404786910d2a06dc34781bb0d4606e434681250ca6006c103842680370004047869100361a64002869503721a340b581fc8037001434a81b70d1e06ec35181b90d1a04d43a5400580021a740378065024a194c25b8797084e008c024869705221a7c3f9869880031a7402280010d1a06e4092865304c2001434b8023052e1e12002c0050d320114000868d03720984126843f0102001434c8283069a006a040c1250ca60114144811480370114000868d0372049432982610449001634e80010d1a04943298291008a06e413087948003011400081d308d1000634e804503ae04943298169000a1a8414d806d0036062c34c80a30d460514169817b0d3607cc0d880c101ea0004251843102d9006e350804503ae006c0d2869880370d3409286530536011413080a30d460b4c05d4005808a020434c8091069a0d6435181bb023a0984092865302da006c002802300421f1434b868b09420d0c09f84710fa6058208ec1250ca6109c24d8156812301140a2817481030d6c09740458d22) (ReplayFast.packedGroup 6 0xb1442181a7077a015c052412787c206842084121816a0c1208ec3b90281046e10d88428233125c23f8423045a08bc0f5885f0ec904160a9810482171d6c3fc834a813f0f8404f40bb8e260d0c371407791c20df4202838d07a60f441c8807702ba1ecc05d8307057a1eda006c301001904161d084ea82030e840a9832c815b054c11e40098152002204dc54702561432026c5d308210036108800c803b1cdc27b811c801b10241be8553080e0f4c0568101001a007404d85290a0a086c0ef886502520132056c1c3081208341c180ad0a9213dc0db40ad8fc602b43ac8783047d040617b80fe803b00742a584070152040200ec0ab0a0a0036106821d026220e400e8241011a0032080c3d305f103b61ce884a814f0b9405340d987ca099a061c6bb08021b1205ec3770ee623540b6829f049a05a4437408b81561d8203bc855068d01c6034806100ce227c184406f8a46054c29b405b8a621802023c313018500b612d811b0e4a0a4c33b4009843e016c00481ce801b10241c1804b001a00b409380ec804b0e243a4401f854213da003c06303920d8a000c0070cca0004144801e80031bdc00086f5004a1bc400386650e42109c24c82b8804b1be4023824d04fe236c27b808b0da6009406880070cca1bdc03e86fd069a1b2c038806f0dda06ec20e86ef03e60402038c0070cca01f437e80010dd221340df8161088501be04586d30dde01a411a87df033606740854047808e001e04580070da5011e3328199003f036435b801f07261bda000c6f7008e01bc37b80010de60b44038806d02421bba038c6f90dee000437982d10ebe0a9437781d502f9000600086f1000e19943908431095e01f400080bd0de1009606c86b701260462003c0e30df1000637c80d90d6e0b14353818b0de61bdc0128077020a1b4c07186650332000421380d1000e1b2a012c6f9004a1bdc0718046804b036435b80250cca05fc038418b853e1d7a0bfc6f70cca1e7c378828903320a6c37d84f706f2064c182407182fe01c426740d98df21bdc06c8046830f095c0f6417d905e0efa08cc0d10d95022e18b86f680df1bdc032806100c60c5c369808b0fee199435381190dee01bc3e0817e82331be40be806502321fcc37841198dee0a5c08c866482fb066437b81198116011e18b86d2801304640be821880070d5402388590012000c3978278830b1b7432d82910dbd05ce0af85310c1905a6190837707e223743c0806b03a609fc39c414b88ee133209fc36f078a1dd4422877f084201fc0df84648193043442240ad81161d62021c49708fe123405640018002010a053c0c9014d03161bf80c506921f8c1de40c58eb60ef2057c13307c60b740b48801014202bc09f88f4815f04cc0b480a105ba20041ec832b015e031209fc26311ad04ce19483ad10d504b63af84f7058d04961ab882c817b0a2c16b4007888e126c00380bc82370a6c1478674822f0a0c38c410b839a1eb40d7410985a205ca03cc13f00f1028e05183ba820f1484055859481370e8404d40ff861e152a07cc1530a5d02061f983df010207fa026c0f903de053c0d981ab009a05f40838453042903e623a847d0912115410a810702fa01340d740c5818a03e204dc1530135030604280998132012a041c085059d01e647688330779015e0338069076d00de03c80370666020c02d821f10c6015c3da408380561d5203cc083000a0dbc19980a106da088c11480790a71020e19980ff0a92001405083f70426030416182cb0d5e02141c2808281ff0fdc0028213014208843878221024a1c3202bc057114903de0fd82c68163039406f881e81371db420d408382960422002c00502d200da02cc08300f619ba002c037026200dc002805b022e077c125874f109d00160028131006d008643f806c800b00dc002875301ed001601b802102661e8c10e809b0ea60fdc00283b30776231422082bd05960c340918305021603aa010c0370ea6016410e83330ea200840de823b01ee2072010c751043a057c11580ff023602c447580db04a6008208dc101046623e2058c0050ea60af4183409b8162046a028c0510bed016601b87531011008630585fd0b6200840964045802e229a01bc18501420b0c3fe81850142026c01b80590382011204dc09b030a00d4050409b806e061405082c30ece0b2c0d28089010e0f041fb8213013500de0c280a106660b0c3b382cb006e09cc1718808830b04343d08187030a086c27081df0315061e0798231030a1e8426d848b046e1eec0a7818702fa085211bc847022a15fa118c0f30a15061607981850f42136c23b84d9105213341188572830b03cc3d084db09720ccc2808871108a1442022c045101206140da405980b209ac42840f38f42136c24580f283430c8c0d0418b8ff60e9411b40f18316205a04fc09f0129030e05582f110ed026e15682ab01e2026c061419f8f5e067a134c2ab0609099e2c283ef0b2d085e051839681e7085c0798214824b0aac3b340f382fa03cc09241fd83fa195207dc82d0775029e07d80a684cb01ac458423d898a12c4177848f05d9030619780c10479096e33d872d05221ca20a5c28110ae1e6c035814a8033062400c423d85820e6a0fec1fd0d65047608e823d052a0a5c341423d8d020a6439e4207864e0d220fec2910d6106660cc866483f7)) (q (ReplayFast.packedGroup 6 0xa0c21980010e2e091441840bd833e19ba05cc8cf001102d6180800880a3002400c854c801b002400688af00a214142a5805d005602be0298552813f0d0404f40a791c20022006c00d0011029619a81f081471c8c39380490cf102863b98008813b141c454854081130e0c00440538032002201bc089006e014c3374089811219ca04dc3ed025d025632b86c7006e1b0a048c7130cde012438b406980d20194084408b882a10ca044c0470e3d020e14e854880ab0a2c2a44053851e1522024c28d0a91011e148854880870a5c2a4403785261522019c2990a91009607b854880431b5c20086dc803b00742a440098ab200242a9880509b611dc09e80b500aa141440284e309b6211c021853d0112153c15b811b0a4d0026004880509b600cc08684b9067e097423b81ed0152205c07f4009900a136c044848b08ee00840048049006e201426d847703da02a4010810d0972122c0448033081600240ab802507ea0c4428f4033900a136c24584770042002401980ed0112142a019c0ed0112201426d8477021a00840c8804703d6164c0a88115006614fa024c54f0296142a010c021100a136c23b808901f207aa010c3e50042043440284db097221c41ce833300a20894280402585ba205c154809104ba07a4041833a80430084064810d0092143c3ba8053004a047a024c80509b611dc0f581950a4900864078477021a201426c8089009203240458095073a008204ac049101e03fc261408b828a15c429e84c307ca09ba024c0c9015e0224086880f01160ccc128804904c1022e25c808b04ba205c054886881170cfc46c4089821a03ca041c319048501f617380fe80bf017c1598548801307ac0f6814f0011000e001814680db000c3aa405b8006118a02bc003082101460018750809b03d42a44039862a0802010c02103d500ce3d084e3092e1dd41e2822d0e9206fc03f843c8057097c2a4402189c6125c26d848b0065006e02b8076800f132c222400580fe1192001c003029e0f7c04e855880070f7c00183c106da0f841f185530ab2152c0238505108a218c29440038006008400d8003000e1d7c002817a800f000c1ef83e3000e000c2a483df07c60a44182864880430234060401b80060f7c1f183050b61001e1828642800b1354163400380060134105803900a1000e003800300b60dec0bc400380da013400382890772022c15280050416000a002c007009a01b404582a507720a2400280038b52000431580030c65001603e83df01b2001c02683e101160f8c134802b03c6016c207823301be020c002802111d6006a041c3e102be0f7c298860280db001c157806d0c5d01f61bd800680db01341198007055e18da02dc1dd009b001c02683df06da075c1f0802b02be026c02d880b110a14c202dc60103f2180a026c02b00b6026c0f283c9079e13c4026405b87920f3c0e3809b009b044431b40398072016c0e381c501360f241e780ce807308e4003804d007216a2026c2af0c5d00e6098823905120f8420783e300da18043c7815f112200e42df819101fa01343d881030bdd01b611a8239000e0a241e483cf081e0f7c1f1862f04d20a9412980d10c5218ac316804d0bc6080c122807d012609643f48001069a224a02dc02b0ee1001e1448007011201b4046808f056a078c04d81f300560f841ef815f0a62016c2d185f101be035c041406d811201b4044800707be06a404a802b0ad61efc3e688cd031e158204ac02b012902261f283fd09b6122c1e684790611001e00380a30446154427682c6800f001c08686310c9e03942ff4007800e01b61f083df005614c40af805b0466180a003c16f000e022416787f307c20f7c015806d02be0282036c08f1131001e0b781a907960f2403680070f6d028e034806501450286298860880b70f841ef815f00b5026e0d483df0426089c313409587c20f7c0b9408b8c5e08cc31b40838bba13a42e640778232103202bc40d08fe130c27d848307d60c6c22e88ad03da07dc2688757012e0ea4440405387ca201426d8477021a07ac3ba8749027e05440a6404987ca04fa016c3130115006e1fe84db08ee07ac28084cd0092153200cc019042201da00cc37d1192006c00c837d017a05c407d810b0f1a089c016854880370df41e0401980360f5c183801b06420c8c00c84571181006e00c8347034613ba00cc05706fa046c029814f0036239c1a1815902b60dfc1b6818901e2006404181e9036a0da418280a9014e0c1c15e88ef04121fdc16740718f520b2202bc37d0236163c029814f03d611dc249822f06fa239c08d809a8037239c1be811b00a6053c00d80a1013608042a3401b91ce014c1a1801a80a70dd402b8053040e043c03887e306fe014c00b837505060df402b80b50242043c038811b07720c9c09b801311ce0db419980a50596025415e8191018a03fc3e780c70f2202e42aa40c58d6a1cec342873f05221fba05cc6bf0e060e9c1d48181020e11ac1d18848814b014c1ba8057021e01c40cd884280e306b40c183bd116e0b2a029c057059e0df402b837f02420dd405c833303220d0413884f7021e050c08e80c5014a066c16582bd036a1f3c038854903fa03bc0c28027027210dc02940a580ae043c08e83bc80af0dfc1ba8057069202dc02b837f010a0df4090805f0a91015e09388e706ea) (ReplayFast.packedGroup 6 0x180190002022400780af00f2011400280068003014c00e813300120004005800f0aba160400c800300ee0e7c2954001803a028400080108013004403680090056004c005800c8027002c00e81330032004c001824700ed002600a801d02660064004800f073a005c005801a803b000c2ad8011001e000c002c53900da0012004c0090a9d005e0048532802b00242a640118022141c004854b015622a400c40118032004400780078012000c2a585090a7202ac00340118012152c00480ff026600ac00880150a1602ac017802c802b0e7401685048023002407f84bb00ba142a001c017002200540298003001e14da001c053000622b427d8477099a01b42834017801200441f5800300a600f4295800f0a6e13fc3bb819701fe109200ac00900a20046004854b00060fac008800f00fa0414291806d0a06052c27d84128027003c29a401180060c6c009801100321ddc003833705d6006a009c31b02020064294800700da010a008c003098e13f2005c00901fd001e0f6818708ea11dc3a28493115a08b41178003037601fc42f8007054e0eaa004c00f02d602d40118819031a00540104005806e14b41d081530072006a001c8070112201c0078009000a00fc0018023004100161a6800b074e001400780108013201c044834d074e00140078009002300a429d400980a60e941d38005100e003c004800b0022008c1a683a50a7601bc0d8867502ee009a008c003077a1f8c01180168013201c0048089074e0014403800f002214ec029815f00060e940d888210046028a008c003003900260078807001200141d383a900ea000c0098011003e021436886c90d4a01cc05f4013869a00943a0817702f205240098067042e160a014c285016e01a2013c3550ccd009632f83550cc1001600280ae80170e94038400580320ea41f58025000a0d44014400580320fac012831b074e0ea40188167004e07dc00284f3045a0554249847709a607b404b800b0aae0b6c01a854a800b00641f58025075200c401381f7000a119403d822f092611dc0f6831b09a6025c100883f092a12940aa835502ce0e94005824900e2020a013c485092a009c117403187d600a604d81f5090a1254013c0050459009618d88c3020211d41a888bc800302c4000401f81a6000200ac0db000100460708000801f01640004009809a0002001c0330003029c008804f025a000c008802701a20004008804f014a002400740038022013c0138025000200440278027014a02d4024800301d2005402b81130022013c013800301d20b2c12780530269000e00080290006007c3cc81fe8007079c1ed8049000623b43e4402980020124102820303a20252013c001002203540278085004e02040318098804f022c008804f0181007e000801101a200a2000c0010022048c06880cd01aa008c33486cf0d72010436a400d874202b2000c0a70022013c006802700a6015c036815f0046003c3f38001012200ec00f40018002008c00687050dc206e409d86ab00b6044c0744027802202d40278053004d003600880b500a600c402380ff0a96003401582f2808f152c021c0ab0a0900c60278010803f1c240238668803b00743eb4011814202e40358031009200441de8125001e1c6400f80550e2a1d643c1870c802301ac05c800f003e02343fc804b0e2a004402a811680771e6c27382c6803f010c01d801f0e31010e38a80430ce100ee0238670805302540ff40218e5619e40238726803b00743c180290db5007602480590061005e393872b00aa1c8a009c0a1003a028403280170502004c02980208027024c009402187aa017a009c0610142019400980cb002e0a0401480eb01520084004c31706da02cc02380088053028404382cb00c6019404783bd05860eda00ac015013e00ea010c029001e016406f80230e550036006809c8013008400440b381660022052c8c9001102060408008812b003447440938ef60022048c00d0ad5022e00684f080f3100c00440758ede0022038c779001101ae204800880b3083c004404f86060022026c3ff001101261f98008808b0fc4004403d801a150201bc00d0a8500ce20080088063101c004402f866e0292014c00900520c0c3624029801200a406186c68053003c017836d0052093446d83ba80530db40078029012900be36080330cae00a607386c4804700341104019801a14fa007c009107a003c0148716801f0034004871d0ebe00bc0188001001e0c0400c806b00ca1f5c33788c9007a1c4c01182a300e21c1a017c00d0032099438540298012003c00c80650fae19bc0a7871d060209d401b8049012202ec27a401980120064004800f0e3a0c0427a804502be1c4c13f81910e2e013412280d501ba0214071802f0d9a1aec35686d902c6024c014831f026e022a018c009001e238403c400f80120064371800f0aa6054c2944027810a0b3c0188276801f1b8c38e8191001e1c1c01386ad00ea06b40cf866f01aa037407186cd0d761b643f8804f03e610e40e58471000206e40ec402783220214004866f04aa10bc238805911c205940ec86ff037220d4000400f801e1ab400481a709dd003e00481910dc61c7401388e103c2076c05e80d501ba038c3fc804b0d9a1aec36c8713001e0044049831f02ea))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12977 : (runProg 6 (evenMask 217) (s12977,get4 s12977 0) p12977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h44 h47 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u63 (R u48 (R u47 Z2404 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2407 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2409 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2411 47) 48) 63)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4153 u20 20) u43 43) u84 84) u107 107)
  have u67 := (R (R (R (R Z4154 u20 20) u43 43) u84 84) u107 107)
  have u5 := (R (R (R (R Z4155 u20 20) u43 43) u84 84) u107 107)
  have u69 := (R (R (R (R Z4156 u20 20) u43 43) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z5079 u20 20) u43 43) u84 84) u90 90) u107 107)
  have u29 := (R (R (R (R (R Z5106 u20 20) u43 43) u84 84) u93 93) u107 107)
  have u109 := (R (R (R (R (R Z5157 u20 20) u43 43) u45 45) u84 84) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12977 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1389,Z3117,(R Z6362 u28 28)⟩,⟨(R u7 Z343 7),(R Z1814 u67 67),Z3572,(R (R Z6874 u44 44) u104 104)⟩,⟨Z653,(R u76 Z2284 76),(R (R Z4904 u20 20) u84 84),(R (R Z7648 u28 28) u44 44)⟩,⟨(R Z1046 u5 5),Z2706,(R (R Z5475 u43 43) u107 107),(R Z1046 u5 5)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1601 u93 93) u127 127),Z3333,(R Z6478 u44 44)⟩,⟨(R u65 Z422 65),Z1847,Z3649,Z6899⟩,⟨(R u71 Z739 71),(R u121 Z2535 121),Z5052,(R (R Z7764 u28 28) u44 44)⟩,⟨Z1110,(R u62 Z2790 62),Z5970,Z1110⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z1658 u128 128),Z3386,(R Z6634 u104 104)⟩,⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R u102 Z1903 102),Z3803,(R Z7147 u104 104)⟩,⟨(R u65 Z843 65),Z2589,(R (R Z5121 u20 20) u84 84),(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6066 u31 31),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u102 Z1739 102),Z3501,Z6799⟩,⟨(R u76 Z589 76),(R u121 Z2119 121),Z3862,(R (R Z7522 u28 28) u31 31)⟩,⟨(R Z913 u84 84),Z2660,(R (R Z5185 u20 20) u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z1224 120),(R u126 (R u121 Z2996 121) 126),Z6186,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1393,(R Z3123 u128 128),(R Z6382 u104 104)⟩,⟨(R u71 Z363 71),Z1818,Z3589,Z6886⟩,⟨Z681,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R Z4916 u20 20) u84 84),(R (R Z7734 u28 28) u31 31)⟩,⟨(R Z1072 u69 69),Z2723,Z5611,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1605 u93 93) u127 127),Z3352,(R Z6538 u28 28)⟩,⟨Z440,Z1854,Z3665,(R Z6982 u28 28)⟩,⟨Z758,(R u121 Z2544 121),(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107),(R Z7780 u31 31)⟩,⟨Z1119,(R u63 Z2843 63),(R Z5990 u28 28),Z1119⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R u1 Z1668 1),Z3424,(R (R Z6674 u44 44) u104 104)⟩,⟨Z531,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3823,(R Z7211 u44 44)⟩,⟨(R u65 Z853 65),(R Z2611 u118 118),(R (R (R (R Z5129 u20 20) u43 43) u84 84) u107 107),(R u65 Z853 65)⟩,⟨(R u71 Z1165 71),(R u121 Z2949 121),(R Z6086 u44 44),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u102 Z1750 102),Z3519,(R (R Z6839 u28 28) u31 31)⟩,⟨(R u76 Z593 76),Z2141,Z3873,(R Z7568 u28 28)⟩,⟨(R (R Z938 u3 3) u20 20),Z2664,Z5216,(R (R Z938 u3 3) u20 20)⟩,⟨(R u121 Z1277 121),(R u57 Z3022 57),(R Z6218 u44 44),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u76 Z1439 76),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z6410 u28 28)⟩,⟨Z387,Z1825,Z3614,Z6890⟩,⟨Z692,(R u62 (R u48 Z2364 48) 62),Z4933,(R Z7741 u28 28)⟩,⟨Z1076,(R Z2745 u61 61),Z5639,Z1076⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3359,(R Z6562 u28 28)⟩,⟨(R u76 Z477 76),(R Z1865 u104 104),Z3713,(R Z7018 u44 44)⟩,⟨(R u76 Z796 76),(R u121 Z2551 121),(R (R Z5071 u20 20) u84 84),(R Z7799 u44 44)⟩,⟨(R Z1127 u118 118),(R u120 Z2855 120),(R Z6014 u44 44),(R Z1127 u118 118)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u65 Z1694 65),Z3443,(R Z6698 u44 44)⟩,⟨(R u76 Z579 76),(R u71 Z2016 71),Z3833,(R Z7407 u44 44)⟩,⟨(R u26 Z873 26),Z2620,(R (R Z5155 u20 20) u84 84),(R u26 Z873 26)⟩,⟨(R u71 Z1172 71),(R u121 Z2955 121),Z6122,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u102 Z1757 102),Z3550,(R (R Z6844 u28 28) u44 44)⟩,⟨(R u76 Z598 76),(R (R Z2159 u44 44) u58 58),Z3877,(R Z7589 u28 28)⟩,⟨Z958,Z2674,Z5243,Z958⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z3046 121),Z6294,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z3319,Z6446⟩,⟨(R u1 Z398 1),Z1834,Z3620,Z6894⟩,⟨(R Z703 u110 110),Z2507,Z4981,(R (R Z7750 u28 28) u44 44)⟩,⟨Z1103,(R (R Z2769 u118 118) u125 125),Z5954,Z1103⟩⟩,⟨⟨(R u65 Z69 65),Z1649,Z3378,Z6602⟩,⟨(R Z491 u90 90),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),Z3776,(R (R Z7128 u28 28) u31 31)⟩,⟨(R u1 Z814 1),Z2576,(R (R Z5097 u20 20) u84 84),(R Z7828 u44 44)⟩,⟨(R u7 Z1135 7),(R u120 Z2911 120),Z6034,(R u7 Z1135 7)⟩⟩,⟨⟨(R u102 Z292 102),(R u65 Z1701 65),Z3489,(R Z6783 u28 28)⟩,⟨(R u76 Z585 76),Z2083,Z3858,(R (R Z7448 u28 28) u104 104)⟩,⟨Z897,Z2646,(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107),Z897⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2962 121),(R Z6154 u44 44),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1788 u3 3) u39 39),Z3566,(R (R Z6852 u31 31) u44 44)⟩,⟨(R u109 Z632 109),(R Z2185 u110 110),Z3881,(R (R Z7593 u28 28) u44 44)⟩,⟨(R (R Z968 u67 67) u84 84),(R u120 Z2697 120),Z5437,(R (R Z968 u67 67) u84 84)⟩,⟨Z1372,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6314 u31 31),Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1390,(R Z3118 u128 128),(R Z6366 u31 31)⟩,⟨(R u7 Z344 7),(R (R Z1815 u67 67) u107 107),Z3574,(R Z6879 u44 44)⟩,⟨Z657,(R u76 Z2288 76),(R (R Z4906 u20 20) u84 84),(R (R Z7656 u31 31) u44 44)⟩,⟨Z1050,(R u120 Z2709 120),(R (R Z5477 u43 43) u107 107),Z1050⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1602 u93 93) u127 127),Z3339,Z6486⟩,⟨(R u65 Z424 65),Z1848,Z3651,Z6900⟩,⟨(R u71 Z742 71),(R u121 Z2538 121),(R (R Z5058 u20 20) u84 84),(R (R Z7772 u31 31) u44 44)⟩,⟨Z1113,(R (R Z2795 u38 38) u56 56),Z5974,Z1113⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1659,Z3388,(R Z6638 u44 44)⟩,⟨(R u76 Z520 76),(R u109 (R u102 Z1905 102) 109),Z3806,(R Z7153 u104 104)⟩,⟨(R u65 Z845 65),Z2602,(R (R Z5122 u20 20) u84 84),(R u65 Z845 65)⟩,⟨(R u71 Z1158 71),(R u57 Z2940 57),Z6070,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u102 Z1743 102),Z3503,(R Z6802 u44 44)⟩,⟨(R u76 Z590 76),(R u121 (R u109 Z2126 109) 121),Z3864,(R (R Z7526 u28 28) u104 104)⟩,⟨(R (R Z914 u84 84) u90 90),Z2661,(R (R Z5188 u20 20) u84 84),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 Z1228 120),(R u126 (R u121 Z2997 121) 126),(R Z6194 u28 28),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u76 Z1426 76),(R u62 Z3191 62),(R Z6386 u44 44)⟩,⟨(R u71 Z365 71),Z1819,Z3591,Z6887⟩,⟨Z683,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R Z4917 u20 20) u84 84),(R (R (R Z7736 u28 28) u31 31) u104 104)⟩,⟨(R (R Z1073 u69 69) u93 93),Z2735,(R (R Z5619 u43 43) u107 107),(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z62 65),Z1606,Z3353,(R Z6542 u28 28)⟩,⟨(R u26 Z459 26),Z1858,Z3689,(R (R Z6992 u28 28) u31 31)⟩,⟨(R u48 Z774 48),(R u121 Z2547 121),(R (R Z5067 u20 20) u84 84),(R (R (R Z7787 u31 31) u44 44) u104 104)⟩,⟨(R Z1124 u118 118),(R (R Z2848 u39 39) u56 56),Z5998,(R Z1124 u118 118)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u1 Z1672 1),Z3425,(R Z6682 u104 104)⟩,⟨(R (R Z545 u67 67) u107 107),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3824,(R Z7217 u28 28)⟩,⟨(R u65 Z856 65),(R Z2612 u118 118),(R (R (R (R Z5148 u20 20) u43 43) u84 84) u107 107),(R u65 Z856 65)⟩,⟨(R u71 Z1167 71),(R u121 Z2951 121),Z6098,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u102 Z1751 102),Z3525,(R Z6840 u28 28)⟩,⟨(R u76 Z594 76),Z2143,Z3874,(R Z7574 u44 44)⟩,⟨(R (R Z940 u3 3) u20 20),Z2665,Z5235,(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u63 (R u57 Z3029 57) 63),Z6226,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1442 u84 84) u90 90),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6422⟩,⟨(R u1 Z389 1),Z1828,Z3615,(R Z6891 u28 28)⟩,⟨Z695,(R u62 Z2367 62),Z4953,(R (R Z7743 u28 28) u104 104)⟩,⟨Z1077,Z2761,(R (R Z5757 u43 43) u107 107),Z1077⟩⟩,⟨⟨(R u65 Z66 65),Z1637,Z3372,(R Z6566 u28 28)⟩,⟨(R u76 Z479 76),(R Z1866 u104 104),Z3715,(R (R Z7027 u44 44) u104 104)⟩,⟨Z798,Z2560,(R (R Z5092 u20 20) u84 84),(R (R Z7808 u44 44) u104 104)⟩,⟨(R Z1128 u118 118),(R u120 Z2857 120),Z6022,(R Z1128 u118 118)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R u65 Z1695 65),Z3451,Z6713⟩,⟨(R u76 Z580 76),(R u71 Z2019 71),Z3835,(R Z7413 u28 28)⟩,⟨(R u26 Z882 26),Z2623,(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107),(R u26 Z882 26)⟩,⟨(R u71 Z1174 71),(R u121 Z2956 121),(R Z6130 u28 28),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1762,Z3551,(R Z6846 u28 28)⟩,⟨Z599,(R (R Z2162 u44 44) u58 58),Z3878,(R Z7590 u28 28)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z2689 u20 20) u56 56),Z5273,(R (R Z964 u67 67) u84 84)⟩,⟨Z1341,(R u121 Z3048 121),Z6298,Z1341⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z1541 126),Z3323,Z6462⟩,⟨(R u65 Z415 65),Z1837,Z3642,Z6895⟩,⟨(R Z704 u110 110),(R u57 Z2509 57),(R (R Z4982 u43 43) u107 107),(R Z7752 u28 28)⟩,⟨Z1104,(R (R Z2770 u118 118) u125 125),Z5958,Z1104⟩⟩,⟨⟨(R u65 Z70 65),(R Z1655 u128 128),Z3382,(R Z6610 u104 104)⟩,⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z1894 u5 5) u38 38) u39 39),Z3778,(R (R Z7132 u28 28) u104 104)⟩,⟨(R u1 Z817 1),(R Z2581 u58 58),(R (R Z5098 u20 20) u84 84),(R Z7829 u44 44)⟩,⟨(R u7 Z1139 7),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6042,(R u7 Z1139 7)⟩⟩,⟨⟨(R u102 Z293 102),(R u65 Z1704 65),Z3491,(R Z6789 u44 44)⟩,⟨(R u76 Z586 76),(R u57 Z2091 57),Z3859,(R (R Z7457 u31 31) u44 44)⟩,⟨Z909,Z2649,(R (R Z5178 u20 20) u84 84),Z909⟩,⟨(R u120 Z1212 120),(R u121 Z2963 121),Z6162,(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1790 u3 3) u39 39) u43 43),Z3568,(R Z6854 u31 31)⟩,⟨(R u109 Z638 109),(R Z2187 u110 110),Z3882,(R Z7595 u28 28)⟩,⟨(R Z969 u67 67),(R u120 Z2698 120),(R (R Z5464 u43 43) u107 107),(R Z969 u67 67)⟩,⟨Z1373,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6330 u104 104),Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1391,(R Z3119 u128 128),Z6370⟩,⟨(R u71 Z361 71),(R (R Z1816 u67 67) u107 107),Z3575,(R Z6880 u44 44)⟩,⟨Z663,(R (R Z2289 u107 107) u112 112),(R (R (R (R Z4912 u20 20) u43 43) u84 84) u107 107),(R (R Z7688 u28 28) u31 31)⟩,⟨Z1056,(R Z2716 u84 84),(R (R Z5479 u43 43) u107 107),Z1056⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1603 u93 93) u127 127),Z3341,Z6490⟩,⟨(R u65 Z431 65),Z1852,Z3654,(R Z6955 u44 44)⟩,⟨(R u71 Z745 71),(R u121 Z2541 121),(R (R Z5060 u20 20) u84 84),(R (R Z7777 u31 31) u104 104)⟩,⟨Z1114,Z2825,Z5978,Z1114⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u1 Z1663 1),Z3390,Z6646⟩,⟨(R u76 Z522 76),(R u102 Z1957 102),Z3817,(R (R Z7163 u44 44) u104 104)⟩,⟨(R u65 Z849 65),(R Z2607 u118 118),(R (R Z5123 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),(R u57 Z2945 57),Z6074,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u102 Z1744 102),Z3505,(R Z6808 u28 28)⟩,⟨(R u76 Z591 76),(R u121 (R u109 Z2128 109) 121),Z3866,(R Z7548 u44 44)⟩,⟨(R (R Z916 u84 84) u90 90),Z2662,Z5212,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1229 u84 84),(R u63 (R u57 Z3019 57) 63),(R Z6198 u31 31),(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1427,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6394⟩,⟨(R u71 Z366 71),Z1822,Z3596,Z6888⟩,⟨Z684,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z4919 u20 20) u84 84),(R (R (R Z7737 u28 28) u31 31) u44 44)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z2741 u61 61),(R (R Z5621 u43 43) u107 107),(R (R Z1074 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3355,(R (R Z6550 u28 28) u104 104)⟩,⟨(R u76 Z470 76),Z1860,Z3691,(R (R Z6996 u28 28) u104 104)⟩,⟨(R (R Z779 u12 12) u15 15),(R u121 Z2548 121),(R (R Z5068 u20 20) u84 84),(R (R Z7789 u31 31) u104 104)⟩,⟨(R Z1125 u118 118),(R u120 Z2852 120),Z6002,(R Z1125 u118 118)⟩⟩,⟨⟨Z247,(R u65 Z1689 65),Z3427,(R Z6686 u104 104)⟩,⟨(R u76 Z576 76),(R (R (R u102 Z1975 102) u110 110) u118 118),Z3825,(R (R Z7252 u28 28) u104 104)⟩,⟨Z859,Z2613,(R (R Z5151 u20 20) u84 84),Z859⟩,⟨(R u71 Z1169 71),(R u121 Z2952 121),Z6114,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u102 Z1755 102),Z3545,(R Z6841 u28 28)⟩,⟨(R u76 Z595 76),Z2145,Z3875,(R Z7578 u28 28)⟩,⟨(R (R Z941 u3 3) u20 20),Z2666,Z5237,(R (R Z941 u3 3) u20 20)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u63 (R u57 Z3031 57) 63),Z6242,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u31 31) u61 61),Z3317,(R Z6430 u104 104)⟩,⟨(R u1 Z392 1),Z1830,Z3616,(R Z6892 u31 31)⟩,⟨(R Z701 u110 110),(R u48 (R u47 Z2458 47) 48),Z4956,(R (R Z7744 u28 28) u44 44)⟩,⟨Z1088,(R (R Z2766 u118 118) u125 125),Z5784,Z1088⟩⟩,⟨⟨(R u65 Z67 65),Z1640,Z3373,(R (R Z6582 u31 31) u104 104)⟩,⟨(R u76 Z481 76),(R Z1869 u104 104),Z3756,(R Z7033 u44 44)⟩,⟨(R Z808 u112 112),Z2572,(R (R (R (R Z5093 u20 20) u43 43) u84 84) u107 107),(R Z7813 u44 44)⟩,⟨Z1129,(R u120 Z2858 120),Z6026,Z1129⟩⟩,⟨⟨(R u102 Z288 102),(R u65 Z1698 65),Z3456,(R Z6727 u44 44)⟩,⟨(R u76 Z581 76),(R u71 Z2022 71),Z3837,(R (R Z7444 u28 28) u31 31)⟩,⟨(R u26 Z884 26),Z2632,(R (R (R (R Z5160 u20 20) u43 43) u84 84) u107 107),(R u26 Z884 26)⟩,⟨(R u71 Z1175 71),(R u121 Z2957 121),(R Z6134 u31 31),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1765,Z3563,(R Z6849 u31 31)⟩,⟨(R (R (R Z621 u5 5) u15 15) u45 45),Z2177,Z3879,(R Z7591 u28 28)⟩,⟨(R (R Z966 u67 67) u84 84),(R u120 Z2693 120),(R (R Z5283 u43 43) u107 107),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u31 31),(R u121 Z3059 121),Z6302,(R (R (R Z1363 u25 25) u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z1542 126),Z3324,Z6466⟩,⟨(R u65 Z418 65),Z1841,Z3645,(R Z6896 u104 104)⟩,⟨(R u71 Z733 71),(R u57 Z2512 57),Z4985,(R (R (R Z7759 u28 28) u44 44) u104 104)⟩,⟨Z1105,(R u62 Z2777 62),Z5962,Z1105⟩⟩,⟨⟨(R u65 Z71 65),(R Z1656 u128 128),Z3384,(R Z6614 u44 44)⟩,⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R u109 (R u102 Z1899 102) 109),Z3780,(R (R Z7133 u28 28) u44 44)⟩,⟨(R u1 Z823 1),(R Z2582 u58 58),(R (R Z5117 u20 20) u84 84),(R (R Z7844 u44 44) u104 104)⟩,⟨(R u7 Z1141 7),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6050,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z294 u69 69),Z1712,Z3498,Z6791⟩,⟨(R u76 Z587 76),(R u121 (R u109 Z2115 109) 121),Z3860,(R Z7470 u44 44)⟩,⟨(R (R Z911 u84 84) u90 90),Z2656,(R (R Z5179 u20 20) u84 84),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z1217 120),(R (R u121 Z2964 121) u125 125),Z6178,(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z341 7),Z1803,Z3569,(R Z6859 u44 44)⟩,⟨(R (R Z646 u69 69) u93 93),(R Z2188 u110 110),Z3883,(R Z7596 u28 28)⟩,⟨Z1023,(R u120 Z2703 120),Z5467,Z1023⟩,⟨Z1375,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6334 u44 44),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1392,(R Z3120 u128 128),Z6374⟩,⟨(R u71 Z362 71),(R (R Z1817 u67 67) u107 107),Z3579,Z6884⟩,⟨(R Z678 u30 30),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R Z4915 u20 20) u84 84),(R (R Z7692 u28 28) u104 104)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2719,(R (R Z5608 u43 43) u107 107),(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1604 u127 127),Z3351,(R (R Z6534 u28 28) u31 31)⟩,⟨Z436,Z1853,Z3661,(R Z6961 u28 28)⟩,⟨(R u71 Z748 71),(R u121 Z2542 121),(R (R Z5063 u20 20) u84 84),(R (R Z7778 u31 31) u44 44)⟩,⟨Z1116,(R u63 Z2836 63),Z5982,Z1116⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R u1 Z1666 1),Z3422,Z6650⟩,⟨(R u76 Z525 76),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3818,(R Z7165 u104 104)⟩,⟨(R u65 Z851 65),(R Z2608 u118 118),(R (R Z5125 u20 20) u84 84),(R u65 Z851 65)⟩,⟨(R u71 Z1163 71),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6082 u104 104),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u102 Z1749 102),Z3506,(R Z6809 u31 31)⟩,⟨(R u76 Z592 76),Z2136,Z3868,(R (R Z7557 u44 44) u104 104)⟩,⟨Z932,Z2663,(R (R Z5213 u43 43) u107 107),Z932⟩,⟨(R u121 Z1276 121),(R u57 Z3020 57),(R Z6214 u104 104),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u76 Z1430 76),(R u126 Z3206 126),Z6402⟩,⟨(R u71 Z368 71),Z1824,Z3613,Z6889⟩,⟨Z686,(R u62 (R u48 Z2360 48) 62),Z4924,(R (R Z7739 u28 28) u31 31)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2744 u61 61),(R (R Z5623 u43 43) u107 107),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3357,(R (R Z6554 u28 28) u44 44)⟩,⟨Z473,Z1864,Z3696,(R (R Z6997 u28 28) u44 44)⟩,⟨(R u76 Z785 76),(R u121 Z2550 121),(R (R Z5069 u20 20) u84 84),(R (R Z7792 u31 31) u44 44)⟩,⟨(R Z1126 u118 118),(R u120 Z2854 120),(R Z6010 u104 104),(R Z1126 u118 118)⟩⟩,⟨⟨(R Z268 u5 5),(R u65 Z1692 65),Z3430,(R Z6694 u44 44)⟩,⟨(R u76 Z578 76),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3830,(R (R Z7353 u28 28) u31 31)⟩,⟨Z864,Z2619,(R (R Z5153 u20 20) u84 84),Z864⟩,⟨(R u71 Z1171 71),(R u121 Z2953 121),Z6118,(R u71 Z1171 71)⟩⟩,⟨⟨Z334,(R u102 Z1756 102),Z3546,(R (R Z6843 u28 28) u104 104)⟩,⟨(R u76 Z597 76),(R (R Z2157 u44 44) u58 58),Z3876,(R (R Z7588 u28 28) u31 31)⟩,⟨(R Z943 u3 3),Z2668,Z5241,(R Z943 u3 3)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u57 Z3033 57),(R Z6254 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u31 31) u61 61),Z3318,(R Z6434 u44 44)⟩,⟨(R u1 Z396 1),Z1831,Z3619,Z6893⟩,⟨(R Z702 u110 110),(R u48 (R u47 Z2463 47) 48),(R (R Z4957 u43 43) u107 107),(R (R Z7749 u28 28) u104 104)⟩,⟨Z1089,(R (R Z2767 u118 118) u125 125),(R (R Z5809 u43 43) u107 107),Z1089⟩⟩,⟨⟨(R u65 Z68 65),Z1643,Z3375,(R (R Z6586 u31 31) u44 44)⟩,⟨Z484,Z1871,Z3763,(R Z7097 u28 28)⟩,⟨Z811,Z2573,(R (R Z5096 u20 20) u84 84),(R (R Z7823 u44 44) u104 104)⟩,⟨(R u7 Z1132 7),(R Z2877 u127 127),Z6030,(R u7 Z1132 7)⟩⟩,⟨⟨(R u102 Z291 102),(R u65 Z1700 65),Z3471,(R Z6743 u104 104)⟩,⟨(R u76 Z582 76),(R (R (R Z2053 u38 38) u39 39) u56 56),Z3854,(R Z7446 u28 28)⟩,⟨(R Z887 u20 20),Z2645,(R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107),(R Z887 u20 20)⟩,⟨Z1182,(R u121 Z2961 121),(R Z6150 u104 104),Z1182⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1787 u3 3) u39 39) u43 43),Z3564,(R (R Z6851 u31 31) u104 104)⟩,⟨(R u109 Z629 109),(R Z2183 u110 110),Z3880,(R (R Z7592 u28 28) u104 104)⟩,⟨(R (R Z967 u67 67) u84 84),Z2694,Z5303,(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u31 31),Z3071,(R Z6310 u28 28),(R (R (R Z1364 u25 25) u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z1546 126),Z3326,(R Z6474 u104 104)⟩,⟨(R u65 Z421 65),Z1846,Z3647,(R Z6897 u44 44)⟩,⟨(R u71 Z736 71),(R u57 Z2518 57),Z5047,(R (R Z7761 u28 28) u104 104)⟩,⟨Z1108,(R u62 Z2781 62),Z5966,Z1108⟩⟩,⟨⟨Z141,(R Z1657 u128 128),Z3385,Z6622⟩,⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R u109 (R u102 Z1902 102) 109),Z3795,(R (R Z7141 u31 31) u44 44)⟩,⟨(R u65 Z840 65),(R Z2585 u58 58),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107),(R (R Z7845 u44 44) u104 104)⟩,⟨(R u7 Z1145 7),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6062 u28 28),(R u7 Z1145 7)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39),Z1726,Z3500,Z6793⟩,⟨(R u76 Z588 76),(R u121 Z2117 121),Z3861,(R (R Z7479 u44 44) u104 104)⟩,⟨(R (R Z912 u84 84) u90 90),Z2658,(R (R Z5181 u20 20) u84 84),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 Z1223 120),(R u126 (R u121 Z2992 121) 126),Z6182,(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1813 u67 67) u107 107),Z3570,(R Z6865 u44 44)⟩,⟨Z652,(R u76 Z2283 76),Z3886,(R (R Z7647 u28 28) u104 104)⟩,⟨(R u29 Z1032 29),(R u120 Z2704 120),Z5469,(R u29 Z1032 29)⟩,⟨Z1388,Z3106,Z6342,Z1388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12977 ok12977)
