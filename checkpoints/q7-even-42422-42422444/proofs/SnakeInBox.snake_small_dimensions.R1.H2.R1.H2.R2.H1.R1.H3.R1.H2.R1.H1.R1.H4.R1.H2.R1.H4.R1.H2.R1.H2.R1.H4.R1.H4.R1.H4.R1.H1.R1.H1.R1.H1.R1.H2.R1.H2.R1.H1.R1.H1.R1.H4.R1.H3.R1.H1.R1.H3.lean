import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s15914 : Store4 := (node (node (node (node (node (lf 548869) (lf 9076653869361651925158) (lf 206716307161176) (lf 1103478676735262756)) (node (lf 11879456909) (lf 1468216364308684866) (lf 3522869) (lf 134703329247300)) (node (lf 2080595991) (lf 1745107) (lf 9150422830154240180278) (lf 5534689831825006821388)) (node (lf 163831125229611) (lf 131407277777063) (lf 1103492968507588616) (lf 1071957877524906022))) (node (node (lf 2483134469) (lf 105015911211163) (lf 1153058959936684220) (lf 1130500274633703462)) (node (lf 12013756563) (lf 48933166948361) (lf 3260743) (lf 1130531062570352702)) (node (lf 12953313437) (lf 14899888278) (lf 119859250413626) (lf 828753600296828940)) (node (lf 3288719403) (lf 1957999) (lf 1130494775330652172) (lf 3288719403))) (node (node (lf 9664798852) (lf 106115691405495) (lf 3195149) (lf 1130534359494672422)) (node (lf 1252030385236402194) (lf 13624713357) (lf 3285391) (lf 138004682096710)) (node (lf 12013838499) (lf 15101305051) (lf 136353669906516) (lf 747678907909849108)) (node (lf 16040452267) (lf 974931) (lf 1103478675661520916) (lf 16040452267))) (node (node (lf 1302673) (lf 1597507) (lf 3244315) (lf 1103489672657010736)) (node (lf 10404369013426501148690) (lf 14027448523) (lf 7822257242551085383708) (lf 6124985639985762959368)) (node (lf 126456052375714) (lf 193520556818520) (lf 1103472077786349576) (lf 828753601236353050)) (node (lf 12550824083) (lf 1728691) (lf 1130525562327777302) (lf 12550824083)))) (node (node (node (lf 1161964990027153412) (lf 9076653868811560468630) (lf 1153058410315284664) (lf 1130507971080994852)) (node (lf 1450129) (lf 1646665) (lf 3309887) (lf 134704134553680)) (node (lf 6375596055) (lf 1728707) (lf 8043735279319965663286) (lf 6272559594774731063308)) (node (lf 11879669925) (lf 1108016365787996386) (lf 134699301928968) (lf 104465953390654))) (node (node (lf 10000343173) (lf 12953559227) (lf 210014103650366) (lf 1103489671985922086)) (node (lf 237589) (lf 114912455598217) (lf 3244363) (lf 1103496271069052996)) (node (lf 105563720745104) (lf 135254830104726) (lf 116561118134336) (lf 675621313871790100)) (node (lf 3154468903) (lf 131407076245678) (lf 134702523580428) (lf 3154468903))) (node (node (lf 1155085) (lf 864796144299262110) (lf 3162383) (lf 1130507971483648042)) (node (lf 1543675913) (lf 120960239304844) (lf 3424633) (lf 1130534361910591562)) (node (lf 15235080355) (lf 1810645) (lf 1835104) (lf 792714904183635988)) (node (lf 1450033) (lf 2056437) (lf 1103509461987557396) (lf 1450033))) (node (node (lf 1695903) (lf 13624713411) (lf 3391773) (lf 1103492971191943216)) (node (lf 981886983952629915) (lf 16040714443) (lf 9150422815860589019164) (lf 666607517547266056)) (node (lf 2617548809) (lf 15101305041) (lf 1103475376321282056) (lf 936849888569327652)) (node (lf 1499191) (lf 991351) (lf 1130494776270176282) (lf 1499191)))) (node (node (node (lf 1335443) (lf 136352328261814) (lf 2056413) (lf 1103496268921569316)) (node (lf 1812111379) (lf 48933703852103) (lf 3440961) (lf 134705745166440)) (node (lf 1564831) (lf 117112149942421) (lf 8043645209526441345082) (lf 7231790286609372577804)) (node (lf 12685025445) (lf 1908841) (lf 1103509461182251016) (lf 114361557975110))) (node (node (lf 11074117765) (lf 12953559197) (lf 3195139) (lf 1130514568285077542)) (node (lf 117108525670547) (lf 127556839309448) (lf 3244369) (lf 1130534361507938372)) (node (lf 123158188507280) (lf 6510288969) (lf 123158724870216) (lf 6493992585651732906004)) (node (lf 7449468967) (lf 909417) (lf 1130525561656688652) (lf 7449468967))) (node (node (lf 10537279629) (lf 175926223028272) (lf 3326223) (lf 138000118513706)) (node (lf 153937533648916) (lf 6376005711) (lf 3219847) (lf 1130534362313244752)) (node (lf 11074289796) (lf 6510338139) (lf 1103458883646619656) (lf 909828289731313684)) (node (lf 12953460881) (lf 2056439) (lf 1103472078725873686) (lf 12953460881))) (node (node (lf 1140957193) (lf 15235375299) (lf 3326247) (lf 134701986283568)) (node (lf 15944730714125) (lf 12396644407632502259728) (lf 9150449837458353291292) (lf 828752500516749320)) (node (lf 7046750217) (lf 1892455) (lf 134702523547656) (lf 855785095410728998)) (node (lf 101717107957911) (lf 16712130791) (lf 138001058578458) (lf 101717107957911)))) (node (node (node (lf 872488965) (lf 1531963) (lf 2105533) (lf 1103512761596231716)) (node (lf 14161191059) (lf 48933166964745) (lf 3195205) (lf 1130514569895690302)) (node (lf 14966579355) (lf 1098999269653250196) (lf 116560715481146) (lf 666609716570521612)) (node (lf 103365905563788) (lf 136904835915977) (lf 1130484879725854732) (lf 936853182003937342))) (node (node (lf 1122313) (lf 4362592315) (lf 3350935) (lf 137999850078246)) (node (lf 116558232961156) (lf 181425459019851) (lf 3318163) (lf 16845045830)) (node (lf 2885984291) (lf 52232909840411) (lf 123159530176596) (lf 6494001592850987663380)) (node (lf 12819243183) (lf 7449747505) (lf 1130485979774369812) (lf 12819243183))) (node (node (lf 253969) (lf 12953575609) (lf 3408153) (lf 134702523875376)) (node (lf 50031738740763) (lf 7449731147) (lf 3539327) (lf 1103512766159634536)) (node (lf 127005875298467) (lf 15101321375) (lf 1103464381204840456) (lf 936830092259754004)) (node (lf 12550856883) (lf 2056419) (lf 1130507970141470742) (lf 12550856883))) (node (node (lf 5435957257) (lf 14295834821) (lf 3309867) (lf 1103512762401538096)) (node (lf 12684861595) (lf 14027399313) (lf 1277980) (lf 101164197134344)) (node (lf 7046832137) (lf 61029808136231) (lf 1103489669972656136) (lf 936849888703545382)) (node (lf 135802102669479) (lf 2023607) (lf 1130525562596212762) (lf 135802102669479))))) (node (node (node (node (lf 286739) (lf 9076653869361651925142) (lf 141303956185273) (lf 1130500274499485732)) (node (lf 1187977) (lf 12027736546106405347394) (lf 3359031) (lf 16443179078)) (node (lf 4228112411) (lf 14295916739) (lf 105565330604086) (lf 5682263784414951669772)) (node (lf 1342104577880973346) (lf 135805324288167) (lf 1130514566271811592) (lf 936849889374634032))) (node (node (lf 4630618117) (lf 9224227824150620029098) (lf 7449862207) (lf 134702523793446)) (node (lf 14161240211) (lf 48933703852041) (lf 3293511) (lf 1130534361105285182)) (node (lf 12953297041) (lf 135254830104726) (lf 123157785346106) (lf 855760900920426508)) (node (lf 3288719399) (lf 909415) (lf 1130496974353940492) (lf 3288719399))) (node (node (lf 109960827576452) (lf 7084410014100092207262) (lf 3244301) (lf 1130500274902138922)) (node (lf 12282159251) (lf 14027366541) (lf 3252619) (lf 1130517869235929162)) (node (lf 15235063971) (lf 1810651) (lf 1785946) (lf 828759098391920660)) (node (lf 12819226791) (lf 974899) (lf 134702523645972) (lf 12819226791))) (node (node (lf 1433745) (lf 4765294659) (lf 3277083) (lf 1130511270421233712)) (node (lf 102814874558611) (lf 14966989007) (lf 8043618171436002656284) (lf 6493920521460625080328)) (node (lf 126456052433063) (lf 193520556769360) (lf 1130493675550572552) (lf 855768597501820954)) (node (lf 20669939748) (lf 9224480056518695862450) (lf 1103509462121775126) (lf 20669939748)))) (node (node (node (lf 1204357) (lf 136902151184567) (lf 1121531563521933496) (lf 134701180829732)) (node (lf 1712273) (lf 44535120453701) (lf 3350935) (lf 138002669437008)) (node (lf 6375858207) (lf 1728659) (lf 116560447045686) (lf 6493920523659648335884)) (node (lf 11879669901) (lf 1108013067185963174) (lf 137997836812296) (lf 107764488126532))) (node (node (lf 11074084997) (lf 1548475) (lf 17249018081) (lf 1130511269750145062)) (node (lf 5704491029) (lf 128106595131529) (lf 3342667) (lf 138001863344196)) (node (lf 123155906789520) (lf 6510288981) (lf 1572928) (lf 828747003763834900)) (node (lf 4228243499) (lf 16040706222) (lf 1130507969470382092) (lf 4228243499))) (node (node (lf 1206980094371930116) (lf 864796144030826654) (lf 3211535) (lf 138000118366250)) (node (lf 5972877333) (lf 1695823) (lf 3449251) (lf 1130525566220091472)) (node (lf 12013887651) (lf 14832803997) (lf 1884262) (lf 8781442893991406600212)) (node (lf 4362477585) (lf 2007267) (lf 1130531059751780372) (lf 4362477585))) (node (node (lf 1695919) (lf 14161584323) (lf 3227943) (lf 1130514568956166192)) (node (lf 981886983818403986) (lf 16040845519) (lf 7822284264148849655836) (lf 8781316786604770230280)) (node (lf 7046750245) (lf 17248821457) (lf 1130496974085505032) (lf 1044936279626416164)) (node (lf 34638307581975) (lf 8121147447) (lf 1130496975293464602) (lf 34638307581975)))) (node (node (node (lf 1597587) (lf 16644513974) (lf 2056381) (lf 134701180977188)) (node (lf 1812127763) (lf 57729796874311) (lf 3506497) (lf 138004682702958)) (node (lf 1826975) (lf 1098999269653364932) (lf 105565599039546) (lf 666609715362562060)) (node (lf 11879620749) (lf 860263) (lf 1103512759717183496) (lf 12348751942))) (node (node (lf 11074183301) (lf 1548445) (lf 3227907) (lf 1103496269055787046)) (node (lf 85771907383428) (lf 127557309112456) (lf 3391829) (lf 138002265882694)) (node (lf 123158188490896) (lf 8120967257) (lf 9150593976835685220424) (lf 7231862348601457147924)) (node (lf 7449600047) (lf 909393) (lf 1103512759985618956) (lf 7449600047))) (node (node (lf 10537246853) (lf 21475369022) (lf 3227927) (lf 1130525563669954602)) (node (lf 1269787) (lf 7449747535) (lf 3416479) (lf 134705744511064)) (node (lf 10847144912193109418018) (lf 12913153249393756454942) (lf 1130480481410842632) (lf 936849887495585812)) (node (lf 105564995960976) (lf 2023651) (lf 1130494776001740822) (lf 105564995960976))) (node (node (lf 3288473613) (lf 11953868501719538221060) (lf 3195179) (lf 138000521166896)) (node (lf 156132597465100) (lf 14027448521) (lf 116558702215196) (lf 828753600028393480)) (node (lf 3288637449) (lf 61029942616135) (lf 138001058430984) (lf 882806693175001126)) (node (lf 105015777091751) (lf 2040055) (lf 1130507970409906202) (lf 105015777091751)))) (node (node (node (lf 2483101701) (lf 34638576050203) (lf 2007261) (lf 1130534359360454692)) (node (lf 10403111059) (lf 57729259986953) (lf 3162439) (lf 1103496270666399806)) (node (lf 12819095703) (lf 14967005335) (lf 116560715481146) (lf 8191020978444014092300)) (node (lf 103365502861452) (lf 16644907238) (lf 1130488178260787212) (lf 103365502861452))) (node (node (lf 139273) (lf 4362592311) (lf 3449251) (lf 1130525563401519142)) (node (lf 954848892909928580) (lf 119860593516738) (lf 3408225) (lf 138003608223814)) (node (lf 2886000675) (lf 122610245001371) (lf 9150593983432754987092) (lf 828753600833699860)) (node (lf 16040468655) (lf 860209) (lf 1130488178797658132) (lf 16040468655))) (node (node (lf 647185) (lf 12953575601) (lf 3424537) (lf 138001058758704)) (node (lf 10404224882845128286226) (lf 6375989319) (lf 6863008536317934354460) (lf 5460866824533992112136)) (node (lf 127005875364007) (lf 1008928926708908190) (lf 1130485978969063432) (lf 8781587009179482718228)) (node (lf 12282388643) (lf 2056403) (lf 1130514567211335702) (lf 12282388643))) (node (node (lf 5436219409) (lf 13490495621) (lf 3375413) (lf 1130534360165761072)) (node (lf 10537312397) (lf 123709085524113) (lf 126454307012636) (lf 936849886690279432)) (node (lf 1400875) (lf 131407277777123) (lf 1130511267736879112) (lf 101166210547750)) (node (lf 105015642742935) (lf 2039929) (lf 1130534358689366042) (lf 105015642742935))))) (node (node (node (node (lf 548883) (lf 9076626847213796245654) (lf 1153058410315284712) (lf 134702523777060)) (node (lf 11879456905) (lf 1468229558850879559) (lf 3359035) (lf 16845832262)) (node (lf 6375596059) (lf 14295916691) (lf 9150449851752004452406) (lf 6051198665889813790732)) (node (lf 12550758563) (lf 131407143526567) (lf 1103496267042521096) (lf 101166881636400))) (node (node (lf 2483200005) (lf 9224227824150620029082) (lf 210014640652350) (lf 138001058676774)) (node (lf 7748434236364146507923) (lf 57729796874249) (lf 3342663) (lf 134703328313412)) (node (lf 15100780689) (lf 16510501014) (lf 126456320278586) (lf 936825693676290060)) (node (lf 4228259887) (lf 16040902862) (lf 1103478675124649996) (lf 4228259887))) (node (node (lf 109960827576452) (lf 864796144299327662) (lf 3293453) (lf 134702523826218)) (node (lf 12282224791) (lf 120960239353996) (lf 3375481) (lf 138002265997386)) (node (lf 11476983971) (lf 15101305045) (lf 126458467762266) (lf 7231916391796985692180)) (node (lf 16040452263) (lf 679987) (lf 138001058529300) (lf 16040452263))) (node (node (lf 1695889) (lf 5033730115) (lf 3293467) (lf 134701986136112)) (node (lf 837756402579759250) (lf 16040730831) (lf 102265050841116) (lf 828743704423596040)) (node (lf 1035927981531652258) (lf 15101321437) (lf 1103473177297993736) (lf 828753601907441700)) (node (lf 20669939732) (lf 2040053) (lf 1130534358420930582) (lf 20669939732)))) (node (node (node (lf 1335429) (lf 12886417590) (lf 2056411) (lf 137999715713060)) (node (lf 14027202705) (lf 48933166964805) (lf 3375425) (lf 16443179096)) (node (lf 1302683) (lf 48933972254741) (lf 116560447045686) (lf 828743704692031500)) (node (lf 11476967565) (lf 1108016365787996326) (lf 1103503963624030216) (lf 936856486981271620))) (node (node (lf 13221568645) (lf 12685107357) (lf 17249018049) (lf 134701315047462)) (node (lf 696341) (lf 128107132035209) (lf 3178833) (lf 1130525565414785092)) (node (lf 123158188507292) (lf 5973385289) (lf 8265096218100487585864) (lf 693635712381304852)) (node (lf 7449468971) (lf 131407076245678) (lf 137998105100300) (lf 7449468971))) (node (node (lf 1206980094371930116) (lf 860289795624386718) (lf 3244303) (lf 1130514568553513002)) (node (lf 5972877321) (lf 5436465227) (lf 3539321) (lf 1103509466014089296)) (node (lf 15235113123) (lf 1810589) (lf 136354877866086) (lf 855785094202769428)) (node (lf 532529) (lf 2007251) (lf 1130534358286712852) (lf 532529))) (node (node (lf 113261375897744) (lf 15235326147) (lf 3260711) (lf 1103496269726875696)) (node (lf 981886983952621714) (lf 1712209) (lf 8043645193033766928412) (lf 6493929528659879837704)) (node (lf 3288653833) (lf 1153045214564942032) (lf 1103478674856214536) (lf 828755801064947750)) (node (lf 11437512784544503578662) (lf 974951) (lf 1130500273828397082) (lf 11437512784544503578662)))) (node (node (node (lf 1597603) (lf 136352328261814) (lf 2105589) (lf 1130525563267301412)) (node (lf 10134659219) (lf 44535120453641) (lf 3522881) (lf 1130511271360757822)) (node (lf 10671579287) (lf 1098999269653364884) (lf 9150449853951027707962) (lf 7453151215494289850380)) (node (lf 103365905563812) (lf 991337) (lf 1130534357481406472) (lf 114361558040656))) (node (node (lf 13221666949) (lf 1564735) (lf 3252619) (lf 1130517866820010022)) (node (lf 954848892909928580) (lf 1486237360290619458) (lf 3539285) (lf 134704133701702)) (node (lf 1335331) (lf 8120901705) (lf 1638472) (lf 7674584206371291693076)) (node (lf 11879702699) (lf 909361) (lf 1130534357749841932) (lf 11879702699))) (node (node (lf 1155205) (lf 21475369008) (lf 3277079) (lf 1130531061228175402)) (node (lf 50029725442067) (lf 5302214727) (lf 3359103) (lf 138004682096728)) (node (lf 100617059360931) (lf 15101321435) (lf 1103463281693196296) (lf 855765298966937620)) (node (lf 450611) (lf 2023635) (lf 1130496975025029142) (lf 450611))) (node (node (lf 5435957261) (lf 11953868501719538221060) (lf 3244331) (lf 1130525564072607792)) (node (lf 10537361557) (lf 123709085573321) (lf 116558702215196) (lf 828759097586614280)) (node (lf 7046832165) (lf 61029942616103) (lf 1103486371437723656) (lf 101166210400294)) (node (lf 105015777091735) (lf 16712130743) (lf 1130517866014703642) (lf 105015777091735)))) (node (node (node (lf 4630585349) (lf 1414164371814629402) (lf 2007229) (lf 1130496976098770982)) (node (lf 12013723795) (lf 48933703852101) (lf 3211591) (lf 1130517868430622782)) (node (lf 14966579351) (lf 16577716375) (lf 9150539925943575281722) (lf 8559955859918876213260)) (node (lf 103365905514636) (lf 15638249672) (lf 1130493675819008012) (lf 103365905514636))) (node (node (lf 4899086345) (lf 4228341815) (lf 3383707) (lf 1103509463195516966)) (node (lf 116558702747780) (lf 14027415749) (lf 3490145) (lf 134705744511046)) (node (lf 11208532131) (lf 9224371956933029675162) (lf 126458065109076) (lf 7231871355800711905300)) (node (lf 11745452199) (lf 663601) (lf 1103473178103300116) (lf 11745452199))) (node (node (lf 647215) (lf 12953559225) (lf 3522841) (lf 1103486374122078256)) (node (lf 10404368998033204142098) (lf 7449731143) (lf 9150404801462079504412) (lf 5534689829625983565832)) (node (lf 100067236438178) (lf 1843297) (lf 1103466580228128776) (lf 828753600967917590)) (node (lf 12282388627) (lf 2056371) (lf 1103496267982045206) (lf 12282388627))) (node (node (lf 9731940489) (lf 14295801989) (lf 3391797) (lf 134702926594110)) (node (lf 12684861589) (lf 1008921229322158224) (lf 8043618185729653817398) (lf 101164197281800)) (node (lf 1342104577880973346) (lf 128108608643239) (lf 134699301781512) (lf 999900283486847014)) (node (lf 135801968320663) (lf 1693419988264484952) (lf 1103473179177041956) (lf 135801968320663))))) (node (node (node (node (lf 548899) (lf 9076653869361651826838) (lf 9445854497302812360888) (lf 138001058660388)) (node (lf 14026940553) (lf 1468229558850871362) (lf 3211583) (lf 138002266783818)) (node (lf 4228112407) (lf 1794259) (lf 109963377180726) (lf 6124985642184786214924)) (node (lf 102266259726498) (lf 135805726941351) (lf 1130517864806744072) (lf 855780692129726512))) (node (node (lf 9463472261) (lf 9224218816401005428890) (lf 210014640521278) (lf 1130507971215212582)) (node (lf 1220629) (lf 128107132035269) (lf 3195211) (lf 138001863196740)) (node (lf 15101075613) (lf 16510599318) (lf 109964048269376) (lf 7010438369321756573716)) (node (lf 7449485359) (lf 16040902830) (lf 1130500272888872972) (lf 7449485359))) (node (node (lf 13422952585) (lf 864796144299327646) (lf 3326221) (lf 138001058709546)) (node (lf 100066162565266) (lf 120959836651660) (lf 3408249) (lf 1130525565817438282)) (node (lf 12013854883) (lf 1843421) (lf 126458870415456) (lf 7674638249566820237332)) (node (lf 16040583343) (lf 2023669) (lf 1130525562193559572) (lf 16040583343))) (node (node (lf 1433759) (lf 5033746499) (lf 3326235) (lf 138000521019440)) (node (lf 981871590655615122) (lf 14966972619) (lf 102265050841116) (lf 7010429355525432049672)) (node (lf 3288653861) (lf 15101321425) (lf 1130494775062216712) (lf 828759099465662500)) (node (lf 20669825044) (lf 2007253) (lf 1130493676758532122) (lf 20669825044)))) (node (node (node (lf 1597573) (lf 136352328261814) (lf 2056379) (lf 1130514568150859812)) (node (lf 1204243) (lf 40136939708425) (lf 3408193) (lf 138003608961118)) (node (lf 1302679) (lf 1531272257522515988) (lf 1490998) (lf 7010429357724455305228)) (node (lf 12684976269) (lf 1108016365720846502) (lf 1130525561388253192) (lf 107764488273988))) (node (node (lf 10000375941) (lf 1581245) (lf 17248821441) (lf 137999849930790)) (node (lf 5704491029) (lf 1044949476249731208) (lf 3211601) (lf 1103512763743715396)) (node (lf 1008911880251736208) (lf 8120901717) (lf 9150539933640156676168) (lf 6125057704176870785044)) (node (lf 4228243495) (lf 131407076245678) (lf 1130517865075179532) (lf 4228243495))) (node (node (lf 147335631970308) (lf 1581121) (lf 3260687) (lf 1130517867088445482)) (node (lf 5972860937) (lf 5436465223) (lf 3187075) (lf 1103512764549021776)) (node (lf 1351717) (lf 1826911) (lf 2031736) (lf 101165002440724)) (node (lf 12953460911) (lf 2007219) (lf 1130488178931875862) (lf 12953460911))) (node (node (lf 1187857) (lf 14161633475) (lf 3309863) (lf 1130517867491098672)) (node (lf 1286173) (lf 6510223433) (lf 105563585773596) (lf 7010438362724686807048)) (node (lf 7046832167) (lf 126459072495778) (lf 1130500272620437512) (lf 828759099599880230)) (node (lf 101717107957927) (lf 974903) (lf 134702523695130) (lf 101717107957927)))) (node (node (node (lf 106663500726404) (lf 16644571321) (lf 2105565) (lf 1103509463061299236)) (node (lf 10403094675) (lf 57730333745223) (lf 3547567) (lf 138001460543550)) (node (lf 12819095707) (lf 1098995421161226388) (lf 8043681238323460374586) (lf 7674512144379207122956)) (node (lf 96768433094796) (lf 860233) (lf 1103463281961631756) (lf 127555697705048))) (node (node (lf 13221798021) (lf 35738356244535) (lf 3318163) (lf 134701315194918)) (node (lf 116558702747794) (lf 181424653688898) (lf 3277151) (lf 138002668585030)) (node (lf 2617548835) (lf 1794139) (lf 136352864600136) (lf 738671708655091732)) (node (lf 11879702695) (lf 7449944113) (lf 1103464382010146836) (lf 11879702695))) (node (node (lf 1286285) (lf 106115691389105) (lf 3293463) (lf 1130534359763107882)) (node (lf 50031738724379) (lf 6375989323) (lf 3383707) (lf 1130534363252768862)) (node (lf 127005338427555) (lf 15101321423) (lf 1130484879457419272) (lf 81369766608916)) (node (lf 483379) (lf 2023603) (lf 1103478675795738646) (lf 483379))) (node (node (lf 3288473609) (lf 14295802051) (lf 3260715) (lf 1103509463866605616)) (node (lf 10537361549) (lf 15101206729) (lf 9150539909450900865052) (lf 882806691161735176)) (node (lf 7046733833) (lf 57731273252903) (lf 1130507969201946632) (lf 909828290939273254)) (node (lf 101717107859607) (lf 2023655) (lf 137999044771866) (lf 101717107859607)))) (node (node (node (lf 1409392645) (lf 105016045559979) (lf 1810621) (lf 1103478676869480486)) (node (lf 14161207443) (lf 44535120437257) (lf 3227975) (lf 1130525565012131902)) (node (lf 14966841503) (lf 16510599378) (lf 8486484160886587736122) (lf 8781316788803793485836)) (node (lf 1433647) (lf 16644907208) (lf 1103473177566429196) (lf 1433647))) (node (node (lf 598025) (lf 96111964126363120197550110) (lf 3178765) (lf 1103512761730449446)) (node (lf 1237015) (lf 14027415693) (lf 3514795) (lf 134706147213382)) (node (lf 11476967587) (lf 9224362949183415074970) (lf 1736788) (lf 7674593213570546450452)) (node (lf 12819226795) (lf 7047094321) (lf 1130494775867523092) (lf 12819226795))) (node (node (lf 1216014783430770704) (lf 12953526449) (lf 3195163) (lf 1130507971886301232)) (node (lf 10404369013426501156891) (lf 7449862223) (lf 7084387479601361141788) (lf 6051198663690790535176)) (node (lf 126455515504802) (lf 53332690018385) (lf 1130488177992351752) (lf 936849887629803542)) (node (lf 12550824099) (lf 1859795) (lf 1130517865746268182) (lf 12550824099))) (node (node (lf 1187981) (lf 954873085387358340) (lf 3424565) (lf 138001461477438)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 102266795671606) (lf 1044936277747367944)) (node (lf 163830319898658) (lf 135805726957799) (lf 137997836664840) (lf 1044936279760633894)) (node (lf 7010591510958326464662) (lf 206716307161192) (lf 1130494776941264932) (lf 7010591510958326464662))))))
set_option maxRecDepth 524288 in
private def p15914 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x86c0be45f581121f4c1ee83d10fd216e410445f1812e03ac3e9841307ba0f4408688030ff6080c10485130332179604485cf84be16e22e3c23904a116ee209840f0a3706740cd81b5030d144e207851282ff00cc0a840eb8a3616ec075817f0bda146c2dd817302da179c2f4847980661ff20bfc51b0b7620442af817f10aa05fc04b83dd07a211e412f820288f305fc04b83dd07a211e42cdc25f040111e604b81f70be1111e04481d28327122c223417f82fe0f4420783db0372092408d811f064505fe28d85bb0be602242dc85e910ae05a40d780950bce00cc05980ef02a2064c0c481350b3617ac038801902fe012c222c479097211122dcc1b703a5148e01587aa89931324248451b8a46146c2af4523819e17da28dc0a708220f241ed851b062a13d228dc413082203fc41287de8a2705140de818689eb02a405684f489ab06dc0ae40978a1e025c11e87d481d7157c014c0290f55025e07580970b9e1354281c09509cf043c06344d5812e1f54281851308220f2420783db0b76135429183150bee0cac28d44d5881e135409380ab8a3602ac27344d588220f241ed8314812f1f4c07587d50b72025c26a806700d204642f08423075617922dcc41107920f6c18a840f0a361f4c07580ad0b7116fe0db87ce81d7103c27f87d503d6140c28987f701d617c42dd85e904be17d42f681c5107e05742af813d02e6179a075c40f081a16fc04b80f501d516fe3fb85bf081e1034290810d01da03a4008812702ba148c035835106b6171a3fbc40f08220f241ed80a7015a0c5428d47d58faa17cc33f820d04be216432f47d58fee103c3ea485d87d20ffa3fbc5f102221fa440187f690b70044005815090b3104c206840f0392043407680e9100600440058123008206642bb818702da06f43134117822e1882242c3d107b60c8a21ec3d107b60d3c191421d83ae087421e84848993132c26444b389a612ca429c1d703c9204604288108a07093c207850310a5144e20785128beb17ec2f6840d084617e43cf85f48a27140c28948578bd217cc1ee83d1081e173c10481eb0a0613fa42ac2570be1140e11e82390a05214e11d84fe8fa704543e94851838e213e17283aa8f431e842af484d86520bac1d5484b85ca01b2424c1a103461872409c6531026211e08480c0907f00a441f484585b618ba421c40f023607d412645ff82e617fa420c1c7075520fe0208065075520f616583aa9077002c3d5483782760de40a947d7898611aa2e9c07700e6154a122c16702da158a08bc7d70c0e0914349840d0ba6045c084863b0f3e0ee431a424580de20da08bc6070ba6045c3498839034e103c12c824503d2202a41cc2dd0c5d20de03b80730ace1f742d04117811e024c08b483580f6017a08bc1170bd120ce2d682bf0d6d20c60148042905f18c41bc86b2905b1344220482b89a211ca414c449099e10fa413c40f0a4920962098411004e00a407f482385b20b743594439894a017c21c8450886b10d4410c44d00bd207e02f8283089a2076261849e88df11bc25c84a2903704d40c3481986f2205e1338286902b0b7433346078c0e1fda409c08f0126045c2f547a980561ea2408c0290081203e170806c901b130c22946078ffe181a405c05f089a10d422980c090130ee42c345f5877217d232dc101020a1782303c1110386103c12681f30cb6009c3034807838607cc0ae48058982118a32dc1c3081e09340f9807f0082181e303865b02e615ca400c40f04ae1f6e0f982448d271a4c3f4867a8d271f6c20981c9032a06fc3f086928fb704443fd81930cf620042ca840f0fb609240e1816d0c81200e07b87e290031fec01887aa8fff00c43fec13d02a11fee3f487f68ff3134422f47f78826103c0cc819d037e1fd609f81868fe7103416082bf0d821ac436882cf04c60a2c3f886d705ce0d6c1ae849a8fe30b3c08287ef80be11343f6c435093e0a023f5c45f09a2112a3f4c111081e1f9e0dc87e584b609223f1c40f081a03a23f0c40f0222096412447df80fa010208bc11709a911b604a80c688ab1154260846c886f10dc23747dd804e01023edc2590d251f4e207840d0fa51f663cf86d68faf103c0fa87d584b209123e9c09b01d91f4616d86c08f9f04f40ae42a9805a0aa226ac40f081a03b2123c3e909a909161238067048905261f3827906920c4a0a3c14702920f8a3e6c0510591109e1f484268f97131c23ec4d308f910ee264843b092209423e4c3f507ca10b4105840889af050c00b443d887a1234129448389ae120a3e3c4b309a612ea23fc47f04a610ec24847c5899611fa3e1c08500811f0604a80b2844f103c11582268f7f103c11347bd80c201941ad440b87e6102a3ddc22f08411ee603280690255010e04180428f6f12843dac4c108a9050e0a0814307c51ece17382ba8f630fcc20247af8106043c09447ad8106043c09547ab81060102099c347059104b6099806102591ea615680448f4f0d9c17182fc8f4b0aac02247a38112097c0e9449b85020bc424d84cf09590dae0dd83ac864f0c9c1ea832086d30dac1b484208f43160c19c858e86cb044c094812b085e0d94210479f82260d9c171835a8553021c15480428f3b0f6c1e6879b869a08cc21042fb869a108217ac2f505f601b226ac3ff084a1314182c4d709a90c0e1818305002d) (q (ReplayFast.packedGroup 6 0x22a4003884310da198c03b807100f221ac0dc85a68cc7001c454884310da114c206806b057609a4130819f05be041402f844d0986127c34a81b9113a198c1bc81168d2b001c22986970c4e20fc34a486d881a01ac15d826904c2067c16f810510da017c442c07100f2108c445486d88461134261849f05be21b436048439152210c442807700e201e443587e90b4d221621a80071086114c0d688a905be0414447805f089a130c2358885113a225444482e11185225616f810508a606b402f844d0986127c4648379112923263138117822e1892442c00705be041421a884308a606b402f844d098611ac454888f1026232408281ad00be221446548cf911e103c2da88cd8d2e092412b86849193222435b488591922212465c88f081e1a8e31386a30491232622684c3093e0de444948c583d20932444c1ad111e103c31a869d02760de412681e902a522163f486969087001c4548435020a108c421807100f2222a421c1ab05be017c22484cf095a231c36082df111e16d4368881385c21fce046806c8b6b0a541a882f0886b223c1e8840f07b616d421a85130c92070c27dc24d03f60ca221ac5b5086a13ec0df81b50fe3189c0b6865e89f710d400385b508a622a4447840f118a13ec43281a70362092431086a384ae189227dc40f030e04fc1e883d9071e0b7c082805f0892133c21f88bb0fe6015c1d1882701ae13ea229c6930d4510d62da88a9000e0b7c08286570c3a19240d887f1118a10d422947f18b6a19240dc88b088a7114c447840f049a07a440985d51086191a2dac8a9082610342da806b033e0aec13088850a2606dc32587f1111201240cc48858b6a22140da88c88b4f169c15f866e9193001c21188c78c8205b433d4885800e22122dac8a9000e23142da851311092316447806f00ee01c403c888900da0b84337818b0b5d16d6003823510ca22a416f810500be1124267843f084616d245dc019009d1fce2d081690b3916d6447840f0cae061c09f861b0fe6006c02785b491530ce445d88a90d32070c0dc82ec91530ce400388a89177001c19c86c908461a6445f88ba9187022c03648c180ca074a45fc7e90c0d22f61dc866a9177223c207863108461a6412488b982da1a1c12b866a9153108c3644007800e22a445c88a49153001c45c884f000e22a445cc1bb038a22de33a88b382da18ea456c2cd04ce22ae14a82829153001c36386cb0d7622cc34f86150ca622a4455865a91530a5400386c704ce0b3445488ac916b095c34748a98d8e0b3403c849f0986113402f81a1115122ce00386bb052a099c16680790206185432981ab00be1134261849f115b0a0c44fc371074d185620785130c29001e44f8007038a06ec0cf806b0672041420688ad057e0af415d82610b4e0e941b8889d0cc70b6c21a86628b4f01dc03885a68cc7127c141828f0c5605b433148b18c8622be0b6861c915b07140dd82ec913f001c0e281bb033e01ac19c840d05da0aec130889f114f18d40b6866e913f1fc444ec62f0fc305b433342ed8cd605b431840078756001c19c83d107b60ba444f8328800f213c17687e103562294003489585a2224e14a8284800f0ce43618079020a0b4402f844d0986127c22584d108e61acc14a800702f9219e0028280800f04d4003813b05061f4431847e186721f8445088950c951f86207864d0a26224a176c2ed0fc2071c453869e8fc3229c34f87e10d1d0bb606b80d9113a22b417688af033e071c435886700e20064403804a915b2274208840d115a0ba415d826104d20b2402488af033e071c43587f10d2d22be45288ad913a0ce434c81c70fc21a1a455c8430d1d22a63f48674914f103c10d86530a26070430ac1870c7604fc0b48614914b0ba41d5489f8d32071c44f48a380fe01b244fc8430d0d227619c840f0436227432585130382061c09f889f1143103c0e08187002a103417482ba913f2244318489d8436035c06c888f05b62254176808b05ca22644448071003201b4026819f100d225619c888f0822103444d82e90576005413082690592225403f87f100da0704327489b881e193428981c111252266172889783820eaa3f8c079052a1fc244ac40f033e069403681870102190a449c1870c6204fc448c1690c1d223e089810f090922362d882bf0d95222e2da82bf0da121ae34f869d0b560ce443548898ca6168c3278339057e1932443c6490ca6221621186569107086c070445188a2017a440c21b030121fe360887d88461aea43dc8550c9206b4351487980be1134261849f08961344239828f04c60a0c43bc37102be04d40be48558356215243ac8010d1d21ce0d5821b10e3001c0c1486f88720a12436c281051e1ac2411c8230d820b54364486b857e1a62434c857034a1922433c2db0d2d219643281b10366189a432c641035e1a8a41fc379107d218e01980b2847f086c11f486180d2019c1d5485f86e20eba42cc6570312186a42bc1ab0342197a42ac1b30cad20fe14782828fa30dc40af42df85be1f42406c06100ce074a3fac80d08c1180e20786030fea190a2fdc5fb0436195a232c10308c920a609f81989023122c25244b983760eaa244c0fb0f81119611f80db091212e423248079052017a3fec44b00bd1fae10d805f0fd6036a3fbc6430436197a3edc40f0fb51f5609e88068bef) (ReplayFast.packedGroup 6 0x20434a4135803a001c09a8663881a1e7c331463985ba18e413082670fda20bc36282848fdb103415d463985ba0a04143829906f218e209ac01d007a12e4229813506f21fa43134135807a001c206888f06b60d7400e84b908a60a5435182dd07a20f641c78135104d1a8e16e8449099e12b4178413581b2017c0cf81b1119500f600e800705d6114c01e805b026a1a1e1dc8666826b223c035840f003a233401ec01d000e0b8c01e869d026a19bc303847582da18d209ac88f00d6103c00e800705c600f434e824904ae1a2a01ec01d000e0bac229803d026a10c630381818772197a09ac00705d610c401ec01d000e0b9c351803d0d322004343403d91021a8c00e800705d6114c01e81ad052a0b2c03582670302057c09a81830fda11d20c0c371115a127426884730301220600382e7003a2204442c7e90d312206165801d000e0bac229803d035a036443bc05f10eb1134261849f10d70a543f0c26705011a8e3f0800705d60f441ec838f003a114c035888f081e14941bc86a28fc3007400382eb08a600f40d682e7059601ac447840f01b2017c22684c3093e11ac465813b06f222b40a988c50d3100f600e803d0fc2144c30386488fc3001c175803d0863007422982e705960f641e8838f08620364307c82706f20ee431044318b5e10c445e45af834e06c4310403d803a001c17382e3007a16bc0c587e90c9116be00e87e90b5500f6208804905890076003840d003a01e401e860e80b70b8c35b403d800e0074038807900ee0adc02d821b00de223c01e85af0d2b06dc036403d800e0b9c01e45af881a12e43cf80d50da10ade206879f0cdd016e206879f0b5e062c327403d803a01e4038807700b6001c17186c30cde16bc133818b0c9e0adc268849d007a0a0215bc473094e0ada06ac3d907a2103c4408634803b001c34a82e7003a03543f0885910ab0b4c35686c08fc3001c173862f10aa12e43f04855881a1b04169860e81ab0074003869505ce0b7416780d50d5a20ce20682e709721a9e3cf88a681ab10344358006803b1034003888f0d2a0b9c1ad835d057609a413080d50356040c02f8449089a133c261843f095a127c42a86a7003a21d4027883290eb0a7c1784871881a0aec13481b7102601b404081328d731ae415182f090ab0a04355c299051e1aaa34ac0070d2a215435980070d2a21541668859881a183a42ac40d05aa0b3c42c469581aa06ac081805f0896134423984a70d2a0adc359469581aa06ac081805f089a130c24f844b09a2129c239821b056e1b1434a82808d8b0a64362469588e621c215bc873056d1a3e417882685db0b8c17586d081ab040c003840d081e035417382bb002a0bb431585131142061c0da868f0d2a1b02347c2dd118d18ae206864b059e1e7c32742ed881a0b9c15d826904c2005411a840f05da144c450818710ca06d402f844d0986127c463869505020a1c14783790c550bb620682e70576098432582ed093e130c226805f033e229442a40d5800e103434780d505a60b6442cc79f0d85035634781b30206017c22684c3093e0354289864d0c961946289826705db0a0414c865081ab1a3c0d981031032035417680070d2b199c20683b90c1f1e7c35b42ed8366040c176843180be1134261849f04ce10c414082990c7116762078187027e17fa218c26700be1134261849f0d29035602f840f036a06240c58187026a035422484cf087e22ec2d640d580be112c26884310892133c21f859d003605a431885a104ce03522cec44b09a210c422484cf087e183c2ce82670032035606a804a903306cc081805f089a130c24f864d0c3a2064325468f800e1a3c20686c910b20b34435c79f0da1216632b8513046a2194081805f089a130c24f86c104ce0a0436ac2990da920fe32b85130c8205a442c468f85d61a3c356c1c507551a3e1758435112e22c22dac5b50d66192c16688990d6d16d616a82cf0c9a226436145b1834a06bc310443585d612e2003c007086a16c42da85a70d3e185643588748b4f1854081821b0b4d185603880791119169e36b81ad0d760b7402f8449099e10fc30a867507721b2c15f85a68c2b185436b86bb05ba06b402f844d0986127c347844b09a211cc44781b710261b2c356887711551ab60d688708d1f1b5c35d82dd0c760de414245b5886a194c289863b0b6a20fa30ac6bb051e0a5435682bd0d9516d60da86148b63001c21a85b500ee01c433a85b10fd21a7c0c58653043622140db87a30d1d221631d86d707b20f4420786bb11030e3c436c3790a4916d621a86c70b6a1a7c43688758c7621d4303486d886a21ae41f888f081e06e445a82488b6b001c21a86d705b2040c0d9805f0896134423985b50a26220432945b5800e10d436b82d9020606cc02f844b09a211cc31d85b50ca6210e10d813b030516d621a863b000e1b5c16c81030366017c2da883f82da19d234ac379050d16d622484cf087e10d40c585a7917616c206ac0d5001110d600388a9086a169c2da869500e201e445f886a8d2b10d400388a90b4e16d422981ad05be041402f8449099e10fc34a86070cbe0ee445d886a8d2b001c16f8105086a22a42d385b508a606b402f8449099e12b40db888f1026233c331c7e90d3916d6082888508460b7c0d5805f0892133c256843f0d8216d445d888a8b4f))) (q (q (ReplayFast.packedGroup 6 0x2d400081b7111e016c06a87f30d39016e02d80df10fa1a5a06fc6c105ca1ada002c001036e223c2078005046a09340f480df09721a4c2548093093606b440540df800a000444781b7081e09340fd80b50a26001c06f8693087a185417182e70c9e1b0c0d6827889530014000888f036e103c12681fb016a144c00385df0baa204c0d685db04f3017c32386a30895037e1e883db01bd001605a8001036e144c003888f081a09e41d5887b00be112c26884a70a2e12a400282ed06b621c432386c4895300040db80b504f20eac447842300da02343684279816a00042898279095221ec02f85a70d3a0b8c34f45a78896134425380b509520004289800705da0b8c17386470d8512a617582e50d9509e605a8001036e144c003888f04f221ec02f844b09a2129c25485178d3a204c32844a9800e103420781350bf509e6206840f05ca1a7409a864e81ab144c06a4005889a130c24f844b09a2129c22f80010a26001c447840d05da0d6c438828104f2001444142ed800e194c2d386470d8d02d605a8001036e223c044806c816b1fa405a40df85d60ca205ac0b50d2e000428980b501ab001c206840f05d902d60008007052a02d4081810105721764173869904ce0ad425484c3093e037a05ac0010a26035443d800700be02d422584d1094e145c34f82e70ca31a64323c2670569145e000851301aa21ec02f844b09a211cc22f80b5000e145c2e7c21b0b9b0384001817c8a2f144c32982e704f31134261849f0a26194432640b5852a0354000805f089a130c24f80b5087a037e2e7867e816b017c22584d108be0a5400081b7000e103420785fb043621e428b80df01c2108c35880ef011e02442e6803504f202d22fdc423107d173e0db81f702c60dc414240d58002144c003840d081e0bac15c80d50b431a5c176c1350c950ae608181050d3d035615c805f01aa0bb40d5867e85db000428980d50c8d0ae606a82e9052a00f433f40d580ca173c000401d889a130c24f844b09a2117c45688ab003a1a62000c7e901aa001c00084b903271a5c22986c90c4d000600080d50d3a189c003840d07b20f441728697071e151422940d58002035416581930972216420682cb111e0d6c00380d3081e0b7441186d110260af417b81b50d5617ec28b419383260b7c36b82dd10fd064e16584b881ab035400082b9020612e4432805f089a130c24f81930c7221620c9c6c10daa064a15cc007081a0f641e882e305d60bb402d86b90c69035606a84b90b42035425c82b89033023425642b9800e10341ec83d1071e21fc15c854586f2151206ac0d510ca21fc1ec83d1071e1684081805f089a130c235806b000e103420782b906f2147c10d823d0846194c40d81528573001c206840f107e04d610d852081ab01ac081800105d20b9436186350d6e099c0d7805f089a130c24f889f050d000615c80d50c4e000400381350972114c34b86c9881a0f641e886b986f20e3c2a24135800e0bac173869708a61a641bc8267026a22b2353c49d0d47134425340d581aa0ae616582cf05a612e436040d58002035425c8865057112b60da806c8573103444784b90206017c22684c3093e098422484cf095a0d6c1ae86b884c30a540c940d58206000417582e710ca017c22684c3093e0354317886b0c610356081805f0896134425382e7000e035414a82b90d650356081805f08961344253847305d60b9c00380d50d66098415a40d58206017c22684c3093e112c268845f000e035410d860d90ce038206ac10300be1134261849f107e20641bc8189115a2242000c0d500021a5a2d6c2d10d75000600080d5097221fa000c0d50d2e0354003800110fd168631d84a58846190215bc25f0251000608182cb05d21acc31781af00be112422584cf09a210fc23984a7056a0004439864b0316013c2d6426190e6192c0b481890c190356167829501aa12e443282b70d3e041413042b781aa12e44328295059e040c130c05f089a130c24f819385020a1413082670fda20bc36440d5852a0b3c06a869f0c4e04140c9845310ca0de4437419380d60b3c00382e90d32099c09a889f115904d624e80dd89a2129c15a40d5859e040c06a886500be1134261849f0896134422f8449099e12b40818065052a0b3c003888f0502001406e80ef05e20d7409540d585d2040c14a82cf007a017c0d581af11361874133818b050216842528193117500f6225844d09a2130c22f849f050200760818007000a099c070821b1135001e003801d007a01dc03c860f0fd20ada01ec135007a103400380d50d4d10c64208452807b00f409ac0d50c0e04d206ac7e9026900f606a801d007a114c09a87e90d0d04d606a801d0d2d00f601e84b9108200743f840d5800e007409a843101aa181c30740d5886204d401e801d000e1034351845305ba18e42d7849f0986113402f80d90f3e0352307c40d0c1d1a8e218803d003a001c20683ab038e183e3cf869c886304d401e801d0c1e1ab421884528c1f0a541678135081a001c447803d06b60d7400e888108a616bc30780d90d46017a307c3d107b20e3c30748818756071c3f84135800e007409a8662904f07ec126449b8a260f4420783db0c9209340fd8324826b04d4447840d000e00f41ad8871003a221401e8007081a223c1ad835d052a0b3c133849a9003) (ReplayFast.packedGroup 6 0x61c000801d022e15da01dc1b50755007600e803b007a06d42078187031606240bd84b90b6a01940758117801a0102075c0010ace161c2b18553035e008403a80d9900e013a01ec3d907a2103c01e801d01d6040c3138453071e1a5c0c9837901b2149200ec1170be610d400e4117886a0ae201ec03d022d03561ee83d104120004206840f0ace156c2bb87a101a900f601e826101d60b7c16c80dd0f5d0b661ee83d105b10b7e00083d907a2103c2b385770b2a086c1c7886d0afd098613084b885b3097c10082799076031a130c2eb07a20f6c18f40dd904a1eaa05ac4730002159c4218576807b00f4000840d0ad6193406e865705b202d402f8261110d02d6326865705b21134261849f016909863cf82610c9d02d63258267016a0a1a06ec4b90c9a00ec32782cd000215ac01e82eb01ba017c130c0750b46060601387de81bb193432582670bd6194c19c82cd01ba112a01ec03d035606a4313403d807a192209ac1bb03a5045e1e883db0649037e13387ee800300042f840b58cae0de430e405b80be1134261849f112500f60d7861c80770b9425c401d820e042c2f087d30bf1001e21c88ac800b071c42540018076000400e800501be1a4c303805b02da20e2002c007081a103c01e8135003a037c16f800508a602d434f40df803a037c0e2883c81bf045c206879f030222cc06f4181803a037c0b68844822f001435b801d05961ab400282d505b61b0c41986ca81bf007416586ad0002199c00e800500020b5416d866b106619d201ec01d081a00f416f80df022e0b743cf86ba822f10343ec40df803a0b7c00286d10d9602d616e885880b7205433d403d803a00f432582db0c56194a01ec2cb112d0076000801d00b602d4303803c816b016c0e38005111e103c126801d016a068408b884f03d218d40fd85df0126040440540b5803a001402d88510c9e144c23a405b800e02d402d81810d2d016e00280df003a000402d851310d2017c22584d1094e1124267843f000e098434e86470d320afc45d85aa84c302d40038181881a103c09a40b580b6144c325805b0a2600143278649016a195c06f801d000221a402f844b09a2129c206879f08460bb205ac00501be0074000805b0a2621a402f844b09a211cc22f81c5016a060434e82e5075e0e040bc86a08303001c2e740b5838a144c32782e5075e0e040bc865480b7016c08b862e80b7007402d80b5000e1034207852080b7001402d80df10ca017c22684c3093e007408b86410c3a18e4035859c822f05b400e405b800a016c06fc1030c1e0ae202dc05b0002215c00e800700be112c268845f08e605b42e7862680b7007402d8899115d016e00e800508e900760008007003a016c33386070c421b2433d405b803a08d400280010cde0e841728430803b000433380010cbe040c02d867b0366017c22684c3093e001406f85130039037e33d866f04f20b8c31c405b8002199c000865f020600143378899003b190c00e82990ce50016000800505960b3c42a8667059e016a06ac21b03d613f201ec16d022d00160028001007a03543438692807b0014447840f01aa071c126803d03e61a1206ac005000e103420780d50a26168206ac005007b00f402dc16d0c5d00f60008666800b0004003840d07b20f44002803d0c0e1a4c1c780de807b00040028007007a144c06a843d000a00f428980070002016a01ec001000a00f4432826100be040c0c0845284c31134261849f04c109e632f867b084619d2002c03d1082000401e86ad000a040c4404005852a0004002885700be112c268845f08e6007413c80b5843605b4313401d8002215c02f844d0986127c22584d108be05ec00387f70c1900160008005003a16c40d18626803b001401e805f115e22840e0885f00390016000865f0c862284002403d8002001c05a8513007a181c06a846b087b040c21e446b800e000405a8513007a181c02dc0d510f6017c22584d108be11cc02d8279043610f61dc845284f3001c2e640d5881a103c3fb852080b7190c1dc8656807b02d4035888f081e0bac01e82b9104e196a01ec2eb016a01ac44783d1081e0f6c27d82e90002016c42b805f089a130c24f8295007a1f8434c405b85d202d4289829500b502d60008007081a0f641e880b5071e0354081845301bf0ee42a2862081ab000405a80df00d6223c207805f01aa1134261846b04f2093434981e9106e045a13cc001016a037c06a817b00be0f441ec838f000e09e421e816d0c76189c32082e7043621d4347443d87a20f641c7840d081e18843fb867b06f2147a13cc00104f205b4252862684f3197c211867a81bf21942d7869281ab000403580b501aa0ee446340b580020bac05a8105116d02d600080df02f602d442481a90c4102d6447806b081e02d412482e910ee22e431840df881e01ac00088b1030e04fc06f8279034617fa13cc06b0002035206fc06b05d2017c22684c3093e037c1d3837102da22b431840df80d6035631081690c0502d617480010fe2001614a80010b62001202dc0010c8619240d28005807a017a000c88f000206dc00282cb00b602d41d582df10b21aea05ac05b059606dc16a82db016a204c25c8822816b103436586c310e20d6a02dc2cb081a0b3c16685ad06b621c43594005816a001408187e90cc60ae2002c7e9000a)) (q (ReplayFast.packedGroup 6 0x10ba258c5130ec50e5e04281d2831306243df42b5872e0e5429b426584ca0ad21d3c1b503350b9e17385a6808b003c1348044874b0fdc1c44273874a01ac1d34023853a008c03a82cf04c60a0424e881d067a12c4139832b05e10f0e09583c302510ca61fb83288b5f0f841eb83288b5b0ffc3e581e48b570a543ca43df85461e421e9c3df07a60c922d3c33b06b5168e1a4849e8b430a3c3c6443980ae0b22143c439050d125e37c829f852a0a7c3c5404d892e01322cec1cd04a9165637680cb0dc5163e1808324871b0eac1c64231826208c4095458b875e136228bc51710a5161e0b681690ecd160e020800d02b915fe0c3857b83b215de11582248503098c1468280808b02e4059834b04f1009e01380448ae701a403281308adf070c413451f834e01cc410440b828e057217dc22d05f5038619c80e0820304042054271861209c41f1442f8352054a03ec1070181011603e804485eb0bd41b643c3885e1eea1e0c3c10786147a0dfc111037d15ae1fc831e8acf005c1818315016204a22b1c23b04a5157e216823e8ab70d34162435d83ca0d7426684008aaf075405481e48aa707540f24545860214961fb83248a430bfc187451f861e079428bc35d09690dee1bd83e28a271d54078872285db0c1c176423f87e608fa288c1bd028a057a0a6c1b709f9052e0a5814d07c513f609e815e89f70fb421244d58112044403644cb8112044c0364215842a0fcc08884ca89a71c640668700899704c421584ca89a310ac267c3f30997083411f44c3811601fc38b40db806602e2049c1010126036a0dfc1bf00d9130601b8150897f00dc00b44bd85ba0dcc14144b98f8a12421b5c2eb06d502f62168420816f02f400580b6896f10ac20344ab873a0c5a1a8c35106c112a61fc832884070fe410144a786020b62252c345093f0c0418a4313860e0c4a24dc22b08411266264825282670aec1348132825f022c0974497905a1272130c1130116098216bc2d70f6e030224ac09b09cd045608a809b01c9122e0428487805a1e92242c0750046013a240c10f04b604c223bc1ab0fd511d61808278856f022415b4473811a074a15bc10f056d047608e80c688df002c020446b823606e412b81f5048511a6033812888c7096c22fc1b9088d04be1b3812e88bb0d24210445b8436040c06d42b98372047c15c445386020522227c2630501001608d8004889b00540a8444b838e0eb2224c263050511061b48130887f0964106426d875e094a135c26d04d60f8a21ec1c7049510ce04a8862840f0fe410041ff83fe0f5c103443188de0a0a205c0930181001e16a800685af0b5c40b440987ca102a203c3e50f611016265845a87a3134c2344009898600221d7c49709290d7624b848086a7125c22e433f897e12f219ec4d10931002621980088633022c3d34225881e089218bc3e508090c561f383148627103419e42ed881a0cfa16fc3e706310b661f3831684f30f9c189424587ca101a11fc3e50811088e20782228397021c3d44001800216520bec0010b1505ee0008586822f00042bf40eb800215ea06ec0010aad017e08782788077122c255401d80760074000840d081e0434076800b0f56160c2bb810d0fc603d407788030fa60004206856f0ab6174c2a98557034a041c00f804b08821344225817b00be161c16b879f0b1d00ee01d801d0fa610341ee83d1081e0434076801109aa080c12f85f4812f066c040c08103a500ee00e87d307ba0f4410480d3012d007601d801d000215dc04185130826037201dc03b003a144c0758116816b043c0fb80c6807703ac00e85130002104c01d817d0ae500ee000856f081a165405a803a82fb05f409e819482fb07141e883db02ba07dc42640eb803a144c209808901d6037629180dc81d702240db81d30002097c2b940dd8fba066a03dc02b0f85007603d801d0bd217b4000855f0a46059c2f3407b803a01ec313865f000215dc29181670c1103560158044816b1e7c075407b803a01ec06e840d0f3e02d406a80eb0302148c209819c81d7000440440dd803a01ec05a80dd030200ea06ec4130076148c0ce403b800200ea05ac0d50002165429180b481ab00042b780830a46035400680270b75035600080410add02d632081670c3501ee209801d00f607042078187027e067400680b50fbe103c0e08187027e00041228566816b00043ef856e80f7218400e800100f6045c2c1407b803a01ec06e82d901d6060410d840d0f3e00742d881030002103c2b380d50f42163c09d82d7016a1344225848700be05f40e5851082fb086c081824f047e07a4063808f01c2118c260847702f903ae00e80ea85b30004209856f0a46065206ec40d0f3e16c408180010ad6190c32982d706720604000856b081a1e7c329808b0b4601cc02f844f098212dc06e812b06ba0d4a0c9c44f00bd01ee00e811700f505ee1668834822f0604075c413033101ee2d881030002159c2c3856b0ade01ec166821b0276017c225803d89a211cc0be401d803a044c242810f003b0074000803d0abd007600e80010aee00f6042803d081e06d408b8186803b040c00e8823081e00f40da8187031606240bd82b9032603aa15cc08d04c30b8c036417b803a103c01e81b5030e05ec0c9c085022d05ee00085950077108c2c7401d807a00ec032840f036a) (ReplayFast.packedGroup 6 0xe9a227c28b089d0ede03b83a782021b6a140c5bb0e1d05d608086db021e134a0b5c0890e15054e1b88892829b06dc0a681630c961c12080c15302021c74041870d0a461c140ba870b096a097c0fc83a7042d054e38381010e3a054c38f828102d61c2a140c101076d054e0a9870682031c4c140870702021c7c0a9c5230e0a059c386856f0e15000e08381eb1042202c3eb800302a5196e38081fb0e1d195e1c0871d00ca018403186570db6021c04286350e2d195e1c081770e39195616787128ca704240828701092a1c0a328c70d0faa1c12042c08500d9193e0d588208c9b068c0d4870b10321c22325c1690e1a07dc38344bf84d612fa324c28b0e2200b4144804286ef0a0c1bb871c8c870ee438544a3810605cc36d43a184ae1c32140c1010e3e07141c0815f001a1eaa080c3a102021c0414086430e150a06245871105ba1c6414084a3086e01ec38286490c7706dc31d46498e0e06c41bc813702a61c340f5825f08be1c3a321c083008e0ab4320c3b90e2d040604181010e2e0ab402341018e3e020c08784310e16040431fc06b0c77111c31cc25f0e19040634a84ad0e0e04043844635877e1c2a318c2910e3118260fb870c8b7707cc38643b7876e1c720e5c16f02ce05b438e87050db60ee40e587168a0b05cc382437f903a0a1210ac4e701360dfc381870b020a040c38d870f04b2085421e84c308630ee438f437f892a1c0c081870f01120852080c1010e3a05ae0b5807b0e09040613f828909161c4415687130c120de413184310b7607a402f409382021fd4049437b86fe0dea198c331066a1412317c579058216021bac3750d1902ee01780ba86eb04942e1437386e60dd41bb86be86e718fc1b9862c8c57162409285548c4f085c10146218c421dac3bf81690dfd1886310817102d61bc2310c76502ee1bca13fc085008d0056006801504fd07960eb81e488cb08e423284b8843b08e410e461d8b22187436640d58106035230ec2950d7916a608882028a6701e403b866c889b00dc226827e86670f941cd41258a6618741978333019e0f9c310862709ea020c023818107ca049c09282170d2216a4156868900461a0a313c3e70a7118861f280cf0ae2085c30e832f066618841f384f48c430f9c09385388c3b0f941f380ad0a8104961f28127042e1a443408571024a121a17ac41b082a0bd4036404d80ea01341a0449987d6126217ac35705e913de05684f68a6702b429945f987ca05fa299c3e507ce0e542a0411f8bf2127a08cc119023d09a62998269003909e6180849f04f2186e01a87c0868b12941a285f9806a09e20e0c1c10bf118560e081868727022c1b6417f872a0e4c2a64143828605fa073c33701cd183e1be83e28c1b099c16a82828c130b4c16e8724874f0c5c20c83a703a5181e041810f026106f60a281bd02b917b608785ec89f7020c098426d84da13ea301c30b064917fe3d9831e8bf700dc29d45d584c20c7a072c10d01c9162e08887e487c30b6c140434185aa1f82116c58b09710896116822486270d2413c430d87c20c9214bc1c1029615fa13ac3470ba9013e039804e84df0d04189404584de0112012c025052e098c18682748bb7176c42941cf83a2073c03645f98116212a24cc49907fd07960f284b887af00b402143d381860f4a102c0c304090f561f08202814b0f541eb80a4870f0e1c1f145f78ff600722ecc0630bb1161e08680ec86270d54189411f823e0892100c217040114ee13480168a671fb400e452d8dfa1e140b6877a812306ac04845158386057a048c21b012112e611c8252847b12e411e4315862a1bc42c387648493018c03082488a03076c28a4315862a140228ac1dd002d141619783330a5908f628a823d0a090cc629983310a750c560b981670de50c0e1fc830b03ba0f8a058c34b0606005c05883148ab7015c2ad45f58ad617ce1fc83e1040114063b785870de902e601a80b8897308ec11c8500823b0c9408e831e88eb018c030824a84a308ec12844658b161092048c09108c90be620b847483cb12e40f242f385e60be2297c02f01710cc6198852e8b4f003400880b887830cbc1e042418482169a299c32b065a14ca0f6c1d507d607b22f4c08b0bd117c611281df83be078400b45ed81fe01fc098435d87d20d722d3c3f90b4d10ee21d83fe8bd7072412a45e9869a1f3217dc40f05f50f0605683c08b070f1c1e58388896b02142c140f3809203ca1a9c4b506a603420f1c1d503c51006174806c87830f0420042bb84760aea136c26d09b1126e207849a8a630ccc19a85308bcf01a412540bd845e02f217cc2f900d917861f2842b0841177e18480168aa70fdc18f44b387ee0e3a200c401098e0f1623e84b3078911fe04582fc857711fc2a9427184e20aea1dec3bd076a1d6a2edc4b904a902f61f280bc8bb3019c098436386c60ef412a45d585ee0db22e9c037059109ee13d82c889f70e8c27d43c5861e0f140f24477820611da2e7c083008d0b5e08482d6800f01e4003448181121202027c021009d160e0db858281c3041407044d5837213522e6c1ab0bed16ee0d6883684cb0b3413242e782320b9a21cc34d087115be0dd87a28237046c2b7443d823e10f2097c113025d16d603888ba8b6310ac11f45a783b2080229bc1b702c5144e09e8160842b096410a442f8276)))) (q (q (q (ReplayFast.packedGroup 6 0xdc403e871d0a221c24139871f0e26040436d805b04161c6a03ec1010db605c431d870680bb051c0af4041805a010202cc2cf0516112201ec71f05d21c54175871b0c62099c25a82cb028a1c240d087ef0ca60424085865a8037006c28981f709a5006e0e587068013002438582e502ea040404586db02da1c1c0e2806c801315bc3864005811a1102001c713014a1c0c00182db05aa0b3c38d87150e2e0cec3cf400380061c7c00d8707007a1c6c0808435010a1b6a001c003007a1c6c02c870b000a1c0400d870701be002438983790209016600d803b81f21c1a001c01b0e0e1c4c00287010012016401d871f06f2000c38781b906d50166035801b0e0e00f438d8713000a1c040478059096a0edc38b870b00ba06ec0da80c10e3e1c2422b8379086d00ee00d8707000a1c04004808f038e1c3c08381eb1015006e08086db00360dc40028701007606dc38583b70012070c38781071042207405287030146028438985990b2e0a141fb829b01c5006e01d81b70e160edc002870103861c3c083801a8077038438980050e02023c00881010db60a5401d8371050a12843da815d03d201f414040e387c60df438e40e1807a1c6c130871681bf05d403784b500da0b8c38b403d807a1c1c00880df01c60edc38581b70fa20382071c08f000a1c0406f81090012202a06fc03d0e0e07a4002834f014a1c0c05180110652058201ec0050e0200f40f580df0e1d00f607c870b0e26038c38f8379007a001438081090012023c070880a81bf03e4385871301c61c7c1bc803d02ea07a406f870c807b0014380808f036a06e4384870f03d600f4423410580061c3c3868257088d038e07c870b000a1c0408480a50e0600240478175037604dc40581e903d61c3c12d80890486038c09440f982da0e9a069c2cf0985029600280d3014a180a070c713000a1c04047817500de12d4036871705c60b8438d82d70e29037e12b824a810b05b4385405d800a1c040ba82b9011a1c3c34a81eb0e0d00f622a842e803700240478011101607a40b04005800a006c38f81c50e0e002c03181bb0e1605b402086da8037006c002800900ba1c2c0db803d0e260b743fe84b503221c5a01ec09b0e06001402e870b03721c3c0da8709043606dc383813b001200f202ec1cb0e0e017436d8011013a027c2cc859702f21c7438681f702c20e0c307405d800a018c237401b800a01ac04d870302061c3c08084d503861b6c385816d0e0d00160ba800500da03e4387801b0e0e017438f81cb0e161c340fa825708e9017600d8707000a021438e809f013a16642cb837b0759001607c870f00361c1c04d8703013a002403282cb01c2017438981050e3e001417582e901be1c5a082c1cb0e161c34113846a81bf1c6c38a81050c62037a070c01b096a1c5c08086db00ee0644385405d81f21c3c02e870d03ea085202ec2cb00ca03e4387801b0e0e026c38180090326201402e871f03961c2c1d081d280bb023c00882eb05d21c6c38a805d01c103e604d8703013a023c00882350236060c402818705d60ba438d871501c2086c07c41878236006c383809f013a16642cb818706f61c74042c17502de05c438580850db5061e1d6811a8307046c09b809b0e06040c00481930caa046c04d87030206002409b819302ea0b2c261806c826f05d403784b500da0b9438b411b82ea1c7c08d806f096a01b438b82e3026d03e607c870882371c7c04d8703020608d400d8707013a002400880f90e1204ec10d811b030504de211871a8237002441587fd05ba1c4a07cc577030d006e304801a80bb08640c3403b8022057a00dc01102b90026004819f00220574004801b0e3e06cc140401b8012067c047801100760b9417582e90e2e1c4c38d8715003605940f4863100ba1c0442387b7068101760088009033e006c0b285990b2e026c04f81fd03f61c3c14b80f8803700ec38982e90e2a099c175871b05ca1c5c004805d011e004c00585990b2e0dc41c0871d05260a0c24e87f9023608640ef80e10036028c381411b80760dc4174871505d61c6c3898009033e023c0088175030e1c240d5870f049a046c0f482d70e0100ee004819f002205d4036803b030e1c240d5870f02be195c328403b833e0024009800b002216642cb81df0616057c00dc385070d002638381af0e1e068c38584d50e0e068c38581af0e1e067c2c581b10e3e0ba438a871304ce0bac38d84510e2e06a438481a30e1606bc387805d011e004c005821903be088410f8703067203842308467103a00ec132871103121c1409b800900361b6c245864906ed11460d8871f02ea0b9432642b7873605fc38e40f983561c22076c70f02161c6c044870f020e1c040818703013605d410a825f056e07c409880f904460d5407644418376212a0d6c1ad0e0e06441b5c1cb0e1506b613182dd051a0dc4141881d0bca1c2c03b81730e0a134c3ea81f70e1e06f410a864f0e11064608086db011a05d42cc85970e0e05a4386870504be054e0c8844080b7016c085870f0742117a0a6c0b50e19016e14a84b505ba06b40c984510f6a20440a9805b06f21c1c29b81e9029a1c04433884680b706b416e84b500b5054e25a84511022054a105c37106d61c1c0db853703a60e6c105870c86d70dc41bc836b0e3d021e0438046886f10dc21744b580f2) (ReplayFast.packedGroup 6 0x158a0c9c4530a4d0646294823b09310536287814d072a0fac1fe84c50906131c23e8190829b05341ca83eb07fa131c23e855709dd064611d8190829b14ac1ca83eb07fa131c23e84cd075e05320c8c3eb03c610ec0b381ec831f10e429d855a813301ac2ea405186220262004c051001101160098044831310640ca4187860e0d542a941838182127a0bac51102e9026604c80b882eb057c0db819480bb0f5402e4031832a00c40cc416b817e03420b2c2130f2d055e03280690251054e2c380fe829b078c0a785eb0269051e1198146812f025c0ca4149892a17b20a3c057033505160f981bc81f703ec05980b70132052209cc0210272012c22285cc811b023434a413b82ce159209bc7390dc605a4398400f83aa003a09ac23300ae0672097c34b05bd0456001819c820b08ac11140e984c60b7440f40d782260db2018c03102a102ae030806905f902961f3845c812704d43538340801f0fac2d64003845e08cc0968233014a02ac001800f01ae024c05384a50289035e05281e5001d024e1ca82370931003e00180a5057608ac05280ab000608cc05384a504760fbc049800f084a091c26c83af07760942007c23b001d024e04984e8801f0ec424c4003822a08ac0018233014a02ac27f823903ca029c25280d709ba003c1f483b108c9035e057850901ae0872055c003045e134202dc6e7019a1c9a007c25309922172001c233014a000c00780e9020a0514055834f0472016a055c233045e107c20c80aa820b000c0528233045e003c20f8419020a0d3c055c0ab018a04442d78626820b08e4429847b08fa0c142478429076a171a074c3f9020a129405980950b1d016e1168426801f08cc20f814d014a08cc001800f039a016c279400f815a0792001c233045613941198419083e02a4117814706ae003c0c78003058a106420f812e8007045400185b107f203a41868115082610741fc827081d30fe420e841303e209c2007c419046608bc20f80e9025e003a099c0b7020a02ca097c12f028d003e20c8233045e107c1b68359025201fc0448197001e0fe405b84330b1d03a6099836d06ae03a2099c2e501d3028c1d5400f877a1d1c1d9874a800704ec0018359018a16bc2d44003846610742098003020a129405983d3026d000e20c841f045e08cc00780ab06ae08ac08a80e9083a104c05b815701521cac0a986e506ce1d4c1e18079049201fc044874d00061d0c08181a5003205ac099875082af138419784e882a708cc20f841d0826020c1e14137860602ca052c22f0a55024e057851c801f024c2528233020a02cc04a8011001e0454117841f0832028c052836d06b20d5c2658567010615142528105016602540088301026e163c1fc821102ca14b2052c79f02a5024e115823302ae0d6411780a504560454119815706b203a405b8093083e10742098175078601bc041807f011212c4054872d0e921d6437480030206069400c80d9059e1d5a0bac1150f3d051e0a380aa82d70b3406c40ab872604a2049c233045608bc0ab8359012602961248128812708ac08a823302ae0d64074834f0826107420f822f06ce0f0c044816b016e024c05284b9047212343cc8787060a0ee4214409389c61384055809305fe0c3c05f835282d7107c1808105094a029c3e081370b1e0fe40b5821109b6137c11d878882d7075c0f2835d09e1055e20c8413083a107c11983930786051e0878326814b13b427580a5028d024e26f80ab0e521d54396823b0125054e1808320829b0c0409b41478a2e14820a2c0a909ed04561158145046609bc08a8355064d0516119822f025904ee1178216826f0fcc13c8324826b0b54323411b859e113a084c42b04e904161808344820308a42f840f98066135a076c4970f21038e15682ab087103860e287ce81bf081c06340d3811204c2060c325012a0472052c0a9015a13aa051c06308d1028604c85de810b09f416c405b8152176a007c013001e02ca01dc1c50801006e3af875301921bea004c5e9011617ec1624003801202243858003034a1c3c0d1870709461942001c0030e26034c004400380761c1c001870d03e610fa001c00902d6000c08086db02e605b400d8705027a1c1a00dc00900c6040436d816d02ba1c1a001c70f00761c1c00d8701020e0024037806302021b6c410881d010a016c001870b0e2205cc38284fd0e260dc402c408589860022001c1010db6000c2cc859700b61c2c38681ef03f2141409e84be80b70224004403b82021b6c00480890109006e00480890e1600ec001814c8013016c01d805b0012071438f864100361c4a01ec13d0981006e08086db007a00240e2871f00b605cc382801b0e1900f600481c50e3e016c0ab81010db605cc382870d09821c440d687188013016c1db81010db605d401e8717101e1c5438982d504ce05cc00487050e1a1c7c27e87d50f9e07dc0d383710e1e1c040838286807b016c0e4803d0c6a1c7201ec05b007a0e04218403d8e26016c0e481750c86057c01e806c80b71c2c31c80a100b6040436d81750b32165c0b481530e0902862dc870680b71c4c38b82cf02021b6c14a84b50c7e016c31c80a10e12074c38681b90e1e03b41bf864e814305d4256407d837a16fc0cd405b8c7204d438f805b0e0e0de4389405b86e206dc29b805b0e2e11cc3e482b680b7)) (q (ReplayFast.packedGroup 6 0x107424a80c708da17bc04780ff08b6062c322407f80160f940e782130242018e20d841d082a0f9c05b8062803f0f941cf82b50359002e00f8083083a20341f2820f00ea0f2c1e383c9079a06e4239808100fa12cc03f843d0646002c063401f810601ac03a83e5041e19f420d83cb083a0f2420a814d047a007c0de88970965020e1e383cf07ca111c0dc81b7040101fe1f2839f056a085c348407587ca0e6c1f2817f04e61b64037c3a30a95018e27a802e80b70fec0b24055849206a2005c09d013e0254005837506f61eac15940118a260042028c0ad0789013608781c080970644130404590520672021c017060200341f984cf082e060a00bc349093e0c0408f804307f2011400b840d04ee015c2ff85f6802f005c18083e707f2010c1a4811f093e011413581430162052c0a34045806a02ca021c3010625005e0ec81db002e000c1808055010a00cc28d401787ba000c05281dd03b6005c13b82f8806b030c1fc8602805f170c2e28420805b074c2424011837a14dc0ca400d802210b41f88317073201143e48535005a00bc13f83d7008e20c402180d5010e018c006803502ba01340b387490e8a0a743a3402f87e200bc2c7802f005a10b41f88317073214d42af87c9016e00fc37486dd04b2097c02d832d0b2a142c0f586e107020ed4375402f805a012c05b80dd005e0d1c05e402f8f92157c1f8802d009602dc06e83e504be139c0c8830b10b6102c017404b869209e2016c0a70b4613d2008c7c900960fcc028806f005a0c04216840707e6157c3e484a70556047412f801080a301143e4855f00de02dc12f805109ce017c008405187e60c941ed855f04ba00640e580508023004442d8161005d01be02284f508a6012a028c3f30abe1f241f281d504ba0d92026c73f0e820a7439e40458abe09641f98044809710b41f984aa808b10b43e483e50f361e740e381a30039010642d80da806b1ccc39b829d0e6900be09b819b02e605b4397402d86020302012c1110361008e1a3849a803f10841e7822280330d1c2f0401380de004c3bc801f0de61dec0cf80cf021e1cec28183f90032008c09887c906620c0404c847e804718940098779003e1bcc0cf877b019e1cec04a813301fa188c1b44019803e1bcc0cf877b019e1cec00c809508a6036c18a40198032118c009877906ce007c379819f0ef6033c39d85f50a05006600f86f3033e1dec067873b0a060fe404a810f00321c8403880130ef201bc095848101de03d43b885f30ec20264256876d08a604e406d8764803f004c3bc801f06ce1df43bd82a90ee601fc156877f0eea0f8424e833d0052148c39d80250ec9007e00f80290e75007e3bd80cb0eba1eb41a680130ef20aa4053877b01961d743d6812f00de043c1188607003203fc04d849504821f240a98331066e0c1c144856b0eea0b9c04987768033060400c40138026060400980198de6014439d819f005e1222009c0190026067c379401980461dcc037804080271c840168019023601d4087846d0e76007c24a876101e2031c04780130016004403780350ee2040c23b876d009605d40808128806b096c0d584d4805b006423180830e42008c3b98019006a0114077873b003e06ec08780df03b61dfc3ba8293009a1ddc29d85fb005a1882041c0230ee600d439d806f090e014604186f2808b1cec0dd81e9021e01bc094824f04b609043b880df01ca076c3b080f101221db40da857e806b008c3b981bb003200d413b80b8806b00d423181d68033008c3b9872100de01043798019028203bc3bd82a3019e1cec02880450eee01343ba405180de008c3b980410de61dec067873b033e140c1fc809500a2188c31280f88283008c3b9806f00821bcc3bd819f019e186c39d40238e42008c3bd411b85a60b443c084350ef901fe0378046809718543c0804b0366201a037c07f00dd020e067877a80ff020c03f877301161de4379877502361274416806500c2018c45185b50e4101fe03280630106132c03f83150282130203fc19700fe1c820cbc77b01161de40cb87730047008c3ba419780ca01bc03184cb01061bcc3bd86230c4a067c067873b012a0c7418d826b01f303e418a406f81161de43be806f06be1dea037c77d00fe1c8404186f301161de4168819700de0bc4257882d0b69065e144808b0ef2065c3ba828b07ae1dca0efc5cb0b9210820ebc501040d06be17981af031d075618f83270616139a0e9c443103a01641b8839a83970c9419383070f7901ae03588c080b7016c06780cb0ddd034e40680d2821b106420b80ff021a13ea0e4c5110a2a088a0e3c40d068602f20e1c3510f8e14820ddc3f9037501761fa83e500ba07fa0ddc1dd040906c6062811307aa12a2029c34d00a6174a0d7c34d00a609ea0d6c2130d2105d624a80c703c20892004c34d001103ee01780fa82ab0f0429f409782ea14440aa809680f7060403d819881af035c09441ab80d6179a0d4c41104d20b220d1c11d002617fa0d0c3f70181066e36f81670dc1064e0c9819a832f065c379419f8ef603343ae419b8f2616ac37e41978eea0a543bc419180c6019c09540ed81da06442d086fa8327064c37d82910df1064e14c83de83230a7c14586f6829b05340c88335065e141c229850c832305341ca832f0322053419a83eb072a064c1ff84cd075e) (ReplayFast.packedGroup 6 0x13ec303810d022200ac1cc805c803700a402f87530ebe032c3ca4013809a004c3af85030ea6033c3ca4013801a034c2ec80390d1602fc00d80430b4e0574009806d0066001c02185a707e6028401b406d8f06059c3b44065830a0412031c0a3088d01362d88006801b003400340498dca018c3a7403d8dfa1e3c0328792803b05f41ec839907e2045c036817b057a00743ed8851071d00c6018813d031100b603883f9000615ec03980c301ce012c026803d005a01241b7407387f208240e4803d0c06039a038c0030232031419340438086001a027c113009d01b6148853480cb0a3c29a4063852a14d202dc2990a6901661508534807f00fc29a405585de14d2029c28d0a69013e19b835a809b0d542a1404b860e150a024c309063d009e01381148083059c0094007800e153a016c40f03b200b200bc065081e0152003c155002e114c003403d830e150a01dc057000601140ce805310b6063a002c00505f500de0028142805f00143cd402d800a0f8a003c14d000e0fec29882b5073e016a003c127072a13e4003850e80570fd4122402381da14d2010c0050045003e02884ba800f02a40074005800e1074002802b02a204fc03d4005800a10740ce8181000d007e0568538800f00dc0108007003e001420e83e5005a066401e80410b0a15942b88569007616441cf828906e20f9410981e9085e11c4408802e80830f9c0b680410b7a033c31b403d800a001c016856d0ce200141f380cf0082170201bc005007a04fc0a88033006e15b42e080cf0ce100de01e813f02a200dc0c68007003e0f94024817902da18cc2cf86290c7a12140e9862c8093007c01e818d027e054401b800707ca16142b285510af200ec242859103a615f201ec007005900be2be860d00b218ba016c02d005e01c42b0402f82e604ea016c0050ada01b43004021800e00141f2839b02fe01fc2c84007800a0f94003839b02fe14442c886770096001420e813d0061001e0038021003e00b42c883810b260ee42c2402d800e008400f802d0d6a1af41c083b90d7d00b60038021003e00b41c0861d0a6a0abc01e804a805b001c1b8801f07960f1c1f28389073e0a24016802f00921abc02c849d105a12140b985b30ffe1862024c3b9000d00be002853307ca1b3c35481a701d21a2410981f303ee1a6c08385dc805b00f401681730c2100b61dc81730c31001e0108371003e001420e86770cda15b41c080790cca19e414a802d009216940ca81bd0cb205140fb865d0bae06cc08380e9000e00bc3304049800a19dc336802d083a01240ce402d800a0f9401e87ff0cc200b42d24021800a00842b6801f0cda0a9429a8391055e001401e804e805f0b04334402182f2007c1df8584803f00bc00f802107220ac200fc04d003e00840028179009f05dc300404d809a0af42c0404d805e15f4133804d003e1584002856d00c60a2401082c30aa2013c221881d097a18342c98371038a0ea2017c02f0041018e010839107960f1c0314021878e0f3404c802080e305b42fe406d82d2187a010c01f004201b4002841d032901b604581be809b0f1c1e680988043007c01085610c26001430083e502da17f40668605042607dc2e8402180420a240268371000a0f1c1e6806d0ada16442ba857d054e15e413181670aca0e042c982dd0506207418f80050ada0f3417180710a3e154408988a30c56056c0d0407188360f9c08381030ab215743cf809b067618ac29782c680db001403681730cc901b6010800500da0a9c0b9867680db01340108073000a0ac403681730cc101b61448371000a05cc32e81690cb2187c1c0867900ea01b407d807080eb06cc00280e9020e033c2eb85c1012a02d2039c0050b1205cc3384021803e0f9429a807500420e7c36940218a6a007c00280770ada15d42be81a5051a15e415e82c30b02154416a802100e6036408583190b1901de29a8005083a0a8414c86a50586067203ac5610c160a643094071824a1702036c00500ee01c42d2404d803e001419985910cee012e0b98616807700140b8816f0ad9007e01d8391003e0f2c1e3804d009601b41c58479010216da036c5f90075012e00f803b009a0e441e583c7009601d42aa404d87220f2c1e383e507ce05fc27a858307160134172815b042e048c090806c80eb11e4031c38b0bf1012e1f28213017e0324025800502f21702025c39507220f2c1e383cf07ca11e41c582090a9a0dcc172844a8077007c002841b083a1054031804b0cee01d40ef80c90bc600ec040c005083a04f40fb81bd006101fe01d867680eb001433b8479007501361e583c70b0603841c5404b87ca007c1cd800508360f2c1e3841d079a084c03a81f7071e01340cc855306ce1e7c02582bf01ee0bb203ac3cd0a49018e2c483e7024a01042aa403b82da18f2017c3e50569007e00286590ae21a3400f816d0025007e20d841d082a11e4067802e8017064c29a400580160f1c1e7801f000a166c12d800a800b007c00583cf007600141f2839f003e002c0448075018603140ac81b7039e0bd40d787b88077097c12d8202800b002c12f80750016106c1e5841d082a0f941f38691072a07442a083a5015a00bc05b8121007600142ad401f80fe0b2c0348075003e0a24005837107ca0f341098683050a12743fc825b0cfa149403180ef0836))) (q (q (ReplayFast.packedGroup 4 0x360a78255091e0f440798114801712ec1b1400980e610640048015001606f4018806b100201f2005c049001201cc20c8085001a00e400580790a46009a006c4fd0021002e00a8009001a01ac046800a801b0074021844d006a013408a813501760b0c0064015804a01840338009010a0134021816302ba00e400a80ab008e008a004c009021e0024034804d003d0026004804d00ed0026027831510b601cc20c804d0052015c0228009007d007600e803c809f01340434049809a022200fc05f064a0c9c027804a803b007437c80590f150076029805b0ded004e281807e801b004c0248055003d001e006801d000d005e0068016811300342ec40198032001a043c00d01a501ae006806a810b10240034083801a035a040c00d02ad01fe006814880f700340514079801a0e5a03bc00d09f501d6084800680e708fc0034071862e001a036c403000d018e215800680bf0fcc003405d87e2001a020c00d0a5500fe006813080730e640034037801a018a019c00d041900ae0068572803712dc0034011801a025c008401380361bec01f800d000e006c37d80130056010c2d8840901861764069879507321e0c06787530b4e036c0af80410ed100ae00d86fb0ebe03343ca4029801a04b200dc68b0036013400680070b9e00a40c0812d0bb2) (ReplayFast.packedGroup 3 0x734077853f015e0032004c0090029007e1ce8014803700e400a4007802a001c1ce401580860054056853e802b0054020400f8656003c0e18051069e012c22c816b0951005600d8549002200542ce84910926101419f80d106a20d8405f804b069e12a200ac043065614fa005c0510015004e0318020801f0cac0078360801301b40044007802600e42e78007002a00a4004801300da00ba003c009007205f400380eb00a6045a00ec43904d200ba009c05d00e2018c00e802b003e018c0148419082e004a00ec00900ba01c4031802b0112007c0fb838c802b000c00c401180660022006c037001a0954247847d03cd)) (q (ReplayFast.packedGroup 2 0x72005c0430a7900060008040800b002403a82f700320d1c040807b0226228c00b808280030004006800900860fb41d1800b08ca001428c400b80160cac2a4400b80a2123c0058548801b00a4000c011001a00041368235047213940ec8065005900061b88015003e09cc0378009005e038c000400d8086) (ReplayFast.packedGroup 1 0x70036000c000800b0002151c056800f0021000e003800300ea0bdc009800502260d5c01d87e70012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15914 : (runProg 6 (evenMask 217) (s15914,get4 s15914 0) p15914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h99 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4677 u50 50) u53 53) u114 114) u117 117)
  have u67 := (R (R (R (R Z4678 u50 50) u53 53) u114 114) u117 117)
  have u5 := (R (R (R (R Z4679 u50 50) u53 53) u114 114) u117 117)
  have u69 := (R (R (R (R Z4680 u50 50) u53 53) u114 114) u117 117)
  have u12 := (R (R (R (R (R Z4890 u50 50) u53 53) u76 76) u114 114) u117 117)
  have u86 := (R (R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114) u117 117)
  have u26 := (R (R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114) u117 117)
  have u102 := (R (R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114) u117 117)
  have good : Claims4 f s15914 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1389,(R (R (R Z3094 u28 28) u58 58) u64 64),Z6358⟩,⟨(R u71 Z363 71),(R (R Z1787 u3 3) u43 43),Z3570,(R Z6538 u28 28)⟩,⟨(R u7 Z716 7),(R u121 (R u107 Z2112 107) 121),Z5429,Z6884⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),Z2646,Z6006,(R Z7596 u28 28)⟩⟩,⟨⟨(R u1 Z41 1),Z1487,(R u126 (R Z3210 u118 118) 126),Z6408⟩,⟨(R u65 Z430 65),Z1833,Z3647,Z6596⟩,⟨(R u80 Z787 80),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z5562 u53 53) u117 117),(R Z6961 u28 28)⟩,⟨(R u7 Z1132 7),Z2825,Z6052,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1580,Z3373,Z6448⟩,⟨(R (R Z519 u3 3) u43 43),(R u102 Z1957 102),Z3823,(R Z6652 u99 99)⟩,⟨(R u65 Z845 65),(R u126 Z2377 126),(R (R Z5777 u50 50) u114 114),(R Z7103 u108 108)⟩,⟨(R u71 Z1171 71),(R u57 Z2940 57),Z6126,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1659,Z3445,Z6502⟩,⟨(R Z625 u5 5),(R u71 Z2007 71),Z4969,Z6735⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z2477 u16 16) u46 46) u64 64),Z5974,(R Z7322 u28 28)⟩,⟨(R u121 Z1280 121),(R u121 Z2963 121),Z6224,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1393,(R Z3120 u108 108),Z6368⟩,⟨(R u80 (R u71 Z368 71) 80),Z1818,Z3611,(R Z6550 u28 28)⟩,⟨(R u7 Z723 7),(R u121 (R u107 Z2123 107) 121),Z5465,Z6889⟩,⟨(R u86 Z1103 86),(R Z2660 u99 99),(R Z6014 u108 108),(R (R Z7737 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R u126 Z1530 126),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6418⟩,⟨(R u26 (R u12 Z452 12) 26),Z1857,Z3665,Z6610⟩,⟨(R u80 (R Z805 u76 76) 80),(R u107 (R Z2241 u99 99) 107),(R (R Z5613 u53 53) u117 117),(R Z7049 u108 108)⟩,⟨(R u7 Z1141 7),(R (R Z2874 u117 117) u120 120),(R Z6062 u28 28),(R u7 Z1141 7)⟩⟩,⟨⟨Z247,(R Z1603 u127 127),Z3382,Z6460⟩,⟨(R u12 Z548 12),(R (R u102 Z1976 102) u118 118),Z3860,Z6672⟩,⟨(R u65 Z853 65),(R u126 (R u102 Z2391 102) 126),(R (R (R (R Z5839 u50 50) u53 53) u114 114) u117 117),(R Z7124 u108 108)⟩,⟨Z1182,(R u121 Z2950 121),Z6162,Z1182⟩⟩,⟨⟨(R u71 Z331 71),(R u65 Z1692 65),Z3452,Z6510⟩,⟨(R Z649 u69 69),(R u71 Z2019 71),Z4977,(R Z6744 u108 108)⟩,⟨(R u20 Z973 20),(R u80 Z2495 80),Z5982,(R Z7526 u28 28)⟩,⟨Z1341,(R u63 (R u57 Z3019 57) 63),Z6244,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1443 u76 76) u90 90),(R u126 Z3198 126),Z6382⟩,⟨(R u1 Z392 1),Z1823,Z3616,(R Z6562 u28 28)⟩,⟨(R u80 (R u71 Z739 71) 80),Z2171,Z5513,Z6893⟩,⟨(R u86 Z1113 86),Z2666,Z6022,(R (R Z7749 u28 28) u99 99)⟩⟩,⟨⟨(R u65 Z67 65),(R u126 Z1542 126),Z3319,Z6428⟩,⟨Z473,(R (R Z1868 u99 99) u108 108),Z3691,Z6628⟩,⟨(R u80 (R Z809 u76 76) 80),(R u12 Z2260 12),(R (R Z5687 u50 50) u114 114),Z7084⟩,⟨(R u7 Z1148 7),(R u56 (R u54 Z2879 54) 56),Z6092,(R u7 Z1148 7)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3390,(R Z6480 u108 108)⟩,⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R u7 Z1986 7),Z3868,Z6688⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u63 Z2404 63),Z5954,(R Z7131 u28 28)⟩,⟨(R u86 Z1222 86),(R u121 Z2954 121),Z6178,(R u86 Z1222 86)⟩⟩,⟨⟨(R u7 Z335 7),(R u65 Z1704 65),Z3506,(R Z6518 u108 108)⟩,⟨Z657,(R Z2052 u38 38),Z4989,(R Z6796 u28 28)⟩,⟨(R u20 Z980 20),Z2613,(R Z5990 u28 28),(R Z7588 u28 28)⟩,⟨Z1370,(R u121 Z3046 121),(R Z6256 u28 28),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1447,(R u126 Z3203 126),Z6398⟩,⟨(R u65 Z422 65),Z1827,Z3633,Z6580⟩,⟨(R u71 Z746 71),(R Z2188 u108 108),(R (R Z5545 u50 50) u114 114),(R Z6897 u108 108)⟩,⟨(R (R u86 Z1126 86) u118 118),Z2700,Z6032,(R Z7787 u108 108)⟩⟩,⟨⟨Z141,(R u63 Z1557 63),Z3328,(R Z6436 u108 108)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R (R Z1895 u5 5) u38 38) u53 53),Z3756,(R (R Z6640 u99 99) u108 108)⟩,⟨(R u1 Z817 1),Z2310,(R (R Z5768 u50 50) u114 114),Z7096⟩,⟨(R u71 Z1163 71),(R u56 Z2888 56),Z6104,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z304 7),(R u80 Z1638 80),Z3433,(R Z6494 u28 28)⟩,⟨Z615,(R u7 Z1993 7),Z3886,Z6710⟩,⟨Z958,(R u107 Z2434 107),Z5962,(R Z7163 u108 108)⟩,⟨(R u121 Z1274 121),(R u121 Z2958 121),Z6200,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u102 Z1749 102),Z3524,Z6530⟩,⟨(R u80 Z681 80),(R u102 Z2069 102),(R (R (R (R Z5043 u50 50) u53 53) u114 114) u117 117),(R (R Z6841 u28 28) u99 99)⟩,⟨(R u20 Z989 20),Z2632,Z5998,(R Z7592 u28 28)⟩,⟨Z1376,(R u121 (R u107 Z3060 107) 121),Z6284,Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1390,Z3115,Z6360⟩,⟨(R u80 (R u71 Z365 71) 80),(R Z1788 u3 3),Z3572,(R (R Z6542 u28 28) u99 99)⟩,⟨(R u7 Z719 7),(R u121 Z2117 121),(R (R Z5439 u53 53) u117 117),Z6885⟩,⟨(R (R Z1049 u5 5) u53 53),Z2648,Z6008,(R Z7692 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),Z1495,(R u63 Z3231 63),(R Z6410 u28 28)⟩,⟨(R u65 Z431 65),Z1836,Z3649,Z6600⟩,⟨(R u80 Z798 80),(R (R u107 Z2238 107) u108 108),(R (R Z5568 u53 53) u117 117),(R Z7005 u108 108)⟩,⟨(R u7 Z1135 7),(R u63 (R u56 Z2830 56) 63),Z6056,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1600,Z3375,Z6452⟩,⟨(R u107 Z535 107),(R u102 Z1963 102),Z3854,Z6656⟩,⟨(R u65 Z847 65),(R u126 (R u102 Z2382 102) 126),(R (R (R (R Z5824 u50 50) u53 53) u114 114) u117 117),(R Z7118 u28 28)⟩,⟨(R u71 Z1172 71),(R u57 Z2941 57),(R Z6130 u28 28),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u1 Z1663 1),Z3446,Z6504⟩,⟨Z631,(R u71 Z2012 71),Z4971,Z6737⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z2480 u16 16) u46 46) u64 64),Z5976,(R Z7366 u108 108)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2964 121),Z6226,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1427,(R Z3121 u108 108),(R Z6374 u99 99)⟩,⟨(R u80 (R u71 Z369 71) 80),Z1819,Z3613,(R Z6552 u28 28)⟩,⟨(R u7 Z725 7),(R u121 (R u107 Z2125 107) 121),(R (R Z5467 u50 50) u114 114),Z6890⟩,⟨(R u86 Z1105 86),(R Z2663 u99 99),(R Z6016 u108 108),(R (R Z7741 u28 28) u99 99)⟩⟩,⟨⟨(R u65 Z64 65),(R u126 (R u86 Z1535 86) 126),(R u126 Z3302 126),Z6420⟩,⟨(R u12 Z453 12),Z1860,Z3670,(R Z6616 u108 108)⟩,⟨(R u80 (R Z806 u76 76) 80),(R u12 Z2255 12),(R (R (R (R Z5639 u50 50) u53 53) u114 114) u117 117),(R Z7058 u28 28)⟩,⟨(R u7 Z1143 7),(R (R (R Z2875 u117 117) u120 120) u127 127),Z6068,(R u7 Z1143 7)⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R Z1604 u127 127),Z3384,(R Z6468 u99 99)⟩,⟨(R u12 Z550 12),Z1977,Z3861,Z6680⟩,⟨(R u65 Z854 65),(R u126 Z2393 126),(R (R (R (R Z5853 u50 50) u53 53) u114 114) u117 117),Z7127⟩,⟨(R u20 Z1199 20),(R u121 Z2951 121),Z6164,(R u20 Z1199 20)⟩⟩,⟨⟨(R u71 Z332 71),(R u65 Z1694 65),Z3501,Z6512⟩,⟨(R Z650 u69 69),(R u71 Z2023 71),Z4981,Z6747⟩,⟨(R u20 Z974 20),(R u80 Z2500 80),Z5984,(R Z7529 u28 28)⟩,⟨Z1358,(R u57 Z3022 57),Z6248,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1444 u76 76) u84 84) u90 90),(R u126 Z3199 126),(R Z6386 u108 108)⟩,⟨(R u1 Z398 1),Z1824,Z3618,(R Z6568 u28 28)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2183 u108 108),(R (R Z5517 u53 53) u117 117),(R Z6894 u99 99)⟩,⟨(R u86 Z1114 86),(R u56 (R u20 Z2673 20) 56),Z6026,(R (R (R Z7750 u28 28) u99 99) u108 108)⟩⟩,⟨⟨(R u65 Z69 65),(R u126 (R u86 Z1546 86) 126),Z3321,Z6430⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z1869 u99 99) u108 108),Z3708,(R Z6632 u99 99)⟩,⟨(R u80 (R Z810 u76 76) 80),(R u12 Z2261 12),Z5691,Z7087⟩,⟨(R u7 Z1149 7),(R u56 (R u54 Z2881 54) 56),Z6098,(R u7 Z1149 7)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3425,Z6484⟩,⟨Z599,(R u7 Z1987 7),Z3875,(R Z6694 u108 108)⟩,⟨(R Z943 u3 3),(R Z2423 u43 43),Z5956,(R Z7132 u28 28)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u121 Z2955 121),Z6184,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1734 u38 38),Z3519,(R Z6520 u108 108)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R u102 Z2057 102),(R (R Z5015 u50 50) u114 114),(R Z6808 u28 28)⟩,⟨(R u20 Z982 20),Z2619,(R Z5992 u28 28),(R Z7589 u28 28)⟩,⟨Z1372,(R u121 (R u107 Z3047 107) 121),Z6260,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1461,(R u126 Z3205 126),Z6400⟩,⟨(R u65 Z424 65),Z1828,Z3642,Z6582⟩,⟨(R u71 Z748 71),(R u107 Z2228 107),(R (R Z5547 u53 53) u117 117),Z6898⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R (R Z2714 u84 84) u114 114) u120 120),Z6040,(R (R u86 Z1127 86) u118 118)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R u63 Z1560 63),Z3333,Z6440⟩,⟨(R Z491 u90 90),(R (R Z1923 u69 69) u117 117),Z3759,(R Z6644 u99 99)⟩,⟨(R u1 Z823 1),Z2336,Z5772,(R Z7097 u28 28)⟩,⟨(R u71 Z1165 71),(R u56 (R u54 Z2891 54) 56),Z6108,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z306 7),(R u80 Z1640 80),Z3434,(R Z6496 u28 28)⟩,⟨(R Z620 u5 5),(R u7 Z1995 7),Z4952,Z6713⟩,⟨Z961,(R Z2451 u127 127),Z5964,Z7166⟩,⟨(R u121 Z1276 121),(R u121 Z2959 121),Z6212,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z344 7),(R u102 Z1751 102),Z3563,Z6532⟩,⟨(R u80 Z689 80),Z2074,(R (R Z5047 u53 53) u117 117),(R Z6843 u28 28)⟩,⟨Z1023,Z2640,Z6000,(R (R Z7593 u28 28) u108 108)⟩,⟨Z1384,Z3071,Z6292,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1391,(R Z3118 u108 108),(R Z6362 u28 28)⟩,⟨(R u71 Z366 71),(R (R Z1790 u3 3) u43 43),Z3589,(R (R Z6544 u28 28) u99 99)⟩,⟨(R u7 Z720 7),(R u121 Z2119 121),Z5441,Z6887⟩,⟨(R u86 Z1054 86),Z2652,Z6010,(R (R Z7693 u28 28) u108 108)⟩⟩,⟨⟨(R u1 Z43 1),Z1496,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6412 u28 28)⟩,⟨Z436,Z1837,Z3651,(R Z6602 u99 99)⟩,⟨(R u80 Z799 80),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R Z5577 u53 53) u117 117),(R Z7017 u99 99)⟩,⟨(R u7 Z1137 7),(R (R (R Z2872 u117 117) u120 120) u127 127),Z6058,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z1601 u127 127),Z3378,(R Z6454 u28 28)⟩,⟨(R u107 Z538 107),(R (R u102 Z1974 102) u118 118),Z3858,(R Z6660 u108 108)⟩,⟨(R u65 Z849 65),(R u126 Z2386 126),(R (R Z5828 u53 53) u117 117),Z7120⟩,⟨(R u71 Z1174 71),(R u57 Z2947 57),(R Z6132 u28 28),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u1 Z1666 1),Z3447,(R Z6506 u99 99)⟩,⟨(R Z646 u69 69),(R u71 Z2013 71),(R (R Z4973 u50 50) u114 114),(R Z6738 u28 28)⟩,⟨(R Z969 u67 67),(R u80 Z2484 80),Z5978,(R Z7491 u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u126 (R u121 Z2992 121) 126),Z6232,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1441 u76 76) u84 84) u90 90),(R u126 (R u121 Z3156 121) 126),(R Z6376 u99 99)⟩,⟨(R u71 Z370 71),Z1820,Z3614,(R (R Z6554 u28 28) u108 108)⟩,⟨(R u80 (R u71 Z733 71) 80),Z2151,(R (R Z5469 u53 53) u117 117),(R Z6891 u28 28)⟩,⟨(R u86 Z1108 86),(R Z2664 u99 99),Z6018,(R Z7743 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u126 Z1536 126),(R u126 Z3303 126),(R Z6422 u99 99)⟩,⟨(R u26 (R u12 Z456 12) 26),Z1863,Z3689,Z6620⟩,⟨(R u80 (R Z807 u76 76) 80),(R u12 Z2257 12),Z5665,(R Z7064 u108 108)⟩,⟨(R u7 Z1145 7),(R (R Z2876 u120 120) u127 127),(R Z6076 u99 99),(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z1605 u127 127),Z3385,Z6472⟩,⟨(R u12 Z555 12),(R u7 Z1981 7),Z3864,Z6682⟩,⟨(R u65 Z856 65),(R u126 (R u102 Z2394 102) 126),(R (R Z5855 u50 50) u114 114),(R Z7128 u28 28)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u121 Z2952 121),Z6168,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u65 Z1695 65),Z3503,Z6514⟩,⟨(R Z651 u69 69),Z2030,Z4983,Z6753⟩,⟨(R u20 Z976 20),(R Z2501 u108 108),Z5986,(R Z7568 u28 28)⟩,⟨(R Z1363 u28 28),(R u63 (R u57 Z3029 57) 63),Z6252,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1445 u76 76) u84 84),(R u126 Z3200 126),Z6392⟩,⟨(R u65 Z415 65),Z1825,Z3619,Z6572⟩,⟨(R u71 Z742 71),(R Z2185 u108 108),Z5519,Z6895⟩,⟨(R (R u86 Z1124 86) u118 118),(R u56 (R u20 Z2684 20) 56),Z6028,(R (R Z7759 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z3322,Z6432⟩,⟨(R Z488 u76 76),(R (R Z1893 u5 5) u38 38),Z3715,(R Z6634 u99 99)⟩,⟨Z811,(R u12 Z2262 12),(R (R (R (R Z5694 u50 50) u53 53) u114 114) u117 117),Z7090⟩,⟨(R u71 Z1158 71),(R u56 (R u54 Z2882 54) 56),Z6100,(R u71 Z1158 71)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3427,Z6488⟩,⟨Z606,(R u7 Z1990 7),Z3880,(R Z6700 u108 108)⟩,⟨Z954,(R u107 Z2428 107),Z5958,(R Z7141 u108 108)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z2956 121),Z6188,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1736 u50 50),Z3521,Z6524⟩,⟨(R u80 Z679 80),Z2061,(R (R Z5017 u53 53) u117 117),(R Z6829 u28 28)⟩,⟨(R u20 Z983 20),Z2620,Z5994,(R (R Z7590 u28 28) u99 99)⟩,⟨Z1373,(R u121 Z3048 121),Z6276,Z1373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1470 u30 30) u61 61),(R u126 Z3206 126),Z6404⟩,⟨(R u65 Z427 65),Z1829,Z3644,Z6584⟩,⟨(R u71 Z749 71),(R u107 Z2234 107),Z5549,Z6899⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R (R Z2715 u84 84) u114 114) u120 120),Z6048,(R (R u86 Z1128 86) u118 118)⟩⟩,⟨⟨(R u20 Z160 20),(R u63 Z1566 63),Z3341,Z6442⟩,⟨(R (R Z492 u76 76) u90 90),(R u102 Z1951 102),Z3762,(R Z6646 u99 99)⟩,⟨(R u65 Z840 65),Z2344,(R (R Z5774 u50 50) u114 114),Z7099⟩,⟨(R u71 Z1167 71),(R u56 (R u54 Z2894 54) 56),Z6118,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z316 7),(R u80 Z1644 80),Z3439,Z6498⟩,⟨(R Z621 u5 5),(R u7 Z1996 7),Z4964,Z6731⟩,⟨(R (R Z964 u67 67) u84 84),Z2454,Z5966,(R Z7217 u28 28)⟩,⟨(R u121 Z1277 121),(R u121 Z2960 121),Z6214,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z361 71),(R u102 Z1756 102),Z3564,(R Z6534 u28 28)⟩,⟨(R u80 Z690 80),(R Z2081 u120 120),Z5423,(R (R Z6844 u28 28) u108 108)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2643,(R Z6002 u99 99),(R Z7594 u28 28)⟩,⟨Z1387,(R (R Z3092 u58 58) u64 64),Z6350,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1392,Z3119,(R Z6364 u28 28)⟩,⟨(R u71 Z367 71),(R (R Z1791 u3 3) u43 43),Z3608,(R Z6548 u28 28)⟩,⟨(R u7 Z722 7),(R u121 (R u107 Z2121 107) 121),(R (R Z5450 u53 53) u117 117),Z6888⟩,⟨(R (R Z1075 u69 69) u117 117),Z2657,Z6012,(R Z7701 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),Z1498,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6416⟩,⟨Z440,Z1856,Z3663,(R Z6604 u99 99)⟩,⟨(R u80 Z800 80),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R Z5594 u53 53) u117 117),Z7044⟩,⟨(R u7 Z1139 7),(R (R (R Z2873 u117 117) u120 120) u127 127),Z6060,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z1602 u127 127),Z3380,(R Z6456 u28 28)⟩,⟨(R (R Z540 u67 67) u76 76),(R (R u102 Z1975 102) u118 118),Z3859,Z6664⟩,⟨(R u65 Z851 65),(R u126 (R u102 Z2388 102) 126),(R (R Z5838 u50 50) u114 114),Z7123⟩,⟨(R u71 Z1175 71),(R u121 Z2949 121),Z6160,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u1 Z1672 1),Z3449,(R Z6508 u99 99)⟩,⟨(R Z647 u69 69),(R u71 Z2018 71),(R (R Z4975 u53 53) u117 117),Z6739⟩,⟨(R u20 Z971 20),(R u80 Z2489 80),Z5980,(R Z7512 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u126 (R u121 Z2997 121) 126),Z6240,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1442 u84 84) u90 90),(R u126 (R u121 Z3157 121) 126),Z6380⟩,⟨Z387,Z1822,Z3615,(R Z6560 u28 28)⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R Z2159 u46 46) u58 58),(R (R (R (R Z5495 u50 50) u53 53) u114 114) u117 117),Z6892⟩,⟨(R u86 Z1110 86),(R Z2665 u99 99),Z6020,(R (R Z7744 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z66 65),(R u126 (R u86 Z1541 86) 126),(R u126 Z3306 126),(R Z6424 u99 99)⟩,⟨(R u26 Z459 26),(R Z1867 u99 99),Z3690,Z6626⟩,⟨(R u80 Z808 80),(R u12 Z2258 12),Z5670,Z7082⟩,⟨(R u7 Z1146 7),(R (R Z2877 u117 117) u127 127),Z6084,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1606,Z3386,Z6476⟩,⟨(R u12 Z561 12),(R u7 Z1984 7),Z3866,Z6686⟩,⟨Z864,Z2401,(R (R (R (R Z5858 u50 50) u53 53) u114 114) u117 117),(R (R Z7130 u28 28) u99 99)⟩,⟨(R u86 Z1210 86),(R u121 Z2953 121),Z6172,(R u86 Z1210 86)⟩⟩,⟨⟨Z334,(R u65 Z1703 65),Z3505,Z6516⟩,⟨Z652,(R u56 Z2047 56),(R (R Z4987 u53 53) u117 117),Z6755⟩,⟨(R u20 Z977 20),(R (R Z2556 u114 114) u117 117),Z5988,(R Z7578 u28 28)⟩,⟨Z1369,(R u63 (R u57 Z3031 57) 63),(R Z6254 u28 28),Z1369⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z1446 u76 76) u84 84) u90 90),(R u126 Z3202 126),Z6394⟩,⟨(R u65 Z418 65),Z1826,Z3620,(R Z6576 u99 99)⟩,⟨(R u71 Z745 71),(R Z2186 u108 108),Z5524,Z6896⟩,⟨(R (R u86 Z1125 86) u118 118),(R u56 (R u20 Z2685 20) 56),Z6030,(R (R Z7764 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z71 65),Z1554,Z3326,(R Z6434 u108 108)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R (R Z1894 u5 5) u38 38) u53 53),Z3754,(R Z6636 u99 99)⟩,⟨(R u1 Z814 1),Z2295,(R (R Z5696 u50 50) u114 114),(R Z7091 u108 108)⟩,⟨(R u71 Z1161 71),(R u56 Z2885 56),Z6102,(R u71 Z1161 71)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z1637,Z3428,Z6492⟩,⟨Z609,(R u7 Z1992 7),Z3881,Z6708⟩,⟨Z956,(R u107 Z2432 107),Z5960,(R (R Z7154 u99 99) u108 108)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z2957 121),Z6190,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u7 Z340 7),(R u102 Z1743 102),Z3522,Z6526⟩,⟨(R u80 Z680 80),(R u102 Z2067 102),Z5019,(R Z6840 u28 28)⟩,⟨(R u20 Z986 20),Z2623,Z5996,(R Z7591 u28 28)⟩,⟨Z1375,(R u121 (R u107 Z3058 107) 121),(R Z6280 u108 108),Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1475,(R u126 Z3209 126),Z6406⟩,⟨(R u65 Z428 65),Z1831,Z3645,Z6592⟩,⟨(R u71 Z751 71),(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5561,Z6900⟩,⟨Z1129,(R (R (R Z2718 u84 84) u114 114) u120 120),Z6050,Z1129⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1574,Z3372,Z6446⟩,⟨Z493,(R u102 Z1954 102),Z3763,(R Z6650 u99 99)⟩,⟨(R u65 Z843 65),Z2346,(R (R (R (R Z5775 u50 50) u53 53) u114 114) u117 117),Z7102⟩,⟨(R u71 Z1169 71),(R u56 Z2897 56),Z6120,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u80 Z1649 80),Z3443,Z6500⟩,⟨(R Z623 u5 5),(R u7 Z1997 7),Z4966,Z6734⟩,⟨(R (R Z966 u67 67) u84 84),Z2459,Z5968,(R Z7252 u28 28)⟩,⟨(R u121 Z1279 121),(R u121 Z2961 121),Z6216,(R u121 Z1279 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z1762 u114 114),Z3566,(R Z6536 u28 28)⟩,⟨Z703,(R u57 Z2089 57),(R (R Z5427 u53 53) u117 117),(R Z6846 u28 28)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2644,(R Z6004 u99 99),(R Z7595 u28 28)⟩,⟨Z1388,(R (R (R Z3093 u28 28) u58 58) u64 64),Z6352,Z1388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15914 ok15914)
