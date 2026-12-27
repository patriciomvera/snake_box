import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27256 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 155653) (lf 155653)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 2040033) (lf 137998641561608) (lf 2040033) (lf 2040033)) (node (lf 2105537) (lf 891794094777614356) (lf 2105537) (lf 2105537))) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 138001460477984) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 891817184522125334) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856673923078) (lf 15435874344) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1130534362313244752) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424627) (lf 12752191550) (lf 3424627) (lf 3424627))) (node (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 9371981927318366765128) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 101166478606344) (lf 2007253) (lf 2007253)) (lf 126452897726504))) (node (node (node (lf 1597575) (lf 954875280248963148) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 954873077803057204) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 134705073340424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 7305658332095684329492) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 8412670144302153367576) (lf 1187975) (lf 1187975)) (node (lf 140750441906360) (lf 9150539923744552026166) (lf 140750441906360) (lf 140750441906360)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 101166478606368) (lf 3342663) (lf 3342663))) (node (node (lf 981871590588432522) (lf 954875276826345512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 58829979607107) (lf 17046683754) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 101165002031112) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 999903583229689918) (lf 3473789) (lf 3473789))) (node (node (lf 125355869642884) (lf 7527172396562072010796) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448521) (lf 8412724216084984234060) (lf 14027448521) (lf 14027448521)) (node (lf 2023607) (lf 130854232637448) (lf 2023607) (lf 2023607)) (lf 1035922481355735084))) (node (node (node (lf 4630814725) (lf 1026940568519524363) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 1026937269984591924) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1130507970007253012) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 936849887495585812) (lf 3211543) (lf 3211543))) (node (node (lf 2214731785) (lf 1008900880973791272) (lf 2214731785) (lf 2214731785)) (node (lf 8338874188302428700867) (lf 123158187999296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426148) (lf 16845881406) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 123152416636968) (lf 2214846487) (lf 2214846487)) (node (lf 59928820162629) (lf 9371927879724791709760) (lf 59928820162629) (lf 59928820162629)) (node (lf 974947) (lf 122052099096584) (lf 974947) (lf 974947)) (node (lf 126452897726475) (lf 8191246189211708604484) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 1035923583015338118) (lf 954857686116761644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1008922871877861460) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 9395421196) (lf 893021) (lf 893021)) (lf 136348502523956))) (node (node (node (lf 40133852209157) (lf 774702702281457688) (lf 40133852209157) (lf 40133852209157)) (node (lf 1116998273120780440) (lf 1144039658134208564) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 138003608223766) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 122052099178518) (lf 3211559) (lf 3211559))) (node (node (lf 14161240211) (lf 12214255656) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 119860458373196) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 1130512370872401982) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 108862791794726) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164884619280) (lf 1026915279751774252) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 990904631520952460) (lf 8043735289215570313288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 122052099178504) (lf 2023651) (lf 2023651)) (lf 83571944275992)) (node (node (lf 95668988559498) (lf 1116987273641803820) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832804037) (lf 9371972933313251541088) (lf 14832804037) (lf 14832804037)) (node (lf 14093884496544902398014) (lf 91268860657676) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 13691347020)))) (node (node (node (node (lf 286731) (lf 918839886160166976) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 868404) (lf 7449600047) (lf 7449600047)) (node (lf 2039961) (lf 137999715434504) (lf 2039961) (lf 2039961)) (node (lf 3195139) (lf 8191048004439824875540) (lf 3195139) (lf 3195139))) (node (node (lf 13758505101) (lf 136349643374616) (lf 13758505101) (lf 13758505101)) (node (lf 1144019871287656622) (lf 8412616117599299239990) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401457348688) (lf 138004682096672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 999906875724562454) (lf 3359031) (lf 3359031))) (node (node (lf 13745439023113) (lf 900825483422728232) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120437257) (lf 125359358771296) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 765688905285599240) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 13960151120) (lf 3408249) (lf 3408249))) (node (node (lf 29140078370853) (lf 11543593004) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972615) (lf 8043735291414593568844) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 13153894408) (lf 8121147447) (lf 8121147447)) (lf 94567060111404))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 1335443) (lf 1335443)) (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 16442818572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 828755799856988180) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 9150593950447406153752) (lf 1302667) (lf 1302667)) (node (lf 5570601027) (lf 8412724203990356328502) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1130517866820010022) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 13959299104) (lf 3244363) (lf 3244363))) (node (node (lf 12684845197) (lf 112157300195368) (lf 12684845197) (lf 12684845197)) (node (lf 120410416455883) (lf 7822338327135587500096) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 909808493555515400) (lf 17114718439) (lf 17114718439)) (node (lf 3383707) (lf 999906881764573252) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 9150485875051465343020) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027432081) (lf 1026932872340865100) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161204) (lf 909834881834975240) (lf 206716307161204) (lf 206716307161204)) (lf 1105972))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 855785096552530086) (lf 1008926169741606964) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832853197) (lf 137999044263958) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 7305793440084505690132) (lf 3326231) (lf 3326231))) (node (node (lf 13959831692) (lf 1144008871808172072) (lf 13959831692) (lf 13959831692)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 16443326538) (lf 15369789637) (lf 15369789637)) (node (lf 3440987) (lf 107763145932836) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 1117018059967332392) (lf 4228112411) (lf 4228112411)) (node (lf 100344237589254090412032012) (lf 9150593972437638709312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007699) (lf 882790193923571720) (lf 1007699) (lf 1007699)) (lf 10201653272)) (node (node (lf 22542605918217) (lf 8412697176895033917484) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 9150611997831264501844) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 693631310576697356) (lf 2056381) (lf 2056381)) (lf 12214255627))) (node (node (node (lf 40134926082057) (lf 10200973336) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953559213) (lf 139646433312820) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1130496975293464602) (lf 17114603743) (lf 17114603743)) (node (lf 3408169) (lf 891803990382395414) (lf 3408169) (lf 3408169))) (node (node (lf 46732801122309) (lf 954863182198259752) (lf 46732801122309) (lf 46732801122309)) (node (lf 8412634141899923931268) (lf 13691076684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1130534361105285182) (lf 15503777959) (lf 15503777959)) (node (lf 3408231) (lf 891813892429758502) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 100067101294636) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 9371900862525073948744) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 11006148616) (lf 2056403) (lf 2056403)) (lf 94567328481320)) (node (node (lf 11068532857727317475340) (lf 864791188308672564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827027) (lf 1144037459111002208) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 107761535320076) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 14630838362)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873081225707592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 918839882200645684) (lf 12819226791) (lf 12819226791)) (node (lf 15101141145) (lf 16443179016) (lf 15101141145) (lf 15101141145)) (node (lf 3293443) (lf 936830091722489876) (lf 3293443) (lf 3293443))) (node (node (lf 7527046280383705464964) (lf 7527172385566955733016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1144019320927797406) (lf 8265060179407863906358) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321437) (lf 101166076616740) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 936849887898239002) (lf 3408193) (lf 3408193))) (node (node (lf 12416393365) (lf 1008911876090232872) (lf 12416393365) (lf 12416393365)) (node (lf 13490512069) (lf 139653010145376) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 891789696731021320) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 111063828348996) (lf 3506553) (lf 3506553))) (node (node (lf 88255274378863047984037892) (lf 7822284272944942678060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 954875278302806092) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 14898937864) (lf 17114800375) (lf 17114800375)) (lf 11543085067))) (node (node (node (lf 872488965) (lf 1144026463994478603) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 1008918473160097844) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 137998641578004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 94561490010152) (lf 1433735) (lf 1433735)) (node (lf 13356277955) (lf 1026920777712959542) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130507971483648042) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 114361557975072) (lf 3457357) (lf 3457357))) (node (node (lf 103364428988556) (lf 1008922871206674472) (lf 103364428988556) (lf 103364428988556)) (node (lf 927853687049044106) (lf 8043735284817523802176) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 84664140349448) (lf 17114718383) (lf 17114718383)) (node (lf 3539327) (lf 1071965575314260038) (lf 3539327) (lf 3539327))) (node (node (lf 56628540203047) (lf 8265060173910305767468) (lf 56628540203047) (lf 56628540203047)) (node (lf 8265082710607389065360) (lf 1144026463994724428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039993) (lf 936857579513495560) (lf 2039993) (lf 2039993)) (lf 112155286732811))) (node (node (node (lf 1105927) (lf 1117019160485757030) (lf 1105927) (lf 1105927)) (node (lf 1107989974287311014) (lf 1117012562409111604) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1843421) (lf 138000118136854) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 8191264177221939052564) (lf 3277083) (lf 3277083))) (node (node (lf 5570207763) (lf 109955995041832) (lf 5570207763) (lf 5570207763)) (node (lf 55531042021381) (lf 119860189937736) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 16443490398) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 855785095276511268) (lf 3342687) (lf 3342687))) (node (node (lf 6375858207) (lf 819749693805723692) (lf 6375858207) (lf 6375858207)) (node (lf 121510062301387) (lf 9371981922920320254016) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 91262015504392) (lf 679987) (lf 679987)) (lf 900803497418096664)) (node (node (lf 10994466657705893576714) (lf 1008900881645305900) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 46734814781461) (lf 9372062998708729348180) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261)) (lf 1026920777309929483))) (node (node (node (lf 106507) (lf 1143997876691959832) (lf 106507) (lf 106507)) (node (lf 69823350956087) (lf 112162400469046) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070927) (lf 1130512368456482842) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 13959299094) (lf 3162411) (lf 3162411))) (node (node (lf 10268876947) (lf 1116992771199516712) (lf 10268876947) (lf 10268876947)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 1130517868833275972) (lf 16711999717) (lf 16711999717)) (node (lf 3441003) (lf 7231979452087373643814) (lf 3441003) (lf 3441003))) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 9371927884122838220872) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 11140382728) (lf 1728691) (lf 1728691)) (lf 327691)) (node (node (lf 103915460010125) (lf 1026920777309929524) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023623) (lf 9372063008604333998182) (lf 2023623) (lf 2023623)) (node (lf 17249067257) (lf 999900281742016524) (lf 17249067257) (lf 17249067257)) (lf 15033524320)))) (node (node (node (node (lf 1335429) (lf 1035937874518523976) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1026926274868150324) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 134703462531080) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 7674584206371291693076) (lf 3383707) (lf 3383707))) (node (node (lf 647179) (lf 8412634115505134338072) (lf 647179) (lf 647179)) (node (lf 21475368992) (lf 8043735279319965663286) (lf 21475368992) (lf 21475368992)) (node (lf 141302345490641) (lf 1130496976098770982) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 11006148640) (lf 3162439) (lf 3162439))) (node (node (lf 10404368998033136959498) (lf 918844280247222312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1663051) (lf 15435907174) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 81365337014280) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 114362497499206) (lf 3375485) (lf 3375485))) (node (node (lf 125355869642914) (lf 8486367059599694495788) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553310987325458780586000) (lf 8412697194487219961932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089207) (lf 108863999754248) (lf 2089207) (lf 2089207)) (lf 954857688331354156))) (node (node (node (lf 1409392645) (lf 1035944471588290644) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 1117004865827602484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 1130494775867523092) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 1695919) (lf 900814488306286632) (lf 1695919) (lf 1695919)) (node (lf 13624729795) (lf 109964048269376) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520133) (lf 1130517867088445482) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375445) (lf 936856480001851424) (lf 3375445) (lf 3375445))) (node (node (lf 990895282450497676) (lf 1144030862041055272) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 12348211208) (lf 2105553) (lf 2105553)) (node (lf 112159246352395) (lf 999913478834339920) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 100617059360931) (lf 9371864818334892130348) (lf 100617059360931) (lf 100617059360931)) (node (lf 12470404363979179180050) (lf 981901274113589332) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007707) (lf 1071978764487606280) (lf 1007707) (lf 1007707)) (lf 123154631229492))) (node (node (node (lf 581639) (lf 10200875032) (lf 581639) (lf 581639)) (node (lf 136901614297241) (lf 123152416636980) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 134703462531094) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 999883785980035094) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 123151745187880) (lf 10403094675) (lf 10403094675)) (node (lf 125908377182403) (lf 13422641224) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 138001461477438) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 999900283352629284) (lf 3490145) (lf 3490145))) (node (node (lf 122058542669978) (lf 918828887084269612) (lf 122058542669978) (lf 122058542669978)) (node (lf 114912724033677) (lf 8412634141893413404744) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 107756703186952) (lf 2007267) (lf 2007267)) (lf 1008889888475185176)) (node (node (lf 783720904639398026) (lf 9150611975841031946284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 1117012562409242714) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 9395503116) (lf 2089087) (lf 2089087)) (lf 12885426187))) (node (node (node (lf 1155211) (lf 109961363914776) (lf 1155211) (lf 1155211)) (node (lf 106115691372719) (lf 125356540198966) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612319) (lf 137999715434528) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391789) (lf 108863999754262) (lf 3391789) (lf 3391789))) (node (node (lf 14295408773) (lf 14227767336) (lf 14295408773) (lf 14295408773)) (node (lf 12027736546106405347334) (lf 136353669906516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040037) (lf 1130534361642156102) (lf 2040037) (lf 2040037)) (node (lf 3309935) (lf 12349423658) (lf 3309935) (lf 3309935))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 9371954905720602493000) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 909818389160312840) (lf 958549) (lf 958549)) (lf 109960491499560)) (node (node (lf 846771849111306380) (lf 12885426228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745097) (lf 137998104625160) (lf 1745097) (lf 1745097)) (node (lf 2105593) (lf 8191264172823892541452) (lf 2105593) (lf 2105593)) (lf 15436177510))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 7449468971) (lf 15033172020) (lf 7449468971) (lf 7449468971)) (node (lf 1843353) (lf 16844505096) (lf 1843353) (lf 1843353)) (node (lf 17248821441) (lf 936830091722407956) (lf 17248821441) (lf 17248821441))) (node (node (lf 9887652990688889487364) (lf 125354526933016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 140200551833775) (lf 7822284278442500816950) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051105) (lf 134703462531104) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424565) (lf 999903577189629974) (lf 3424565) (lf 3424565))) (node (node (lf 10256632915856606773254) (lf 868392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120453701) (lf 14630600794) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930564976683) (lf 1130534363252768862) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506547) (lf 13154844740) (lf 3506547) (lf 3506547))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1117002666804592712) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 891806189405683720) (lf 2023543) (lf 2023543)) (lf 136348502523944))) (node (node (node (lf 1204363) (lf 954875280517398604) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 981894675969933364) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 138003608223752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 7674593213570546450452) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 8486484142194890063896) (lf 1302673) (lf 1302673)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1103490771497566246) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 1507360) (lf 3457353) (lf 3457353))) (node (node (lf 10403094669) (lf 981896874993221672) (lf 10403094669) (lf 10403094669)) (node (lf 99739700883462732043010058) (lf 139654620758136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 855765297221763080) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506557) (lf 1071961177267748926) (lf 3506557) (lf 3506557))) (node (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 1008918473831350348) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 882809985133166600) (lf 2039929) (lf 2039929)) (lf 94567328989228))) (node (node (node (lf 10000375941) (lf 1035947770123173978) (lf 10000375941) (lf 10000375941)) (node (lf 135802505339063) (lf 1035944469373550644) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820749) (lf 1103489670777962516) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 999900282278887444) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 1026915279751708712) (lf 5435957257) (lf 5435957257)) (node (lf 1613893) (lf 125357211287616) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 16443277380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539285) (lf 93469494558756) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 1117015860944044072) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 8412724209487914467392) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 130849265860616) (lf 974931) (lf 974931)) (node (lf 83571943735320) (lf 8191291225207982391364) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1794259) (lf 9150593983432754987092) (lf 1794259) (lf 1794259)) (node (lf 1711434936395595868) (lf 101164465176588) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136348770959412))) (node (node (node (lf 40134925950981) (lf 94568200896536) (lf 40134925950981) (lf 40134925950981)) (node (lf 136351858475160) (lf 1117019159478976564) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 138004682096662) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 11006148630) (lf 3227943) (lf 3227943))) (node (node (lf 945853788618653843) (lf 864791188308672552) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 125908377182341) (lf 123158993305676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 1130514569895690302) (lf 16040911047) (lf 16040911047)) (node (lf 3457381) (lf 114360350015526) (lf 3457381) (lf 3457381))) (node (node (lf 10625756967207516225552) (lf 94565113954348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 990906280989720716) (lf 8412670170690432434248) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 130849265942536) (lf 2023635) (lf 2023635)) (lf 1116976279532273688)) (node (node (lf 1417261) (lf 1144008871808679980) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 9150621011627589025888) (lf 14832803989) (lf 14832803989)) (node (lf 14093884496544365527102) (lf 7453232280287582666764) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 1116998269764829248) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 16643981364) (lf 11745452199) (lf 11745452199)) (node (lf 15101239497) (lf 138000118136840) (lf 15101239497) (lf 15101239497)) (node (lf 3227907) (lf 9932374036) (lf 3227907) (lf 3227907))) (node (node (lf 11610988677) (lf 139648178307096) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287656606) (lf 9150485880549023481910) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348640) (lf 16443015204) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 936857579513495574) (lf 3522871) (lf 3522871))) (node (node (lf 18143619768329) (lf 918839882200645672) (lf 18143619768329) (lf 18143619768329)) (node (lf 1477224663142154308) (lf 126458870415456) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288176133265261609002) (lf 9395339272) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 14899675230) (lf 3424633) (lf 3424633))) (node (node (lf 55528357437477) (lf 136350985551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714439) (lf 8265096220299510841420) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 13288128520) (lf 8523800679) (lf 8523800679)) (lf 94567328546860))) (node (node (node (lf 1597587) (lf 1026932874287022156) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703188) (lf 1144024264971190324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 1130507969470382092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7305676346494193844244) (lf 3293453) (lf 3293453))) (node (node (lf 1433739) (lf 9150611964845915668504) (lf 1433739) (lf 1433739)) (node (lf 5033746499) (lf 1008906379203444790) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1130534359494672422) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 104465953177632) (lf 3260747) (lf 3260747))) (node (node (lf 14832328845) (lf 1117004865827602472) (lf 14832328845) (lf 14832328845)) (node (lf 120410282221763) (lf 8412634137495366893632) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 936830091722391560) (lf 16040911055) (lf 16040911055)) (node (lf 3408255) (lf 1071964475802632260) (lf 3408255) (lf 3408255))) (node (node (lf 56628540153895) (lf 9371846803936382615596) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206729) (lf 9150611993433217990732) (lf 15101206729) (lf 15101206729)) (node (lf 25233924212) (lf 999906875724562440) (lf 25233924212) (lf 25233924212)) (lf 425995))) (node (node (node (lf 13221666949) (lf 125351439925259) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 1026940568519524404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 16844587030) (lf 1810651) (lf 1810651)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073))) (node (node (lf 1204243) (lf 100059182432296) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 139650862661696) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 16845979722) (lf 15369789605) (lf 15369789605)) (node (lf 3473755) (lf 108862657576996) (lf 3473755) (lf 3473755))) (node (node (lf 6375596059) (lf 1144039658134208552) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939107644646129676) (lf 1026926275271098432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007667) (lf 909811792090447880) (lf 1007667) (lf 1007667)) (lf 10200743947)) (node (node (lf 162730472685604) (lf 981879283881033772) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 6272586616372495335436) (lf 2105589) (lf 2105589)) (lf 12214951990))) (node (node (node (lf 79790579942186610048679940) (lf 900803493190074392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581245) (lf 1144050653250650164) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 16845586458) (lf 15101321375) (lf 15101321375)) (node (lf 3424553) (lf 1507350) (lf 3424553) (lf 3424553))) (node (node (lf 10182836929063844724740) (lf 981884780365135912) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8412670170696942895236) (lf 136353133035596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 7527091331768779194412) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 8412697192288196706376) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 101166075904008) (lf 2056371) (lf 2056371)) (lf 9060122664)) (node (node (lf 1351139264859242508) (lf 918834384642424884) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728711) (lf 9372063005305799114848) (lf 1728711) (lf 1728711)) (node (lf 9445881521099734106302) (lf 108861046964236) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 14630469643)))) (node (node (node (node (lf 1106053) (lf 981894678989979720) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 954868679756480564) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867118911640) (lf 16845832200) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3449251) (lf 999880487445200916) (lf 3449251) (lf 3449251))) (node (node (lf 139275) (lf 7822320290746845429784) (lf 139275) (lf 139275)) (node (lf 1581121) (lf 918834386655871030) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 138001058660388) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440961) (lf 999900282681540634) (lf 3440961) (lf 3440961))) (node (node (lf 12349284500) (lf 1026926274868150312) (lf 12349284500) (lf 12349284500)) (node (lf 1646791) (lf 15301689444) (lf 1646791) (lf 1646791)) (node (lf 7315742797) (lf 909804095508938760) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 114362363281476) (lf 3539321) (lf 3539321))) (node (node (lf 125905692565667) (lf 8043645201829859950636) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750412361) (lf 9150539935839179931724) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 15972810760) (lf 2040055) (lf 2040055)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 981901273039798283) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 1026932871938015284) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 1130488178797658132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 111060607123476) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 819749693805658152) (lf 1695879) (lf 1695879)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130511270018580522) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 122058139484192) (lf 3490125) (lf 3490125))) (node (node (lf 120956615032972) (lf 1026937269984591912) (lf 120956615032972) (lf 120956615032972)) (node (lf 981897982156300426) (lf 8265096213702441074752) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 2147663880) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 83571943604235) (lf 936859785516154954) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 88858040197222780681601030) (lf 8412634126500250615852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 936859778536783880) (lf 2056315) (lf 2056315)) (lf 112159514787892))) (node (node (node (lf 73735) (lf 139646433312779) (lf 73735) (lf 73735)) (node (lf 1107989974220161190) (lf 1144034160575987764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 2007062) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 8191291198819703324692) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 112155286732840) (lf 1812127763) (lf 1812127763)) (node (lf 117111478853827) (lf 123158724870216) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 16846143582) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375457) (lf 882806693040783396) (lf 3375457) (lf 3375457))) (node (node (lf 12819095707) (lf 11543150636) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082829) (lf 1116998268758081600) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 262152) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918817895927611416)) (node (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 9150593986731289870426) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007229) (lf 7674539165976971395084) (lf 2007229) (lf 2007229)) (lf 1035927978913873974))) (node (node (node (lf 221195) (lf 100065759117336) (lf 221195) (lf 221195)) (node (lf 69823350956079) (lf 116560447045686) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587355) (lf 1130514567479771162) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 14898937878) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 12885426216) (lf 14295408787) (lf 14295408787)) (node (lf 56629748359235) (lf 125358553464916) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023753) (lf 1130514570432561222) (lf 15504023753) (lf 15504023753)) (node (lf 3457387) (lf 7674728331454972461094) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 819749697295401004) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 101166210138120) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138728)) (node (node (lf 103365704237220) (lf 1035927976698888244) (lf 103365704237220) (lf 103365704237220)) (node (lf 16577716423) (lf 1144050653250650218) (lf 16577716423) (lf 16577716423)) (node (lf 2105599) (lf 7453340366678639755276) (lf 2105599) (lf 2105599)) (lf 15301640203)))) (node (node (node (node (lf 1597573) (lf 109960223342664) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 1035933474257109044) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 138001997414408) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 918817893981454360) (lf 385055) (lf 385055)) (node (lf 106115691421881) (lf 8265096208204882935862) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305041) (lf 16443031590) (lf 15101305041) (lf 15101305041)) (node (lf 3211591) (lf 891802890870751264) (lf 3211591) (lf 3211591))) (node (node (lf 10404368998033136959498) (lf 954873077803057192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 50033081294923) (lf 136354877866086) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 693635708220506120) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 882809992917844030) (lf 3391869) (lf 3391869))) (node (node (lf 1026915284114751620) (lf 864785693569187884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502292496) (lf 981896876067078220) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 111063023042568) (lf 17114783927) (lf 17114783927)) (lf 981879286095626284))) (node (node (node (lf 2483134469) (lf 116555346771979) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 1144026463994478644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 1130496974890811412) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 7600842271574581133446) (lf 918828887084204072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 14161600707) (lf 112163071557696) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1130534359763107882) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391829) (lf 999906875724562464) (lf 3391829) (lf 3391829))) (node (node (lf 120958896734348) (lf 1008926169741606952) (lf 120958896734348) (lf 120958896734348)) (node (lf 44535388921925) (lf 9371900858127027437632) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819088) (lf 107756703105032) (lf 17181819088) (lf 17181819088)) (node (lf 116557292929035) (lf 1071971072872398928) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 127005875298467) (lf 8043735273822407524396) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 9150566961834990714964) (lf 1745107) (lf 1745107)) (node (lf 2089211) (lf 81373255860236) (lf 2089211) (lf 2089211)) (lf 125353386082356))) (node (node (node (lf 1368199) (lf 900803493189976088) (lf 1368199) (lf 1368199)) (node (lf 136902151184537) (lf 1117015860944044084) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034767) (lf 138001997414422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293473) (lf 262166) (lf 3293473) (lf 3293473))) (node (node (lf 12013707411) (lf 125351036878888) (lf 12013707411) (lf 12013707411)) (node (lf 125907840344261) (lf 136352864600136) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219110) (lf 134703463465030) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 8191291207615796346916) (lf 3514795) (lf 3514795))) (node (node (lf 35736342700049) (lf 954857684640104492) (lf 35736342700049) (lf 35736342700049)) (node (lf 121510062301325) (lf 918844282260521032) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 108856349032456) (lf 2007251) (lf 2007251)) (lf 1008889885857349643)) (node (node (lf 783720904639398026) (lf 9371972904725949218860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262509764628) (lf 1144034160576118874) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69826438225983) (lf 101164465258508) (lf 69826438225983) (lf 69826438225983)) (lf 13422878792))) (node (node (node (lf 1269899) (lf 112160387203096) (lf 1269899) (lf 1269899)) (node (lf 106115691372703) (lf 126456051843126) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 138000118136864) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 114361557975062) (lf 3457325) (lf 3457325))) (node (node (lf 954846693886673028) (lf 14630469672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12027736546106338197510) (lf 139652204838996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876169) (lf 1130517869235929162) (lf 1876169) (lf 1876169)) (node (lf 3482023) (lf 936849888971980842) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 1026930673317609544) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 936839987327189000) (lf 958517) (lf 958517)) (lf 116557292929064)) (node (node (lf 103365704188044) (lf 13422362676) (lf 103365704188044) (lf 103365704188044)) (node (lf 2040021) (lf 81371712356360) (lf 2040021) (lf 2040021)) (node (lf 17249018081) (lf 8781559983183671934988) (lf 17249018081) (lf 17249018081)) (lf 868363))))) (node (node (node (node (node (lf 548869) (lf 17046683659) (lf 548869) (lf 548869)) (node (lf 4228243495) (lf 15301640244) (lf 4228243495) (lf 4228243495)) (node (lf 2040009) (lf 137999044263944) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 999880487445118996) (lf 3162371) (lf 3162371))) (node (node (lf 9887797105876965343236) (lf 126454038577176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 140200551833759) (lf 8043645207327418089526) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 138002265882656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 891820483057057814) (lf 3473717) (lf 3473717))) (node (node (lf 1253401) (lf 16643981352) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 693631310173929480) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 13289062470) (lf 3252619) (lf 3252619))) (node (node (lf 29139809902627) (lf 125355869110316) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966972619) (lf 1144024264971468872) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1507336) (lf 8523817079) (lf 8523817079)) (lf 136348770959400))) (node (node (node (lf 1335435) (lf 981896874993221643) (lf 1335435) (lf 1335435)) (node (lf 100067571941522) (lf 1008916274136809524) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510733373595) (lf 137998104789004) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 8191102047635353419796) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 9150566928849641881624) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 9150566945342316298294) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130512369261789222) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 13153894432) (lf 3490121) (lf 3490121))) (node (node (lf 12684845205) (lf 1008918473160097832) (lf 12684845205) (lf 12684845205)) (node (lf 99740291179273090748661770) (lf 8412616123096857378880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 882786895388639240) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325))) (node (node (lf 30239321546787) (lf 8265042159511796252716) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027432137) (lf 9150593979034708475980) (lf 14027432137) (lf 14027432137)) (node (lf 206716307161204) (lf 999903577189629960) (lf 206716307161204) (lf 206716307161204)) (lf 1116987274916986924))) (node (node (node (lf 11074117765) (lf 1144034160575987723) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841255) (lf 1117009263874179124) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 1130514567077117972) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 1071957876316946452) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 94565113888808) (lf 5436088337) (lf 5436088337)) (node (lf 46734143692867) (lf 126456722931776) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076771388835266596) (lf 16443293766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 12349374500) (lf 3359067) (lf 3359067))) (node (node (lf 6375612447) (lf 1144037459110920232) (lf 6375612447) (lf 6375612447)) (node (lf 51132458639373) (lf 8486511185782886891584) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 84664543035400) (lf 974899) (lf 974899)) (lf 83571943833624)) (node (node (lf 1035927981531652230) (lf 9371900847131911159852) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 909804095509020684) (lf 2105595) (lf 2105595)) (lf 139647037456436))) (node (node (node (lf 22541666230281) (lf 7379472332187444281368) (lf 22541666230281) (lf 22541666230281)) (node (lf 1116998273120780440) (lf 1144040757645852724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202833862875) (lf 137999044313114) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 891802890870751254) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 900819985864507432) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 125358016593996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1130517868430622782) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))) (node (node (lf 87046201075363972919787536) (lf 1116987273641361452) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1695823) (lf 954873079279550536) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 747687700647411720) (lf 2023603) (lf 2023603)) (lf 1143997877296545816)) (node (node (lf 24741897609229) (lf 9372062976718496792620) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 9371981940512506298464) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388927) (lf 7453250294686092181516) (lf 140204310388927) (lf 140204310388927)) (lf 14227767307)))) (node (node (node (node (lf 548883) (lf 1144019867529101376) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 17046683700) (lf 12819226795) (lf 12819226795)) (node (lf 15101239449) (lf 2007048) (lf 15101239449) (lf 15101239449)) (node (lf 3252619) (lf 101165002129428) (lf 3252619) (lf 3252619))) (node (node (lf 13758472325) (lf 8265006119719660945432) (lf 13758472325) (lf 13758472325)) (node (lf 1144019871287591070) (lf 9371846809433940754486) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457250336) (lf 16845668388) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 999907975236206614) (lf 3309887) (lf 3309887))) (node (node (lf 18143619751945) (lf 954868679756480552) (lf 18143619751945) (lf 18143619751945)) (node (lf 1477224663142137864) (lf 15033253984) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 109412288167125515646877738) (lf 101164465094664) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 15973417070) (lf 3449251) (lf 3449251))) (node (node (lf 55528894308389) (lf 139649520484396) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040845519) (lf 8412670172889455689804) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 13556596744) (lf 8523800631) (lf 8523800631)) (lf 819749699509993516))) (node (node (node (lf 1597603) (lf 112157300195339) (lf 1597603) (lf 1597603)) (node (lf 11363716796102272647188) (lf 954875276826345524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 1130512367516958732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 12349243412) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 9371972893730832941080) (lf 1695883) (lf 1695883)) (node (lf 5570617411) (lf 9150593966940080570422) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 16443064362) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 107764488110112) (lf 3293515) (lf 3293515))) (node (node (lf 12684796045) (lf 1144026463994478632) (lf 12684796045) (lf 12684796045)) (node (lf 120410416439491) (lf 918839884214009920) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 999880487445102600) (lf 16040911023) (lf 16040911023)) (node (lf 3473791) (lf 936857586492899398) (lf 3473791) (lf 3473791))) (node (node (lf 30239724199971) (lf 7822338316140471222316) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399313) (lf 9371972922318135263308) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 1071964470836232200) (lf 2040055) (lf 2040055)) (lf 109960223064116))) (node (node (node (lf 13221798021) (lf 1144039658134208523) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287311026) (lf 1035947767908483124) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101305045) (lf 134701180551190) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 8191237155624174780436) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 426024) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 112163608428616) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 16443375696) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 111061680865316) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 139646433312808) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939109294114897932) (lf 1035933474525855808) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 999883785980035080) (lf 811091) (lf 811091)) (lf 10201686040)) (node (node (lf 162730472669192) (lf 9371927868729675431980) (lf 162730472669192) (lf 162730472669192)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 7010456379322219577356) (lf 2105565) (lf 2105565)) (lf 900819990092513334))) (node (node (node (lf 79791760533807327459983364) (lf 918817891967991832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1548461) (lf 105565330604086) (lf 1548461) (lf 1548461)) (node (lf 140202833862863) (lf 138001058578458) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457321) (lf 13153894422) (lf 3457321) (lf 3457321))) (node (node (lf 10182981044251920580612) (lf 1008906378532012072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412670172895966150788) (lf 139651667968076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 936856482484977732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 999900283486847014) (lf 3359083) (lf 3359083))) (node (node (lf 2886000675) (lf 7822239236948668891180) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 981894677043822664) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 855774093314916360) (lf 1859795) (lf 1859795)) (lf 100064618266664)) (node (node (lf 95119232770189) (lf 954863182198259764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 1117018059967381604) (lf 1827015) (lf 1827015)) (node (lf 9445881521099733975230) (lf 882806691430170636) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 14630871130)))) (node (node (node (node (lf 1138821) (lf 1008916276754251848) (lf 1138821) (lf 1138821)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 134703328296968) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))) (node (node (lf 647185) (lf 8412616101106624823320) (lf 647185) (lf 647185)) (node (lf 21475369022) (lf 9150503894947532996662) (lf 21475369022) (lf 21475369022)) (node (lf 15101321425) (lf 1103490771363348516) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 1071957876719599642) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 105560230330408) (lf 1269787) (lf 1269787)) (node (lf 1646789) (lf 136354743648356) (lf 1646789) (lf 1646789)) (node (lf 7315742765) (lf 999876089398525960) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 122058944790596) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 104465953177608) (lf 16712130743) (lf 16712130743)) (lf 900814492534374444))) (node (node (node (lf 2483101701) (lf 981901276328181844) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 1035940071326974004) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 137998641659924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 114359142055956) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 11543085096) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 1144014369366818870) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130512369530224682) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 130854232637472) (lf 3178833) (lf 3178833))) (node (node (lf 120958896783508) (lf 116555346772008) (lf 120958896783508) (lf 120958896783508)) (node (lf 981896882577490058) (lf 8412670166292385923136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105583) (lf 91262015422472) (lf 2105583) (lf 2105583)) (node (lf 9060024331) (lf 999910180299456586) (lf 9060024331) (lf 9060024331))) (node (node (lf 88859811084653856798556166) (lf 918828889097732140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 999910174259494920) (lf 1040507) (lf 1040507)) (lf 119855827861556))) (node (node (node (lf 188423) (lf 774702701744554008) (lf 188423) (lf 188423)) (node (lf 106115288719513) (lf 1026943867054456884) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810645) (lf 2056214) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 855768595756695574) (lf 3211553) (lf 3211553))) (node (node (lf 3422773267) (lf 116553870114856) (lf 3422773267) (lf 3422773267)) (node (lf 117111747289283) (lf 125357748158536) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 16443621486) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 891813892295540772) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1144019866924957760) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 12348293128) (lf 2023669) (lf 2023669)) (lf 954846692946640920)) (node (node (lf 10994736874783047434250) (lf 9371954890327439704108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308438262509879316) (lf 9371954915616207143002) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1810621) (lf 8191048000041778364428) (lf 1810621) (lf 1810621)) (lf 1116992772475125814))) (node (node (node (lf 352267) (lf 8043600154838469885976) (lf 352267) (lf 352267)) (node (lf 69823350956063) (lf 119858981978166) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 1130534358689366042) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 104465953177622) (lf 3244331) (lf 3244331))) (node (node (lf 10268876933) (lf 13422362664) (lf 10268876933) (lf 10268876933)) (node (lf 12027628456416746422278) (lf 126458065109076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 1103496271203270726) (lf 2040039) (lf 2040039)) (node (lf 3244399) (lf 7674737338654227218470) (lf 3244399) (lf 3244399))) (node (node (lf 15235063971) (lf 9150404810258172526636) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1008916274808094792) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 882796790993436680) (lf 991349) (lf 991349)) (lf 105562176487464)) (node (node (lf 95119165653132) (lf 1116992771199516724) (lf 95119165653132) (lf 95119165653132)) (node (lf 135254830104774) (lf 2056309) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249067233) (lf 7453376395475658784780) (lf 17249067233) (lf 17249067233)) (lf 15301959780)))) (node (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 3557187619) (lf 1116998268757737524) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961290) (lf 134703730999304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 91269397528596) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 9150503878454858579992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1153027620231151800) (lf 8412670160794827784246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821457) (lf 16845684774) (lf 17248821457) (lf 17248821457)) (node (lf 3227975) (lf 11140382752) (lf 3227975) (lf 3227975))) (node (node (lf 14698143899) (lf 1026930672914726952) (lf 14698143899) (lf 14698143899)) (node (lf 58829979623499) (lf 139653412798566) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 747678904554258440) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 891817192172601406) (lf 3416479) (lf 3416479))) (node (node (lf 125355399856260) (lf 9150449846254446313516) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502259728) (lf 9150566957436944203852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 114361557975048) (lf 2023655) (lf 2023655)) (lf 1008900883859898412))) (node (node (node (lf 2483200005) (lf 1144030862645379156) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 981901273039798324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 16442884116) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 1140957193) (lf 954857684640038952) (lf 1140957193) (lf 1140957193)) (node (lf 15235342531) (lf 116561118134336) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 2007224) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424597) (lf 1071964470836232224) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 1117012562409111592) (lf 1302559) (lf 1302559)) (node (lf 59928820162635) (lf 8265123235300205346880) (lf 59928820162635) (lf 59928820162635)) (node (lf 958547) (lf 108856348950536) (lf 958547) (lf 958547)) (node (lf 119855827861515) (lf 1071978769453793374) (lf 119855827861515) (lf 119855827861515))) (node (node (lf 127005875364007) (lf 8265096202707324796972) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 693631310174011404) (lf 2056411) (lf 2056411)) (lf 125351036878859))) (node (node (node (lf 1630343) (lf 1026904284635398168) (lf 1630343) (lf 1630343)) (node (lf 105565532897432) (lf 1144037459110920244) (lf 105565532897432) (lf 105565532897432)) (node (lf 69825498701915) (lf 138002265882646) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 12348293142) (lf 3195173) (lf 3195173))) (node (node (lf 14161191059) (lf 136347495333928) (lf 14161191059) (lf 14161191059)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 114361558327376) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 12349390886) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293657) (lf 981879282806980652) (lf 53330676293657) (lf 53330676293657)) (node (lf 990906280989769924) (lf 9150503904843137646664) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 111055640723464) (lf 2007219) (lf 2007219)) (lf 1026904286984699928)) (node (node (lf 95669055742090) (lf 9150620983040286703660) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916741) (lf 9372063002007264231514) (lf 14295916741) (lf 14295916741)) (node (lf 14093884496544902529118) (lf 909804095509102604) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 13422362635))) (node (node (node (lf 1400971) (lf 116558433779736) (lf 1400971) (lf 1400971)) (node (lf 140200686117047) (lf 12214681654) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587295) (lf 2007072) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 122058139484182) (lf 3522861) (lf 3522861))) (node (node (lf 84022336846697872777953286) (lf 15033172008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15503777987) (lf 123159932829786) (lf 15503777987) (lf 15503777987)) (node (lf 2040009) (lf 1130525565817438282) (lf 2040009) (lf 2040009)) (node (lf 3359091) (lf 999900283755282474) (lf 3359091) (lf 3359091))) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 9150611991234194735176) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 999890383049900040) (lf 2040053) (lf 2040053)) (lf 123154362794024)) (node (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 1745049) (lf 134700106678280) (lf 1745049) (lf 1745049)) (node (lf 17249018049) (lf 9932292116) (lf 17249018049) (lf 17249018049)) (lf 1138794))))) (node (node (node (node (node (lf 155659) (lf 900825487650652224) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 15435874356) (lf 7449468967) (lf 7449468967)) (node (lf 1646745) (lf 134701180551176) (lf 1646745) (lf 1646745)) (node (lf 3187075) (lf 7674539170375017906196) (lf 3187075) (lf 3187075))) (node (node (lf 11611021453) (lf 10201415704) (lf 11611021453) (lf 11611021453)) (node (lf 864796144030826654) (lf 8412580088802280210486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332555735073) (lf 138003608223776) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 936856480001851414) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 17046683688) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120453641) (lf 139652607492186) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 747674506507681800) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 13557497930) (lf 3375481) (lf 3375481))) (node (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 9372062992111659581512) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 12751192072) (lf 8121147495) (lf 8121147495)) (lf 139646432772107))) (node (node (node (lf 1597579) (lf 981896878281670732) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 1035937872303685684) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 93468420816916) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 8412724187497681911832) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 9371927874227233570870) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1130514568285077542) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 13288128544) (lf 3195211) (lf 3195211))) (node (node (lf 14832328853) (lf 1026932871938015272) (lf 14832328853) (lf 14832328853)) (node (lf 99740291233317385855918090) (lf 9150485886046581620800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538181550126) (lf 891794094777597960) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359103) (lf 936856486981271620) (lf 3359103) (lf 3359103))) (node (node (lf 30239724216359) (lf 900814490588217388) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206733) (lf 9371954907919625748556) (lf 15101206733) (lf 15101206733)) (node (lf 206716307161204) (lf 891820483057057800) (lf 206716307161204) (lf 206716307161204)) (lf 1144008871808172043))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322663) (lf 1144030862041055284) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 1130534358286712852) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 7305766418486741418004) (lf 3293463) (lf 3293463))) (node (node (lf 14026940557) (lf 1116987273641295912) (lf 14026940557) (lf 14026940557)) (node (lf 55531042021443) (lf 12885770304) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382180388) (lf 16845946950) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391835) (lf 104464611000356) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 125351439925288) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939109294114947140) (lf 1008911876761583680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007715) (lf 747682203089190920) (lf 1007715) (lf 1007715)) (lf 819738704125280280)) (node (node (lf 8486322024707295297670) (lf 8265123224305089069100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728659) (lf 1026937270387376212) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 1071933684510277644) (lf 2056413) (lf 2056413)) (lf 139646432870411))) (node (node (node (lf 40134926016521) (lf 8412490000317058220056) (lf 40134926016521) (lf 40134926016521)) (node (lf 136352328261784) (lf 136347495776308) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025195679) (lf 1130494776270176282) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 11140382742) (lf 3309863) (lf 3309863))) (node (node (lf 46732801155093) (lf 918834384642424872) (lf 46732801155093) (lf 46732801155093)) (node (lf 7822338331541218279556) (lf 126457528238156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 1130525565012131902) (lf 16577781959) (lf 16577781959)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 1144008871808237612) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 765702099425329160) (lf 2056419) (lf 2056419)) (lf 94560953106443)) (node (node (lf 1351139264859291684) (lf 12214255668) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9003002017000365523092) (lf 1117015860944126048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 12349177868) (lf 140203773386943) (lf 140203773386943)) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 918844284206678088) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 900825483422728244) (lf 16040452267) (lf 16040452267)) (node (lf 16711852185) (lf 2056200) (lf 16711852185) (lf 16711852185)) (node (lf 3260675) (lf 891794094777696276) (lf 3260675) (lf 3260675))) (node (node (lf 13758734477) (lf 8412580072309605793816) (lf 13758734477) (lf 13758734477)) (node (lf 9371810785588483047582) (lf 7822338321638029361206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401323032608) (lf 134702523777060) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3350935) (lf 999913472794427414) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527668744) (lf 981890277923356712) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 114912455614661) (lf 136354475212896) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176132714901618730) (lf 882782497342062600) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473785) (lf 108864805060676) (lf 3473785) (lf 3473785))) (node (node (lf 55528894341157) (lf 7379562415175108132908) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 8486457149184428113996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 13959299080) (lf 7986798647) (lf 7986798647)) (lf 11543085063))) (node (node (node (lf 7158066364012550996100) (lf 112159515033676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461588500) (lf 981896874993221684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675162) (lf 1130514566540247052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 107762072190996) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 9372062965723380514840) (lf 1302663) (lf 1302663)) (node (lf 6644359235) (lf 8486529194683838267446) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 16845717546) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 108863999754272) (lf 3391821) (lf 3391821))) (node (node (lf 14832279693) (lf 981901273039798312) (lf 14832279693) (lf 14832279693)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 1071938082556772360) (lf 17114718415) (lf 17114718415)) (node (lf 3506559) (lf 999907981276201030) (lf 3506559) (lf 3506559))) (node (node (lf 56628003266595) (lf 8043699245025388494892) (lf 56628003266595) (lf 56628003266595)) (node (lf 15101206673) (lf 1117004865827848268) (lf 15101206673) (lf 15101206673)) (node (lf 2105593) (lf 909835981346619400) (lf 2105593) (lf 2105593)) (lf 109955995041803))) (node (node (node (lf 882795696851353733) (lf 126452897759334) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1107986675685277862) (lf 119853881704500) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 137999849668630) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7674737328758622568468) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 105557411659816) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 116561655005256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 16846028880) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1144050653250650152) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082885) (lf 9150620994035402981440) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 1071941381091704840) (lf 811059) (lf 811059)) (lf 864774700399067160)) (node (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1144030862041235540) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105533) (lf 7305604284502109274124) (lf 2105533) (lf 2105533)) (lf 954863185621057590))) (node (node (node (lf 79791760605864921497911300) (lf 1026904284635496472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 1130507970409906202) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522857) (lf 13288128534) (lf 3522857) (lf 3522857))) (node (node (lf 83418980840614172431630340) (lf 1026920777309929512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412670172896167501956) (lf 119860995244116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 936856482887630916) (lf 1892581) (lf 1892581)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851))) (node (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 765703198936973320) (lf 1859763) (lf 1859763)) (lf 1105960)) (node (node (lf 103915460059277) (lf 1008906378532012084) (lf 103915460059277) (lf 103915460059277)) (node (lf 2023647) (lf 1144039658134257764) (lf 2023647) (lf 2023647)) (node (lf 9445881521099197104318) (lf 936849886958714892) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 1026930675263766600) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 1008911876090232884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52233044189259) (lf 138001863180296) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 385035) (lf 7822338305145354944536) (lf 385035) (lf 385035)) (node (lf 175926223028256) (lf 9371864823832450269238) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 1130514568150859812) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 1270031589404983306) (lf 1116998268757737512) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1712329) (lf 139653278580836) (lf 1712329) (lf 1712329)) (node (lf 7315693645) (lf 1071933684510195720) (lf 7315693645) (lf 7315693645)) (node (lf 3219847) (lf 130855037943876) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750363153) (lf 8265123241897275113548) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 107764488110088) (lf 17114783975) (lf 17114783975)) (lf 918828891312324652))) (node (node (node (lf 4630585349) (lf 1026937272333533268) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 112157300195380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1103472078591655956) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 130851816718356) (lf 3326223) (lf 3326223))) (node (node (lf 1695903) (lf 864785690750451752) (lf 1695903) (lf 1695903)) (node (lf 15235326147) (lf 9372062982216054931510) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 891820483057057824) (lf 3277139) (lf 3277139))) (node (node (lf 120958896783500) (lf 1117009263874179112) (lf 120958896783500) (lf 120958896783500)) (node (lf 981897982089117834) (lf 954868681233039424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958097) (lf 180232) (lf 1958097) (lf 1958097)) (node (lf 100064618266635) (lf 1071967774337515594) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 88859811120685952352403462) (lf 9150503889449974857772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933395) (lf 8486484175180238897236) (lf 5704933395) (lf 5704933395)) (node (lf 1007723) (lf 999913472794427400) (lf 1007723) (lf 1007723)) (lf 119856096297012))) (node (node (node (lf 319495) (lf 83566373699608) (lf 319495) (lf 319495)) (node (lf 136902151184567) (lf 1035951066443415604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810637) (lf 138001460477974) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 891797393312530454) (lf 3244321) (lf 3244321))) (node (node (lf 5570256915) (lf 119852807651368) (lf 5570256915) (lf 5570256915)) (node (lf 125907840311491) (lf 126457259802696) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 16846274670) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440993) (lf 936849888569327652) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 900814488306352172) (lf 14966841503) (lf 14966841503)) (node (lf 121510062301381) (lf 9372062987713613070400) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 104457765650440) (lf 2056437) (lf 2056437)) (lf 981868290710913048)) (node (node (lf 96218878664867) (lf 1026915280154820652) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308434414017740820) (lf 9150621008329054142554) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153058959936684220) (lf 8781343810401557757964) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 12886007872))) (node (node (node (lf 614411) (lf 8264961083723387158552) (lf 614411) (lf 614411)) (node (lf 96114251527134608588390430) (lf 123157516910646) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 134701180551200) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 107764488110102) (lf 3309867) (lf 3309867))) (node (node (lf 14295441557) (lf 13690830888) (lf 14295441557) (lf 14295441557)) (node (lf 98531217785703672605851654) (lf 14227947604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 1130517868967493702) (lf 1892553) (lf 1892553)) (node (lf 3285391) (lf 8191291208715307974694) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 9371765739143089799212) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 891803990382395400) (lf 958565) (lf 958565)) (lf 109960223064104)) (node (node (lf 103365704237196) (lf 1144014369366392884) (lf 103365704237196) (lf 103365704237196)) (node (lf 1843413) (lf 134699569741832) (lf 1843413) (lf 1843413)) (node (lf 17249067201) (lf 7674755338759085572108) (lf 17249067201) (lf 17249067201)) (lf 15435874315)))) (node (node (node (node (lf 1335431) (lf 1144024265575612488) (lf 1335431) (lf 1335431)) (node (lf 3557187603) (lf 918844280247222324) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961242) (lf 138002265882632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 8043735262827291246616) (lf 1187979) (lf 1187979)) (node (lf 140750441922748) (lf 954863183674900534) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942032) (lf 1130507971215212582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 882796790993436704) (lf 3260743) (lf 3260743))) (node (node (lf 14698111123) (lf 1117002666804314152) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 16643981418) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 9932275720) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441021) (lf 936853188446388286) (lf 3441021) (lf 3441021))) (node (node (lf 1026915284114751620) (lf 9371810775139363586092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448525) (lf 9371927886321861476428) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 122058139484168) (lf 16577781943) (lf 16577781943)) (lf 1026915282100977708))) (node (node (node (lf 4630683653) (lf 1008926172627337306) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 1008922871206674484) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321749) (lf 16845537300) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 2214731789) (lf 981879282806915112) (lf 2214731789) (lf 2214731789)) (node (lf 15235375299) (lf 119859653066816) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426180) (lf 2056376) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473749) (lf 999907975236206624) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 1026943867054456872) (lf 2214846491) (lf 2214846491)) (node (lf 51132458688525) (lf 9150566950839874437184) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007735) (lf 111055640641544) (lf 1007735) (lf 1007735)) (node (lf 123154362793995) (lf 7674737355146901635140) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 819750800901554310) (lf 8412670155297269645356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 747674506507763724) (lf 1007725) (lf 1007725)) (lf 9329000500))) (node (node (node (lf 22541666164741) (lf 1116976278524985368) (lf 22541666164741) (lf 22541666164741)) (node (lf 136352328261814) (lf 1117018059967332404) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451407) (lf 138002668584982) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 108856349032470) (lf 3162407) (lf 3162407))) (node (node (lf 12013756563) (lf 139646432870440) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 138002669437008) (lf 15504007367) (lf 15504007367)) (node (lf 3391845) (lf 107763280150566) (lf 3391845) (lf 3391845))) (node (node (lf 10625612834976808763408) (lf 1008900880973856812) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 990906280989769868) (lf 9371864833728054919240) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056439) (lf 114354578259976) (lf 2056439) (lf 2056439)) (lf 1035911486239457304)) (node (node (lf 94569476931722) (lf 9371981911925203976236) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916693) (lf 1026943867457142880) (lf 14295916693) (lf 14295916693)) (node (lf 14093884496544902529086) (lf 90169349013516) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 13690830859))) (node (node (node (lf 1663115) (lf 119856968712216) (lf 1663115) (lf 1663115)) (node (lf 140200686117039) (lf 136351656640566) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 2056224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 130854232637462) (lf 3375413) (lf 3375413))) (node (node (lf 10256524826167014998022) (lf 15301640232) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8486430125394151096454) (lf 125358956118106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 1130534361910591562) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391859) (lf 1071957877793341482) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 9150620998433449492552) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 11408850952) (lf 2007269) (lf 2007269)) (lf 125353386082344)) (node (node (lf 3154468903) (lf 14227767348) (lf 3154468903) (lf 3154468903)) (node (lf 1843401) (lf 81372115009544) (lf 1843401) (lf 1843401)) (node (lf 2105569) (lf 101165002047508) (lf 2105569) (lf 2105569)) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p27256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27431887050c8640cc62880cd18150db622f85dd06da0ddc18541d38ff616f458185b303a619cc38b862f09de027458c845f0a46177213bc299158d058e2b5855f0226408c126406580a6301403d8c410462240c2de856b0abe16ec61982931f9e02d405b813d02a605541298fc9110e01948168bdb10a630b40858c5718c2314410082770d1a1b3c31a865b013a116c0b14c2d80a601ec6408c8718f6080413b868d0c571b3c31a862b013a0dac1b88375185a3212816c15302aa02dc05a855f0b7615a48168c81190e176c8128c88a05b054c0aa80b7016a157c2dd85690216315c63085db18c6409681285329f9f3014618888698db014c060814102be03f4632cff70cad30c67d780d9205a30c4624c10d189530ce6028c410ad6157c2dd903d049a093c0a98211051930166198c65180a3124085888698673f3c619811118d940f62d88266a077186c38a863f020140e633b86cf0c5540de81a86929f9f03947e7503382ee082c0f045a78b4e401e2e187090e3a1c6a7edc6fb0cd9336627483f4988331048188ac704de17242e2829e8b5315d42d446158c2a1b02637c263053931067ed8c5718de33648198c41200e40dc443500799b240cc6208409200e097a819c5bd16063d8406c8faf02aa339c22e8b0d02221004131500799b228242bd8c81020e401c4434fdb9fb616ec5048289207215ec8039033110d401e2de8b031ec2096c8038b1ea073408c63550079ffe1c1c39487271f4611742018b0c9fff16142d346aba00e3ffc6578ffd181e074c06086aa8d8f1c743635033a06640b46075033989640cc0868c02a06f041c64050358e1a1c2a819cc49204630c22d4c5a9076a10ec38483d50d771c7435d50319ec209c453e502f82a60a42615c031006630ac0918c40a05b042c0848c34a0571ca43938fa2a05331a42828c72a04f0e3423f502589d60fd2811c0d91fa140860888134a03f1394299501d82a604d280dc5bb0522095414646ab813a1aac33946718e2a19c280cc5c51f39405e2de8cb71eea32d2616c5bd066630b419c80310109198e38286629817314461d8c0b202b042407e461f8e0a187a809c05501fd183602a860ca02302dc1484c2d8b7a01fc7ba8333185a0d4c67b500f994e135467946278e2e189a7e2c37b1f8940361b9837719e5402e318809ca0131c1434e416782ce07827e2c0790b7a3f12803c07300ea31ac6578faf041a401601481e0a00708340f0500198fe3ffe0a08c549ffb16f41b983771ff7332c7eccf75198d32fe035800101f90c9e1938cbf042217242e385bb04823f9c14843278422016c193816f1fb13fe67fa809c9fe73fcc04e4ff78e0a190a7fac6430e0a18c27f9c63309ce03f2306c09d0c62183432181029fe31c5431f4327864e084402d8fd9837e090465f465180aa3f62193c5c9042201e47e481f319ae16f400c802d1fde028c05b813d02ae024419b8339195e00a47e8807518aa31ac6698ccb01a60de420d8505064e194408c4fef8b9208442e285bb051a0a4412082a09f9305dc0f0465f9f92197a7f6c14701f93fae108824e9fd31c5432f4fe782a604da7f2c7170c993f8e0fb81fb00fa08347f0c17103c13f7e38a86989fbb046404e864d0d571c5c31746518ca21bdc35546078c0e194c0b04fdb8b9217142dd82a105113f660698fd7813a3f563188fd38c1a190c07f4fd182a63eba7e7c5c90b8e04d27e6c0fd00d63f2e31f8fc98e2a186a7e3c6550c771c5c31d41a180fa06827e2c35306653da603f8f689f873dd41fa4fc18e561bbe38e86ee834308340ee4199833200640d04fbf82da06ca7dec5bd06ea0dc467c8f7519fd3eee05780b105213ee61f280fa9f6f16147cf85de9f6b006c7d9c02d032d3ec62c585df0c331c9c30c87198e32170a7d7c5bd1e9701ec090428b8b0a3d2a144c28b016a0a227d6c5bb042a14cc7d5c0b705191a2e2f985290bd5185e30b868a82f705e40bd85729f0309ac22b8f808c2b18543884f9f8e4e18647cf4fa984d616042eb4fa781120d8a7d2c5870b493e8e2c28f909f431c7434046138e16184c34982949f3f1c1c2d24f9d872214ea7cdc221005d3e660ba802e9f2f01140cd45e18b1a17827cac15d052d1a2639486889f27122435d871d0da93e462da85e09f1f184c3494f8d88aa175a7b5c22b0d07170c7b586829f170bf41604f89843606ac11c46bd8e1a1af27c3c5bb0b2217aa325c6150c953e1635c86c58e521b12380c5530d921c343804f838e1a1a0a7c0c089026d3d662b385591eb13dfe13585d683b308340ec4f7d8416076a7bdc4891ef31c2c38686d69eef005c01582e689330ae424c4f7580fe0e0c15c83369ee716ec2fb8f7184d2175a273c6f70c89137e17f84df09ce15ca7b7c0ad016600ba7b6c5c30dc23dae386871e82eb05cc0ba85729ed30e1419b4f67871a02ea7b2c44f06bd0e6e1b3839a9ec7113c1b14f618b762c8224cc07f07060cba249c4990926175a187c37d00ba0c3c15882fe9ebf170c14a871b0e3a1a427aec45704da175a7adc5690ab63d661358f5788ae175a7aac43d0b720c74289841d0b861b1439487189ea715d42d384c11ea31c2436fc71d0dbd3d3e22785d69e9b10e420f4f4b8b4e177c7a4c7071e8f1ca439345ab8aea16aa7a2c5750b1216a21e0c3bf078200ba2d2c5750b49) (q (ReplayFast.packedGroup 6 0x328624a8d00990f0dfc1c68d0098f3014c7e143998292106c03985bd18f23dd41cc8c871902331c1bb8cd6990f0c6408a85c90b8e405c1b48cb91f8a04da1ccc5bd070a01fc19b82b305463dd41378053073240cc6408c2b013a18c4382869d19ae331c02982f505f60c1426a8ca0873316f42dd8003070a11fc240807f066e0acc151833306720c6402990171966336418286990d3a1c5438286b50c620e6404e8cb903fa321c3334c7998f232d41b98cca996b31e41048149083601cc029809d0c621c1434e8cbb0a4632dc7e683ed19693f36291805305563f3466cc00300a616f42dd847f05ea0c1c66c4fcd86fe32e47e1c30705e932ee63c8cbb1f86106a7e4c3ed19493f0e1f68cc6997708240a48ccb00e6322464e4cb1892a32a2644c2ab00a6027431887050d3a32c263cc41b18f209bc2b5855f197633fc03e903319563f0c18f825318c640c4069823503a632227e1ccbb00fa40cc655826f185605240398cbf18c53efe1bf849508fd31e62dd838d18f23ef6109901e98f33d8463c83ed1f7a33cc1b3853719ed3ef61b783691f1f14dc67d4f61840a327263cc14900e6014c04e86310e0a1a7463c8cc7071a05240398ce9193232fc6284ce98b76083c271853298f316f42dd8003071a11fc0298c7905560bec17a84d1060e14cc1078cd9892a32e263cc53718f132fe06982350c1931262828c488837106c6694cb189aa0bea20dc5bd08363dd4190463589aa149e04e86350d9e1be42934c9f8b8a14ea643c07f070e16f46434c97810e07ea646c307060a33c220dc41b1995321e19b8021190d321603e81e1003e3212643c5bd00fe321c1994c858b9201f40ee81e1017605c46424c87875202ea642c0c703f5320603e820f03c200b42de8387066d31e60298c85196e33ec060807d2066083c0f08307194e05c41028c97013a072401a86310c3e01ba31bc637013931b608480fe98c3014c08580fe98af01948148c748ccf0804333470b85e20c862af856907e909de2dd870a801f0804006800f02360c840ea4003800631ac09e805318fe315408582769893075400581169883403467c836f19fd30d6316809c985b138c6634c2b9856081c1048c9e985732ac1028ce8984b14145814c0586260bfa08cc00d02311bfe38e86478dfe154a315c5bd0b7631241388b068a4316f455f445f80a6072401a806a84ef01cc06981171fa6193a001c003193a05542918c0508be148413b445f8b7a157c2b4807500ee3f0c65b42778a4605540a9813d00a609dc6588c7b018218ac22f809c8c57148c05b80b50abe16ec2b48209204a32ea22fc62b0a4631ec085864684ef18ac0a9813d00a6059c61582770216320461282010062027431687150c4a020c0f181e508be31e2615c16702a630ac09e80530c8e0272615c2011981191e323862b027a014c6158630984b30940918c3488bf05bc22f819698571c143218100980b0554669470b89d614ca323c0030c8e3272290c3790a423ef2333c2091975191e1188155016a02bc2af856919b20712315c15518c230140a98c570006313c2918c510402312c060813d00a601d404e86350d9e1be408a8065016e02d405780a90b7a1484631850518ba0cdc016862b09a20702315c5db0a4d188e04781f88a4302dc05a85bb203d000e62a800302cf030463f4003985a04540328155027a02dc05a80530006072463f870b0a421bdc6204003985a055409e80b70152014c6158205000609dc0858c35190e048c612807102ce18ac3334167816a02a47df81b302ce31ea001c0530c461b3c33381b30016000c7e6462380a6188c3238cbe98b70de47de4c2b985a054c09e805318563204060810b207601aa624c5bd14e93106322813d1867014c0858100985b054c58c4c058b7a0dc41ba8c5d1eea316a58cccc1046a3152290c1ff02da01d42dd86330cca02740db84d10a4214cc7de8d0283a3034c0a38075046a045c0e887279fee193a33bc6cf0ced1c2e6468caf0d5701f47f046a183320674346c17103ed19b634786a08cd701140f68171032d155e317809c8a4701f48194277821231220e9c10b18d9074606980fc82c701d40e84065980a19ac22f8c410a4606742b5855f00ca02bc05a815304a613bc0e04065980a19ac6208f610aae01940b182770aea078c03d80530b92171c2b5855f0b663ebc06c813b03da074c129826f20360a2c0fe8c9d18fe32bc0b686aa83a7240c0e98f6104ee1a0438786fb0cda068c0e546818aea3ffa335cc050aae01ec62085c90ad6157c03281630cd6094c81981f28cd717240a9901b041a07ca2abc1d30aae323232dcfaf01b204ea2abcc051882117c0cb85238ad6157c014816f1fa2094a22fc5c90b8e116e024804502750db67c7866a83a709dc0e98a0884ef31040328c0502c6096458f41d3920606340c48185030631040328c0502c609542bd8f6100a601ec2e4856b0abe16147ff82770e0e1c2c11387290e1a2b1c4c48b130e4e1a4c14c8295018209bc0a1827304a640cc0e981f9024630ea13bc9030af63104602806502c63d847ff870b0e1a1a4c38387290e4e1c3c37d86a30e121c743408585031a06240c2818304aa014c03d82310aae16f42b585670abe16cc11580e504ee0304563829504de050c139825316061fec58984cf05860c5456c81d306da) (ReplayFast.packedGroup 6 0x136464e40ad81aa003c03280ad0a46059c29086670b6616f403d80030242036406582f11882003c032805304ee01dc04e86310e0a190c18f862f0a0a19166368c468c5f014c283cc6d18750c7e2838c6284ef014c65b8c5d188a01d40848fd681ff332c657850519ad02b632680d5185618ac2de807b0006048406c80cb0052059c1788c410b7602b4385847f07fe12542018c3110f20c1c6598d01195201dc64440ad8172078405640d58d3632e4326869b0c5e18ac03d800302ce16f409080d90d32083c0658f6100a609dc64c8c4f1872329c03a810901fe191437b863301aa027213bc69b0b7a16ec001827708fe18bc315807b02ce048400e80cb00563d8418f8ccb198e2c6462a807705fe18341d58367199d0c7e3178c2c81ab15ac2af8253001e01942e485c5063e035213bc69b0c5e18ac03d80030b7a048400e802b04ee32942718c0484ef18ac03d800302ce16f409080cb1ec2332c58c8c5504ee01dc30646998b761ad2317c69b197218ba323c0c7027518be34d862b0c9a059c323820f0c5e332a326c14d0286312a317c2ab06de01dc7b085bd00f6000c09080d90196014c04e862f0c621c5c38286090c8632bc3268c4f18da30e2326c5bd00f6000c09080d90196014c0b68011006630fa323c5bd00f6000c090802b002e16ec29984f709de14dc385847f07ee100c1758c31191a21e2315c00f18d516ce0078c56873b31440e98c7a815b0d94007806500a602b403a809d0c621c14321839d0a0a329c62e84d918890e760298c63188e136465540ad86ca02e40568053073a32646288077046a02747fa8c0a8a4305346318c5d0a0f141462844d9846a405220dcfdf0c350a2e03d828a873b003c00185bd18e632dc145d0050241003e0b3800e84ef332c1b88cd282333ff466b40d58c560a7c290400f81aa003c00185bd199e09dc08c8cd70516331c06b837d073a3094657439d841a3212145c327193a335c2de85670abe0bc434c427782320354667800f000616f42dd841b1f7e334a08cccb501ab03541b4836701af16f47fd40d58722171429d811901aa331c1c58c7881ab046428e800f00e6014c2de85b30b7633046638bf502923dd41c58ce9199609dc6578f6116062c1c616809d0a0e2c04317858b0e2e136432686e902361c7406b80d50c8d04661c885c50a761a9c183800f0b7a16cc2dd851d023209bc10a853309ee13bc27a8b7116d62dbc2bb828a82331a9c65c80030b7a16ec08c81490d3a11fc240839c8233046466046a787221714353853a8837330420d8cd687330e6466b4c8783fe327208cc30700e6014c7b081190139106e2de85bb083531fe22c83f48d4f15a42af82f1071a0fd234ec1490296339a34dc38b071a0c8234cc4ed09aa2c02339c69b0c7f1c5c353433380fe0cca20dc5db160d0466029862f0c621c5c382864d0d3a0bd40a4800f00e60462007c167001e16f420d85bb000619cc23f8495199d181e303863e801f0e442e2853b0ce61a640078c798b76085435acc2d0a65003e34c841b001e0fb46704699883616f42dd80030ce611fc00786990d6a32e41938c788d6b1a64339841b00e6014c6438cd706ee1ad41cc869d0e0a18c404e813f18fd321e34c8cb498f3125467246998b7a106c2dd80030ce611fc240800f20320e76183836900a61a6410a839d05ea0a8c1558c5f19c51a661b485bb0a66134434c46b586ee0bc42de85bb000611fc02986b505460aac62f900f19660be262fc5bd189301fc19b46b586ee16f42dd800308fe014c17d84d519611a6617c839d8d321c5435a839c8ce7106c2e2837f071a14ea1ccc20719390c6e28f8ae6801f059c007831b0b7a3f6218dc31b0836003c1b4807f0b7a0e142dd800308fe0ccc1d38cce863716f420d85bb0006003c1c2847f00fe0cdc15982a31eea0e64100814900e6014c04e86310e0a1a74663805318f20bd4182849519e1003e20d800f07360c6c62f4277842609da18dc41b001e0e6c2de85bb00060d9423f837306ce0c6c18f8ae9189219cc1d38d008ce7084c3394c4984de17242b5855f0b8a094c818829f158d19ce2dd8533074e138c67b439b85e20dbc1b48f8f1881003e1cc82010292106c0398053013a18bc38b864d0ce6003c1cd8c4918bf0fb4679439b801e0e64100841b190e317c65c8fc90736328462e4cb98b763ef262fc3ed19f10e6e2de841b0b76000c643847f09020e6410080730292014c04e862f0e2e19cc31687150d6a3f240b681d5063a3284631839b0a6e317a650c14900e632fa643c389071a33e2007c399040201cc0a48053013a18c4382869d0c5e1c5c339864d0836000c2de85bb001e3124650847f1966321c17a4cb3860e125467d4c878c9a321a650c399040201cc0a48053013a18bc38b864d0ce6003c624851d08360dfc80c8cfa990f01cc6434c49840205240398c48990f003408b400f883616ec643800f19fe0e347de400f87320804039814900a6027431887050d3a18bc38b86730c9a106c00185bd0b76003c65980b9042611fc17a83071941321e6658399040201cc0a48053013a18c4382869d0c5e1c5c339864d039e09bc20d800f18f2321c10b8cb58a6e333a659c399040201cc0a48053013a18c4382869d0c5e1c5c339864d0836003c63c8c878006014c2de85bb190e11fc17d84d10a66))) (q (q (ReplayFast.packedGroup 6 0x328607c83e6993b12bc256802e99330f54072813a991b0f0c2174c89874e127a631c43b18c5321e298852f01760ebc24f4c858a6202ea14bd037052d31ee2e1853f0b4931e6239856898db01dc03a8c6498d740d42d24c65894a1432631c3b508453186106902e98bb005c0cb4c5b8baa0d7220dc4490865052e1998c4905663d8a0a4c149028e052a0a4c1491caa053c74b4149829a05240a88e588297052c0a48e8280df106c0374c578072015405f808302ce31567f8862498a315fc0ce42f7806e0c1417b8c4f883601b2625cdfb09aa37d2623c471188b0f0c2164c418b3217a261fc14d046a03f261dc3c3088a118c21645fb8bf6175a61cc2bd057615ca61ac44f06b930c615b82e6985b0df417f4c2b81f6309622a8136984714bc2d9465f876a10720d9c16908be197c0d9431186220bfa60fc4390c5d306e05c83b0982f17dc2f44c1388a6175a607c5b10825300e0ab8c02981709b40fc4c0982c202143138654980b0adc1754c03842a3d9a600c63d0c512fe631d80ec82bf00b40ce40eb8c72194c075815f04523e84348829497eb404c273860e96d70df41d841f183e2175a58cc5e70a651c0e381861a8e5308c412f4727805a0ba2392c6210c9a0582391cc652025046e809872702351bae07686eb0c711c6e38d82868e43007c0cb471f8a72175a38ec2b105fd1c6e10a85b28e2f16642d947159eda1312386c4cd05d51c2e362841c8e0b3fdc36647039fe21b3237ec0c706b2024237dc6290df33fdc80946f79f9601aa379c695052d0ade15b82b50ae51bb62fa859908d216ca375cff120251b8e32186b109111b8635186428db70ed416483d28db3189c04146658cca139c08146d18b42094a124c2490aca094226fc05d09bd1b3e1028ca082cf05040b346cd82823182360c049032d1ade2da8fb68bc316d42f0406f80a601ba035c05300d501b6029806c8a1f16dc287450d8b6e1432285c5b70a1514262db8508884316e4210441d8b721072261c577098513162bb84c4822f01cc08b41b380ae06ca08dc07302350bde02c82f6810701c4041432580ee0c9217ac05905e90bee02c82fa85f3016417c41b780ae06da0dac0570369040e02a81028203015408040fd80aa03f2191c077064502160388084845b15ec116422b8af608aa117c57b045d0f5e2bc83d687b715e41ed43d98af20f621eac57907a908a62bd822883ab01d40ea45dd8b6a1772211c5b90845107e2dc841e8d6b16e47a643d38af20f4a2efc5b50bbd178e2da85e2898f15dc26344bf8aee12fa260c57709811ace38686e08c671c7431946af8e3a1aba33cc71d0cf1182e382860a8c7b1c1431e46978e2a30d2302c7150c091a5634b86948d0f1a5c343467d8d2e19f2337c6970cdd1ac636d86d88d4f1b6c36646a58db61b02351c6db0d651a7636d86a48d371bec37946998df61baa347c6fb0d611a2e37d86a28cf71bec37146118e521842333c7290dd9197634786d08cb31b3c37c43b98dee0ee2326c6f70cb1182638b86088c8b1c5c32e45c38e4a170a321c7230b8518ce38d85c28c631c842e1462f8e3e170a2a9c7030aa5184637e855287731adc1dc40118c220042307c60f0021182e30580108c13182400846058c0a0042316c20d03c118ae06980551fd9019609f80648bdf16ec34545ed80fa3df20ecc07d03b10cbe03f832e812301e404841bf80b606fa198c07f06610cd603f8334838f016c0e341c380b6070a0e0c05b0381071602d81c483c301f40f041db80fa076a0eec07d03b9077e03e81de8bd716ec2f745e98b7617aa2d9c5bb0bd115a62dd85ec885f16f421744318b7a10c2219c5bd086510b62de842c85ff017417f44cf8afe133a1f3c58107cd10d62de84348a43000c61145078006306a26cc003182d0e760018c088737000c6014399800630021b2c00317f10cde2fa85d6864f078c0cb406580e6019218fc6fb0cf509de13481f2826714d42eb41318266175409841d188fe0f0c2194167819a041c07e41218006304a08cc18d1ea503fe0b7821300b613940e040d7841e14ca06ac37f0a75032e0018c0e815b000c60f409d8c660272032c0cf022d003e02b81d080074004056800f02ce000c06a83268007003c03f80030b7a18ac090802b066e02e41b283870732035a007c0ad001e000c7f7400f82ce02b400185bd0b76003c0fe828d05220a4c118862b00f6048401480cb03c2321c1ce400f815a000c2de862b00f604840149003001e019407f811906ca02b41cd8c788233003c03280ad0c56035c106821501fd035e2de807b000604840658029015a014c2dd828d05220784149823118620e7403a809d0c5a18c438a87050ca6190c0af80fd189502b60568cc081ab0e1c65c40ad815a16f47ba807f0006157c2b4862b024200ac19b838507e902b6007806501aa035c291852101aa035c29185b30b7a01ec001812101b2032c0b38667015a014c08c8cf318ba311465b810900ea09dc04e8c5b07da33f213bc0531fa9046606a80d70a4616cc2de807b0006048406c80cb02ce199c029807702320274620837106e60fb46814119801e0194291831f00a618c438286430232141428341198c621c1432180530c89035e32680ad01ae0354615862b023201dc2de807b0006048406c80cb02ce014c04e86310e0a190c0298c55187e) (ReplayFast.packedGroup 6 0x3c92845c0e707b5422621f83d285ef0a9417b508780ba016c7704ee380b63b8a842d02f04511e263a187890e8d09461289083820a0fec2d88e0d9dce37fe6ff8e0d1a42041c69c4e0d9aaa37fe706810b021a37fa706ce0d02123972332c665036d3b9e00e801301f534b6084810b1c251dd66a08d61020e34b2369cd41046a3692128c405210616b42d8877500b60084009840907f61d643b287510eaa162c21f84890da63d1c7c8826f04a21d1c27c87430eba0bac0d582cd1dcd420e20484f50ebd34061368d00a1033e84115507f902a1d440ae8806a0fb0334327479f8216043470147758b621dd23c4c1ab0ebd1dae3b58789031206343cf507b8896175a3bac40507f61dd23c0c05d1cf236640858eae8eeb102402e805b0042004c00f84f905d606743ba8f2d1dd636747938ed7060a07243bb47758026007c2c884f9033a13d42f8857d0a6e3e1c2d983e90f0209f43ba8e9f1d7b1dfc6c24e9f80b63b723c0c0b301420ec400f85bb003a1e041128f590ae51e0605880af050d1dd63ba87428eff072476247758042004c175805d00b61df43bb877b0efe1e043ba82cd02ba3af474f84d51d6d41e673d8d9d02163ac283bc05d1b32072476a469f80ba3c12212c013003e067217ac05b04fa0922036c0b300420d44212832e800b188434f830705ea001403650758ada15c40c0507381be036c09a5071889604ea837c169040e06d2836cf6f05fd0e2e1c582fe984717cc6114b19814e029458c46ad8b3617a2213c4271e95196619285250cb21ab2835c3c5057e15ca834c1ff036d046e0a380d3020e046a833c15d20cb0a5c2d5506381b23d2a3ddc387057e0cc23b5c76b0efe06243dd476b831e062c3b5402580b6070401280baa0c31c2436f84bea0bf14a42cb85b2a0bb146c1a3505b877641662d08572a097145c8254f718c063dc2678c2cd19e20f5c2a68551098a40bc1154cf18d7e1b0c33d868719e1415e2a7822ca0ab0b34829c4a5097d41462d08407209940162a185452009413e228849e9ffb166c13e8ffca09b0f0c2168cf907e9412e16584bea09314247e085dca08f15341e884c4a08b128c28b84bf068e410e35186e4a08318c4347834ca07f10e422e841ca04b09b404781f6a03f14640c581ea9e633cac6d083051e613b06373866f03951f2e3df819a8f1b18bc7c182288337066c40185750f961e4c8128fe10fe23d143c687090c661fd62db87fc8f1b10fc21c87e70ee740043f6419b8f261f2c3c68015004a407c27a87f909f21fd40cd8773031606ac760503b84de17be2cb85eea057062c263502980fe01ec2258430a03f02ac01281bea033113c80f45538aa6405e35283d28f371154135879a9fa7115c1af482f8a3620ba612c07900f630923cec44520311e3680b880320521efc3c6479b8b02329a3cccfd304551e363c6858904d63f84815879d0f3210fc2d287090d7601e403d81370262112c07290150f3540de28987a2a06714742f441f980f2005403e8025033a07e2818c4c1205f19ec34247bf84d21efa816c21b045540a680b88030f9609ac7f087f11e8a40ac38490290fcd40ae03c807b08aa04e407b82629fc309ac7f050298d7609ac8128575087e18cc03c807b0b7215243f683d50896039409c50258a2a1ff280fc07f00f20e9c1af501b894a130280cc07f00f61194218482f8a2a20ba80bc25b04d6008a80ac3b507a9400603f807b088e4002807c4410c5d40360728130a00b0f54801c22b18571a1c361402380f2008c00a807b185604c2800c3bd08653ffe03c807b026d3ff62fb85689ff718c433d84be9ff30054012819c8f7f01e403e81f6886b01fc03d83c308e610d23c5c78b0a2a1efa7e9c6871fa5185e2d286170e253fd622e841e9fdf01fc03d8fed878610ca7f0c07900f6114409b4fdf84d20a827eccce107a53f5e2ba85a50e123f5636f86330a8e13027e9c7130b49082e1058177038124860238090923724cc49082cb12353ec62da85150a3e3ec27e7c5cb0b8a05fe0be817f0ae53f360b781c09f9709b46734fc980ae05a4302431185620c427e2c37305563f0e26a82fa9f7f1124646434386760d0c6f94fbd8b16177a7dbd02b0e0d0fce7a885a4857b0f141f982bd0ae520ae7db880f059a20aa7dbc2cf0592205a7c7c5751efb401c7a24c4f989e0bd217cc38b0b6501be1b4830700de0be27b3c04901f53d8631380849e9b1ac4321436781860d9c3274e9780fa083405d4e8381be3d2a36cc6d90c39193e02a8fd6822f051c37c864f022d3966258859f0ae533e61c18cf89c0338141f68e009cab05047fc8100994b10fc65284889beb0fdc1ff82e69a073e0c3494d0188ae023c09d4cff8946130267ec5fd0bad33ee22685d699d315f46744cf985720bfa67bc6b30de133ce04781fa99e308b4177c54f09890b96172801b05dd33a62fc85d699cf031c0484ce5808e0d5415982e699c7086c343822899c31a943214cd98e121a02636c51118d9335e35d86df097e15341e94cd3877a0f9a667c2dd07cd332e2d083f4998f086c138823a998318c434d850c997f0b742674cbb88c610ba65cc5ff0bad32de63586c8996b16841264cb3824a175a658c6d50911108622e8420995f1a9438885a4995708341464ca98e121692653c6010bad329636a86d70d7640d41ea85430b49)) (q (ReplayFast.packedGroup 6 0xc0405980b10142017402d801f0202390471e8e1f07620c1419c8e3b069e14dc71f8e4506de0aac10384d50cb214140f08e2882030c048418101020a1e04182841307ca137673b810b1d5904060808748890f3cb41f0c3051e4d04061fe869f060a0c04080811b1e060e5e01080130e19046e3bf8e9e820301948418783194a1dea032c3011f52420c02e805b00420074009801f072e019408d8cdb1b323ba473c8f2f211a0f8471e83e508260bac08283ef07d23abc26484cd028215cc76a845f0c363fc4243810087c3046c072811300ca017408d8d991cf2042407283e083b31334212419180e200c404286290c4a187c7fb869700d6069c07e411b82360c240328301210601740c881d9019e135e742810b1d6d0e4e2bf85d683b3064408d806503b204340858e0083b3017472f81091c1d06c683085aa8323046c184806507260e5c180805d0042004c0d883e107fa06441758f0e83230644184805d1e1d06467d48191210d06ce224809683231334264857f00ba007400f81911cbe3a3473283ef07d2072422f85730c3606cc740823f044906ce0288143040a1cd434b41918afe12dc02e81b303b2078c0ff805d00a2186c30e8ff10c8a404c08080070002002c06686971c2e069c0c841d980ba076430d81ff88be3b2a0ecc05d00a2007c7f890130202001c06682350d2e391c0ff81d91c5506ce02e801d003e026c0a08e9b1d7e07241f783e9036615cc243c23104490f861848065072a0c0484187630ea616ac384870f0e0e1b7c34c8f4707c21d7420983bb08a6333a1f0c4870ebe0f8428e85290eca134e2c285dc890f161c25184dd098607243a143e180ba016c2ce84ed094212fc28887608647170421b843f0eaa0eec1f382dd0eba12fc2528760836304443a441a9846a081472a411b80ca01746c540ef811e0d8a067c11107ca104a032c397072a0e4c18380650c0214d418085cd0be606a406781b1023603ba0d8c05b1ae1046e1e18415036210a408d8d43064634fa0d8c0b1015e01746dc83f509aa16842ce828f0da61f4a08dc39121060084009811b07fa0b9c175835f09de364c26a808f0361046e20a908308260f9408d8d631aba0c8e1558fc50ce60c8a08dc4870e920574083880b101a2ffc5fd8d2f1a52161410384d50556196428085a681df0c0c1838393072a0e5c1c890831b2e36ac077842907fa0d743a9880902ba3562067c301072e0e4c183830300ca17342e785f30a6a06a420a8fa9210602cc057805b191a07440678d751a7636b46a4820709ad033e20a805107c20f94269811b040e18d46998d191a62033c039813f1fb918d626b8d451a36050406681072125135e028807301a6051c7ee411b9a86353c697811b1ac5134e02d8d351a8e347408d8d5087c3016c010801305d6339427784cd03f606c46b884d51b2506c6427883910a21e842db8579087e16ac28a9006835302cc057805b00a2008423f8d7d1a8236e410380971a9a01cc0a386370cda31247e28db480cb0c0c1838393072a0e5c84180b3015e00740328d971b5603bc0d8847f0352176469d805b1aea014403981470d9e368c2f38dad040e18d20d8cc151b5634ec02d8d751f5202c405783bd088e0f9c23981b11a921b3c6d1909d0bad06c660a8cb281df0c0c1838d3b0602104c08281111ab234940a080cd2026190431f80ef082a046c6a484291b5206be155832281df34ec0a0805b1aea02cc057801d08fe03bc0d4cf4b1a9103be03986cf0ca2368c10385e71b5901961838d8507c20c048418391072e0e4c1838d610b32104c082802100260bac27784c90afe3ea402d81111b220fa423985730432025c07780651a3a346468d84d302821b3c3288d23040e179c69740ef80b635446998d4509a6051c36786511aae081c2f38d6280cb0084009830105d613342778303060e0e4c1cb848700ca34da04bc0af003a3d2a032c30100b601440668141202619247fb866d035e0bcc0d48d6500ca402c03880771a0e33946bc4065807a050406690130c8218ec7f284e7015e016c028801d012e183c077806502363d2c6a340ef807a1dec0c280ee80cb0ed41e986b90d8a019420f41a9819a404c273821909a606a432741af9072214417d85ab05561c1c362865f108506a6102805105e606c40d481af0c1e1db401e823f1ad9134e03b80730e821cec39e8c6309a6135c2bc85b9076a1c026b0d08308260414010801305d615fc1738fa900ba016c84b8d9f1afa35046b084570bae428c6d287370b42094c2b883f4a14702c4057909d85360a3284bd0830042004c175857f05ce3ea405980af08fe11242eb8d85016602bc23f83e90826008400982e70222425c2148ce50261425e224841b02520d7a1f0cfa907c11cde0288235040a1cdc72a4fa9816602bc2dd85bd08fe14821f0c3e1212e3ea484e50a18e12427e7d08228a13b420c84dc3fd04cd42660c78519098d425e1838d84a12b18047bf4c01810a300407650938c9e0ff4399508fa11a3662841c5b107f6420c00e8013081203ea815c5192055420e847840921060944202805d0042004c3a88307061213e41758f24a11f1014841908f2123044c3a8508fa106008400984090eaa13e4175908f0eb9349e07d8dfe9a4b0174692830706123922692c05d1a4e0c0c692508f859a365a846c3070612) (ReplayFast.packedGroup 6 0x4c00f81f1032d051e01c80bf180104062b683e6806f040401b8147090e0c04190845907c6347a322c4130a03114c26cc3bb07cd121e01b8d84876f36241818d8e828f00dc0a38d84873312742eb414788a204041cc8037090e0c841db85d7093a051c26c44d78602135a26ccd251a550c8622c805d0641121e00e80130b021db45fe43b78ba617242438d1e846f0e9c7e5403780ba016c0018237006e3ba4710805b00ba328c2434037876e00dc11b80030202017428086450902126c24e8673028a1b3c66d85d700ba39e40608013003e09b426c819720ed1b3e24e849b00ba38c42d880030222202c3674673800601747078eaf1906121a32ec45707cd1916180823702021a7c02e8e31000611641f1c11107c514061db8309046e000c1cc805d1e5a393c339848689b3042c26c44878b62044400e80130da603ea1dbc2370732040402e8f251c92121c2808eb700ba3c9479f836b1c920444742810b076d140602e8f3f02223a143d0848502161d62243c399046e01747428eb702160e447928e4902220c2c2d884618d161d8c1abc70f0b5508de18283991e060c041cc8305060e08dc088840306ad08de080830107320c14183823708b211841d3880d1c9511861ab800307c7202c02e85b108260f7c1f183f5212a16841304357800614041ab8e4a876f053c240840107ee1d8c3aa85ab0e121aec1eb83b7076a404c230865d0c9108de183830507320c0405980a100ba38bc11b811108060ec4243423782021164183830506ea0e64180805d00b619147938e8719de33b477985b1029e203420983df07ea16842cc8eb900a2030408587330ec61cdc11b87648c8b02cc050880d07610e66180802100260e6417383fd00260c0401083990e0216c417383dd0202116402e83f50b42098a1ccc701003a004c3c083988c6b016c6bd80c51aa10e663be8399074e38d21ccc77d073219141808191058618d23bec645060e347a30ac6150b551dee02e87438ada15841fa46458e021e7c32247019b0a38b4180802100261d0c17582c3072e1f4c27c811b0ef61e0c3be85ab087e1c023e9c4031dcd1d0e1f28e2c8e4b348471e83071c811c362b886c18aca0fd211bc2370d6d19ce67a830919d5148626a906e89b31c9403544979f6e1a02248c44f05cd0abe0098fcb0bad064601080130b0215fc17541018e860abc0808191092a126c6cf8521184242542d88672832304041578191092236dc6cf830302221f4c6d54491855e1d0c08081910922125c386830309b204446c244d989b21f4c6cb44d9803a004c7dc880b09b2175c2d886c090170074009858101f51c3608082af0e86051c6ce44d7905620841658836832304043a18191055d0ab621d9014832301746cc814782222032080c743055e04041fb830506120b0c02e8147092a0644797414780ba0074009876d090d04060018743055e0404180805d00b6008400984d7028e12542488497101603044218111081a213c175857f0bae04943868e7b1d223bac0698397055a3b5a386c3010182017402d83071cf23ba40a083970e1a3b52427d08d1e4d210e1578743101b0fdc773480b80ba1e843cf88099d620c1c75747a19d6e0c1c75c4147828e3aec3d087d387ca3b9a3d0c1111d651e7e1f28190828f017400e8013028e3d04797878187ca1db608880fa828f135c18083070eda126c24e83f7028e3ca40c8c1111dcd051e060800300b60144010801305d60b9c2bf8339069e0d6477385d7022204947498eed1cfa3cd46f880d3028e06423b6c0c100b63d0c7478ef707ca05041cb870d1db5135e00e8013020a3ee402e876d060e135a3b6c76d1d0e042c75c476d892a3a240858eba8e8704043f7474189de0baa39ec1c91dad1cd62a2822a8e1b1c9422f47018e121aec1ed42af8c8a347c182810106020abc380850107320d5a380c305060e392c38081d91c311c0602d8e2303921df2157c3011a3e0c1418382ae83230dbc0c842af80b60144010801307ee0abc7298e251c0a39342018df5072e384c696834f1c36030422f87331876394401a81690c3a025c1558e0901a61822157c3f700b6118c24a8e031c46392c1cb8e19012e384470380c10f3e034c156c70308bd08de26a82072016402417d800d055e0ab43068237046618de2d286110e0d040624081011a3e120431b46d387c6425413346cf8d82175a35cc4a50a22130234ec5ab0ec519ce08882668c6f0c0408086371f52420c6c28111082616041f1871f04d6099c6c2465f8b560c3434e87108c6f01946c7410180ca0c04841805b020218dc067811108260f8c32f86b9060a1b4c3678ef30ce63a1a367c5811f52420c36746d3a106033c75246b9a106044420983e30d72017475346b98b023ea484186b90d9f1c7c360c26b04cd1ae602e805b1dea3a2c339c1c902161d0a32fc6370602420c080811108260f8c2c08fa9003e19cc182865f00ba3b2a339c6370602420c08080cf1d9218dc18090830202044420983e30b023ea4841801f0cbf1b04133865984d2329a328cfa1045d18de31b864580ba38c231bc06506023ea418285010c6b0d5c71a45018042004c2c0857f05d6310a1abc0b301420ec429b8e2f06720d3c1ab871f0c6a09b4280463580b63872280ce371c66135410383770162007c15586590a0a076c713410180ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3f605980a107620d4c68580b301420ec419c805b00a203f46b840ad8ab615541fa4095820a354c24084951b120a9401f80ad02820ce41a981ef012a0dd46048d1483df016c0288d7101fa342a056c0b300420cc204bc243047e15ca036c13f013607fc0368105006e025c6c6836f055636246a9803f019a016c02881411b0e35c461f8235040a19047f98609089a02fc0b48d7f1a1619ac6b440978136363408d80cb027e026c0ff806d020a00dc06680b1015e014415580ad0b9e174c2ea829b012e04a46c4803f050e08c40f881ef0c82059c3158d4483df016c028860903de0d6c0b6816b1ac90d6e02d8d6f02d2359a0f7c0b1003e07bc0ed40978baa0c0405980a106c20ec424a840d1b1217541b08013003e135c8068097085a15b413681b3832e133a056c0cb013607fc01b83010166028405681b307620c9e22b83608367032c24d849d081a175c2bf8c1506c2135a056c327015a0c0405980a1076230340d9432781ca0c0405980a1015a0ec41ad8134815b30341cc406d8166008403b806d18be02b2036c06d064e01dc1b2835b06a6307438f4365864e0c0405980a107621ce420683990e760b2460a406d864e01cc03b807117ee0d946828d1300da1c7a193c07100ea02c400f83271a1209b40ed432780e601dc00981291f960d4c6a542338c82404a0ffc13f01360eda075c16102820334391409b827e0c04001830503fe03ac04d81911d49026e075805b1d3a03ac09f80370466041404d42f381660284010801307621034173409b806603346ec809b03b23a62119c0eb027e0c1475240eb818207fc09f8305006e00cc001810506020c9c28382f3060202cc05083b106a606440a08037019a04fc0288f110a6e01dc1b782ab1e2e081c7f985570d2e08d4119860902d203aa179c3050066033422f8de905e6026c764445f860202cc05083b10672030401984870c82139c3138621010a117c0ec8dde8a0f030408280210026120424a840d04a20e9c17342518282033430384251e2906460c88250864f07fc09f8305006e0c042018327016602841d883390066033402d86551bc10c9e05980a10762016c1ac8ede83ff04fc1838037020a06d477180c1060e0c9c0ff845f1d9d0c9e182830703b23c4a179c0c10066004c00f84870c82189c1938082836b0c1c754409b82d2072403880bd08be186c7f88fe91f92404c179809b0369124e35d83d286432fe432042a78be6175a08dc03701ca37fc08d82a71b3a00dc69c80cd1aaa050406280650df234e40a0865702c10a9e08d82a706421924336813f1b2e0a9402d8d7300ba14dc79883771f850c8608d80371a7203346aa814120250a9e01b811b1a72016c6b98c11024204fc180805104a234341538339069e366c1b782ab1aaa03f601c8071019a050404280bf0c5218947fb860b0d2e06b407e42af82821bec04242a7860202cc050802100260a9a128c0b30142004c1ac83b11f9617fc19085d68237046c0608ea2823704fc1828f03006e00cc128806b03b2046a128c251055d0e5e79e8f350a0a3bf2128c251006e186c7f8813f060e3ac473d8323828203348094251806e039408983010c3a189c09f8307060a00cc05980a109260ec43ac833906b2141c1cb845904a21a7438487110dbe1ac419184888a0f39740428dc2892718843268481092a0e5c72e8e7d028a05821cbc0370c363fc406683971d6610960a79012872f07fc01b42af827e0c1478142a787620fdc173423788aa136209fc05d1d4e017409f8237028239ba11bc05d1e3208dc01b810d018200cc180830900ca058432b861f0c7a01ac153805d1e1e39bc1cb80cd079a03b2032c48100c907fe0668702827f08dc01b8301016602c405780a100ba016c0ff8141027e050c0a28e791cd2395c7408e8d055e025c14d828d08ca04a41d8833908490abe0ff814100ba0514746813f1cae3164283849300ba31642838301016602841d881b383661c7a0ffc037060202cc05081ff07620abc34f86cf08ae19ca367c0e50ba204ea34fc0b301420c041d8805d06b63314339c05d0a0e1c7a248c35b0e3d0abe18080b3014207fc1d88339046e00dc02e805b055e3b84212c05d0ce61a7c0e482a71bd639bc248842503c609a427c872918ad19ce08680c100660174035861d0c4e02146f54655810a1c14314449180ba12447654487819a1b32157c2370ede17542e985cf00ba141c0f882a780ba421c0e48eca83ff08dc01b82a70cae07fc30f810d00ba016c1578e69019a1be2157c10d01820174283845f090e0e9c22885ff055d0e6624d8398890f0174009801f18a232520ffc237006e043406080330cae187c32a862700ba121c04181e3092207fc843449180261c82243c05d1bd50a9e2408237006e04340608160846f017428380370026306469e80cd1ab6041c0a090131fee195c15384871b62126c24880bf1a2208dc1cc44918902017469e8141020e0582243c48100ba34f40a080cd020e404c7fb8657018a0582153c05d1a7a00dc6ad8141019a041c8098ff70cae190418082a71b6203140b08065890a0192153c0b301420ec419c862700ba34f46ad80cd00b635dc07280b100a2007c68083e31a220d641a98da71b5e00fc153844d03b6360a226c07502da18221f1c039010b02fc04243218042004c226849083e3) (ReplayFast.packedGroup 6 0x32060c4822e98eb297428f8a5698e716442d94c71857e30541984c6b872231a628e853a98cf15d42d34c65831e316610d822898af063c11749b38a2226ca15fc02d00360afa621c4a90a3e142261fc5150a2625625d4c62f0d6604fa4ebcce30b8526d64eb85190a2e26d24ebc9d70a362ea24d9c5150a2626ca610c0e50bd90afe15f82b30365307626784fb05cd17b680285ec9833144c2888ba0982f144c2888baa982b0dec1c3853a9823063467f4c0f86f60cc22abc51702350f662ab83d8980315ec2d34bff99c20f6a1c1c2b907060cc2553caa71e8a2f723b6c3b50ed9205601b881497fb16dc252851117f73db42604bf984364282428c5bb10a12fde38185a4923331241cf836290a316642b942df88a60b7c650484f8aea15dc52f48478be2181a422c037103d207601b881c900f00dc403429784e20a5a40dc03710351f062ba857b0f81210e014802b03c202e4624473f816a02dc39f483782a60a32415c02b003603ea3cfc08f04da187c3cf482181ca08aa406c21b04590b6e16d80ee8fa7039c11545fb8afa17ea3d0c51118c91e0e3c185aa8bbf163413885de8f3f15fc047826d08ae1b4a3c1c4570e121aec64c47818bee16ca3bec59d09d91db62db84a90b0e18da3acc6a50dc91d061c3820f0e7f07840168c488bdb16943848fa10d7617b239dc2c3099d1ce685085aa8e6f161463586f08e6b1c242d547338c6618bc3848f830e6a1692394c5b11aa91c8e28f8f308e4319fc11447059e123a8c2428f0a8e0719443844701876a40fc2c28cb68df70f1c2b946f9876a318c7c283d28dd70f1c66546d9878e038a367c6cf17cd1b4e38f83628d9f11745ec469f8036067234ec5ff093d1a5e2aa85d68ce7007c05881e08cdb15f467e465f8952143e28f850e8caf05c42674655816200ba324ccaf07a50a5e14b8f448c7b38e472285db1c8518e62ba8579148918d617083628c57015472a46298b6e3302312c0370f59187e26681fa8c3b0f6c615822e8c3700dc40846078b2215a2302cb0b0a3e2c422f6c3d50aaf154411545218b6a141e2c285a689af401c2d5449d8b0a16244fb449b8b6a16dc534449381964252061c0bf00d900160618004891b0b2c822406f818601ba243c51120a911862c0905a822f034c08b44218872108222fc20102c506460aa819081df115c077444d8c023f7a213c2710bc10e6603985bd00ee31cc7ba8c7100ea31a42918c67190231d42b3855f07310d6e2fb835a81c3055407044258a3640da1dbc5f320bd0e6e2f88f868733135427687f686eb16d431843658b6a16e4422435b84fa1ab21a4c18b0a3233fa190c029002e0672186c599182d0bce0b781c2855f15c412742a5871a055c2f3847e82db05b4834429b88e63232128c5f50ad1090e2d0824e847f0b3c166891883b300c40ec40e181c2109a0ffc4b3005d02562c2809483e3180429d417782ee17b20ecc0bd0db201aa0dac0e108563d2a0c8c385085211fa0b3c45104da32e209fc517097d046e2c384a320c21692042c4410691019628b8f5280a3115c09d403780a204fc01b83051a6d00de0328051027e00dc08d83071ce239b472d83010736064405980a107620ce402d81d90a6e398c04281c91ccd021608680c10066016c035861b0c3a3fa431380851b7e14846e3406580a204fc01b8065023612540b38e5b028a39ca0b3ce5b060a0c040b38e6d073606446e04167821a0304019848118120ce41828021002637d4736411b80a234da032c0511a6e014409f83071ce1014609f8167060a0c1c0328f1300a200dc032811b01ca0c0405980a1036a0ec42808c0e836b00dc0b38109027e0c140328481092a3a94060825082cf00dc0b381071aa506a622a83e682cf01443a4406580a2046c01b82c300ca16c40b381070ec6197c08d85b100a200dc0b381070282033418080330352104c1e686ea835312040b380c1006e046c2d88051020e050406690131fee195c0b2829304cd059e1808021002606d43a0811b0b62014401b806502ce0b0c0d48461061906a601b803307ee00dc08d805100ca059c2d8830103523de434e41b5823616c403282c300a204fc01b83010042004c0b387630ebe161c2d287090e1e1c4435d868b0d620c3401981a907ee37d40da8755069e30ec3ab81ef88760ed41e941a9819a1d64209848d079a0c8421241678212354a075c709013710ec1da8492812b3e7c2ee406d80723022032c03700da041c03280c5028203aa036c13f060e354a028c13f006e026c036809502ce0e4402d80510c6a3544032805b1aa2050408280ea80a3100c09f8037013601b404a816706d2041406680510812354c0a080c500ca404c39f88471fee06a432b8165035b184c2d54167820a0334180805b00a2008400981ef00e200e40ff8db31af6357c1b782ab028202fc0f8833905ce0f34076907d0c723fc430281ad02cd07fe0f78301020a0bcc19c81fe84673d3424741ff9aa607c601c80cd055d07be06583011b1e0644685409580da0c040108013012a03f61fe82e6812b026c6a9806d06aa0ce404d8d0b0282041401b80cd03dd01b604d8105006e033409f8301016602840ff806d1aa6050404a83b106720d4c07e8d0f03df1bec1f140fd860202cc05083b106a60ce40a080cd054a00fc07e83770466189c04285371a2d)) (q (ReplayFast.packedGroup 6 0x3a7604381369d370f2c2174e999dba281c46681ab13cd3a4639c8a468ce31ce452946538ce2194a747c2710d6d3a361368d43810e07da68acd151a8539ce1668d229b5b283c527c4a5209528de6d68a4f1ce628da745ca3b087a294a744c0370f293a1e0e783190a193a1625285089d032acc2d24e73887a169a734c2cf1cd139c623483b69cdf114467442bd857a0b0271ace3503d539b6736843b087a2e4a736cbbb08862e72734c2cd16b9399e165902a990f17d42288c870b65399622e848a9cc7180414f4c6f88ba31ba72fc2d51f15397630082a09ca7394c4e24d679ace13020ffc4b103fd395628c8e549c9f15dc7274cfd894a144467e4c6f8c021c1c7a38fa304de31ba72bc357098135be2c28519031e35ba72ac577031e18bc71fc6b31f0608bc11480e50a9e38fc1f34e498a223922729c9cd076a15d44b3863712ed394628c851113c1393e0c78c7a9c9b17cc2f443578cf60d5a725c5f30d59391e72385aa8c6f162431b49c18a3214444e04e498b4a391e7a8901a8e171c2c36e4ceb99d62f12492c925087a24ea722c08d00a11f4e10d87d29967063c6594d49831a35225dec43f08722ef2659ccb312cd390e25186fe96e30e545b84e3f8586131271ec43f1a8138de28f89988a1712942854d238b6e348a71ac67d0dcd2d8621f843916c1215e0c588569c670b340f74e31831e421480d4d039f2a340c1154e2f8356136a1a3c31d068d38ae1668a1e936b26cc4da4bfd8aee2ff270dc0190052386a714c135026e010c07d45538952154a70bc21b1c2d389e05b83b09c4b147422c8c729c4715d42904e2182ba32542e14e1f870a0cca6bfcd7f0e6d387618c82c306b9386e07d81349c330b241ca8f9303dd385e0739003055908ce1ca82329c23112c6744e0f8592320a704c04d1f660b9a703c45719d1380e220843f14593806319872b0bb937d62da85b717e537c61c283309bd7062439c4de9888214826f0c1150269377e07382ac8ceb05ac305867502c537664e5852093a31b1c4e84dc788b215a26d4c9b10a412ed60ae8298972f2e5c5da468f876a0c74164839507a60d1c34786be995f1624657496b92d6146c289897292d72a4c28a896a995f32bc0f74c3f9ef616924d6c9ad0a36144c4e049ad972214544d64963987e36a44b14dc3876a1ad26e0c019005a0b9a5b6c6bb0c6616e42a485b716da0f4a5dacbb5088210e45c44bb5971610f45da409b8136272a6bbc5b71aed31ee63d86870452152c2a285a69397272c2898515135d27461da8ff4936327442898515136127465d1851b13a136fe22e89929b73152c1144db79bfe00dc8484b6d97360b245b646498aa21514324463588ae023431a43d78c2a0f5a11cc21b0b1208e25e9c43f08762f4a532c58714c936d65e983b517852cf621d8b3c98eb296452e8a5b18ea02526d9c515180136c601b8750871f02246728359071e02ea37cc43b0df12ace2c285890b0e2aca0d9c02d003612b40d94daf94d211745274dad8b7216dc5274dab815e11fc3bd4da98a3628da6d3c441087228ba6d2c57b1ed52f662dc85b717b131ee3898c7a923324641b04da3858200ba6cdc0ed1f8e05826ccc57f054d364e16e8d9185660cc2370c6e120b936366c685130a2a26e26c6c9e30a362ec2452c3fd1149361e6c385130a2a26da6c3c9e10a362eba6c2c0f70275272e4e5851b173520861d985511041360e0c482289aff1a0429087071e8e105e20b8d0a9afb146c290482190420f9a6bdc175032d108e08a84229af306344624d778b6a16e45ed4d75831231626b9c589180134262dc8d0898e717c463947338e6614fc2a587989ae3161c6334d6f8d0235b67a987090a9e427a6b3c5452109190e28b86429acb145c63347038e0616aa6b1c26f1a7935868178cfe9abf110421c8b989abb063c0c688c09ab7356c21e84391749356e5e98441173935665528b3f04e22f726abc59f096615ca6a8c18f031a231a524ca31087a2922087c069021d353e2ba84d69a9b180482747338aea1cca5d3cba7087211045cf4ba7974e10f45ea4d4b872a12226a4c18f117d333e0c588d293ab27540c48944927f062449f48ab8a22333a2f0c3fd1155120e1388f45052e1c1c2418f470bc1351e5f0844117593516026804907cd275e2bd89d6971f2edc21e8b8e9a872ef421e8b948caf144c2888b8c83b7195c0ed4d41937610e44de4d118a22344266dc57b19b534fe2bd86329a7b184c2d24d318a2a34c269dc5131a6134d67bd86809a6714441f990529a63310c7e08d0a9a5f14643194d2da02e1b92695c18f031a22da694c3a91a4b115c7d34d239eda414a68ec43b088628ba1eac0e707a9346e0738bf68caf12bc32b4d1986321c0268bc2cd07a5345621d8443173d344e35986929a2312940c684c09a1f013417547378e6e310a686c5871801342e28f858b0bb934261da8c828c6f086c31b4d07859e335a67ec18b1ea533be2898ca099db0e940774b978876110c21f8b9699d710ec21f8bd499c7039c2f64ce1811e1e0a66dc18f17f9333e28a89969983421467f478d8af61e3265bc18912650f6e80183da996706344644ca58946161c7a94ca38436163c30849618a2214544b049f38b0e27ca650c5b50b0a3002119c15d046532662cf824e992b1a5414c4c838af23f625fccbf91e89) (ReplayFast.packedGroup 6 0x277c75e89d31d66231a0bcc9e3010a133426480470afe339c29d85c50b9a277416c89dd1242029405180a7008e0f941ee813502f23aec7a5802920e607042b98583116e426c7858ebd1182117445f48b79aee27946c68ba718cd05e6744807908b211fc1f783fd023e15cc133802f02f2088475e88b7118e3bb446449dd92420294051828d008e0b9c7bb802d056a07044ee8ebb1e96278409a4bf19996097a4f0c0cf1f4626da4eec459136f26344db8aa713c2147c4ee49d39c6e266a4dbc5b5012a27844db89dd1d52274c6c384a90b162fc482449e3810a00d426684c9008e15fc29a85370622024422b8cbf05ae278c34e838d0a66084c20182671ca73af445a49e38716011c188809108ae147472980b9071a032c2eb8129025a10c44f18f8a83a703340e949e38586278c0e285a102f60ecc4c68f939316161404a85a50e121aec4c18e3d08ba0f4c4dd4f8b87163bbc4f14e538716011c188809108ae14cc05a82130196175c094812d03a2278e744804700f23e2c01790750d8206024efcd7713ca278c4ef84a91ca53e2e3758f8a862302940538532806b13342648085008e0774052820f01220d6465f853b0b9e17fc0ee80b9062213342bf81dd014a083410780b9016a077c0bb804701220d6422b80291f263e7c7a58413204200d47d1cf0d1d7a3c544644f9f87863aea7c9c0cb08fe0f0c1f7817e9f17097c0898412810b13340424f878a2634227b5c2e70562332a7a6c223005d3cfe1bf83b09e2f09c44794f09806e1dda777c2130381003e74a8eff1dde3c8c0078e7e96bf2da45bc8b85170e2d7c5158579087e144c63d4ea98bba162c58d4e918a261a0a5f8c72f0d623d1c2208489072a0cf45b385790e312fa67548a5c8c2b2bb45ca86291d22185406e8be58a860f4a314cbf3170e37d47a68bd081bb169439c871114561ac46a54085811e09b402382c300f202042bf8f0901ba0c6467282b308aa364c19a80b3017202dc1c285bd077a0a342178cb9023e00bc0f981cf02fe160c1fe82671e163c5c31485a50e121abc3778aed010a2fa45f284a90a261432042c4411e7e0212314cbf317662fc45f58a6b0952144c220857b0c513cf613381209ddb16142d287070e223d1c358842710e629c453b8a6f03af05742208eec81bb09b40f9867304163dac16c845501ba011c0478f0900f215fc2648f8703ae08341e0802f019641cc23082670ae60fbc7858f171e793e1e13684551f0e032c38f4f8784da07cc29d8f870b8a07840be820b08c20eec14482651f9e0fc41f78f1700693e1e0f085c502fa082c2308f3d84ca3cbe75e89069ddb0e5424740359dda3cbc01a8f3c9ed70374136857f08263d460658cb8968f116475d40dd84da03740f94b45968e147c5a240fd954e3b8206ec047011e037405c81e1005a03f206ec3fd01b92a9e34080950e221ac418d860508823d4424440dd8416011c0478f09010e09b4161857f05ce3ddc01682b1056a078405a820d019632e41d8853b0b9a2a9c06e8ebb08b23daa30cc5b51f0a2d4c50e8b49169e2cbc2bd8d0b0882144c30c4f85812a3de6563851f15893dae04086d69d671a0424b870704e23d1c53e8d0b14f51b5e36b8eb30c0b181458646d78dae3b6621f844115bd1b5e76c86d709123b6c7a8c5b50b0a319c18d83950a262b6218dc31b15d11b5e36b90350d023b6e58f851f16353b662da809515f22c7c56d8f4d15d503767a5847f01ba3b6c665825f1e2a3b6276dcedb20423d4206ec0dd1ed53cee79d85db1e3d037666580dd04be3c527b5cccb204203747a8ceed1e5e00d626a8034954f023c5538ebb1e4b11647924f4d8a2615e47a1c39520813c967928b10972b10fc2208b949e8316ac5914f3f86960e542898b849e4b2c8c2d587110d622bb42208489072a2b72553c47f19962e5c77387091d022a9c5f98b8717a22ecc5f5868f8a261a3a78bcf0d1e2b176c7804f0984da07cc2bf820f03c200b40658f0905cd3c462d083c7044615ca77ecefd0bb93c2622a813296732e5c59c8b4894a719c45ea4a5194b6294422e8a529dfb177c53b845d14e9178e2f18fbd17ae11745f14ef795f22bac1648ada9deb27fc4fe82c913f52f565c382c917a119c657687391d220b2451540eb8b5619c40758e90978b05646658288973f1c2438886bb0d622dc40f78b69172a352c5e24b7197aa2e7c5b884889de7023c7e94ed99db203767478ee90e562be435d80dc9dd3177c53f4e8f9d1e1a02773c6bb1dc72c1c0f78afa96733b7c59c4ed99db63b7c5a0cabd0d021c2435d81ef157d2cee5ab8b5116762d040758fa49d7b3af476e42b7844a0ada3bfc04b01f501be1388a7e806b3b646cf8eed1e5e3ce401a877f00dd3b8657c8b0515d62c3c70c8ada9dbf2cfc22e8b489db72e5c76d4aa1957e10f455d4a95954a2a545508a8b1c322ab276dc09516722d22747ce8f0e121aec53981ef14e903760f78b0481b7036c06e85729d7f00dc3ed4ebb889610b275cc3c50581096612c824a9d6f31645404b39965e2cfc59c8e19164d3ace04a8b0e9d531ce45f54a539d52294c04a8a29148a28e470c8a5094a728ac5298a3b1c32291a754ca5b012a2972753c94303562f8a752c5a50e123e8462c8a7714ea2a043808a729d472b0455f8abd0e022b2a65cc45119713a7e057828d0491))) (q (q (ReplayFast.packedGroup 6 0x151448842f789aa0bda488c5a104be3a9474c490f878a02040478b9701d622dc1608333017202dc60a828d1256171412f85730b06243c0378f00921f2e5c04080eb116e16ac3838f47121e3bf2391c08f0b8e247c75c83f1187118562568035099e060c015802d04da13bc2bf85710ad608641128cb90c2a2442338cb2716a61c8c5a7461599f2023c0408ccb063211643388615178a299c5318d3b147118565f48aed17aa1852338c739154e29743388614925733e419983851995247e2e6844b122f3054199491184da15ac65c82190ae2023c04082c105e2154c1f68eba8bc73b6c2f14553972e03ac48785528de73b6c3408aa70e26176c379490f9db61ce4553860511e336bc22e851f1499154e2a98ef70c5318a447848b7957a2ae45608abf158e1a3c55d45539aee22dc4788be714a22f8c5e18db50af6162c2a948f18e72280a45bc62914a208a445b86850d160c2c1ca8aea8c53025439c845d140103ae5f48aed14a603ac3144777806e3af43bb48bf92221174487403589de00d245bcb6717062d747c38b6e90bf167c20d8572906f28ac5fc8a8c8d5f16ac3848fa11d6e28322d3c5850b4a025438384591e8e3e7c77e453d8da2097a235c41301e2044a1aacb69170a2e045bc8a2b087e16dc28a8d0d170d0d2e4ee8f9e83732ef463a853d0a8606e45e883b517b906e66bb85ab0b4e1c2428a86bb179e07bc5ed40b18aea078c6c68b2115022c442db8b951ef900d601a81e301a606e42ff853b0a3a114426684c9008e01e42bf80cb0d3a11641c68355012a0d2c1888533012202c4109821505ae274c12f8ebd1e023c5c478434b88a200d40f180d30d3a0e34023807903be083c00f834a86ab00d40f180d3037217fc29d8451008e15fc34e838d019613342648079108a0d5418885330122084c16b89d304be3cba1aac84508a200d40f180d3008e1a741c6807903be083c1a5c02d07ee0b9c044846b017506e626684c9006a078c161808103720c6467282b306aa248405280a718be20dc12f81c51d7a241c2da83fd0696217c4a188dd122e247c495857b0a361104119434b8d021c24357834a906f078c45f43d795b638dc505434b91ee23f428d8441069506e6266803503c606e4144825f07ae0b7449080a5038a3af44838f010edb3c5c47043d78372097c144803505860f5c7808247848e1b5e0378ac8848f10c422c85db1f3e091a218ceb31f090f5e591841303c6032c12f804705860f5c173845708623fb4091811288632acc2d28ee70e110f5e55985a50e1215d426684c90afe00b401582d7056a39f41128d8d0ae63af41f78939128a3e7c21f8b6c848f3a3c5a041b9837201e4023803503c60b7449080a109920b6406588b684830ef475d41b9899a132401a81e301a6011c16180790afe1b5c02d81771cfa0b9c20d8457037209bc12082471ca608442b98837051a0ecc05b815705fe14cc218853b0b9e04d40728d7716760f5c5e98bcd17861db45dd43d7892e0f5c73f8bb908ba2bc20dcc0cb006a06e436b438f8312072a0dcc079008e016c0f18e7d08360b9c26482c30afe168437d8573005e0ecc1f483c307d606e46bb8c75071e2be45e9cbd31d27320c675c515163d0e3e16180790b561c2435d86c71cfe14741c78159022a1ad424b860508ba42245dccbb90a3e2eda35ac5db0c0a1ad46754e7f8b561c2435d80951cfe3a2657881ef15f939fe22e8ceba1122bba63acd77177a33ac5f98c7517a133ae2ba85ab1cfe1c225decbbd19d539fe35d83d30c6614545e74e7d805a0b5c0e080a512411b5e36b803503c6034c72980471ad2024416b84cd099201e42bf8ebf0342274a729c5c51f5a14ea59dcb3b0c2616ac5c38a6b129e38de0c489e09bd71a5414a4d69814a028c14646d78dae00d263ac51519051b5e02380790da2086436b82d70836189440e8deb1e111b5e2b88047058602047b584590dae3c925e2c2290cfe27967a38edb1d51278e5058189120927867678ecb060e35a24efc1e31b1a15d42d587090e221ac424d89d503122e5424483951259126e24d8c75172a18ca4eec3e907de05d24e9c41b030200bc37dc5a10df51db622e8396810b15d43b64035810a1324266803519ca0acc1aa8921014e317c49080a5117e097c0e28e52917f2484050804700f222de20d84608dfb052404a46c19566169a20dc2211e990d9e02d80b11d3d07f629a81798196175a01ac08501a6278c29d85cf0bfe00d206fc6eb1f361182069c0470df900d64f18085006a1334264857f02f20d6465f82d70a7617147448047058601e4209841b1f3e034c09181fd0766044c12f85a10ae6037c7cd41fd931a3e4c0a4c9870a3e2622069cf9f0826041422b8e89008e01e481080d305fe0fac1f880b9016e15cc146811703fa05ec110814883fb00bc0e082230293003c78a89de81a7115c20990211f3e04141ac8e89008e0b0c03c88b7071e1b0401780d305120844110824281a707f410b81b913be052408b8f3b1e02176c77f8e7f1e6e368474a807501a60d9a08bce93022e39f2360c0f1078e1b0407148b7826a2f1407283b313160f5c4bf441b80f20fbc1f485730836048c06f8113005e088412f441b88b2041422b841b2042274c0e880b9051a22fc01781c1044622da4e9c459020a055c839802f117f05ec11088b7801e) (ReplayFast.packedGroup 6 0x279438c43c98bfe11648278537185a100c1338e6d1b0e03f41eb87191e8e3b6c7de8f3116fd0d2e1a58537185a154c1e480948aa7100c13383d707921ada1ebc45904de176c31e8f311b423ad408688788793038c0a4434b8d3a11642018431092e099c1378cb483670e9c62d8f690d3905660d9869d1ed20d740ac41b3874e05665918d8d1a2a35dc26b80fd8af618e2071c5750636146c2908443087a2bba062c56d08a232ea058c00f08a201bc277857f008a065c0148173016203142e489dd0d3903162288cb907920482058c3a719cd023610881c0801f003c0d9806f006a13bc2bf808d01620224071832919f201140cb866b1d7e03141e180fc822f085429940fd889616f403c842f0252175c29a80f199960bca071c3c301c502c602281970b7a024405383310695023601a84ef00de3afc00781b300f215fc26784af011a02c2071c44b0b7a10cc1ae81290e3d02c605885610ada112c826844b0b7a11640788df1086626dc094871f01c503c61c482fe81c72a9c1eb8904816315bc2b68079108a02c4046c08d005e047c2b7856d082603c407140b1931a03f419880b9016e0a340e08b230da202c207ec98d089616f4216843308b204a438f8b2307da0d544ef89e0818b16f44ee400f818a022422b80fd008a06cc037803509de15fc0cb8117001e085c18c835d073e0564137853d133a2cfc50e8b4916a62d3c21c857b1f6114f67bc86b682b314dc0ac42179d46154a007c117008a065c0b78173005219ac0448457001e0e7c10b826f06d6178c6f5873086d7184c34042178a6e01140cb815982de007c335807902b1003e22b835d19f231247b480b9016e0e1c1468f4b0a76173c0078e2883db16346634117808a065c0b78173003e19ac0448457030635dc03c8bbd0b4e1cdc13781170a6e0e7c0acc217019602ec38f812902b1045e6bb8bbd0b4e1cdc137845706ba0c64368811715662c8a08bc25f1d323a9459140c581fa01140d9806f006a13bc6738091014a028c0538d690622076c17f847f0a7617342e78fcd032e00a40b98f4b1c362054007c1050da2097c08b800f018a3cea07ec0fd06d6115c0f6436b972e22da17bc8bf031236fc4ca40fd903600d426784af036601bc27782f701fa07b62bf8035099e159c04684af036613bc03c836b0e3e04a4096856f0ada038c0f6436b8ac215b448740fd972e00d4277806f0366133c257881b05ee15bc2b6836b0a7a14ec2e7891f01fa1d0a48fc0a7016e024400b80431e9604d23a1c2ff0e8503f65cb845901f90dae5cb896a85ef15bc2b685cd086e115c48f40c586d6176c7558f1b1dca3c746ca80c505ed247e4b5853b0a7b031c1d88f3f185a02e405b828d0382247c29e8bf11e1514f62ed853d1e0125ae28e8eef12d602e405b828d123d25ae28e8533042a247e6bb891f1b0e29442bd87191e8e1b44774491f8da211c240dc035099e12bc0d9806f09de15fc2b3856f0ac2205422b856d1036243e1ae8cf91ed20fd240dc84500f22054046802f08ae1c7c094812d01c520565de8d771b1a353c59148098d021c4c34a87090d8e11c414a82710bb629d45398dc314ed1cde3098f4082b327740ac41b380de00d40d947238862116475d83191ef21a0438486ef12f22b1456386fb89521454284461584e225ac53e873714f5169e5aa899f16ae2d4428a8d708aa7267476f8b531a622d3a238c5850d023d2477e446b890a0f2e6c78f13060a3c6215dc8091aa901be2bf826d1ea201ba0e8c26d03e501be03784af0576022c047807903a203ac01788451036186c3128037103a203c40a8513087e32820e8c06f099607420f6cf6f1b5600ba0e8c2bb00de12bc2b0856d04da13bc0f981e1016a02e423f82ff07e903ae22583ca80df00d426781ed03260aec0458087011e09b427780790afe01bc0e880eb185a0e2c836853b078e243a0e8c5bd0896175c29a81d087970f2c08f86151be210ca0e8c44b0b7a0f0c2b986150b4211c475f82f281d7022c043808f04da2e5c19a818300f203ac45b81d1078e00bc40d8625006e2074677880e83a301e40e881fd08d6207401785530dd61bec79f8c9e88d72a9c22c846b0abe0fd2235c5730b420a2412f8f150b4d074603c85c7025e15cc2d0825f1b6e11ac01740eb972e01e4040884516be03ac576891f005e15442d581d108b21bac2a9c25f08d5074638886b10e121b1c5cb8b9f16e20b2420e831d179d01be01a84cf0326060c15d808b011e13bc040821900de0bc41c182ff07123e7c2a9406f83a201ba30ac44b1d7610bc198811f1edd074622582190ad601e4386847108ea0cc40e8811f005e189439c881c80df020410c8b9701d622dc03c8615103a106c144825f00de3bdc78d46158aca15c463f8aa6857709b401a84ef0afe12b42678615057632e4090845100560f26133825f0abe40847e88faf04a602d47e642bb8c2a12b401a8087011e09b42bf872307920aec5b581fd0a76243e2e283f10ae50f262bf803509de12b4267818303da18543918021010e09b403c890f0b7a0f242eb8573058214d419685a105e70a241798217017611d4488c11d085d243e047890f078a2e5c01682c106320ccc05c80b7070e30540e0828d0b8a15cc488891f116e1684495c25f00de3b6c791491f972e2d7c5ee8aed17a22fac3478bf29223)) (q (ReplayFast.packedGroup 6 0x2c0c68c835e822b10e421f8bb881e304547cf8115042e0d5405884ef1d7e0aec007831919f20ca418783630a6e0ea426c843106ce40a41e180f08863133c218856d199513662d587091f42126c0c183c3199618a224dc4cf0ac24132187c355022a13bc15f8319205216f410b80b11d7e15fc17084c9061e169c218c5ab0e121bbc144843104be3c0413885db14fa1bec53d430f8b7a169c123c1ad046709c44b44115842e0d5405884ef0576003c24d836106be0b0c1878247022a08cc0d64247848e0ecc6658808848f16ac38986950e121b1c35d8e7f0d6a0a52119c26f048e16842098ccb0ae208cc12640c5818a260a24dc3550576003c15f8c49016e30542e7813705ef3d2c06c8050842f0d5405884ef0576003c10b82f71f3e11647c242f7816213bc7c2845909de33e400780b105760d5410b83c3199618e44bc88f3031227e210bc5ab0e121aec7d084ef042e0c641b0835f05860e4424d82f71f0a14f411485db0aa239fa17bc5ab0e221ac417b80950dfa2d140c48489087e243224dca1303de28521aac4ef012e13642f18d8d131a0d542e385ab0e1215d424d467191ee110c47c45e389b2025c27785e289b302c404b84ef0576003c15f8533182a173c26c8d8d141a04ec07287030e662e544ea44d9826e37c426c8383063210ac1b58ccb0c29196e4e281ef139918f61618ee28c7327e45fc8a6c8c53254c62c89688c2728344c6890703123ada24dc49b13be2bb463d844315f5178e55385c788b23e7a2d3c41b0acd163608f8e9a8acf0f0c82c45538bae196c09b4533857e0cc226cc4d907863aec1c18cca89b30f0c3914097972e025a238c8f9190227fa235c0a31c4d0aee22a845108ae112c21b809789de205407e809707922a9c2ed82ba8793361c57c8ef71a122c120a4cb6f17ae24f45dd8b9d154a0b240d58ef08163003c2bf826b0c0202c42288cb9026e04ec811829e816302c40a44397857e31220a4c60104d615fc0a4817886cf05c40ef42bb857636a20a4c00f0292104c13581f70c020a7c226825518c208ce088813083fb0ec429d415982a63d2a0a4c457089610dc119860104d6003c07e834b06ce3d9c2778149053a09bc0fe414981fa115c225843704aa05640a4803486cf08cc1a5844b0c0209ac00781311e96054c14f434b80523172119c60104d615fc119817886770acc01742bb85760252188c2b3099d07f619d809781fa07f407e8311012d08ce007823304d607ec225845701fa10dc19dcd771b1a135c01acbd1006a2faa188c497057711746ec42b9803200b460e4233801e09ac0fd815988ae03f421b81fd086e112c22b809701fa05642908115135a258c610813083fb36a4587415981fa025c34085210e1226b44e889ca812f025c58240d397862e941648b76806b2fcc5c38bb30d1e2f72007c00f006a02c6300857f04d611540bc4035801e09ac01a84ef02b2114422b81fd008e0b9c016823301a602c449041fd89de180426781fd054108ce30081f30c5a0a7a0fece630ada18040fe853b018e0ec479f8b6b017202dc665829083fb045c10a80b7052205ce12a8412829336346bb86c0818b05244c0845d0129025e22e8ee0806b003c01a845102b100d6277800f0c0209ac2bf803502b2171c22b80c5010e113414f84cb02e6025c131417382e6113412a8291016e0ec429981f083671aec57d8b0715ba1b6c5764173817208541d881f082b31804135857f02f100d6277800f0c0209ac7ad80c5089a00d420940c5808a024467380b1862207c201ac0450c0201e412a80350122064c14f83c5078e3eec0174035814a028c148829e801f00d41fb800e806b003c22a803509de01e42bf80c502b2060c022866b016215c42b5821902e60f9c2eb819701ca048c07b80f30a7214d40478267044a0d9c01781b31aee07f45d38acb17d22bb415c8a6b170e2fcc457857b04650ae62ba873914d228ac43882338a2608ca0fecd7708aa0f9c07282bb1ab607f45a98a1d165e15ec748822c83fb35dc22a83e701ee03940b782b9069607f41f683971e6a3ca479c833b175d07f66ad86cf03fa11740ae88a486971bcc75a41fd94b607f45d242bb8b562a9c3848fa1045a15d431488f11492296451885130a4106ce217845907da06cc5f48aed088203746fa8a6b17e607f62898da481bb110439c8a6501b906ce553867102df22245878adb02ba0aea0acc45500f2133c2b684ad095e0f9c07b80f901e6099c017812980b61dda058c035001e04a4047834b018a13bc2bf84cb036611540fe818307760ff40ac83e704ce0394090871f0ae60fbc1f88f0b079205bc05843c99d021c247d0822f079220dc52e846b05750f2679d83c91e6211c450743c98bb623c46ca908d14490d2e22a857f0b7a0ef41f38123086610bc1f7838520d60cc2094c57f006a003c022819709de0314257812903670a240acc3fd1e7a1182094c159164605640228197025211540fe83fd04ce048423089dd1e1605be4958ede82b301140cb845502de060c1dd83fd07ce099c07281210e06118474c412988aa16f41de83e70246277421740c5801e115401a812d09b102c63828bea80df2ce45cb8d5904e22ab422e8a94801f03f4007845100de00d4277857f0162133c2b3856f095a32e4094812d018a35dc0ac81b30696361c73683c907af) (ReplayFast.packedGroup 6 0x1bc10b9051026e06441f682c080df0f0c40e825f00de04dc1f68191023e368a037cef7061d00d6188820b006a11fc03786d1026e088c7a5406f8512097c037830f02923c8422e80d281d73fbc075802e81bb037422b803904da003c2bf81250326038e0fb81e1016a037c1b185390aa5037601c800f04da05840fd8193032a060c058857f099613340fb81e1016a03742ff855281bb09b40fb81e1041e083405c80b5014a19cc105807d039e038c1d885c501ba09240d983c303aa3fb475d811f044a0af401741d587860cc401582250ae60fbc64686af063216ac38486ef03aa1ce410d854f14fa143c53d41b3956616ac3838f470e120ccc5cb847f03660c3c45b8aa71dfa3cec2ed83430635037612f81370da208641118f4b20a211645538aed01ba2c420eac1911dea0c3a0b0c4510b9a00e4136800f024a064c071414b895e0ae2092c039001e03c613681fa81c707dc0f080a50172083c0fe40df807209b4007861e818b358c36840978afe1b4a01cc4ef012e17fc15d800f00720e9c7b28c150296118c34e4039812e00e41aa8d8d0bfe31c45918c3b0aea031474584d6818b2bb458e8b07087a3432036c3bd086604941f34039812e17fc6388039131630ec5828aeb087a037a01cc0b1012e17fc638806d079a12040628c3b01c61a0438986950e1e3f6c3848fa10cf216142ba84d905e60a5414c852104ea00e44fe843d140100e60c48bf7045207ac0e6821f017e00e40868d9a81c715d424d8aa10a41031637e8459048215d44c4898112fa261c2898d7e80db025c2ff806d18e230ea036c06d0162025c24080c501fa075407885850b4a1c4c34a870f1fb61c2433c80e31dea136417980950d6e062414c852102a22fdc0e681eb021a0d1406140f1893603c4290406d80da031673683c880db025c05885ff18e230ec24085850aea01b44b18521146e34745c78d7f147901b62c285a50e261a543878fdb0e121bbc33c857506ce031415f85c10ce2038c0c48299052a07ac0e6816117ee1ce40a180bf021a153c036833f0a110d9e2c285a50e121aec4bf81ef130109ce1d38f6283ab25fc4be82c912f505862e086810e261a543878fdb0e123e8433c858517ee08a4338821d05320a540f581cd03ce050c13980bf03aa04343298160857f148428d89fd0a361a043848fa115be10ac3248228818b0314078cabd08862aea062c6810e123e84290851b1652284448586491b05025e27780b1018a211404b82bb001e0dac1b3836106c601fc15f837b075224641de83e705be03cc078436786ce2c8a1b5c0c5012e2c8c16e83679b1a0d542ba8aed09ae110458843558b6e2c8219dc5b9160d031627780c485e7146c28a8ae8848f10e42208ae0818b025c15d80b1001e031416e836106c601fc15f837b075224641de83e705be03cc07b826701e2007c02d81970eed03c62bf802f095e133c10b853706ce0bca062c5b5012e02c415d80f1018a262c6c38ac9161e091c1de83e701ee282c57588890af6110471042479ab6037e2da8b1f14162bac582857b063a0cea062c0f1012e0aec0629001077a0f9c07980f9048e037c1aa824108b202542ba85b507ad0d5675f857f06320afc01784af042e18541b540df857603c404b80b1018a0ef41f380f901e640042de8ebf06aa0afc1c18df1005e1c8c25780de86ab090422c8618848f0aec0788097016203141de83e701f203cc8008ebf0afe1bf422c8241057e00bc2578217048e1c8a078c5b5012e0b0c1aa898b1b0e141c56d8b0f14162bac1ca84710af6110418c863301e20902283c5b5163e2c3c5758b05063a11c21aac09706aa03141208459154d0f5e18d86050a36110428340c587ae031226cc5751206240447d85151afd0f5e553857507ae26c45868afd1afe2c2a1ebc3d708ba2b8224dc51b0a2a2cb21aac0970576003c6c98c150b9e0d52238cadb14162bac1ca857b0a3611043704431831223f2215c9fd031223da1ebc5750a3637a21aac3e502750cd607c813a81e31164658409781e22c8c04b80f11bea0aec00784ef066a0d8418c898b01fa2be4587843f06772c7c28a87190cce310c58d433581e237d4161898b13c603f457c8b0f087e3a4c2a883350452282a19ac68719d6170a04bc0f1012e2c8a08ac5cf0275025e07884ef022a025c1888d8701fa37d47cf845907ad0c461888bc308822e4a188c43f08862e9208ac0f101620aec00782bf0a660e0c19a8df1017202dc1c3837b051a14ec2e78137085604547048ef717e20c3a08ac2bf066a0aec6f884ef0936003c15d8533070e0dec29d85cf0992045409d430f9e363ca42ed8f2a822b133c0258114837301fc19d411586223072078c2bb001e15fc2d58ebf0e123e8435d835501e204540dc836105ae0b842648fef042e184a0dcc5ab0e123e8435d835501e2045438886b11d7e0aec007898d0372184c1878b10842f16f42d341b98b561c247d080f109de1aec1aa811519f20f0c6658612822b0aec007811506c20b0c0dc865a822b0aec00782bf0c7a2462078c3550b561c4435887091f4213bc75f82bb001e085c0788459012a1bf47598605022a0c3c1af8391091210fc57a851f15ed0c3e22c807f057e06441878391091210fc09880e508e10c3e2de857f06c618d426485a6822b02542ba81150a42122428a839115ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14247f0844b204d20562888e728fd305843858194847f08fc3f48926901f012c41582ea9013287c403c2cf14411fa648d823f059224723edc04b180908fe11f891a8e371c6c2b44043826e010c09a47cf8c5e151c25f47b38a2e144c5f747a984d2169a3ccc5991c99119e23387168f2b38d4260477782ae17ba3bac6df1f42415c260474f8bfe3d3a3a1c5ff19f51b6628b851117351a0e167813e8ccb09b409a42b386c60d7c1598c4887cf0ef42c283e7058634ca331c6831ae9183616a81a8885f09ac14f41158b9a045211ac17b0381081611186d8836f31241988449085d001e1028006801705fc0f0400989d20702003c14d00aa08d4003900b0c1a198c00581b6800f001c004866486f70d3c1bd473784da021c09d40d58be602ec0ca80d518451c162db87048e67146428b89b88e632b0c1388a788e4f2b141388a7a846725e4119898c8daf1b5c591447588ea1c5a391c41b19691c5e22589108e1717cc2e247058b722c0a1aec45706b9080676182011d8d1bf627684fe800b01d400246fb85660baa379c9ef12de063c55446e1919e34ac489419f85d600b40cf46db803200b417546d38a2214643d146b58f6e1ad421c90190f711b3e22982dd02490cde22883368d9b16e43f646c18d8220a421c88268d8310f4220883e8d6b1edc21e87b28d5f01e403e8c0a81bf037c41a843d1045001610080048ce7042471c40a9815602a40cd82868ce300b401582248cb71154135830e8cb317042e343378b760cda32ac5bd1605194e23987168c930b3c15f463d8a2e127a31cc8d914aa062c4af415f809a057c17546379aba24fc4e7434d8a2e0d3482184c68c6b153c11446078a32181a103c20719a918a62888d228c3f11ec61142538b3e094a30cc58f1c5d18562c0826d1f19184e0c586b88c0f063c24f460599ae32a20dfc57309da05ec0df45e380321c9a0dfc211048a06fa2e3c18d093d17162cc847d0ad1169e2c085bd088e175a269c45d09a5167606681411b3516362ea81f68b0726142b0c953031a22d22a9c43b076a1294167813f063a1c2a1f9c3f3090d14f61d38c348a73083c0f045358bee05842b44521929223740c788c68a1f06240c58a5e8a17142c4f8818912e1142e0c6818b12a11426135813686f70dec6c843c9863210b2058c3c90162347a283c04d005e0b640cf44d980ea01cc6e542b7805a00ac15b423d84da39ba02bc05500ae08f226bc21303890a6e223829a893f127c2a08d66893f35b42d2449b8af618da0cfc04d033d11c62bb8fd70a8214fc5fd446d8b0e147c2ee44638b7a3842188c4a50cf61a6c18884c0886709a4731442b88e63e7a1f7cbed0a2e2eba1ebc17b03850f26086810b1bf90f061378dc686d7133c3ae4367888235921aac77506aa384c0858e0486ab04240868e6084c310fc2f640218042164c3ff40218042007400985a306aa0d9c3a788070b420fe41308d2686cf00841aa8407100d0d563f7803706aa05743a484070fb50d562c185a5192a1c4a08dc4410c65028622a8f7e80430d54010859307f22072010c3550b3a00dc01083f9103100862d0835506ce00dc2c183f90f9a086c01080a10a0203943cc40a186aa164c2cc87c1006e0fe440f87ef0aaa032c05980a10762203c2208d7d0f2a09a430081f10bae1474223809508ba204a010c59907f2164c2aa811b0042004c00782e882370b0c01b80cb05ba114c40b811b0a3219643ca436787f218921aac5930ffe1ea43f785a1006e0d543e687cf080e10fc671874686ab160c3f785a50e1200dc2c987c10b3216742d0821b06aa09ac1b387e90b720dac2038811001e0ed4721881686d71c2435d8c6f107a377c3b2436784d61554065844b194d0d562d287091f4200dc41c8819080e1f4c3af43458b3201741a1c3c308e60fd219fc05b0ade158412743298a221b7c3778cff06230c440c181cf03e5040608084ce8647041c1914327811e0c9a18dc5111d090c46288850a861f16ec6cc42bf8a22414a0eac5f103a90af6225858c857716d41aa400d8af6213a002c0551fe500060858005060e139c366800d0002313a15cc5771a5d09d62bc8bfe842f15dc7ea41b388a206cc2fa8469093d07f621e862e83ab16442d982150c0d06ce29b86ec832b14bc6424191865210b20b7c46d18450586140827f01750526023804b0261049603c807f06c103ae2b88cb481c7369c52440df8876110c4134039889600e206ec43b1a11034e0558654816304340838d368137112c07540978e12026c4d6406f82ae0a3201ccebb0866311c0aa80ba806b0dec1d8400f89de00d401c826d0162003c2bf809700de048465c406f801e02c401c826d006a025c22a806f03ee082c1248fe71955025e22a8d8504cd01be75f8039001e09b406f81fb032602c412f8035184a06540c184550afe0f041f380e501e603dc0178225024212b42eb85730a7214d41f883ef04be3c2c037816f159101be1448e810e123e8411786af1e7627ec798908d0bb6365201ac4ef007209b4058800f006a099c04b81fb024209b422b806e812f00d401c826d001e05840fd813b026e03647b34035801e00e401a80f10326115c136857f01c501be2668096806b15fc007803904da05847a881fb032a07dc0b8807d01ba02c40f080b50172083410784cb099a00d459183c3103a) (ReplayFast.packedGroup 6 0x119c64344939906150c633445f95ae14a4329413f88860b3c19f85410a8634b409f4423907e32a21d9c183125503ee0c684a30436328c390405d959e03ec2be805d0be620a42dd8f5d003e2b54568897b09ea10ec28c8ad70c5e1acc1a488f486ab2b5456d897b0a32124c4fd40fb81f62d8c5b383551346181c510436b897a1ce21aac05d068b17cc2dd8f5d0aaa0cf6427902505eb05c414ec1e10a7208342f4413984da023c19381390632108a11ec5190a22269a07dc05d15aa2b4456d843b01f625ec28c8e4f13f503ee568843b076a09b4670405d80ba2b32059c6ab03ed020e18e863880bb2b545688acf059e145c06e405b859e0c742a98e250c7100ee41f8734806f2d9c7348b7c8043046447a401f8b6e2b6200ec03b03ca05ac041903908bd004e02d840100b61014010834500b6007c00e8013006e18947848817031a0fec20480fb102236c40738e148043008402d401f80b6017400f802187f6008202ec0b3047a0dac0c1805b00ba10041fd85930fde420c22c83f507660f0c01b875110221f343d68b6101ce0f54615880c8167016c200805b0166420a11ec40500b5007e02d80cb0026007c11e819680b7016c3b741d38a2e07f2059c459103902be300861480b73afc20380af053a0ffc3e081d3086e1fbc131876307f20bd43aa875708ae1d4c02d876508ba16143808e23067a30fa02dc3b500b63ff422c8f550ec102be14e83ff03a6016c00e8013020a098c1fc80fb05ea12e4057827d0baa173414f805a815f1ed43f780b3015e0d543e244b987f2074c21b84b90fc50d5623f845d06a912e607385ed0ffd0bd622581d2853b0074009829d020a0fe4693429d87fe074c2ea85cd00b60fe420387450eaa1d8c22b844b0ea61d5c14e826f05ea1d1c7a287090e0e1aec34481ef04720b3c3c484f30eb90bd602d80b3015e0bd423f881c83a70fe400e801303a6101c07d82631bfe1d2220fc43f08ba107a0e9c4070026007407d823100b609ac14980cb0026007c3008393033a12e43b585d7186e31dc60381d3189912e602d801f04b709dc31684328043016c12d8257006e0174841802108b210141fa861b0f9a18946d883c31c2e204a02dc05b06d640f220ec44719a50dae2038ebe868b13ec75f43418a26319a0fec5b903f90cfe28b86048253145c2518ba880b7275402d833f0eaa0fe4094433f880e04a202dc05b13aa04a4203874480b7275409489d10fae0ffc20380210fde017402d876306d611641a085850b12161c3b287470ebe092419f85e70ef90d0621f8c3f0b4a1c2438387110d761b1c7a386b113ba1d941a287570b720ed40f78c6705860d0420e875286d710fc2bc805d103a0fd43bd874707660f0c2c4821b17f23d143ab81830e1216e465786330dfe0b0c25c836a93bb016c24b842704de09243a349d582520fe40828e0c903b017402d82af199504a66db80e513a2207400e80130c4a04a430d89d501f504a63eb862513a2207401b83f707fa41fc4ee81290f99277602d824904de4192094cbf9030604a24eac5ed087e100c3f749d387ca1dfa4e8c4050026007c27c819d0251273e2ff83ab0a750d36165834c8017083400549cd8b623b1230ec5c10c391c2e142870a8fd31fa40b087988c730afc67b831a8c6f18dc31c45058a0a3c1a143c2870f020a420a6c07100ee3742002c14d0009272e022819c8ce719cc6ca49c58b02304a4dcc50f120926de65989ad91be01ae0c5818d12cd00ce01980c1021a01aa3cac51903161e524cfce5113b214545f6493d88ba24f24cec58b08ba3e42314c5770c510ace2ea82b28e77166415882f905fd1b562a290808917128439d43c18daa1a440ae8f950782122a146c215051907d610581f4932b14442e3472381d6084415740ab8156106c2d08feb0e450a6e239829b0b3215a40a9871a8e631cc458b400b8aca15742b5857100150be623d82f8907f145c41f4979828230ca4b7c43f1a2d25ae1358c96835f0dbc0d747a98c021ea230fc5990c3d136603884d880730f0c01c49518af631ea49fc5151c6124f621f8e1880db112c03645678b7a159a495c26903f524862408e3c8d1f10ec347491f8442355a2b1c0491f31149e0a98e96855f158c157415182a2176c293491da11e3cb248dc0f901e607fa488c2110389181622082cf0c09243e36f85750882412c28b85470c651076244841d07220c641ae49018b2611cc826435b8a520d6a479c26f086523c60b88538919f11dc61148bf8d4207ea45bc087019122be63385a50a8e41822d3c26b0c02169a452c26d19d121c61a48d130531213e1368cf2908b09ac150441f876a405420f80e51bc120fe2218d06907b110c70748398aee128c28b8f6d209520de251904a8e8716043a1444f8bfe113c64448358a2214644cd48298aee15e45b144b389660782413c4fb001d203e1f2880e904719c461c481f8b7a41ea126c59504ae0d6c13e84f5049a09241108eee903708440e3468389461a0a260c18d0af618c42e1867b0d0e130240cc519031e1b7c7d084c18c6a1302405c43f1801124e2e388f486d31804217406f80de206429b80c8854b11046a5406f842a055c2f382a500de09ac09d82910926016c2ae880b04870954121406f842a179c037400186d20002152c44b08a20a9240cc5e702ae0854601807b051a)) (q (ReplayFast.packedGroup 6 0xf41fb80d10dfe1d540ad8d730a26306444c8bad04e23e520adcd4703da120c14b859d02b6229a087c5890b4a1c2436f8511021e058c24383b90041043e2c485a50e121b7c15f82c30a2204643778fa10b6e0eec1fb84bb07f206a406880e50e921bfc14d8751021e21b4527886a821f1c44325815d021e0a5c5154751944a293c518429b91a6293c46840118b12169438486df0d720afc37785110e0e1a247d085b71802319414d8010830f16dc6a741198b12169438486df1f421d4408c8187166a22b459585130ebd22b61dd826d011e0b7c45f475f82320fdc5a18a190b6e258208cc5890b4a1c2436f8fa10ea21bbc28884a50d720afc0c182c3143a04641ff875e8233129428885890ebe0fe44568119142e284419f8a12915b2434211890a8ebf1294288875f023236b4508475f9216293c48447518ea2244c4cb8d7514311d4635c87439a561b840c589548de704843a14677887e1bca307cb1308462ba220ccc67147e2cf21dcc589053616dc51f83ff14050aa653087d311590a6e2888f450e0e16dc2c4821b079e30020c3c5890b4a1c247d0888f0fa628620b1c5b71f1e16242d287070d121c243778fa10dbe0afc35c89ff18ca0042068c5890b4a1c4c34a8163140a16dc2c483f7110603446d9898481a32c244f08f9501a21cc20b1c4550b6e14443a88f8f07ee280c21c8483141a2804068c5f3053500460208c6d094a16dc2c4821b205a061c24d805705520344008860f0cee0ee420c831b0f42080c0b1447d88fa1d7a3a4c5110e9125b64f68a9d0c0e25b23a4ce49094a34cc306c1830586287225dcf8f086e12ea2fac2f3131112ee5fc82c309761d22000c0c100010be62cc82f888df17d4237414d80e605321dfc3bf0c191e0e21f87828f9f15dc3e74a3f887e319a51bc57b194528763118e87064d1d462d587091f421b7c2db84a50ea20afa50ac705141f2e5c6a74897859a0b2c44b49f38d82353a308c2cd05962b7a1e7c575094a34cc1e7861093df0bf427649e5979610fc5f049e3953a10fc55449e1961210e457f49df8fae2bbc21c8af093bb0c3423d816082730b0c09c466581ee1154332487790ee27bc6718a9a8087028c02149d594ae10fc5214381946a110c521428786fe0e0414349d18b12161c55747278e4e2c724e5caf308862b924e3cb43087e2cd24e0c4750e3711cc38d49a98b1227ca31cc5e70c7104763d6811d1741269e2bf9094934b380c51f8443146125ce54b8443154525c64b88a9108862a6a4b8c441087e2a3a0a8c37902a122ae45589710a2225ca455c5150a322ac241ac83511562d2a4d1c9c1137e14545e349a182c2045a187c30f001d26665a685151331263e4c789a10a26269a4c7c5150a362d6a4b0c4411ae524ae06381f692432c242208ae48927124c2a483d2923716dc4c448d79242350421d89c69173082c0f9489188e6111c8264283850614c4725486588e6311242fc4510c063dfa1e4cc4308b20f220abc15708fd0a362898a0882a7054c146485b88361182414c5a3001d20861d4839f017511be2cd828508de15a21b3c5850b6a0d9a40ec5170235111622285d681d703ac11a411d88862efa021c26b0896047402180910a1111d61e18474902f09ac72e481384d641c2408cd4911ad1ffe13488be8fdf16042de83bd0ae51fa61d083ad01751f1645b80ba808b011409844bd8f8a12f45bd47e383e6272c0fb47d7887610fc57e47cd92c228223e2c4bd0a262d623e0c5850872117461f47b5887e338a3d6c441087e2e323c4c5b50b6e2fba3bdc5b716251dbe13d80ba8bbf31a42ef459d820e1672010c76f15aa2b6425285110b0a0082188c51106211dbe0068adc8ed709b40478457026d1d96569844115991d8e301842e8273115c09c476183ee05d44e547478aee3fea02ecc3909bd003602e83fb00191c062f980a0804300844fd40a18b020282006c00d0be601742c085bb014100360068ada8dff16ec2f98614801b1c0400685f300ba16ec44a886b0dfe21943a38517112209b44e247478b8e216a37fc86b0c0e225222fc26f0b3231e2006c6ff001a017456a8adb0be616ec30a897b0b8217cc4fd8ad3031e10e4652845f15a1003637f85f300ba16ec30a87610e8e16ec02e85f30c2a003400f87630b8618cc34387091e8a26a46328a288ec7007c7c78b7c8e8f16ec02e85f30c2a1d1c3b0c23d15a91d1e02e800d0ec216ec2f9861508aa007c2cc83bb0ec61d1c72a8d4f14511d8e00f898f1caa283a3a3c01f0e8e26923b0c5f3003e2c945448b730b361d1a3afc47b017502a613e80a902c11d163a288d08ebb05642e28f4a8eaf05642174755a05a1d4e0728d008ea30b0c3a4c82109351d1e31983c08e8b063c45c4739944a110450f47219c8e2822380c3fd00b9188e13686228dff0fdc02e46398bee0a7a2b1c61f0c71004e00985628157004c05546b38026246a293c0130a4d07fe00981fe8c73004c3f440d580260352312c01310bd186e0098c9c8a6b004c29a45078026141a0b0c01302c1065600981948137004c04d4039802600e20dcc013037118160098c868837004c20d45cd80263a5a2a9c013180502ee00980ba805f004c0174543859e224202ec05d0896166423983b7209912f628b851116b50946009859b04a20a1464344b980261e7423283c30b32) (ReplayFast.packedGroup 6 0xc241838f0e8bbf00ac17545cf895e133a229c161053d0cb619680ba86c30134174435188a60d82025c04b05d500d61a880348a9b3b541838ed6833f13340cf450584fe035224dcef90a0a3c32181cd890606362a0b2c0c102c90f8648e849b07c23672160c56f0581126e84683031b2d124e05c9010891f15dc40a44839dae36740e48eea88d319a40e642ad8af218c433d82cd097e1534641425188d20942109c5bd08960e4a0ebc61b10b506e636f86ef057e387418d41199cb207fc312403d8b82310c6858319168d0046008803d14f9034610985e8807b00f420181b90232034400881d714e610fc53b41d7802200f416e80f7083a29d421c8a76837306e408c85c1002200f41fe89e312da129433b8e56837304640688011007a0ff42d587090dde1b7c2e089e3094a395c09cc60d057d04662db81191a9e0044247411984da04e406885a3023104e632580d1002216dc2ba85ab0e1218cc28888ab13e22a743a985ec81a3004401e80d1002216dc6a7851314e103461fe8970802300440688a090b1216943848fa10371034600885890b4a1c247d080d10eaa2822068c49b00222ba415685bf027200f400885a314122fe40c180d103ae2c0c22586d4855b004401e83fd09062f0422182ac890700f41fe801108822bdc156c5890b4a1c2435d8011007a28246b984930592101c00f413980222ba401e83fd002216242d287090dbe40d409c8bdf1782145c16784430f9d04e600881390a2e2c4a09cc441007a00442c480d1067e1dec6008a0881a30ff457b4085855a07bc07281388023120c01e80d1002216242db85a30806046427d85df0b9e003c38d84ef010a1f5c6338515130502162c485b7147e14544a9821b130e02144c045df890600f4068801107fa100c2c48af10b6e168c08c84fb0b9e003c38d85df18ce14544bf45df88722bba241c0d10022168c32b40118bbe004428881638a2a2612008c03d08060ff42c485b71f1e058c51f8b0900220b6a0b1c03d08060ff40b18af1090610e457d85f30e362bba2efc0d10b1216943848fa10eaa281428885a50e121bbc36f8419894a34cc30686b882c700f406886f307fa177c2d184fb0806046400785cf09de1c6c0b185b70b121d2420c8515133202144c947498b6e26445998b310a2a10e47c7471b8b322702379c5df106a16dc2c4803d07fa100c2d2816318ce1c1c4e383cf1579177e2d185df01a2195e136811988ae04622efc0d10b12213c0c185a50e121b7c7d086b918b2286219bc57f066e0ffc00740d181a2126e201803c81a300f41fe85df0b6e168c068849b0cae3e3c50a84370dab11d427d830f001e173c2cc871a8caf14544be449b8b6e144c24d8f8f08822bc2068c9b50cae0342360c7e90f89177e01e85df04da3d1438385b70b12168c27d830f086e112c633851313fa13bc1fe85b715be2b9c57084a9076a28da2efc03d07fa03442ef8657893616dc2c48f8f147e26940088ba0893716dc24d40d18b6e195c7c789a50022034233ac6af192e02ea325c3fd0079177e28885c98a262b922d4cc6d06361e8410186748acb159429c800b0bd11676289897c89774004360449b8a26110c7c7448b92b610fc4af42db93fe10fc501429b84da023c3c14083859e020a0b1c21b13f100f601e8a7d007a058c44341d7876a32bc245849a82c7058c2c485a50e123e8401e8a090373240c6ba898882c700f450482db0b12169438886b10e123e8401e85a30eaa1f4c0dc8265053613ec0b18bc116ca075c5c841b98b1216943848fa105b61f4c01e85a304ca06e45e38187126906e62c485a50e123e843aa826d0dfe1bcc25d81b9030e09c45f744bb929a25044a3836712510b6e2c485a50e123e8401e891505b6266c6ba8a0885b700f42c485a50e123e842d182db1696058c50487d3166d0b6e01e89150b1216943848fa11412061e0c68c58807b00f44398187007a0b6a247c51512d10b6e53688e113ce16ac38986950e1e3f6c4b48299031207340868702830f167425d85ab0e221ac401e85a304ca0a6c0b185a9030e144c43b815d091e0e4416d89eb19c62a3a16dc26d08ae0b6c18741878b4600f42ce82650536058c0c385a984da10dc4b8830f074a0b6a2cec03d0b3a279c4ca8a788b3b16ac38486ef0dbe16dc2ba88ef0a22129472b82bf03060b0c3198a1d11ce293c220883f11ca23b420588e8897700f413685a309762a1c0b189e9150616ac07387090daa16a4542844b023112ee471899513d106e62c48d3c807b168c01e81b907af13ec0d9800e8773135c29d429b8afe07b60908166837300f42d181ed053606e42bf85a309f6003c2dd8455077616640ba8d45032d0a6e01e85a3053606e2154c0f901e6186a14dc03d09f6168c22a830f0b92003c277857f04ca0eec2cc83d71d7a168c2c485a50e123e8413288cd205a039414bcdff10b107b601e85a302c606e627d841282c709b40adc455023313ec187410f85fa13fa077c0ef03723bca01ec10f140a00f408781190b1216943838f470e123e842d18c5902b6058c2ff81ed074e177c14b82a917950a5e73883ff09fd07b62c485b71366272c60041638c6e220c3da8af282b716dc3aa89cb1ae6144c32b87d3113103463d68bbe807b043c50283cd021e04642c485a50e261a5438386890e123e842db8c59205a))) (q (q (ReplayFast.packedGroup 6 0x10e29487cb0086112c0ca83691632179443283c307060fd208dc2e7023622d449f83f285cf26d42e3427b9612357c6334277804a168c0e782770e0a26d440b826307fa283a13bc0390bee194a0e7c0390dda09ac31c8fe104d617dc6a683af08a5046e10d88e08073073c0128039023609dc13d892d132a2ec213dc7b30576171c4a284411a9d09de5d687891a8e1ecc6a7411b823600942d184510c0609a413b827b089a10cc44982e685c72bb41718939027e2512171c5170b8d035e0c686b915ed00e608d8601075600e408d81cf07021a0438486df0b0a035c26f833e81af1a0438483670dbe16d406b8ae3041f110c1d140d79782344449840398236134c08d82e312d60e043df82770c021a043838f47004a168c584840b15fe104c20184f7041e035c60a803885c7046c13b83810c020094449843304de083414886b70a3a14ec23584f705c5167628885171252061c54944df831a1ae457443a38a2e34fa0e7c1cf023600945308a3b0746297409f8a4709a718041d5c0cb0c290e8e0e7802514c228ec01d83f7148d09ee301826907561134219826304f209ec33a84ff0a560e8c29d43f3928224a409f893485cf318481041cf82360b9c34087090dbe1c3c2c282690702282415f81cf0622147c26f84f709a628b41f98a1e89a7293c3248a208817134c63587c088070c5c29d438184ee09a41c0876304de083413d84970cea11641d18d4c839f1a0438486ef0dbe1c3c134860104ee1ea418881cf0a3a147c3d0853b0722100c51887c1145d100e527831d144613dc52643ab88a23f841d584330d3a25ac2a981f08703114413485a304ee10cc2268c612042098a173c0251409046e01285f502360b9c39986070b8e2322173c0250bea046c39988df147601ac1738a5d088211c2173c11b0bea0fdc173860713190b9e46f8a4712ce28ec167902b0dca1a9422182cf17ca108a08dc5f50702046c6b7897d004a0fdc6b7840305ce2302201c025136a1a0438486df031a1dd426380e5058608da08dc3810bea167420185190d021c242da85750c1a046a201c5f50702167434087090dbe100c30288d288071a0438486df0ef2102c20188d08ef31674306c6810e121b7c302c6131411167634090350b6a15d44ac85170b3a403c4af459d92b21a0438486df0816255c201ca4f14110e0634087090b6a17d401283811ade100c0ad8604880735bc201851712f90e0630683810b39137e51a82cf14850e0634087090dbe14640c584df069216d415c84f7070118362c289590846256a2fac025162e00942da85850bea319c490802507ee17d44e58e228b3b056c2da86810e1216743028d6f11aa20fc4694605917622c445e84431a7d167649389330886167226fc6df1032137c26345ed9ad60c1476a44df89be38ac51644df9cce201a201c5c71c46256c22189588237046c46c42f39192252c30388de85cf11042ce42e38c02168c217826f0d6e13fc28e831703e1077e2f6860c82b7206c40a414b84d6207a04fc26d042500962778024812f112c455402589f6056c41480250b7617cc30a814b04da166c14e81f2804b009404b81df099e027c15441df812e0b8c16c8829004a056c04f841b0b7620ba04fc42503bd025e0a580251052056c141857f013e025c26781c1095a15bc2b685bb0c3e1b4426f8ccb0bce11645cb85f30b56285438889b10d623e742444097813e009416185ab012e285204fc82902b6166c4678533085500961ff83f702b621dc17985a30806166c0b7828308de09443768015004e027c1c582e7004a099c29b83e10ef111963ce84650c091de675e8778915711cc82848a781723eaa449c26b04aa0a82154c56d055206a2179c4fb05e50cde17182d903ad0cd622a833484a737042e741dfa0021fd44f94177834205dc0ef817d04a50bce0ad85a30c02003c13e842e8237046c469425b84c604820adc5a305e609b40ad801105e6052c12d42f380220bcc13585a302b50bce4498337172e1c141798d4e9127112c00885bd134d21de2d1882690db2bbc073887e866f168c19b826b0021040622a84cf05520402229c3a308a521ae2ea81fa90b706245fc44458bfe1112417c4c908c1206e28b8519117517d6572851b130916762c285b50d02319c38488150572145c45d42f38bea0bcc2ce48159186146c49347e99a8611f23ebc8c1087e22f23e7c26f1c950a9e2dd82a6819314dc064819487970f2c492433f91f223f419f88f687df305c1f747c58a760e9427f417f8b7605fc14e4751831619da38acab1153e2aac09f8a928c1f183c57b4129859e04a22f4c27f05021fa40f843cb887211044914303879617a418140378de600da0e3c5770e2903460e3881b01a11c5e2db8b1e8bd705647a581550bd511e623c8716816302c47058d530212396a399c7330ea1136e25184da8f6b10fc58447ad958210fc55e475f88862bc23aacd0b0a3e0ca43954751975a146c4ed46fb8df63d922a1c8930a86225236acd550daa3ab2318cedb16450b062b882c084eb18c413a8c830cf6411a3a4c5b51c011bce37987491791109641784250f2d1d2616482cd17551bce16582cd172511162de84448dab0c1475746778aee2fea196c475065a00e2339c31307e9192e3398e748c1b2efc1648ba08bdb0b2c1668b8a84830fb41c182408bd3) (ReplayFast.packedGroup 6 0xafc38886b101c60e0c28b86d9165a2e8c44d8bb102ba3992004c009046d007625b807d136a002400e809b096e01fc2db8d4f088210f431b830b077a09dc2338465136d026e04d8ccf12b1026e30385c7117501fe50485c705e5007603e84b7136a01ba004c07d096e03dc004826d04d604b44da801d00df127c390401d8152168c1338177096e096c14283f70c6e05748338ddb1aaa3a8405e801c80130f9461284f701f202a407b806f0b4612dc03e83df00fe099c09080f30b02046410c891f005e1acc07284550e3e27bc12281bd001217bc1f082bb097a16ac6a787090dbe3e841158739141223440b3833d0d7101fe07c80391ff206640ce81710d6607c427b81bb09da3a341fb8b6a80df160405480f307be01f425b85a300de03dc133852900fe026c6b484e50491026e295852d01f212c401682fd01360ccc75c407f88aa3ffc07980f9083600bc0dd8c9880df00e47fc80cb00dd01f62c0807d0b7a0ef42d3900105be004403f86250656397a03fc07d2002169c00883bd05be07fc359811f040901f603e856d094201fc359865d058634040778519036103be1ab82bf098635e4504407f88aa40640928c25058609b4369870505221d1a03ec455096e0eec07783a7019601fc72f827b00fa04941618ff90c460f2a13dc2df0b021894054407f8b020eec25b80ef01960e7c1d3807f06f63dd462481a900560394037884f0b0215cc10c84b70a6e06fc2f7827a81df032c22a835f07760b7c25b80a9088e16042b986250432088c16a83bf01de0d8c072812d0e9e0a9c13dc5ab0e121b7c7d0822b14121f3435c827b061610e431b444f867a1d12223c5810196247a1afc07900fe0d7a1e5c6d307060a4614886070b8e1da2071c0e30cb20f2a045c26d0115108e3b68906883f41ac607440d802e177a197d06b065d02960528c1a8737244426b839a881702f47b0866087e717b476942f1811a3bbc1cd40ab85e202ac0e04193895e064c26742f18b420bc21b3c57d0b7617c47ae434d8a3e14543a442a989920aa2170c57b11b50b5e410836284e70b5c170841a847709b4206808f074e08ec37d8272867f15dc40e433d831a062c4ab433584da118a190c18d17f90be625b8637087e0c840c582f886431f5c0c6848a861720446a4818b12b909d62bb827485f3063c46a4275859a09d2179ca09031e2312075c5950afa03ac1244285850a21540c6886085e3088c12742e38b6e221a150c2cd145904a62bb8443025106960d284be84eb09d42a385491a5a13120d2c549034a1b92148c7b908721eda142c18f10ad09ee19f836684c7297421f8a4684b712dc3a141a58d4a25ba04dc27b0135068614288208117022c19a41918c5a148c1254181859a0b2c5944015802a009c1758124817f0a1412440a98042004202bc0bf1811014623b81908043008402b85a307fa09ac300825b1389008602b802100a209ac22b85f700d60cf2028c0210bee015c22b85bb04d6175c2d182a104c606040d080a90112044402841a188f60be40564181804205e62fb842e80df069c009402180ae01bc01040d7862a33b2037c08f08ae14242198c612049008602b80210c023d62010c02100ae18041b4826b08ae40742d182e304d6180408882a080d7157c34b402184d6015c2d1845700de18041a682e3047612dc0cd836903420a4472e8215042214ec27b8391004206040bc855509da0bc417980d7034a01ac2c4853f1951035e2c286810e121c3c38386df0d163d1c18582cd0816035c67e8a0885e712dc179832119b106060cc826b029615742aa818109da408408f82fd005d0d3602b85a3096e180421786010926045c3e243218d8e1aec15d84b705e623ec47c843b083e0ae446042f58c020b8e1358263054108ee07a8e4480df015c1d3844f00de08ec2d587090dbe20642b086b9131101be047843300de07c211dc057088e169438483a708ae28240dc851d03e1069e016869e80af168c25b860100ae00e424e8ff9085e09fc14081a70b2e17942f484fe834f180406a82f51d19015e30085a3096e015c01c849d06421ea42178159089a199413141a588a627da02bc601007210bc0c1826f069a0b8c25b85850d021adc24b87090e0e0de436f8fa10d121ae41f98a090e2a167410d8239101a32947a984c700ae08ec0d381a5007e033425385250dea182c41d842310590d3626f8601085e00e40c184b704d607e4228845b0ffe0ffc04080870a820e4401084d30a7e1c241a6454183e2154c6a6434d9e8a2a5c4b9834c8a7f1b7c7d086b9156a316450442e385c604fa26fc4b70939134e2c284b70c1e1844699449d833200e2238c5190ea1114e3038976881726ec20589bc888f26a4738849c87cf0c642d443af8a2e0b3c1c143a389a213fa1c1c575115e150429f8ffa870316e441c43679c4626b4238428d851a28ca09fca5d148e04fc51d433f9c4632cc238432d91322284164889485cf225c2a1427b804e0cb20bec17d0ac908262dd870082a308240a84277888e0f9a0e7c599112103ee2bd80fa808716643c040398072010c08dc27d06d1010e01280390bee168c02187bf12d610bc140827f032a03542f4859709fd010e0e78025007209dc13d80430e0a14a44da85a3102e098c1fe8b97023626a4633427b807209dc01281cf136a14a43bd89d104f6)) (q (ReplayFast.packedGroup 6 0xad615a8511110d0ad644483c910d107be444886903de220c1c182b48523187c3858290856b181c31e8863068a21ea0f7c88903de08de81a85aa83df22240f7823702e2004211bc1ef10e621a411b888883df222443481ef10fe12e403282b510f60094220818305aa218c28d895085ab15fc13685f3103d0ad615a82d510c50ad60f7887f110e0b8c2398fbf089212e444485750e9a1454317803105ba0ad423a812305060b5a0f7c8890aea16e416d8065087207bc16a88630c5e145444342d58b761e7a0f7c88909de22142c385a50e121aec16d8065087217cc2dc85bb0aea21ec16a88630c2a21f427d81ef059221e21e7c4a3030e0634818435783160d5a061c0c305290f2e1358ce88793171c42c439b89f22b521c1c18d10b10d8e28b844109810ad616e83f90c89064615a8190855310f4154436184da3a72143c0b7050d01462248050868f12ec018431f84da1fa218ac5b7079d0c4e2fb8fde85fb09b433a42a98a260d1a143c0b9050d067e026819e84870b6c56a42398a2210620e5cea71559021635d86c7010903162a68d6a80cb025c03284fd161d019603284f7012d0196501809700ca260c30380c480cb2c2c2c38a03012e019427d8315161101962d287091f421b7c50180970452153c03280c589f62c22032c097098601941618ced15c5025e47e8361063e2c2c11c8361161e031418f8b0b0b0e169438486bb03962bc416f87f11406003c385861f050602ec1218e891a36025c4404243818a2bc456987f105860b2457188211a49072e501818303960b7c0ff802509f22c3a0e5c4311305031616f87f106c22c3c062818305520bf2062c0c50dfe0d8400782de818b280c1b08b0f15a623f4189831f1616161c2d287091f42260c6c182190e1e3f6c0e581cd034601a444080c504862b02062c5870b4a1c247d08d830432031218fc4ef05bd0c4e1b08b0f05be29dc2c485a50e123e8418f8b0b09560c4c17e431f86c20c7a11cc23914050d8627c82de863f280c11c88fc85bf2c2450182df063e2c3c1b080e50c0e34044c14361862a1c0a18fcad316120fec18f433d831a2064234431f95e200c42478b0c85bf0b7c5878ad316122b8c1658a0311fa0634204888103da0fec57842df95c6280c584851705bd08e611c8011161d08e65878a770472216c4c14239961e29dc0d585890c2e23cc11c4315831a23f2189c18318b2280a17eccbf00490be63ac883685b713e41eb42d58a3618ba142c50b119622cc0c788ee84f726dc4a589db03122982027c111009d05b6142816c84ef34cc5044263874e06e212dc2830e1620820d0c2830be614ec0d086ac848b06ac76e4085876a021211bc02503062fe20f3c27d086506c62bd866282e713d41cd416d90ce21bc0c4885c824b17dc7ad847908ae0494135806b06d234a4282411d93ba010a08bc587036101fe1c685e7022d017618983f107d60172037c31506c100c60188231023a00444ef82d50bf21c6c0374031806201be03f882704f6096c037816d087e2bea0b6cb1100df01bc16a858519fa091203fc4f509f201fc13d827700de0ce408e87ad05b60bf412284a3069208dc3ca40c39a260d22018c031018613e416a40c382da0b6c13b8339023a01bc2e0807f048a128c67f86e70d0e08a411787ad04f6087c061879482db0b6c12282fd00de2064348811d0f5a40ec14a403184f60b6c13b8339023a01bc3d681890b82051c2d28fa50a8a360c3428fdb063e0e3c0e681e703d605b4018840a828f06242e087090e2619e47d0814703d504760b9833d13be16f40378437134e047430389a482e70cf42d189df04d601bc0f1826307060d8c300881f033201fc64784f702e501fe03781e305f218dc21f807e8707180419e802113be16f4135824506f715fc7ab426384f60d8c19e837b0706046c4f2865904c50e0e19e802104890dee3008f5b13be0d8c19e86810e121c1c3778f4706f6282412089d486f717042e3824486c7277c2de8437134d0d5e7608348867b10dc13589df0b7a19b416a42fd95ea10fc585427b91fa10fc47c425b95ee10fc58642458f6a2bca037c27704b60b54122827b00de0bce0c1884e85bf171c47e406f8b8201ba13dc27b03fe2c2213dc43f04f50b5657c843f161d0a4614180ba850313cc00742598b2a096213dc1ff15e509de76c875f15c509c642788f12049096e2be84370bf2096c13888a50b7a277a138c81f11ad096e136824592fe10fc4c14241886e17041e4846c846f1b9c34381479b0608bc10f80c38d2a19bc14a8299039a04340a18147087e030a115c2810b8907fe27c865683db039c30e8cf0837b133417241bb89f200320d8c58f0b162ada0c8c3dd05d505de29081770a1e35444b241779292143c4ec417184d615fc2dd85f71ead047e10d82711a05046621f80e707823e8435d822b0aa20f5207bc4f9104d03be2d286810b0e2e0202cc05900ee0dbc80540e38c6e057404dc25b0dc228640c4899680ff26fc65b8a40801302a42cf83fd001101f60268047808e07ea00ec4ed0a461f8a004c07d096e002400e8039009a069c27b82e8803b00742d1826700fe16040f6407f803a002416186ff00fa01fc2de807d003a1bfc00482c300fe02a42d1826704da11542c084b70776247c12081330fc60644291856f0ef901fe2d587090dbe) (ReplayFast.packedGroup 6 0x36f424c8dcf080a00d468280011ba5038619a80af023e387c2c9857d00ee01c403a8c2f1bca05347a58e8301c200a42b980f308fe17c414e40f380e201dc03a8de501720e341c484b301e61fda08fc36708fe0e141bf8fd281e7312c0e08de2815f02bc1cc80f308962292079c0f30be202bc1cc808f01f2185401887e50fd601cc03b85b918c61a9c2bb86430fbd03e627c87f281e72014136846306ca02bc1cc85f90c2a00c4047806501e603e441288330af21c6428b84f9108103e63ef87e5127a13f43ee40f38fd61b1403980770842201206ec4990afa164c38683f5065e02dc0da40af8256032c452408b8e7e210c7a540818102200420487eb01160fec3f2408b80e601dc03a8c630d961a6c045826b015e1ec422b866d141216ec63687c70f7a197c27887f6815f01dc03986f9059210143d7408b80ee01cc63186c90d7a377c3a54081900209ac2fe857d103d01ee017803080db09ac2fb8212807b01b43038a0d0b0a16943838f470e121bbc28c85b518ce35bc03d8065087200245008a07077a00f4504407b806201b428c86071c462832036c60700ca16ac38487130dbe1bbc34a8081086e00c421c807b0152282415f82c300da0c6418d851d0f9e0a52036c581054e01b4500407b80f627e2040c5191a9e16dc504407b8c0e28242db85ab0e120ae4104803080c309e43b7405f80c2017c47a402f805e1154136813501961bfc00e807b015e0a2203dc0cb015e0f941fb83f908aa0ff401783bb019603941fd86ff003a160413280110dae3c6c6ca807b06120c1478f8f1d06c22dac1be83f107da208c0db832680f721e45938b8716ee2a2c08f8a28805f0204091826d03f603e4079807b010a00bc1d585f907f2115418781a681030204045802b0f5218043ab4081803a1bfc1fc826d0102022e06e8d010115020622a83fb002237d41fe826507ee0eec0d482c3077e0b641f7813b010237fc43c889d0bc222a422085771e85022e1dd81a907f2022c174410f8ec207ca042c68d03f5007622a80cb0b02168400e83bb02ea03746a2819c803b0ff41fc80cb04da07cc087801d08c213841dd8581123e0fec31685a1010a092a087c0dd07f613fa06ec3f908aa09b41fd830e803b007403ec3f70047013c07b401d87f60fe401185810ad616841368455044215bc00e402384da0ff4011822104460eec03e81a901f2043c01740d984421684136829d0fc50216219826680fb0fec03e82210446021403c802f0ad60cdc16982b10ade1684136858108aa007627f81330039021613681fb099a088413681fb033a01f6136807c809f09cc30f80131b2210ac009870b0506187c26682fd002609cc266802504e6004c27c80850b7615fc2648f11066e03f46c38bd91ab60b0c0be85f309f6166c3ae8b0f15b6052461885711996116457c80dd0dc60e545ce401389f216ec042817d0b360d0c30f8273050613bc027801301b20ccc0cb829103260d2c0eb80310e0a13ec181898f1a9e2b6a0c9c5f304da064c04382e283af0eec0d480f903ad065e2568eb881b317cc14184ef009e004c0be84cf01b215b466585e70a750366267856f050613bc368804f83823f342e74013802614dc7254013810a09cc0be81970b3615fc2dd8013083e0e44141804f03b63c441e386eb01b20d0c22c870509f20c7c0d484cb006203f40128d870dc62c3a0edc42b02b1013e042827302fa166c009827d049e14dc27c804f04ce0444102404f810a0a4406385f30b3613e42d9826703b6132c027861a83b705f40428273002615fc1f4885080270a4406385f30b3616ec2bf85710ade088c26785370ca617ac48b82c1002604c20cbc2830be6076c2cd8193053905f6042829109de187c2f984fb0b3616ec2bf873b05fe00b400d84ad1872133c0cb826d068205f449543418be6021427784fb0c3e0bfc016801b0e7612b4267819704da16ec1c982910a7614e4043858c84e702141488089010a0a0c38588210522187c2f985bb0afe0dec69284c904e6159c15940858ffa10d43f68341068e13bc36780310fea0dd43fc87e71a1a16ac28a8709010a1e4a1bac6cf00621fd42dd8d4f0f3e1e2a1a3c4f910050d063fa84f909de0d1c3fc88030ffa1f842c3834086db170c343822f120a06244c5434d894611c2171c29d03ed011e02382ea85c315dc17042b58e7a36720f6c2cd03d90a962e181c70d0e18d20e6c6b9141106e6034815d039a0db414c405b856a2214152887b07060f2402d888b0b160b8c0328457069a21fc22e85dd0e561cbc358848907220dd444181b9110d0dd627c81ee869b0a9443d8457110a0f2402d888b0b1607bc2de88a510d2218c2bd83c3110e14541a6837508b21a6c216831918850f2617181ef07f600c21c1c88500b6222c28f8886854b2214171806503de11041e48879072a13e4441848d106e0c6437282a507050f2627e81ee870707bc1fd887d05c6019402d888b080a21e449e8f9f10fd0b8e20081ee80b7016c03282e307ee21f2171c05b00ca07bc27e887905b6220c25c887f0876123c443405b910e0ad402d8884856b13d40f742a58d621164152405b85c621fc21c81ef09f207bc44182b510f6016c1fd887c85c713440f7844b09fa240215ac1ef06ce218c66d886883df0b8c15a888303de003a171c2b509f6220a16ac75307b1)))) (q (q (q (ReplayFast.packedGroup 6 0x116c04386a0804b12e42ba82512032037c36684250c6500460038010804301cc6f34007800e047c01c4007807205c401c82db007200d40258039004a0d2c01085f70eba001c07a8044800f00842fb8039004a0d2c3ae85bb0142001c098809119ce029c27d803909de00e401284cd00423ed438282ff06060142003c03900421c142fb85bb0142039401880250306001a028c031131e353a025c5a305e900e62fb822b0072127401080390096046c03b404b84d63e0404482f6808f3dec2d540398b32011c0bc80510072012c08d827f050e1aac746816080a300843b590631a01011e219804b008e029c0ca81f0809709ac0fc4047916e0582021cd0f008d008623985990096010c7fe85f70ad21e04225805120520082028c387188d0086225802100da0584043873701ca29e42c4821b0b4a1c247d083b30459012e021804b08923dcc2aa82710f01012e7fe802100da27c42c4877b097201945198441051a319a021c4b900da3ff4010877b009626d41e18ebb076e274402187bb070e0da403283310bca28fc33887ef153a00c47c7404b9ffa01b41e18ebb0656014415e844b04d6066c2fb85bb014201ac29a80891026049402584070efd027e62c8a708047053c077401381ee047c01184cd05b6027c0098010813f03dc2f981ff09f213ec093809f163e1c5c5758adb15f22c1428983b5107903664fa81ab11b9008e06c82db0045036627c811f04be03c427d84f904da0c3c09780d8823f03dc3df85bb0c02047c37f856309f61e7c2178e8d0c5a1aac12941278dfe0122091c5b9183d0356141859b01a9040616d85f3009e1c6a024c1230c3e14cc215865b05b6013c008812309f2361c6ad8bd900921f543d287c303621e12024c04909f2049c1f28100824f0b6c027865b04be0362024c3bb0b3216ec2bf81750696012428381a8824713bc2dd85f3138a0b7430f850107f2073c1cb812d06a1012602485bb1af5047e13f85310619041e2d587090aea18cc711833a8117022c15640578b820a6414a81eb0286015a000c00117e903e6000815081e7000431540ef8002193a070c0010c110276000809c81b337fc08981ee8077038407984b7001a00ec0838a2b14121a042c2870904ee0b0c22780ef00120362077c6ef094a144450e403b81c211441fb80f9096e00340778709145628845048a270076147c1318a1e820f038407cc18d11e903ce0c180e18e6a1b7c35c8ad881bb0b6c27f40d381a6070206cc80905960a8202ec05d061612dc0cc89cc816f1ddc1db40af8b62205a02ec36700b9024e2d883e080bb024c2d8805c812716c4226405d8bb201d418085f10b2215f402e853718e612541bf83b104da0fa40bf892a80bb176403a8301096e0fec172861f0812100404985f10b7615f41f080d900b902662d8831281272c1c2c880310be2024c51e8af1113e2a6459883c11f42061c497409380ea0b3401880930c522822049c07501260b34018908b03da1b0c0c686870fa623aa049cb0710ea13d42d881731146091442c408b859a151c2df81a481030c2c0f64075960e01d4040800d09fa2c12040c4fb03762dba03bc19b0ac501d603a8ad100ee13ec57f407794022b84303898109ee2c0437f8557059e2bba03ac07514022bfc3038345130101d627d8ad080e73be40f28ec480e309c40f840078e06258c6a740018ff6001c0008c6d046e1bc2003c071000e03dc4254071800e000403886f1206a1a042d2884d0b0e024a038c00700e21fdc3f980010b460a02038c07700ea12a432f850d109a145428987a703fe20c2003c7f30002001c1498011006b0b6c0274007800200d40398007015e0202003c001011600d43ec8021000e1a040388852811701cc00087d9011600d43ec80010d0202bc04c80710f8d02be00080350d0201cc3ec884d00e30d6c0384099831a063c00080350d021f643c381e70ecd01ce01a80730001024e27787f68117008401a80818fa216242d2800080e713bc038cfa50fed00d63ec80350e121bbc3f98c6d0ff500d62bf87090d8e01cc03b80350c020b6c032807103ce020440240718f5619e403880750f221dc40c481e90a2a1fea01ac0350afe1b1c0398077100a180416d8065010310840a587ea806b3e8401a87910f561f246ba8770806b17dc363807300ee082404f87e518c61faa003c6b919ee31b2000c8010102100400087d90f2201940038691176a10243a5400780e219e43b8901f01f1000603b807100ea02bc19a8001006a37940a68007108e07540458158800f02dc0578035029a01c403b80751bca001c6f98d690a4d001e03b803500e202bc0038dfb000203846fc400781ba02dc19a80af006a0534000807700e237e40a98df30b26001c1fa8405078e3d2c2358ddd1bee1214032400780ee01c40a68dc51bf230bc136800719d213f409382ff1b76377401581071e9611ac2048df7090a1d6a003c093013201dc03884d109d6001c6f140dd80ee00d403880af185e037205bc335015e00d40a6807700e201d46f280b9016e0a2a045c02903c100d601a808a81bb09b4703408b80e202bc03a800109b2309c19a826d1c0e037201ac001066a1d0463980351956022c0008c73015e01cc0388dd51bae3734070c5db100900d619a873e80030cd4057826d00e601c407080a302aa05343b581371b92) (ReplayFast.packedGroup 6 0x10b401d4009807a01ac013803d00120aec2d587070e6a1bbc36f85750c6600c44c689890f1e254c4bf8585057e1ae4107831505860b1c168897d043e0f9c29e403d8e6a206436f8a090c262332004c5a300120fe402280dd007901161fb8027001216ac3838f47206a1cd42ba806b008a017401d4045877a0aec37785750c6626344c48241130d009e2d590350e6a1b7c25b8575004a115402287f5200200ec01389b50c66074c35a88190f2d009e03c80272032246401e82c3057e1e8a022c0a9050600942d590350e6a1b7c25b8575008a0fe4128803d05be262428882bf02460b0c01d80f588aa02f41de841d08f204b416b40458b5640d439a810f096e26d42ba804503fa03d2087c97d103227f2022c4b7007a0114032833f12f9041e1e68025082a10ec083410d85920032042c45101960212082c60100e503fe30080f984da02ea07ac4b900750046008810e81df004441140df802208d206dc0110295033e0088444818700440bf40bd80220a9a05dc011103d02d6008885e816700440b340ad80221f6a050c0110921027600881be812b004415b409180223d72047c01101b5021e0088850810b00447b84081802205ea03fc01102e901ce00885d680bb048c032401b8032006c25a40598dfe2612029c3e100190136204805a808f00c41e9403b940200ec204804d007613d402d8047031e00ec029805900ba07b4039405d976e0d2449740598dce1a1c436822e80a70fec01d404780b600ec02e8053005e013402c8af109fa0034023893a80b323ec01d8405001a016c02e8053005e00c413680590b6a0c8402383630caa381c5c4405380a6272402d803b080a0fec006808113750176200803a80b300ec583805d0099014e27c803a809b013401dcb0500762c1c012812715fe00ec5828b07004a1bfc093805907ee014a02cc03b160a2c1c01286ff0c0e260201dcb0500fe021c5828981010a016457f806503fe091c01d4085810e2c142c285ab0e121bbc36f8981047216d40178084810f021c4c08b0500ff01fc6b78a0080ff176403f4087805e004432a81670026021c57f8031160a16ac38486bb1f4216142da8a0100ca2bbc16a880b053615441b5408780262c142d587090b6a2bfc042ca0115c2083c577407f904e2bfa03dc275001901d6166800c80e713f4006405985b62bfa029c95d007a292a026c4f915fd011e0c681ec8077388c28989af00262e62011c32318aa0f8a008c0110b96100c011803b002213dc03f403b8ba6172c14f803b0aba15f4368825f197900ee00883170022008c22c85d30b9614ec27b80ff0a3a082c0f98c8b0afe15f42c08177004a025413d4011981a008c1f6800d004611642bf857d0b02004401d8309060a1bcc67a84950062011c0ef403b8afe16041728cc2802300340088cc3060a3312008ccc5001a0c1c00883a7199900460068307199a0ea4011857d0b0215fc2e880150ab2155429b80110f3211f410886fc80230d6401d834f00460dfc006830708b2013423f8157016a04f466480530b0200c42bf85d30afa00440fd81dd040205dc31b8d3504f5014e155836f0afe15f403a8058809b0d3c19c8415199215fc2be836f055606bc03a86a8804701ec65e80730ba215fc2e9857d0b02008c1728359074e033c09d402380e601ec6688c0d1986008c63e800d060a15fc2be8581074e1bcc0a280c10902014c2be8cc50a6e335462983790216021404e864d009a03740d684d101f1021666a82070406326c65684e90415008e03d8073197a17442aa85d30afa16042ad83f50826044463e80230c8e2daa011ccbd00f615f42c08413022230f4629833900f615f42c08413020a156c2aa83f5019a0c8c320862707c630a460680c119a201ec039857f0afa0d4c664853709fe0dc42748023040e326a03dc31700e501d680483a305f501ce2e5853b0afe15542be855b0ce602b427184fe809b05140b2403b817a30a2008c04d0afe174c2c08199034e3144176835901090036008800d15ad004627a8010801b004427c8ad511ea00344fd832115b1007e1ce80a0801b01cc006801f007601d421d802f16d100ee21b80110b7a01ec13685fa803f06ec008400d8076003401a801e8077007c03989ab145608c401d401f80e6004400f81bb151901ce4fd80730b82004427c8ad512f623d460886dd1e8e199c00884370b8222942de8ad915a2105c6214073803e27ec01dc01109f22b5447a83490dce1a1c0c581e3086e08bc0cc8a6f00762ae412b8c93079500ee1a486e70d0e360c10c801101860cf4438835704de04340d1825910f1007e47a8011073617041e789fa80232b6c008803b0485004600f8ad500e62b6c56a8011001d007e56d8575003e16ac81a8091017618bc11e851116ea28242d587090d763e84047826d01662d9413080870f0502ee25b835500622b6c059c01d0151024656d85ab0e1212dc2ba801f097a1d94319408787a20b5203bc3f7004901ce01a800e80a306346dc84c0809f00c46a7402580220144012804e80db1dec319405180a209b40fc8039850609b401c40518aea009401885ab0e1200d4022863300a22614035c51113110146012803d009714545894045923600f43bd40398522187c385808701660bf2012c0110b561c24012828308de16640b782db08a209b417e81f90176)) (q (ReplayFast.packedGroup 6 0x422c204888c80bb1afc33d8ac50d062aea00dc0510dfe2af42f984f90b2206cc50c8b430812006c4474051836613e427e8011049a0144561806513f2026c41a8cff0dce1a1c37286a5001a08a42a8896f07f62af2028c02115890116373868700a1010e1b18044805716c4757401b82322b0a008c02b0b2200842f985bb09fa187c041801b00220fa42d98043001a13e42d8853700e60f82021c02b0b2201842f980830b76008427e861f003600441f485b3078a003403c84f904da097429b804307c1006e07782fe802300ac2c884f90be616ec00d826d0186004200dc02b0b220184041801b0be6008402e84fd001a13e40d985b103321b5475e83f301c6216200dc02b09fa01e42c884f9004216ec04a840d05d60064112801b010d020e204802a80f30fec0154073833200344078dff02da0312030c02b0be616c4422405d8b7602040684049843601da015c0210be600ac26b8911188100ae0158345009100ae0248021027e017406c802b1db9017601e80590b320124010813f00c20174122802b8056097a030c021027e12a403b8021027e17cc2c78d750d0a19fc34c86891f1209bc8198618809302a403084fb0366025c0308013009213ec036800d007a1a3c01d8061020217cc06d4061800e018402c8071831a048a030c0070a2e008409f8d610246001c02c818700ed00862f98529076e17bc01084ef00c209f403884f5000e066409e8653007a00ec70f86b90dce1a1c039831d1d9901ce04f812480e3018427a803680c300842f9852909de018427a80710a760edc0d984f71e7e031c003803d17fa060c0784071836617cc2dd86150061018603084f5033217bc1db85290b2e16ec02c8ebd09c213a41f4809c80c300840cc84f509ee04f484d800d05ca04dc764402180c217bc05b8529036617cc2dd853b073e0ea427a84ef0b9a001c01e85b70a22129401089c503ee00c4025c13d0ced00862f9852909ea13bc00380b70a7600f425285b709ee06cc2ea8021104204b400a8ff901ba4004357803b019e10e423840218be614a427a82830bde09fc12f8211016e14ec1cf83a90b9a13bc030826d0332008475e804a80c317bc05b85290be601e427a81a10a7620841a9827f041a097c24d803c806f032c300809100c201c41c8802f023e00dc07f803b001a001c01e82bf0dca1a8c35282a91c66049a038c60100c2047c01780cb01220b94006853b09fe138c1814061807a01c427b813f00e6273c0f883a1075a01840418117023e001c134813901fe0ca401d86e9020e136c07d80d881071efc08e40618f7e0184219407384d21804219808303de3f8c0658073025e02c2041c433042a1efc04180a3014e1b02041c4f7086610443008fdf04aa09bc08f80070a3a09a409f83290dd20c4439687bf134214bc08b84db0286052c07f803b133a020c05e4107821e047c0038269029a041a07dc14b076a16e408f800709ee04fc07d8076829b11743aa414b87f201b2038c3a500e1052627b813e800f001c58a40d9800e03620a3c00713710516003836c8287001c0e5413f800e2c6a09ec00702ed00de00380368277001c5ec4139800e18c209bc0070de504d60038df48267001c36b412d800e2122095c0071591049e0038b92824b001c51c4123800e282a088c0071489043e0038942820f001c4a740dd800e1e1206bc0071385033e00387a4817b001c5d940ab800e2c8a054c00715d50216003898a80ef001c53f406d800e2be2035c00714d50176003897480b3001c482404f800e2592025c007118d01160038936807b001c58f402b84d6115c05e4025800e00d44cf401787f213fa004c029002e00ac0554007800e03dc00485750b5640d4025803b004a013c0fe8ae4804b0094025803d0076017402280b30b46035c11d8f3c808b16ac81a80090aea01640fe804480bb0024025803b004a17fc01e8085130a01640cc8a05020e062400f8af2809716ac012803d0b7a02cc025826b00ba0ce4022c709001215d402c804500d9017600480250b7a02cc2d587090aea26d403683f71395012e067802580ca16ac384802500d6060c02e80090b561c247d08a050452154414d804a80bb00242ba805c80d716ac38480090aea0174427802480bb01745898ae50a2601b202ec0091241013e2e48b12809700bc5794025804a0024003878900b2013a012c0090aea16ac81a8065004a169c01d8059024500962d587090012001c0128339009601660b18b1280971c2400480070f1200f42ba8633008b00240358984804b00243c48575136a24843194007800e01dc0324007804a1bfc01e8009008a001c0258045004a002402c4007804a017419c85ab0e1200242ba806d00b216ac003800900d7281400481471585017624085ab0e1200242ba89b5124201b2022c049004900f600488ff007a168c0938826807b009443b4009807a00bc004403d8b561c2435d8045001a017401d8e33007a40d42ba81d315bd0176022800d007a184401e805d008a16ac38486df057e002413680cf15e200342d58709121e2e4202ec03d008a00342d587090dbe121c41f8ae8808b0ffc0128031007a0114711805d0b8e24e41d7892c80bb009409f40458a22145c574803d80123404004803d0b561c2407282f30ca100f62d587090dde1b7c0048a09039a14442528138804f) (ReplayFast.packedGroup 6 0x115c090801100a20054034819900320ee403940198022013c00a812100ea068c0e18019005200b402b8039185a0644031806b00c201741ab806680eb004400a819900e7013c75e806b1e01018e0318d9480e33c040308edd1e1a13547824027804e038a036c027114d01ae0138422800f03ac0034069914a001a033c0270e610186013872680bb009c119405b804e026a02cc595000d015e2c9800680a317e4003404f804e0a22026c027051d01262d88006807f103c00340398102034a01bc26d1171008e00384fd004500ce20480068047001c20480070802001c011800f006e337c83c8033022a216401c809105ca06f427882b503ea3b7201cc00720f2067c76b84f902d900ce0118007001e00dc66f90790b5e00cc76b803904da024417284f110b222e42414039800e13e483c816c806706f42668d010db63e5a011c00f00623ac401b8e4120f221a466e8f27007e367403083ed1cf63ce4066814106461904273863f0c7618840768033021a00e40118001004a37bc10e818519f23b5c3c68f330cd60dc477d8503064900de003803719be41e401a8f27001e009467c84f906ba005a01ec2ff001e20aa01bccdf00a600d64e9880f000e16b4264808e8057001c2d8802b0e520034756402f99d2001a013c0af000d009627a800680431004003401f85fe014a00ec45d0049006e003859308b211741fa803519f2009a009c4fd000f003c0368123003e039c0f781230036001c00982550092004409a803101fa00dc00e862f1f0601a4114401f824600440098037026a006c01880fd003a051200dc2db002600dc0cc813d04d6114400f40078022004c01b8007104e0662003c013006e004402c803d006200bc035804f0b6a013400d8007069a0524010402f805e0136009803700d100be0098c93005e09ac22b8104805f324401e80310036004c01b801d015201b40178084807b016400982db009a324c05a402f800e051c02e40218222007403d40138246004c0108031005e03f4008801d026a01b404285c30d0e004409a8c830aa2360c02c4013804200c4017801d002204d402c8013000e0134028402180da048c16d8007005e004400e803d0d0a19ec05580212132021201ec12b05b6001c0178011003a02ac0108085031e015c11486e705dd008616d85b5000e02cc01e8021094a10ec03381c680af19f434a82db0b6a001c240818f18ae014407380e90886015a017c12b00da048c038805b01520b3c017405b858607fc676805a80e303f400e8071002a001c03a83ff00c901c60428011026a10fc319866900d2275c3c68077043201647af826f0da2068c1c74069802a04f2033c18d00b100be0098006803b006c00385110079003e017800f03320072031cf1b001a3c7200ec3fb001e007401783fd0022018c3cd826502660a2409e8ed080c704f41ce400f87f20fec007401d80fa0072030cf271b3a0034796401d88aa007200fc39d020900761fb806507f6001c030851907760ff40f7801d003e048c0c78e3f0d262ed4095401f8c0204f40cc801e80c30fec00e808480bb0b3c028405b80ea001a00bc017065901462bb82a4809b01c4003400d860a0032025c3070019011e184800c808b018c006404380ce003201dc069001900e6162800c806b112c01d4025878600ea010c5bd0075006e0088826800301540004017896e0b9a00ac01101ed003e0078011806a0044012801709fa13e44da84570036096c1fd8014803700d400b84f9004a26d427e80210be6006c39d8cf906b9006e00b84fd001a004404982830b2213e401085bb0036037c17880190321006e00b85b109fa003401a8093058613e40d98199009a18dc01287cd0b22006c2f985bb0086103c01c8219044e02b439240438f9a16440b6811907f6268a01cc0170b6200d427c8025136a115c1af85bb1c0e1f3400885c1081e02fc4d180d507b6029c04480e5019204c47e982b3085231ca01ac01709f209b40fc80390021009600881b300ca006c0128283002e13f4006859109f200840d985f3006a0664021840f00b6011c0228441087200ec3b9804b116a233447b818f04b603d439d804d8b620312025c01b002e13e427e800d004a00d40d980210086103c02d804702ba012c4a98871140d012e00b84fd001a009400d80350be606cc01084f90086103c02d8591008e011421c803b077a11540c68e3f0d26117c7ca4047930a23fc5028189037101160ae8045008e281c43888cc808f20641e040458b06085c1e04043806227fc5798af512fe23e40228348806b005c27e800d09f200842f985bb04da024445286ff08c610dc56f8af315ea0e0401d4025802e13f400681b3003613e41e6803100ca022c2f98a050b2204640264017804206cc09f8011008600d400384a3002e0f340188025008e012a012c0110086009200bc011008600d4003802100a2146400b80d680a3010c0088035027a008409f8011008600d402381b3000e128c33b80170061011e003854b024602140a38cc0808706cc2f985bb0026024437f80f9000e04ec0238af10222010c09340478be603e409d85bb0122004c0038021027e04a4054401b803604ac08d80108037014404c80510dfe16ec2f9809109fa003400d818104da02ec01d8abd076a229421b80210366017450d8a1105f2011a02ec05d12de))) (q (q (ReplayFast.packedGroup 4 0xcc007801d00163c14002800d101e3c0a005c01900b2007c0cc807f04da002c3f14005808600ec00c82311e1a3af47358e2d0416033477c82031e0a0ddc00280f31e0200ac36d808c803b006429b80150066004c007823107da33e4616802d1056069c0058e2d1e1a3af47358ef9011a0334780800506f20dcc79a401b8066004c007801d003630b44158296803700740098023008e00a41f68f29120e006c0324029806600c442c401d8066004c00e805f10b100760098029001a007401a810b1cee00c60018033002600c201ac0030066004c0158031806a37fa014c019046239e475780c112f2042c37b400b80320164291824f00160922003c019017201b4003401f80321c8c7e682ae8033009400c401d8066216200cc013004200640088015003e0b8448385b5005200e40ad803f001e00c411f86331da61cac31b828500b6109c00dc01d003500fe00a801105ca00fc1f28859009e01ac3254039802a014409081e30c2a01a4172823f1b2e00e409784dd03b237b201cce771b2e38ec084811310b100a600f8019002a01440908199034e1854037823f1e05007e0108019002a007c0288029034e01bc01c8053071614ea01cc011004202942358c2d0a6e013403840298042006400a8ebd003f07140e180b9014a00b42f1801e8033) (ReplayFast.packedGroup 3 0x1600a80050242002a002c003002a00040198005001205b46b54009802a00cc009800f04da04846cb8053005e005c050886a800b000c00a80010026003c0028d971ad608fc75e8d550416074401340058006000400a80130242014c6b58d55004e09b405080f0800700640048015000200cc009800f13a60b940af8d6b000600140138d54800b003c00a80131a020b92001cd0102d900060198013001e000c00d803b008a0014011804b008e0054000805302be3b540e4816d006e3b72000c03310d2004c1f680070e3a00f417f8e771e5238ec15181a7029e033476981850001001600d8537002a004c021803b0006)) (q (ReplayFast.packedGroup 1 0x246b5800b0242001a005c019046200f417f82a31b2e34e46cf8d21008201540a780cd02061904070816902d63b741058d808013069c090800705fd) (ReplayFast.packedGroup 0 0x24801100420094000803300260054001800507da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27256 : (runProg 6 (evenMask 217) (s27256,get4 s27256 0) p27256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h24 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27256 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4415 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5960 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7046 u75 75),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z247,(R (R Z4819 u29 29) u93 93),Z247,Z247⟩,⟨Z1589,(R (R Z5430 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2454,(R Z6316 u80 80),Z2454,Z2454⟩,⟨Z3564,(R Z7258 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1818,(R (R Z5561 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2722,Z6688,Z2722,Z2722⟩,⟨Z3837,(R (R (R Z7688 u24 24) u28 28) u88 88),Z3837,Z3837⟩⟩,⟨⟨Z859,(R (R Z5227 u29 29) u93 93),Z859,Z859⟩,⟨(R u71 Z2013 71),Z5701,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6819 u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),(R Z5353 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,(R Z6018 u68 68),Z2319,Z2319⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),Z4862,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5471,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,⟨Z3651,(R (R Z7424 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z651 u93 93),(R Z5138 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1888,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1888,Z1888⟩,⟨Z2837,(R (R Z6738 u28 28) u68 68),Z2837,Z2837⟩,⟨Z3877,(R Z7738 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5247,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2062 120),Z5732,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6847 u28 28) u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4627,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1372,(R Z5376 u90 90),Z1372,Z1372⟩,⟨(R u62 Z2362 62),Z6136,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z7132 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z339 7),(R Z5066 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1706,(R (R Z5514 u29 29) u93 93),Z1706,Z1706⟩,⟨(R Z2582 u52 52),(R (R Z6500 u24 24) u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5174 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1936,Z5631,Z1936,Z1936⟩,⟨(R u57 Z2939 57),(R (R Z6761 u68 68) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3955,Z7800,Z3955,Z3955⟩⟩,⟨⟨(R Z966 u84 84),(R Z5273 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5770 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R (R (R Z6906 u24 24) u75 75) u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4768 u90 90),Z156,Z156⟩,⟨(R Z1443 u90 90),(R Z5407 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2423 u43 43),(R Z6224 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R (R Z7199 u75 75) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,(R (R Z5534 u29 29) u93 93),Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z6576,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3778,(R (R Z7581 u24 24) u88 88),Z3778,Z3778⟩⟩,⟨⟨(R Z780 u14 14),(R Z5202 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1975 u118 118),Z5664,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z6790 u68 68) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4034 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5308 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 Z2173 108),Z5842,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3234 u64 64),(R (R Z6960 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4426,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5976 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4824 u29 29) u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1601 u93 93),Z5448,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6348 u80 80),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3572,(R Z7269 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z548,(R Z5115 u84 84),Z548,Z548⟩,⟨Z1831,(R (R Z5566 u29 29) u93 93),Z1831,Z1831⟩,⟨Z2740,(R Z6719 u68 68),Z2740,Z2740⟩,⟨Z3859,(R (R (R Z7692 u24 24) u28 28) u88 88),Z3859,Z3859⟩⟩,⟨⟨Z875,(R (R (R Z5231 u29 29) u93 93) u117 117),Z875,Z875⟩,⟨(R u71 Z2021 71),Z5709,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R (R (R Z6831 u24 24) u68 68) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R (R Z6058 u24 24) u88 88),Z2336,Z2336⟩,⟨Z3375,(R Z7108 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),Z4887,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1668 1),Z5488,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6432,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R (R (R Z7439 u24 24) u80 80) u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5144 u84 84) u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1899,Z5598,Z1899,Z1899⟩,⟨(R u120 Z2856 120),(R Z6742 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3881,(R Z7745 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z924,Z5256,Z924,Z924⟩,⟨(R u120 Z2072 120),(R Z5739 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6857 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1388 u75 75),(R Z5390 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2382 126),(R Z6172 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7145,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z5072 u84 84),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1723,(R (R Z5519 u29 29) u93 93),Z1723,Z1723⟩,⟨(R u116 Z2589 116),(R (R Z6510 u24 24) u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3737,(R (R Z7514 u24 24) u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),(R Z5181 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1946,Z5636,Z1946,Z1946⟩,⟨(R u57 Z2943 57),(R Z6771 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3994 u29 29) u93 93)⟩,⟨⟨Z973,Z5286,Z973,Z973⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6917 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4785 u29 29) u90 90) u93 93),Z161,Z161⟩,⟨(R u126 Z1541 126),(R (R Z5414 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2433 107),Z6248,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3509,(R Z7220 u75 75),Z3509,Z3509⟩⟩,⟨⟨Z460,(R Z5092 u84 84),Z460,Z460⟩,⟨Z1761,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1761,Z1761⟩,⟨(R u116 Z2649 116),Z6600,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3786,(R Z7590 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5208 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z5671,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z5314 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5849 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3258,(R (R Z6984 u24 24) u88 88),Z3258,Z3258⟩,(R (R Z4390 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4474,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1172 71),(R Z5341 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2286 108),(R (R Z5990 u28 28) u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3325,(R Z7077 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z296,Z4838,Z296,Z296⟩,⟨(R Z1605 u93 93),Z5457,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u108 Z2481 108),(R Z6363 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3615,(R Z7357 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u108 Z588 108),(R Z5120 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u116 Z1847 116),(R (R Z5571 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),(R Z6724 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R (R Z7706 u24 24) u88 88),Z3863,Z3863⟩⟩,⟨⟨Z887,Z5237,Z887,Z887⟩,⟨Z2030,(R Z5713 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3045 121),(R (R (R Z6836 u24 24) u68 68) u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z5366 u90 90),Z1341,Z1341⟩,⟨Z2345,(R Z6104 u75 75),Z2345,Z2345⟩,⟨Z3385,(R (R Z7121 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5057 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1689 65),(R Z5495 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6460,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R (R Z7448 u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5150 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1920 u117 117),Z5609,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2860 120),(R (R Z6748 u68 68) u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3886,(R Z7753 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z935,Z5261,Z935,Z935⟩,⟨Z2078,(R Z5749 u117 117),Z2078,Z2078⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6864 u68 68),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨(R Z1392 u75 75),(R Z5395 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6188 u75 75),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,Z7160,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5076 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1732,(R (R Z5524 u29 29) u93 93),Z1732,Z1732⟩,⟨Z2613,(R (R Z6522 u24 24) u88 88),Z2613,Z2613⟩,⟨Z3757,(R Z7522 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z725 7),(R Z5193 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1952,Z5646,Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R (R Z6780 u68 68) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4002⟩,⟨⟨(R Z1044 u29 29),(R Z5294 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2145,Z5788,Z2145,Z2145⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4798 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1560,(R (R Z5420 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u107 Z2438 107),Z6268,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,(R (R (R Z7243 u24 24) u75 75) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z467 78),(R Z5100 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1765,(R (R Z5544 u29 29) u93 93),Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z6612,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3805,Z7597,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5686,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R (R Z6807 u24 24) u68 68) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨Z1119,(R Z5321 u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5868,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6998 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R Z5346 u90 90),Z1235,Z1235⟩,⟨Z2300,(R Z6002 u68 68),Z2300,Z2300⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z310 7),Z4853,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5465,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6404,Z2488,Z2488⟩,⟨Z3642,(R (R (R Z7400 u24 24) u80 80) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z621 u14 14),(R Z5127 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1871,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R (R Z6731 u68 68) u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R (R Z7713 u24 24) u88 88),Z3873,Z3873⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5242,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2052,Z5726,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),(R Z5371 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z6120,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z332 71),(R Z5061 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1698 65),(R (R Z5509 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2566,Z6476,Z2566,Z2566⟩,⟨Z3707,(R Z7463 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u78 Z703 78),(R Z5156 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3931,(R Z7760 u28 28),Z3931,Z3931⟩⟩,⟨⟨Z954,Z5267,Z954,Z954⟩,⟨(R Z2105 u43 43),(R Z5764 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6882 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1430,(R (R Z5399 u90 90) u117 117),Z1430,Z1430⟩,⟨Z2401,(R Z6206 u75 75),Z2401,Z2401⟩,⟨Z3472,(R Z7185 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5081 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1746,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z6536 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R Z7528 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5197 u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1963,Z5657,Z1963,Z1963⟩,⟨(R u121 Z2951 121),(R (R Z6785 u68 68) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4022⟩,⟨⟨(R Z1070 u93 93),Z5301,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,(R Z5833 u117 117),Z2161,Z2161⟩,⟨Z3211,(R (R (R Z6935 u24 24) u80 80) u88 88),Z3211,Z3211⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4814 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1584,(R (R Z5425 u29 29) u93 93),Z1584,Z1584⟩,⟨Z2443,(R Z6296 u80 80),Z2443,Z2443⟩,⟨Z3528,(R (R Z7250 u28 28) u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1790 u43 43),(R (R Z5549 u29 29) u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6652,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3824,(R (R (R Z7633 u24 24) u28 28) u88 88),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5222 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5692,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6812 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4144 u84 84)⟩,⟨⟨(R Z1127 u118 118),(R (R (R Z5327 u29 29) u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5956 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7024,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R (R Z4404 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4416 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z5964 u68 68) u75 75),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3306 126),(R Z7048 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4820 u29 29) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1597,Z5433,Z1597,Z1597⟩,⟨Z2458,(R Z6322 u80 80),Z2458,Z2458⟩,⟨Z3566,(R Z7262 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1819,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1819,Z1819⟩,⟨Z2729,Z6708,Z2729,Z2729⟩,⟨Z3840,(R (R (R Z7689 u24 24) u28 28) u88 88),Z3840,Z3840⟩⟩,⟨⟨Z864,(R (R Z5228 u29 29) u93 93),Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z5703 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6822 u68 68),Z3018,Z3018⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),(R Z5355 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,(R Z6020 u68 68),Z2320,Z2320⟩,⟨Z3357,Z7102,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),Z4878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6422,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,(R (R (R (R Z7434 u24 24) u28 28) u80 80) u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u78 Z683 78),(R Z5140 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1893,(R (R Z5586 u29 29) u93 93),Z1893,Z1893⟩,⟨Z2842,(R Z6739 u68 68),Z2842,Z2842⟩,⟨Z3878,(R Z7740 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z917,Z5248,Z917,Z917⟩,⟨(R u120 Z2064 120),(R Z5734 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3071,(R Z6848 u68 68),Z3071,Z3071⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4630,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1374,(R Z5377 u90 90),Z1374,Z1374⟩,⟨(R u62 Z2365 62),Z6138,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7134 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R Z5067 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1712,(R (R Z5515 u29 29) u93 93),Z1712,Z1712⟩,⟨(R Z2584 u52 52),(R (R Z6502 u24 24) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3715,(R (R Z7501 u24 24) u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),(R Z5176 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,Z5632,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R Z6763 u68 68) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3978 u84 84),Z7809,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R Z967 u84 84),Z5275,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5772,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6907 u28 28) u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z157,(R (R Z4770 u29 29) u93 93),Z157,Z157⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5410 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),(R Z6232 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R (R (R Z7204 u24 24) u75 75) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z436 u75 75),(R Z5089 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1758,(R (R Z5535 u29 29) u93 93),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z6580,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3780,(R (R Z7583 u24 24) u88 88),Z3780,Z3780⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5204 u90 90) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1976 u118 118),Z5666,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z6792 u68 68) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4042⟩,⟨⟨Z1076,(R Z5309 u117 117),Z1076,Z1076⟩,⟨(R u108 Z2175 108),Z5845,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3235 u64 64),Z6965,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4382 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4462,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2279 108),(R Z5984 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3321,(R (R (R Z7071 u24 24) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4825 u29 29) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1602 u93 93),Z5452,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z6358 u24 24) u88 88),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3579,(R Z7273 u75 75),Z3579,Z3579⟩⟩,⟨⟨Z551,(R Z5116 u84 84),Z551,Z551⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5567 u29 29) u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2741,(R (R (R Z6720 u24 24) u68 68) u88 88),Z2741,Z2741⟩,⟨Z3860,(R (R (R Z7694 u24 24) u28 28) u88 88),Z3860,Z3860⟩⟩,⟨⟨Z877,(R (R Z5233 u29 29) u93 93),Z877,Z877⟩,⟨(R u71 Z2022 71),Z5710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R (R (R Z6832 u24 24) u68 68) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5362 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨Z3378,Z7111,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z325 71),Z4892,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1672 1),(R Z5490 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6448,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R (R Z7444 u28 28) u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u78 Z687 78),(R Z5146 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1902,Z5602,Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z6743 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3882,(R Z7747 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z926,Z5257,Z926,Z926⟩,⟨(R u120 Z2073 120),Z5741,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6860 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4679 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z5391 u90 90),Z1389,Z1389⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6176 u75 75) u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3437,Z7147,Z3437,Z3437⟩⟩,⟨⟨Z387,(R (R Z5073 u84 84) u90 90),Z387,Z387⟩,⟨Z1724,(R (R Z5520 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u116 Z2590 116),(R (R Z6512 u24 24) u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3738,(R (R Z7515 u24 24) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z720 7),(R Z5182 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1949,(R Z5639 u117 117),Z1949,Z1949⟩,⟨(R u57 Z2944 57),(R Z6773 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3995 u29 29) u93 93)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5288 u117 117),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z6920,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4787 u90 90),Z162,Z162⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5417 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2434 107),(R (R Z6252 u24 24) u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3510,(R (R (R (R Z7238 u24 24) u28 28) u75 75) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z461 u14 14),(R Z5094 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1762,(R (R Z5540 u29 29) u93 93),Z1762,Z1762⟩,⟨Z2658,Z6602,Z2658,Z2658⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),Z5211,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z5681,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R Z5316 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5852,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3259,(R (R Z6985 u24 24) u88 88),Z3259,Z3259⟩,(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4482,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1174 71),(R Z5342 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2294 108),(R (R Z5992 u28 28) u68 68),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z302 7),Z4839,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1606,(R Z5460 u117 117),Z1606,Z1606⟩,⟨Z2482,(R Z6364 u28 28),Z2482,Z2482⟩,⟨Z3616,(R Z7359 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z5121 u84 84),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u62 Z2780 62),(R Z6725 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R (R Z7707 u24 24) u88 88),Z3864,Z3864⟩⟩,⟨⟨Z897,Z5239,Z897,Z897⟩,⟨Z2035,Z5715,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z6838 u24 24) u68 68) u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z5367 u90 90),Z1355,Z1355⟩,⟨Z2346,Z6108,Z2346,Z2346⟩,⟨Z3386,(R (R Z7122 u24 24) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),(R Z5058 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6464,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7450 u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5151 u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1921 u117 117),Z5610,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2877 u117 117),(R (R (R Z6749 u68 68) u75 75) u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3895,(R Z7754 u28 28),Z3895,Z3895⟩⟩,⟨⟨Z938,Z5262,Z938,Z938⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z3124,(R Z6869 u68 68),Z3124,Z3124⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1393 u75 75),(R Z5396 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2391 126),(R (R (R Z6190 u24 24) u75 75) u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z7164,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5077 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1740,(R (R Z5525 u29 29) u93 93),Z1740,Z1740⟩,⟨Z2629,(R (R Z6524 u24 24) u88 88),Z2629,Z2629⟩,⟨Z3758,(R Z7523 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1954,(R Z5648 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R (R (R (R Z6782 u24 24) u68 68) u80 80) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4006⟩,⟨⟨Z1046,Z5296,Z1046,Z1046⟩,⟨(R Z2157 u44 44),Z5821,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3206 126),Z6927,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4799 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1562,(R (R Z5421 u29 29) u93 93),Z1562,Z1562⟩,⟨(R u107 Z2439 107),Z6272,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3519,(R (R (R Z7245 u24 24) u75 75) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1768,(R (R Z5545 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u116 Z2695 116),Z6632,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3806,Z7607,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),(R Z5218 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z5322 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u107 Z2232 107),(R Z5871 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7003,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4498 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),(R Z5347 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6004 u68 68),Z2310,Z2310⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),(R Z4855 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1633,Z5466,Z1633,Z1633⟩,⟨(R u108 Z2491 108),(R (R Z6406 u24 24) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3644,(R Z7404 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z625 u29 29),(R Z5128 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1873,(R (R Z5579 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u62 Z2792 62),(R Z6732 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3874,(R Z7733 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R Z913 u84 84),(R Z5243 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2054 u56 56),(R Z5728 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4575 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),(R Z5372 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z6124,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z333 71),(R Z5062 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1700 65),(R (R Z5510 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6492,Z2570,Z2570⟩,⟨Z3708,(R Z7465 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5165 u84 84),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1925,Z5616,Z1925,Z1925⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R (R Z6756 u68 68) u75 75),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3935,(R Z7762 u28 28),Z3935,Z3935⟩⟩,⟨⟨Z958,Z5269,Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5766,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6890 u24 24) u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4756 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1439,(R Z5401 u90 90),Z1439,Z1439⟩,⟨Z2403,(R Z6208 u75 75),Z2403,Z2403⟩,⟨Z3473,(R (R (R (R Z7191 u24 24) u75 75) u80 80) u88 88),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5082 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1750,(R (R Z5530 u29 29) u93 93),Z1750,Z1750⟩,⟨(R Z2635 u52 52),(R Z6542 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7558,Z3763,Z3763⟩⟩,⟨⟨Z775,(R Z5198 u90 90),Z775,Z775⟩,⟨Z1965,(R Z5659 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2952 121),(R (R Z6786 u68 68) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4023⟩,⟨⟨(R Z1072 u117 117),Z5302,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2162 u44 44),(R Z5834 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3231,(R (R Z6936 u28 28) u80 80),Z3231,Z3231⟩,(R (R Z4374 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4815 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1585,(R (R Z5426 u29 29) u93 93),Z1585,Z1585⟩,⟨(R u107 Z2444 107),(R Z6304 u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,(R (R Z7252 u28 28) u75 75),Z3531,Z3531⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5107 u29 29) u84 84) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1791 u43 43),(R (R Z5550 u29 29) u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6656,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3830,(R Z7647 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5223 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z5694 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6813 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5328 u29 29) u90 90) u93 93),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5957 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3302 126),Z7026,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4419 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5968 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3317,(R Z7050 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4821 u29 29) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1598,Z5435,Z1598,Z1598⟩,⟨Z2463,(R Z6328 u80 80),Z2463,Z2463⟩,⟨Z3568,(R Z7265 u75 75),Z3568,Z3568⟩⟩,⟨⟨Z546,(R (R (R Z5113 u29 29) u84 84) u93 93),Z546,Z546⟩,⟨Z1822,(R (R Z5564 u29 29) u93 93),Z1822,Z1822⟩,⟨Z2735,(R Z6715 u68 68),Z2735,Z2735⟩,⟨Z3854,(R (R (R Z7690 u24 24) u28 28) u88 88),Z3854,Z3854⟩⟩,⟨⟨Z866,(R (R Z5229 u29 29) u93 93),Z866,Z866⟩,⟨(R u71 Z2018 71),(R Z5704 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R (R (R (R Z6829 u24 24) u28 28) u68 68) u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4523,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5356 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2330,(R Z6044 u80 80),Z2330,Z2330⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),Z4881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),Z5486,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6424,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,(R (R (R Z7436 u24 24) u80 80) u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u78 Z684 78),(R Z5141 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1894,Z5592,Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z6740 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3879,(R Z7741 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z919,Z5251,Z919,Z919⟩,⟨(R u120 Z2068 120),Z5736,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6853 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1378,(R Z5380 u90 90),Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6148,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7136 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5069 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1714,(R (R Z5516 u29 29) u93 93),Z1714,Z1714⟩,⟨Z2585,(R (R Z6506 u24 24) u88 88),Z2585,Z2585⟩,⟨Z3733,(R (R (R Z7512 u24 24) u28 28) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z714 7),(R Z5177 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1942,Z5633,Z1942,Z1942⟩,⟨(R u57 Z2941 57),(R (R Z6764 u68 68) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3986 u90 90)⟩,⟨⟨(R Z968 u84 84),Z5276,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5773,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6911 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨Z158,Z4772,Z158,Z158⟩,⟨(R Z1445 u84 84),(R Z5411 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2430,(R Z6236 u80 80),Z2430,Z2430⟩,⟨Z3503,(R Z7208 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z440,(R Z5090 u84 84),Z440,Z440⟩,⟨Z1759,(R (R Z5536 u29 29) u93 93),Z1759,Z1759⟩,⟨(R u116 Z2646 116),Z6584,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z783,(R Z5206 u90 90),Z783,Z783⟩,⟨Z1977,(R Z5668 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6793 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4046⟩,⟨⟨Z1082,Z5312,Z1082,Z1082⟩,⟨(R u108 Z2177 108),Z5846,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3255,Z6976,Z3255,Z3255⟩,(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4466,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2281 108),(R (R (R Z5986 u24 24) u68 68) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3322,(R (R Z7072 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z291 78),Z4831,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1603 u93 93),Z5453,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6360 u24 24) u88 88),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3611,(R Z7275 u75 75),Z3611,Z3611⟩⟩,⟨⟨Z557,(R Z5117 u84 84),Z557,Z557⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2744,(R (R Z6721 u28 28) u68 68),Z2744,Z2744⟩,⟨Z3861,(R (R (R Z7696 u24 24) u28 28) u88 88),Z3861,Z3861⟩⟩,⟨⟨Z879,(R (R Z5234 u29 29) u93 93),Z879,Z879⟩,⟨(R u71 Z2023 71),Z5711,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R (R (R Z6833 u24 24) u68 68) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4539 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1312 u28 28),(R Z5363 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2342,Z6076,Z2342,Z2342⟩,⟨Z3382,(R (R (R Z7118 u24 24) u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),Z4893,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1674 1),Z5492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R (R Z6450 u24 24) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R (R Z7445 u28 28) u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u78 Z695 78),(R Z5147 u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1908,(R Z5604 u117 117),Z1908,Z1908⟩,⟨(R u120 Z2858 120),(R Z6745 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3884,(R Z7749 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z928,Z5258,Z928,Z928⟩,⟨(R u120 Z2075 120),Z5742,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6862 u68 68),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1390 u75 75),(R Z5392 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2386 126),(R Z6178 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7149,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,(R (R Z5521 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u116 Z2602 116),(R (R Z6514 u24 24) u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3739,(R (R Z7516 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5189 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1950,(R Z5643 u117 117),Z1950,Z1950⟩,⟨(R u57 Z2945 57),(R Z6776 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3996 u29 29) u93 93)⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5291,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z6923,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4322⟩⟩,⟨⟨⟨Z163,(R Z4788 u90 90),Z163,Z163⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5418 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2435,(R Z6256 u28 28),Z2435,Z2435⟩,⟨Z3512,(R (R (R Z7240 u24 24) u75 75) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R Z462 u14 14),(R Z5095 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1763,(R (R Z5541 u29 29) u93 93),Z1763,Z1763⟩,⟨Z2665,Z6609,Z2665,Z2665⟩,⟨Z3801,(R Z7594 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z823 1),Z5212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z5683 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6797 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4130 u84 84)⟩,⟨⟨Z1108,(R Z5317 u90 90),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5858 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3260,(R Z6993 u28 28),Z3260,Z3260⟩,(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4486,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨Z3337,(R Z7085 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z306 7),Z4843,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5462,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z6374,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R Z7361 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z5123 u84 84) u117 117),Z599,Z599⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5575 u29 29) u93 93),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2781 62),(R Z6728 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,(R (R Z7709 u24 24) u88 88),Z3866,Z3866⟩⟩,⟨⟨Z909,Z5240,Z909,Z909⟩,⟨Z2041,Z5716,Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R Z5368 u90 90),Z1358,Z1358⟩,⟨Z2347,(R Z6112 u80 80),Z2347,Z2347⟩,⟨Z3388,(R (R Z7123 u24 24) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),(R Z5505 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6468,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z7452 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5153 u84 84) u117 117),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1922 u117 117),Z5611,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6751 u68 68) u75 75),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R Z3903 u84 84),(R Z7756 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z940,(R Z5264 u117 117),Z940,Z940⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6871 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1426,(R Z5397 u90 90),Z1426,Z1426⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R (R Z6192 u24 24) u75 75) u88 88),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3470,(R Z7179 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5078 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1743,(R (R Z5526 u29 29) u93 93),Z1743,Z1743⟩,⟨Z2632,(R (R Z6530 u24 24) u88 88),Z2632,Z2632⟩,⟨Z3759,(R Z7524 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,(R Z5649 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2949 121),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4010⟩,⟨⟨(R Z1049 u29 29),Z5297,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2159 u44 44),Z5822,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3209 126),Z6929,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1563,(R (R Z5423 u29 29) u93 93),Z1563,Z1563⟩,⟨(R u107 Z2440 107),Z6292,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R (R Z7248 u28 28) u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1787 u43 43),(R (R Z5546 u29 29) u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6634,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3821,Z7613,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z847 65),Z5220,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5689 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6810 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4138 u84 84)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R Z5325 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5910 u24 24) u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3293 126),Z7016,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4400 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1244 57),(R Z5350 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2316,(R Z6006 u68 68),Z2316,Z2316⟩,⟨Z3352,(R (R Z7096 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),Z4857,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1655 u80 80),Z5467,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2497 108),(R (R Z6408 u24 24) u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3645,(R (R (R Z7412 u24 24) u80 80) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z629 78),(R Z5132 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1879,(R (R Z5580 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2825,(R Z6735 u68 68),Z2825,Z2825⟩,⟨Z3875,(R Z7734 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5245,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),Z5730,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6843 u28 28) u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4586,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1365 u28 28),(R Z5374 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),(R (R Z6126 u24 24) u88 88),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z335 7),(R Z5063 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1701 65),(R (R Z5511 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R (R (R Z6494 u24 24) u28 28) u88 88),Z2579,Z2579⟩,⟨Z3710,(R Z7467 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z705,(R Z5170 u84 84),Z705,Z705⟩,⟨Z1927,Z5625,Z1927,Z1927⟩,⟨(R u57 Z2936 57),(R (R Z6757 u68 68) u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3943,(R Z7767 u28 28),Z3943,Z3943⟩⟩,⟨⟨Z961,Z5270,Z961,Z961⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6901 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4762 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5402 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2404,(R Z6212 u75 75),Z2404,Z2404⟩,⟨Z3489,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5086 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1755,(R (R Z5531 u29 29) u93 93),Z1755,Z1755⟩,⟨(R Z2637 u52 52),(R Z6551 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,(R (R (R Z7578 u24 24) u28 28) u88 88),Z3775,Z3775⟩⟩,⟨⟨Z777,(R Z5200 u90 90),Z777,Z777⟩,⟨(R Z1971 u118 118),Z5661,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z6787 u68 68) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4026⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5305,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z2164 108),Z5837,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3232 u64 64),(R Z6940 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4375 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4816 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1586,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1586,Z1586⟩,⟨(R u107 Z2446 107),(R (R (R Z6306 u24 24) u80 80) u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3534,(R (R Z7254 u28 28) u75 75),Z3534,Z3534⟩⟩,⟨⟨Z514,(R (R (R Z5108 u29 29) u84 84) u93 93),Z514,Z514⟩,⟨(R u107 Z1805 107),(R (R Z5559 u29 29) u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6664,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3833,(R Z7649 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5224 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z5696,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6815 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4162 u84 84)⟩,⟨⟨Z1129,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5958 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3303 126),(R (R (R Z7042 u24 24) u75 75) u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5974 u68 68),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3318,Z7063,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1600 u93 93),Z5437,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2469,(R Z6340 u80 80),Z2469,Z2469⟩,⟨Z3570,(R Z7267 u75 75),Z3570,Z3570⟩⟩,⟨⟨Z547,(R (R (R Z5114 u29 29) u84 84) u93 93),Z547,Z547⟩,⟨Z1825,(R (R Z5565 u29 29) u93 93),Z1825,Z1825⟩,⟨Z2738,(R Z6718 u68 68),Z2738,Z2738⟩,⟨Z3858,(R (R (R Z7691 u24 24) u28 28) u88 88),Z3858,Z3858⟩⟩,⟨⟨Z873,(R (R Z5230 u29 29) u93 93),Z873,Z873⟩,⟨(R u71 Z2019 71),Z5707,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R (R (R Z6830 u24 24) u68 68) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1296,(R Z5358 u90 90),Z1296,Z1296⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,⟨Z3373,(R (R Z7107 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),Z4883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),Z5487,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,(R (R (R Z7437 u24 24) u80 80) u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u78 Z685 78),(R Z5142 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1895,Z5596,Z1895,Z1895⟩,⟨(R Z2850 u56 56),(R Z6741 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3880,(R Z7743 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z922,(R Z5254 u117 117),Z922,Z922⟩,⟨(R u120 Z2070 120),Z5737,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6856 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1385,(R Z5381 u90 90),Z1385,Z1385⟩,⟨(R u126 Z2380 126),Z6168,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z7138,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z364 71),(R Z5071 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1720,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1720,Z1720⟩,⟨(R Z2586 u52 52),(R (R Z6508 u24 24) u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3735,(R (R Z7513 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5179 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1945,(R Z5634 u117 117),Z1945,Z1945⟩,⟨(R u57 Z2942 57),(R Z6766 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3990⟩,⟨⟨Z969,Z5285,Z969,Z969⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5775 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),(R Z6916 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z160,Z4778,Z160,Z160⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2431,Z6244,Z2431,Z2431⟩,⟨Z3505,(R (R (R Z7216 u24 24) u75 75) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z456,(R Z5091 u84 84),Z456,Z456⟩,⟨Z1760,(R (R Z5537 u29 29) u93 93),Z1760,Z1760⟩,⟨(R u116 Z2647 116),Z6592,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z811,(R Z5207 u90 90),Z811,Z811⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6794 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5313 u29 29) u90 90) u93 93),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2187,(R Z5848 u117 117),Z2187,Z2187⟩,⟨Z3257,(R (R (R Z6982 u24 24) u28 28) u88 88),Z3257,Z3257⟩,(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z5340 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2284 108),(R (R (R Z5988 u24 24) u68 68) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3323,(R Z7075 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z293 78),Z4832,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1604,Z5454,Z1604,Z1604⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6362 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3613,(R Z7284 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5119 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1845,(R (R Z5570 u29 29) u93 93),Z1845,Z1845⟩,⟨Z2745,(R Z6723 u68 68),Z2745,Z2745⟩,⟨Z3862,(R (R Z7705 u24 24) u88 88),Z3862,Z3862⟩⟩,⟨⟨Z882,Z5235,Z882,Z882⟩,⟨Z2024,Z5712,Z2024,Z2024⟩,⟨(R u57 Z3033 57),(R (R (R Z6834 u24 24) u68 68) u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4540 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5365 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨Z3384,(R (R Z7120 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),Z4903,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1675 1),Z5494,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R (R Z6452 u24 24) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R (R Z7446 u28 28) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u78 Z696 78),(R Z5149 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1919,Z5606,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z6747 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3885,(R Z7751 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z930,Z5260,Z930,Z930⟩,⟨(R u120 Z2076 120),(R Z5748 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6863 u68 68),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4694 u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1391 u75 75),(R (R Z5393 u90 90) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2388 126),(R Z6184 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7153,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5075 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,(R (R Z5522 u29 29) u93 93),Z1729,Z1729⟩,⟨(R Z2611 u118 118),(R (R Z6516 u24 24) u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3756,(R (R Z7517 u24 24) u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z723 7),(R Z5192 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6778 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3998⟩,⟨⟨Z1023,Z5292,Z1023,Z1023⟩,⟨Z2141,(R Z5785 u117 117),Z2141,Z2141⟩,⟨(R u126 Z3203 126),Z6925,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4330⟩⟩,⟨⟨⟨Z164,(R Z4793 u90 90),Z164,Z164⟩,⟨Z1553,(R (R Z5419 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2437,Z6260,Z2437,Z2437⟩,⟨Z3515,(R (R (R Z7241 u24 24) u75 75) u88 88),Z3515,Z3515⟩⟩,⟨⟨Z464,(R Z5096 u84 84),Z464,Z464⟩,⟨Z1764,(R (R Z5543 u29 29) u93 93),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6611,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6806 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨Z1110,(R Z5320 u90 90),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5859 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3261,(R Z6996 u28 28),Z3261,Z3261⟩,(R (R Z4394 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1177 u88 88),(R Z5345 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2297,(R Z6000 u68 68),Z2297,Z2297⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z309 7),Z4849,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),Z6380,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5125 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5576 u29 29) u93 93),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u62 Z2789 62),(R Z6730 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3868,(R (R Z7711 u24 24) u88 88),Z3868,Z3868⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2048,Z5725,Z2048,Z2048⟩,⟨(R u121 Z3055 121),(R (R Z6840 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1361,(R (R Z5369 u90 90) u117 117),Z1361,Z1361⟩,⟨Z2348,Z6114,Z2348,Z2348⟩,⟨Z3390,(R (R Z7127 u24 24) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z331 71),(R Z5060 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1695 65),Z5508,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩,⟨Z3703,(R Z7461 u80 80),Z3703,Z3703⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5155 u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1923 u117 117),(R Z5613 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R (R (R Z6753 u24 24) u68 68) u75 75) u88 88),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3915,(R Z7758 u28 28),Z3915,Z3915⟩⟩,⟨⟨Z943,Z5266,Z943,Z943⟩,⟨(R u57 Z2093 57),Z5763,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6875 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4752 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1427,(R Z5398 u90 90),Z1427,Z1427⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6200 u75 75),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3471,(R Z7181 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5080 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1744,(R (R Z5527 u29 29) u93 93),Z1744,Z1744⟩,⟨Z2633,(R (R Z6532 u24 24) u88 88),Z2633,Z2633⟩,⟨Z3760,(R Z7526 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R Z5196 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1961,Z5652,Z1961,Z1961⟩,⟨(R u121 Z2950 121),(R (R Z6784 u68 68) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4018⟩,⟨⟨Z1050,(R Z5299 u117 117),Z1050,Z1050⟩,⟨(R Z2160 u44 44),Z5830,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6931,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1578,(R (R Z5424 u29 29) u93 93),Z1578,Z1578⟩,⟨Z2441,(R Z6294 u80 80),Z2441,Z2441⟩,⟨Z3524,(R (R Z7249 u28 28) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1788,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6636,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3823,Z7624,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),Z5221,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6811 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z5326 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5954 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3294 126),Z7022,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1245 57),(R Z5352 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2318,(R Z6008 u68 68),Z2318,Z2318⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),Z4860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5469 u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2504 u80 80),Z6416,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3647,(R Z7415 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u78 Z632 78),(R Z5136 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1885,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1885,Z1885⟩,⟨Z2836,(R (R (R Z6737 u24 24) u68 68) u88 88),Z2836,Z2836⟩,⟨Z3876,(R Z7736 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R Z915 u90 90),Z5246,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 Z2059 120),Z5731,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4624,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R Z5375 u90 90),Z1368,Z1368⟩,⟨(R u62 Z2360 62),(R (R Z6128 u24 24) u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z336 7),(R Z5065 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1704 65),(R (R Z5513 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u52 52),(R (R (R Z6496 u24 24) u28 28) u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3712,(R Z7471 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R Z5172 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1933,Z5630,Z1933,Z1933⟩,⟨(R u57 Z2938 57),(R (R Z6758 u68 68) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3947,Z7798,Z3947,Z3947⟩⟩,⟨⟨(R Z964 u84 84),Z5271,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),(R Z6904 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z155,(R Z4766 u84 84),Z155,Z155⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5406 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2415,(R Z6216 u75 75),Z2415,Z2415⟩,⟨Z3498,(R (R Z7195 u75 75) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5087 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,(R (R Z5532 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u116 Z2642 116),(R Z6552 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3776,(R (R Z7580 u24 24) u88 88),Z3776,Z3776⟩⟩,⟨⟨(R Z779 u14 14),(R Z5201 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1974 u118 118),Z5662,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2954 121),(R (R Z6788 u68 68) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4030⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5306,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z2166 108),(R Z5839 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3233 u64 64),(R (R Z6948 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4379 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4818 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1588,(R (R Z5429 u29 29) u93 93),Z1588,Z1588⟩,⟨Z2451,(R (R (R Z6308 u24 24) u80 80) u88 88),Z2451,Z2451⟩,⟨Z3563,(R (R Z7256 u28 28) u75 75),Z3563,Z3563⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1814,(R (R Z5560 u29 29) u93 93),Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6672,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3835,(R Z7651 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5225 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z5700,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6818 u24 24) u68 68) u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5959 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7043 u28 28) u75 75),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27256 ok27256)
