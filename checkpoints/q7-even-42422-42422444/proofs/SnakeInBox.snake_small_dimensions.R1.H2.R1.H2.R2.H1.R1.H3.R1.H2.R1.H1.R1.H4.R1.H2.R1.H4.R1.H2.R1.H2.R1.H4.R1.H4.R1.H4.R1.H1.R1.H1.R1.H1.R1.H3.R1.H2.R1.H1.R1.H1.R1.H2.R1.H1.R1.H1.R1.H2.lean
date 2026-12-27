import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s19768 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 963870381587218484) (lf 286725) (lf 286725)) (node (lf 100617327796375) (lf 134701986218032) (lf 100617327796375) (lf 100617327796375)) (lf 1603338648727339076) (lf 1026906483658555416)) (node (node (lf 112711552835717) (lf 105559156588602) (lf 112711552835717) (lf 112711552835717)) (node (lf 11953940565911115702276) (lf 5534689831825006821388) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16175186096) (lf 1080989262411497496)) (node (node (lf 85772310036618) (lf 1080990361923141722) (lf 85772310036618) (lf 85772310036618)) (node (lf 1062970472097415308) (lf 972878684917268506) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3252619) (lf 1116978477548650524)) (node (node (lf 100066766635142) (lf 1130514567211335702) (lf 100066766635142) (lf 100066766635142)) (node (lf 53332287348761) (lf 1071975470918910040) (lf 53332287348761) (lf 53332287348761)) (lf 3359067) (lf 14227816532))) (node (node (node (lf 1597603) (lf 136347495383092) (lf 1597603) (lf 1597603)) (node (lf 4228341787) (lf 138003608961118) (lf 4228341787) (lf 4228341787)) (lf 131407143526567) (lf 94561490010136)) (node (node (lf 10134659219) (lf 136347495645242) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 101164465651724) (lf 1630279) (lf 1630279)) (lf 2023603) (lf 774704901304713244)) (node (node (lf 990878240020267148) (lf 1103478674856214536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107619411) (lf 828759099465662500) (lf 6107619411) (lf 6107619411)) (lf 3227925) (lf 12214255668)) (node (node (lf 24741897609229) (lf 1130514567479771162) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 130849266532432) (lf 52232909840411) (lf 52232909840411)) (lf 3457383) (lf 16643981402))) (node (node (node (lf 10000375941) (lf 1035944469373550644) (lf 10000375941) (lf 10000375941)) (node (lf 4228341815) (lf 1130534361642156102) (lf 4228341815) (lf 4228341815)) (lf 61030076604459) (lf 116553870163992)) (node (node (lf 117108525670547) (lf 8855392024062220468288) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564237449) (lf 972878684514615316) (lf 14564237449) (lf 14564237449)) (lf 974903) (lf 1026906483658752028)) (node (node (lf 2617548835) (lf 1103478675124649996) (lf 2617548835) (lf 2617548835)) (node (lf 117112149942421) (lf 909818391173873702) (lf 117112149942421) (lf 117112149942421)) (lf 3391797) (lf 116560447045686)) (node (node (lf 1450033) (lf 138004682096672) (lf 1450033) (lf 1450033)) (lf 123710025162959) (lf 3473785) (lf 819749693805723692))) (node (node (node (lf 9731907717) (lf 1080990361923141684) (lf 9731907717) (lf 9731907717)) (node (lf 4765294659) (lf 7969660047360073564168) (lf 4765294659) (lf 4765294659)) (lf 16108085478) (lf 1035944469373550616)) (node (node (lf 117659959222406) (lf 9150593983432754987092) (lf 117659959222406) (lf 117659959222406)) (node (lf 113263322349706) (lf 999900282413105174) (lf 113263322349706) (lf 113263322349706)) (lf 136905708437720) (lf 8855301932278463594524)) (node (node (lf 55528894341157) (lf 1130507970007253012) (lf 55528894341157) (lf 55528894341157)) (node (lf 122609976631447) (lf 1071953475720249392) (lf 122609976631447) (lf 122609976631447)) (lf 3195211) (lf 16107044922)) (node (node (lf 12282388643) (lf 137999850012710) (lf 12282388643) (lf 12282388643)) (lf 15101313244) (lf 954848892238331932) (lf 1035922479140782124)))) (node (node (node (node (lf 1161964990027153412) (lf 100062672109620) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 9076653869361651925142) (lf 134701986414640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1099008066820260036) (lf 1116978477548142616)) (node (node (lf 7527046280383705464964) (lf 954875276826345530) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 117111747289283) (lf 7969669056758351577100) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 100066027552796)) (node (node (lf 1286173) (lf 1117019159479009382) (lf 1286173) (lf 1286173)) (node (lf 14966972615) (lf 118759604551712) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 1080949679992946716)) (node (node (lf 1400875) (lf 134700241584150) (lf 1400875) (lf 1400875)) (node (lf 66526426865689) (lf 1071964470836527172) (lf 66526426865689) (lf 66526426865689)) (lf 3490139) (lf 14227947604))) (node (node (node (lf 1409359877) (lf 105559156588596) (lf 1409359877) (lf 1409359877)) (node (lf 483381) (lf 1130514569895690302) (lf 483381) (lf 483381)) (lf 131407143297191) (lf 1116987273641295896)) (node (node (lf 10403111059) (lf 1080987063388209210) (lf 10403111059) (lf 10403111059)) (node (lf 1468229559387742274) (lf 675621310113693716) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1859795) (lf 7895981168451274506268)) (node (node (lf 516129) (lf 1130507969201946632) (lf 516129) (lf 516129)) (node (lf 14430134467) (lf 90166933454884) (lf 14430134467) (lf 14430134467)) (lf 3227941) (lf 14227767348)) (node (node (lf 130304007577771) (lf 134701180551200) (lf 130304007577771) (lf 130304007577771)) (lf 15101305045) (lf 3457387) (lf 131956428636256))) (node (node (node (lf 13221666949) (lf 117653784674356) (lf 13221666949) (lf 13221666949)) (node (lf 1573055) (lf 134705073340496) (lf 1573055) (lf 1573055)) (lf 16175177957) (lf 131948912001048)) (node (node (lf 116558702747794) (lf 1008911876761583680) (lf 116558702747794) (lf 116558702747794)) (node (lf 14497136776) (lf 999880488116797460) (lf 14497136776) (lf 14497136776)) (lf 16712130791) (lf 1116978477548339228)) (node (node (lf 11208532131) (lf 1103492968776024076) (lf 11208532131) (lf 11208532131)) (node (lf 9002984002601856041108) (lf 828759099868315690) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3350935) (lf 126456051843126)) (node (node (lf 167133284139057) (lf 134701180911652) (lf 167133284139057) (lf 167133284139057)) (lf 123160269340878) (lf 3219847) (lf 954857684640104492))) (node (node (node (lf 1400971) (lf 864791188308705334) (lf 1400971) (lf 1400971)) (node (lf 13624713411) (lf 7969669054559328321544) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 1008923970718318616)) (node (node (lf 18143619768329) (lf 1080980466318524500) (lf 18143619768329) (lf 18143619768329)) (node (lf 42336231399437) (lf 7969885235038023893014) (lf 42336231399437) (lf 42336231399437)) (lf 2056429) (lf 918820093004709916)) (node (node (lf 125905692565637) (lf 1103503964429336596) (lf 125905692565637) (lf 125905692565637)) (node (lf 135804653068439) (lf 909834889216999492) (lf 135804653068439) (lf 135804653068439)) (lf 3211601) (lf 123158187999296)) (node (node (lf 1499191) (lf 1130500274902138922) (lf 1499191) (lf 1499191)) (lf 6913040483) (lf 1138746) (lf 8855355984270085161004)))) (node (node (node (node (lf 1597573) (lf 116553870164020) (lf 1597573) (lf 1597573)) (node (lf 136902151184567) (lf 134703329247300) (lf 136902151184567) (lf 136902151184567)) (lf 1099008066820014244) (lf 14227767320)) (node (node (lf 1695883) (lf 1080976068271767610) (lf 1695883) (lf 1695883)) (node (lf 15369609413) (lf 738667311682322444) (lf 15369609413) (lf 15369609413)) (lf 2023669) (lf 117658213859356)) (node (node (lf 1946378253) (lf 1130484879457419272) (lf 1946378253) (lf 1946378253)) (node (lf 184724396580940) (lf 1071964470836232224) (lf 184724396580940) (lf 184724396580940)) (lf 3211529) (lf 112161729380396)) (node (node (lf 11544125578) (lf 1130494776270176282) (lf 11544125578) (lf 11544125578)) (node (lf 136903762043093) (lf 1071965570347958342) (lf 136903762043093) (lf 136903762043093)) (lf 3440993) (lf 123159664394326))) (node (node (node (lf 2483134469) (lf 963882476215304244) (lf 2483134469) (lf 2483134469)) (node (lf 532525) (lf 138001460822078) (lf 532525) (lf 532525)) (lf 1108012517094375590) (lf 117653515960344)) (node (node (lf 7748434236364146507923) (lf 126450951569466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14430101703) (lf 828747003763834900) (lf 14430101703) (lf 14430101703)) (lf 2040053) (lf 8855211860285916020764)) (node (node (lf 778267) (lf 1130522262853320712) (lf 778267) (lf 778267)) (node (lf 48933972369429) (lf 891813892429758502) (lf 48933972369429) (lf 48933972369429)) (lf 3309863) (lf 15301640244)) (node (node (lf 130304007577765) (lf 138001460477984) (lf 130304007577765) (lf 130304007577765)) (lf 14832803997) (lf 3359091) (lf 131956697071716))) (node (node (node (lf 1237127) (lf 123151745499188) (lf 1237127) (lf 1237127)) (node (lf 4362477601) (lf 1103503968992739416) (lf 4362477601) (lf 4362477601)) (lf 15906676909) (lf 1008918473160097816)) (node (node (lf 1237015) (lf 1117004865827717196) (lf 1237015) (lf 1237015)) (node (lf 58829979607107) (lf 7969732112650693017622) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943) (lf 864776894657544220)) (node (node (lf 11476983971) (lf 1103464382010146836) (lf 11476983971) (lf 11476983971)) (node (lf 48934106488855) (lf 999892582744703018) (lf 48934106488855) (lf 48934106488855)) (lf 3195205) (lf 13690830906)) (node (node (lf 132504104607889) (lf 1130496976098770982) (lf 132504104607889) (lf 132504104607889)) (lf 53332690018337) (lf 3408255) (lf 1026915279751774252))) (node (node (node (lf 1206988891270258692) (lf 1008906378532044854) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15235342531) (lf 74773770272776) (lf 15235342531) (lf 15235342531)) (lf 62129454063665) (lf 123151745499160)) (node (node (lf 48930482233365) (lf 8855446079352376918102) (lf 48930482233365) (lf 48930482233365)) (node (lf 112713566560397) (lf 82470352060438) (lf 112713566560397) (lf 112713566560397)) (lf 1941725) (lf 8855392004271011168284)) (node (node (lf 125355399856260) (lf 1130488178931875862) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076770979996205891734) (lf 1071965575314260038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391829) (lf 136352327729216)) (node (node (lf 101717107957927) (lf 1130514568553513002) (lf 101717107957927) (lf 101717107957927)) (lf 15369789635) (lf 94567328596012) (lf 9150548925446248644652)))) (node (node (node (node (lf 1335435) (lf 125351036928052) (lf 1335435) (lf 1335435)) (node (lf 16644513974) (lf 16845832272) (lf 16644513974) (lf 16644513974)) (lf 57731273252903) (lf 15301640216)) (node (node (lf 11879456905) (lf 1080980466318344250) (lf 11879456905) (lf 11879456905)) (node (lf 125908377247941) (lf 792710507210866700) (lf 125908377247941) (lf 125908377247941)) (lf 2007219) (lf 126454307012636)) (node (node (lf 121506572181645) (lf 134699301470216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1513271053890756684) (lf 122052770775072) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3178765) (lf 126455380754476)) (node (node (lf 26941055131685) (lf 138001058578458) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272277) (lf 1071967769371410506) (lf 15101272277) (lf 15101272277)) (lf 3391845) (lf 15301640282))) (node (node (node (lf 9463472261) (lf 1117004865827602484) (lf 9463472261) (lf 9463472261)) (node (lf 368669) (lf 134703462613062) (lf 368669) (lf 368669)) (lf 66527500755045) (lf 126450682724376)) (node (node (lf 46732801155093) (lf 136347495776314) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486466157489704943750) (lf 828753600833699860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147495) (lf 954848888547082268)) (node (node (lf 6509830169) (lf 1130488178260787212) (lf 6509830169) (lf 6509830169)) (node (lf 1531272257522515988) (lf 999900283486847014) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178801) (lf 16643981364)) (node (node (lf 1062946280693907620) (lf 134704670638112) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510338139) (lf 3375481) (lf 136354877866086))) (node (node (node (lf 145137145552900) (lf 1026943867054456884) (lf 145137145552900) (lf 145137145552900)) (node (lf 12953567416) (lf 134706147213416) (lf 12953567416) (lf 12953567416)) (lf 7584211051) (lf 963886874261880856)) (node (node (lf 118209782145171) (lf 9150548947436481200212) (lf 118209782145171) (lf 118209782145171)) (node (lf 927853687049044106) (lf 7969741119849947774998) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161192) (lf 1008892084880883740)) (node (node (lf 15235113123) (lf 1103472078591655956) (lf 15235113123) (lf 15235113123)) (node (lf 122610110881991) (lf 972874282441506864) (lf 122610110881991) (lf 122610110881991)) (lf 3211591) (lf 15033172026)) (node (node (lf 3691421747) (lf 138001058676774) (lf 3691421747) (lf 3691421747)) (lf 1585320401457315872) (lf 9328558104) (lf 918828887084318764))) (node (node (node (lf 95118293082253) (lf 8855401025763917086774) (lf 95118293082253) (lf 95118293082253)) (node (lf 1613893) (lf 855785093397463048) (lf 1613893) (lf 1613893)) (lf 132507192107185) (lf 1035951066443415576)) (node (node (lf 10330573015638421438472) (lf 1080987063388209242) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 990904631520952460) (lf 999881587628425238) (lf 990904631520952460) (lf 990904631520952460)) (lf 210014640652350) (lf 9150548916650155622428)) (node (node (lf 161631833481250) (lf 1130496975025029142) (lf 161631833481250) (lf 161631833481250)) (node (lf 53332287348821) (lf 118759604551760) (lf 53332287348821) (lf 53332287348821)) (lf 3539285) (lf 13691076684)) (node (node (lf 135802505339063) (lf 134702523875376) (lf 135802505339063) (lf 135802505339063)) (lf 1035953273856082082) (lf 774704900767711256) (lf 100059450884148))))) (node (node (node (node (node (lf 548869) (lf 100061598367796) (lf 548869) (lf 548869)) (node (lf 105015642742935) (lf 138000521101360) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339044) (lf 1035913683047514136)) (node (node (lf 112711552966797) (lf 105560230330426) (lf 112711552966797) (lf 112711552966797)) (node (lf 13758931139) (lf 5682263784414951669772) (lf 13758931139) (lf 13758931139)) (lf 16175169712) (lf 1117024657037197336)) (node (node (lf 10470252682) (lf 131948912394330) (lf 10470252682) (lf 10470252682)) (node (lf 13893198023) (lf 999889283538255904) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 8412724189696705167388)) (node (node (lf 126455045701766) (lf 137998776270870) (lf 126455045701766) (lf 126455045701766)) (node (lf 66526426882073) (lf 122058139566174) (lf 66526426882073) (lf 66526426882073)) (lf 3391835) (lf 123159530176596))) (node (node (node (lf 7158066364012550996100) (lf 918839882200645684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775259) (lf 16443179112) (lf 3959775259) (lf 3959775259)) (lf 127008828350631) (lf 94561892663320)) (node (node (lf 10403094675) (lf 1026943867054456890) (lf 10403094675) (lf 10403094675)) (node (lf 179226167271490) (lf 999900281742016524) (lf 179226167271490) (lf 179226167271490)) (lf 2056419) (lf 774704901707366428)) (node (node (lf 120956816359564) (lf 1130500272620437512) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430150867) (lf 792723701350400036) (lf 14430150867) (lf 14430150867)) (lf 3490073) (lf 475188)) (node (node (lf 26941055082509) (lf 137999044706330) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558297154224275530) (lf 999917871512141912) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309929) (lf 125359358771296))) (node (node (node (lf 11074117765) (lf 116555346772020) (lf 11074117765) (lf 11074117765)) (node (lf 516155) (lf 134703731048522) (lf 516155) (lf 516155)) (lf 1630363545429098570) (lf 123151745237016)) (node (node (lf 117108525670533) (lf 963875879414054976) (lf 117108525670533) (lf 117108525670533)) (node (lf 14497136836) (lf 101165002719252) (lf 14497136836) (lf 14497136836)) (lf 7986798679) (lf 1035913683047710748)) (node (node (lf 2885984291) (lf 134702523580428) (lf 2885984291) (lf 2885984291)) (node (lf 119311307415701) (lf 8781559997477323096102) (lf 119311307415701) (lf 119311307415701)) (lf 3522869) (lf 117659958689846)) (node (node (lf 62126769446957) (lf 1103478676735262756) (lf 62126769446957) (lf 62126769446957)) (lf 123160269340878) (lf 3506553) (lf 94561892728876))) (node (node (node (lf 79174032212100) (lf 1117019159478976564) (lf 79174032212100) (lf 79174032212100)) (node (lf 5033730115) (lf 666607518621007880) (lf 5033730115) (lf 5033730115)) (lf 131957436235982) (lf 1080980466318344216)) (node (node (lf 18143619768341) (lf 8855464092651374805076) (lf 18143619768341) (lf 18143619768341)) (node (lf 1679437) (lf 101165136936982) (lf 1679437) (lf 1679437)) (lf 136905708437688) (lf 8265060165114212745244)) (node (node (lf 10773132750418740527108) (lf 1103489670777962516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211661586583) (lf 909831590682116158) (lf 118211661586583) (lf 118211661586583)) (lf 3244363) (lf 16643981370)) (node (node (lf 12282388627) (lf 1130525563401519142) (lf 12282388627) (lf 12282388627)) (lf 15101313240) (lf 1105972) (lf 94565114003500)))) (node (node (node (node (lf 1138821) (lf 1080963973643681844) (lf 1138821) (lf 1138821)) (node (lf 9076626847213796245654) (lf 1130534360165761072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1099008066820260004) (lf 11543085080)) (node (node (lf 7527046286980976582794) (lf 1026932871938015290) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 125907840311491) (lf 828747003226963980) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 10469457948)) (node (node (lf 18143888236565) (lf 9150666050922397696102) (lf 18143888236565) (lf 18143888236565)) (node (lf 16040714439) (lf 122058139484192) (lf 16040714439) (lf 16040714439)) (lf 3547567) (lf 11543150636)) (node (node (lf 58827831877675) (lf 1130534358420930582) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769369) (lf 909835983359918150) (lf 66526963769369) (lf 66526963769369)) (lf 3318163) (lf 131955623329876))) (node (node (node (lf 2483101701) (lf 1080969471201902644) (lf 2483101701) (lf 2483101701)) (node (lf 483373) (lf 138001460625470) (lf 483373) (lf 483373)) (lf 1108016365720846534) (lf 3892740120)) (node (node (lf 12013723795) (lf 125351439925306) (lf 12013723795) (lf 12013723795)) (node (lf 13893165251) (lf 828744804740546580) (lf 13893165251) (lf 13893165251)) (lf 1859763) (lf 774704903854850076)) (node (node (lf 778273) (lf 1130514566271811592) (lf 778273) (lf 778273)) (node (lf 14430134419) (lf 828759099599880230) (lf 14430134419) (lf 14430134419)) (lf 3309861) (lf 14362001460)) (node (node (lf 95119232770189) (lf 138000118136864) (lf 95119232770189) (lf 95119232770189)) (lf 15101305037) (lf 3408241) (lf 136354475212896))) (node (node (node (lf 13221798021) (lf 1008923970718318644) (lf 13221798021) (lf 13221798021)) (node (lf 12886466742) (lf 138003608223824) (lf 12886466742) (lf 12886466742)) (lf 16175177933) (lf 136347495383064)) (node (node (lf 116558232961156) (lf 8855473088855513284672) (lf 116558232961156) (lf 116558232961156)) (node (lf 14497120392) (lf 101165136347158) (lf 14497120392) (lf 14497120392)) (lf 16712130775) (lf 7527091322972686172188)) (node (node (lf 11476967587) (lf 134699570298892) (lf 11476967587) (lf 11476967587)) (node (lf 9003002017000365523092) (lf 792726999885283370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506497) (lf 12214681654)) (node (node (lf 106114751766673) (lf 1103500666968145956) (lf 106114751766673) (lf 106114751766673)) (lf 14967029966) (lf 3416479) (lf 963864884029063212))) (node (node (node (lf 1663115) (lf 918834384642457654) (lf 1663115) (lf 1663115)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (lf 62129856913489) (lf 117654858416152)) (node (node (lf 48930482233367) (lf 9150666041026793046100) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535388872717) (lf 7969903249436533407766) (lf 44535388872717) (lf 44535388872717)) (lf 2056413) (lf 8412670146501176623132)) (node (node (lf 94569074278532) (lf 134700107366420) (lf 94569074278532) (lf 94569074278532)) (node (lf 9076798002144061571270) (lf 107764488208452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244369) (lf 125357211287616)) (node (node (lf 11437512784544503578646) (lf 138001058709546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7181475939) (lf 14228185172) (lf 9150503889449974857772)))) (node (node (node (node (lf 1204359) (lf 117653516009524) (lf 1204359) (lf 1204359)) (node (lf 12886417590) (lf 138001998348358) (lf 12886417590) (lf 12886417590)) (lf 1892455) (lf 14362001432)) (node (node (lf 113259362467974) (lf 116554273030202) (lf 113259362467974) (lf 113259362467974)) (node (lf 15369674949) (lf 828753600296828940) (lf 15369674949) (lf 15369674949)) (lf 2056437) (lf 10469720092)) (node (node (lf 18143888187405) (lf 1103464381204840456) (lf 18143888187405) (lf 18143888187405)) (node (lf 184725470322764) (lf 6979977248) (lf 184725470322764) (lf 184725470322764)) (lf 3227913) (lf 116559775957036)) (node (node (lf 94569476931722) (lf 1130496975293464602) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101272279) (lf 1071965570348154950) (lf 15101272279) (lf 15101272279)) (lf 3490145) (lf 125358687682646))) (node (node (node (lf 4630618117) (lf 1008918473160097844) (lf 4630618117) (lf 4630618117)) (node (lf 532509) (lf 134703328395332) (lf 532509) (lf 532509)) (lf 1108016365720617126) (lf 6040223768)) (node (node (lf 1220629) (lf 1080990361923141690) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 101165002129428) (lf 15503843527) (lf 15503843527)) (lf 2007269) (lf 85765799706652)) (node (node (lf 516119) (lf 1130525561388253192) (lf 516119) (lf 516119)) (node (lf 46734814781461) (lf 909828290939273254) (lf 46734814781461) (lf 46734814781461)) (lf 3326247) (lf 15435874356)) (node (node (lf 130304007577741) (lf 134703328296992) (lf 130304007577741) (lf 130304007577741)) (lf 14832738461) (lf 3424627) (lf 136354743648356))) (node (node (node (lf 1368199) (lf 125351037190196) (lf 1368199) (lf 1368199)) (node (lf 1441187619047604256) (lf 134704670769240) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15906480301) (lf 1026932871938015256)) (node (node (lf 3691192343) (lf 963886874530332756) (lf 3691192343) (lf 3691192343)) (node (lf 1486237360156401730) (lf 8191093041535610290198) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 16577650871) (lf 954848888547131420)) (node (node (lf 12013854883) (lf 1130488178797658132) (lf 12013854883) (lf 12013854883)) (node (lf 52232641372183) (lf 1071950177185366058) (lf 52232641372183) (lf 52232641372183)) (lf 3227973) (lf 14227767354)) (node (node (lf 105564995944592) (lf 1103478676869480486) (lf 105564995944592) (lf 105564995944592)) (lf 53332689952801) (lf 3441023) (lf 1035922479140732972))) (node (node (node (lf 1207006483456303108) (lf 100062672142390) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 14161633475) (lf 8191093033839028895752) (lf 14161633475) (lf 14161633475)) (lf 1657386792662138960) (lf 125351037190168)) (node (node (lf 48929945329673) (lf 9150593984532266614870) (lf 48929945329673) (lf 48929945329673)) (node (lf 121509793849485) (lf 8191327228716233981974) (lf 121509793849485) (lf 121509793849485)) (lf 137455329968348) (lf 9150539909450900865052)) (node (node (lf 1026915284114751620) (lf 134700240994326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9076798002144061472918) (lf 111063023091786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424597) (lf 117661435084876)) (node (node (lf 101717107957911) (lf 138000118448170) (lf 101717107957911) (lf 101717107957911)) (lf 15369789603) (lf 9328607284) (lf 1116987273641672748)))) (node (node (node (node (lf 1597579) (lf 126450682773556) (lf 1597579) (lf 1597579)) (node (lf 136352328261814) (lf 134704671424600) (lf 136352328261814) (lf 136352328261814)) (lf 61029808136231) (lf 15435874328)) (node (node (lf 96766755176584) (lf 123151745499194) (lf 96766755176584) (lf 96766755176584)) (node (lf 117111747289221) (lf 855785093665898508) (lf 117111747289221) (lf 117111747289221)) (lf 2056439) (lf 10469851164)) (node (node (lf 86321998758028) (lf 137997836353544) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728595) (lf 1071978764487606304) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 11543593004)) (node (node (lf 3288703019) (lf 1130507970409906202) (lf 3288703019) (lf 3288703019)) (node (lf 16711885013) (lf 118754235842640) (lf 16711885013) (lf 16711885013)) (lf 3424613) (lf 15435874394))) (node (node (node (lf 10000343173) (lf 963886874261880884) (lf 10000343173) (lf 10000343173)) (node (lf 1564735) (lf 138001997496390) (lf 1564735) (lf 1564735)) (lf 66528037642343) (lf 131948911951896)) (node (node (lf 46732801187861) (lf 918839884214009920) (lf 46732801187861) (lf 46732801187861)) (node (lf 14564253893) (lf 747678908983590932) (lf 14564253893) (lf 14564253893)) (lf 8121147479) (lf 963856087936040988)) (node (node (lf 53328528777241) (lf 137998104789004) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531270608053633044) (lf 101166210678822) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211569) (lf 12214288438)) (node (node (lf 1062946280693907596) (lf 134705073340448) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510338135) (lf 3408249) (lf 16107044970))) (node (node (node (lf 145137145552900) (lf 1080987063388209204) (lf 145137145552900) (lf 145137145552900)) (node (lf 12953567408) (lf 5534689829625983565832) (lf 12953567408) (lf 12953567408)) (lf 7584211047) (lf 116554273030168)) (node (node (lf 100065692762246) (lf 1008922871206723668) (lf 100065692762246) (lf 100065692762246)) (node (lf 927853687049044106) (lf 7969759134248457289750) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161176) (lf 85769020981276)) (node (node (lf 8338730055520019054755) (lf 1103478675661520916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122610110881943) (lf 972874283515314224) (lf 122610110881943) (lf 122610110881943)) (lf 3227975) (lf 15301640250)) (node (node (lf 3959857203) (lf 1130507971215212582) (lf 3959857203) (lf 3959857203)) (lf 1585320401054597152) (lf 116557561364504) (lf 963864884029112364))) (node (node (node (lf 112710479126669) (lf 8855446061760190873654) (lf 112710479126669) (lf 112710479126669)) (node (lf 55531042086981) (lf 972878683709308936) (lf 55531042086981) (lf 55531042086981)) (lf 16175186156) (lf 123152416636952)) (node (node (lf 1269787) (lf 1117015860944044122) (lf 1269787) (lf 1269787)) (node (lf 1062962225558880396) (lf 8781650060673777647638) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 210014640521278) (lf 1035913683048022044)) (node (node (lf 161635054706722) (lf 1130500273559961622) (lf 161635054706722) (lf 161635054706722)) (node (lf 66526426882133) (lf 12348883024) (lf 66526426882133) (lf 66526426882133)) (lf 3359063) (lf 131955086458956)) (node (node (lf 101717107859607) (lf 1130507971886301232) (lf 101717107859607) (lf 101717107859607)) (lf 1876069) (lf 85765396856856) (lf 864791188308672564))))) (node (node (node (node (node (lf 548883) (lf 1008906378532012084) (lf 548883) (lf 548883)) (node (lf 7010591510958326464662) (lf 1103500667773452336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603338648727093284) (lf 85769020735512)) (node (node (lf 6346382602072256233604) (lf 1080969471201902650) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 14295802051) (lf 666609712812425228) (lf 14295802051) (lf 14295802051)) (lf 974947) (lf 94568469331996)) (node (node (lf 85772310036618) (lf 1080987063388291168) (lf 85772310036618) (lf 85772310036618)) (node (lf 14966972619) (lf 90166933094432) (lf 14966972619) (lf 14966972619)) (lf 3449251) (lf 1008892085552283676)) (node (node (lf 1035927981061849222) (lf 1130522263792844822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769429) (lf 130854232637544) (lf 66526963769429) (lf 66526963769429)) (lf 3440987) (lf 125358553464916))) (node (node (node (lf 1089541) (lf 954868679756480564) (lf 1089541) (lf 1089541)) (node (lf 34638576050203) (lf 1130511271360757822) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941383) (lf 954857684640038936)) (node (node (lf 12013707411) (lf 1035951066443415610) (lf 12013707411) (lf 12013707411)) (node (lf 179227241013314) (lf 101164465848332) (lf 179227241013314) (lf 179227241013314)) (lf 2056403) (lf 7084324429206577840156)) (node (node (lf 270363) (lf 134702523547656) (lf 270363) (lf 270363)) (node (lf 14295916739) (lf 855785095276511268) (lf 14295916739) (lf 14295916739)) (lf 3522841) (lf 12885426228)) (node (node (lf 97318390292645) (lf 1130525562596212762) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224275482) (lf 1071975465952804952) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391851) (lf 126458870415456))) (node (node (node (lf 13221601413) (lf 1080980466318344244) (lf 13221601413) (lf 13221601413)) (node (lf 516151) (lf 134703731245130) (lf 516151) (lf 516151)) (lf 1630363545429098538) (lf 125351036928024)) (node (node (lf 85771907383428) (lf 8855401031261475225664) (lf 85771907383428) (lf 85771907383428)) (node (lf 118760544960648) (lf 891794097059708948) (lf 118760544960648) (lf 118760544960648)) (lf 7986798647) (lf 85769020932124)) (node (node (lf 6644080675) (lf 1130507969470382092) (lf 6644080675) (lf 6644080675)) (node (lf 9003002018649834406084) (lf 91266445082662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424567) (lf 123157516910646)) (node (node (lf 167130062790700) (lf 134702523777060) (lf 167130062790700) (lf 167130062790700)) (lf 15034212566) (lf 3539321) (lf 864785690750517292))) (node (node (node (lf 1155211) (lf 131948912394292) (lf 1155211) (lf 1155211)) (node (lf 5033746499) (lf 675614713043927048) (lf 5033746499) (lf 5033746499)) (lf 16108085454) (lf 1117009263874179096)) (node (node (lf 13745439023113) (lf 1035944469642133588) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388921925) (lf 7969876227838769135638) (lf 44535388921925) (lf 44535388921925)) (lf 1121531563521802424) (lf 8412634117704157593628)) (node (node (lf 10773348923200854310916) (lf 1103490770289606676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 135804653068487) (lf 104465953325118) (lf 135804653068487) (lf 135804653068487)) (lf 3457357) (lf 112163071557696)) (node (node (lf 3557072917) (lf 134701315325990) (lf 3557072917) (lf 3557072917)) (lf 15101296856) (lf 1138740) (lf 1080958476085575724)))) (node (node (node (node (lf 1204357) (lf 105557411708980) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 134702926594110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1099004218327990436) (lf 426008)) (node (node (lf 1187979) (lf 1035940071326974010) (lf 1187979) (lf 1187979)) (node (lf 125908377182403) (lf 101164465258508) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 112160655638556)) (node (node (lf 18143888236557) (lf 1117024657037197418) (lf 18143888236557) (lf 18143888236557)) (node (lf 16040845519) (lf 12348882976) (lf 16040845519) (lf 16040845519)) (lf 3383707) (lf 11543199788)) (node (node (lf 1342104577746755618) (lf 137999044313114) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 123709622509781) (lf 8781560015069509140550) (lf 123709622509781) (lf 123709622509781)) (lf 3375457) (lf 136353669906516))) (node (node (node (lf 4630585349) (lf 1116998268757737524) (lf 4630585349) (lf 4630585349)) (node (lf 483357) (lf 1130522266477199422) (lf 483357) (lf 483357)) (lf 1108016365720846502) (lf 105557411659800)) (node (node (lf 14161207443) (lf 1080989262411497530) (lf 14161207443) (lf 14161207443)) (node (lf 14430036163) (lf 7969669061156398088212) (lf 14430036163) (lf 14430036163)) (lf 1728691) (lf 8264916049926136627228)) (node (node (lf 221207) (lf 134699301863432) (lf 221207) (lf 221207)) (node (lf 963886882651390098) (lf 855785095410728998) (lf 963886882651390098) (lf 963886882651390098)) (lf 3162407) (lf 737332)) (node (node (lf 130303739125901) (lf 16443179040) (lf 130303739125901) (lf 130303739125901)) (lf 15101304989) (lf 3457393) (lf 126459138850916))) (node (node (node (lf 7231862348606289805445) (lf 1080981565829988404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564854) (lf 16442523728) (lf 1564854) (lf 1564854)) (lf 16175177901) (lf 105559156588568)) (node (node (lf 954848892909928580) (lf 1080969471202246720) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663051) (lf 972859988789952534) (lf 1663051) (lf 1663051)) (lf 16712130743) (lf 819740901202378780)) (node (node (lf 12013838499) (lf 1103503963892465676) (lf 12013838499) (lf 12013838499)) (node (lf 9003002018649834291348) (lf 972878685991010346) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3547567) (lf 131953610063926)) (node (node (lf 132504104607917) (lf 1103503965503078436) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3359103) (lf 94564040212524))) (node (node (node (lf 1155085) (lf 954863182198292534) (lf 1155085) (lf 1155085)) (node (lf 15235326147) (lf 101164196823048) (lf 15235326147) (lf 15235326147)) (lf 62129856913457) (lf 1080981565829988376)) (node (node (lf 48929945346057) (lf 1080981565830021206) (lf 48929945346057) (lf 48929945346057)) (node (lf 1495239061920104516) (lf 909809595080851478) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007277) (lf 8486457122796149047324)) (node (node (lf 125355869642914) (lf 137998642249748) (lf 125355869642914) (lf 125355869642914)) (node (lf 8191327264458147414166) (lf 107764488405060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342673) (lf 126456722931776)) (node (node (lf 11437512780695877238806) (lf 1130507971483648042) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181492323) (lf 14228217940) (lf 8265096202707324796972)))) (node (node (node (node (lf 1335431) (lf 6040272948) (lf 1335431) (lf 1335431)) (node (lf 136352328261814) (lf 138002266783818) (lf 136352328261814) (lf 136352328261814)) (lf 61029942616135) (lf 737304)) (node (node (lf 9731940489) (lf 1008922871206674490) (lf 9731940489) (lf 9731940489)) (node (lf 14295801989) (lf 765688909446594572) (lf 14295801989) (lf 14295801989)) (lf 2007267) (lf 123155772080156)) (node (node (lf 2214830093) (lf 1130485978969063432) (lf 2214830093) (lf 2214830093)) (node (lf 1513271053890756684) (lf 999917870841004064) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3293449) (lf 123156845821996)) (node (node (lf 11476942986) (lf 1130500273828397082) (lf 11476942986) (lf 11476942986)) (node (lf 136904298930391) (lf 972888577166475338) (lf 136904298930391) (lf 136904298930391)) (lf 3514795) (lf 131955757547606))) (node (node (node (lf 4630683653) (lf 1026932871938015284) (lf 4630683653) (lf 4630683653)) (node (lf 434221) (lf 134703328591940) (lf 434221) (lf 434221)) (lf 9076870067985174806694) (lf 123151745187864)) (node (node (lf 29139004497941) (lf 1117019159478976570) (lf 29139004497941) (lf 29139004497941)) (node (lf 15503909063) (lf 972858889278324756) (lf 15503909063) (lf 15503909063)) (lf 2007253) (lf 864776894657495068)) (node (node (lf 778263) (lf 134699302060040) (lf 778263) (lf 778263)) (node (lf 48933972254741) (lf 101166210482214) (lf 48933972254741) (lf 48933972254741)) (lf 3162411) (lf 868404)) (node (node (lf 130303739076749) (lf 138002265882656) (lf 130303739076749) (lf 130303739076749)) (lf 1826911) (lf 3506547) (lf 15435907174))) (node (node (node (lf 1630343) (lf 131948912263220) (lf 1630343) (lf 1630343)) (node (lf 106115691389105) (lf 1103512765085892696) (lf 106115691389105) (lf 106115691389105)) (lf 1957999) (lf 1035940071326973976)) (node (node (lf 5838675991) (lf 8265105231896812109908) (lf 5838675991) (lf 5838675991)) (node (lf 1486246156249423938) (lf 738672809240461334) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2039929) (lf 963856087936090140)) (node (node (lf 15235080355) (lf 134700106776596) (lf 15235080355) (lf 15235080355)) (node (lf 103367511432038939215151126) (lf 855785096081817648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342661) (lf 14362001466)) (node (node (lf 131953275011216) (lf 1130500274633703462) (lf 131953275011216) (lf 131953275011216)) (lf 53332287299617) (lf 3506559) (lf 1080958476085526572))) (node (node (node (lf 1207006484530044932) (lf 1080963973643714614) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 15235375299) (lf 738665112659066888) (lf 15235375299) (lf 15235375299)) (lf 1657386792662138928) (lf 7114276888)) (node (node (lf 48930482233353) (lf 8855464093750886432854) (lf 48930482233353) (lf 48930482233353)) (node (lf 130305886871693) (lf 972859989864153110) (lf 130305886871693) (lf 130305886871693)) (lf 7449862207) (lf 8265105201110486532124)) (node (node (lf 125355869642884) (lf 137998775877654) (lf 125355869642884) (lf 125355869642884)) (node (lf 9076798001593970114710) (lf 972888582535184458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473749) (lf 125358016593996)) (node (node (lf 105015777091751) (lf 1130525563669954602) (lf 105015777091751) (lf 105015777091751)) (lf 15504007363) (lf 116557561364532) (lf 9150593961442522431532)))) (node (node (node (node (lf 1335443) (lf 7114014772) (lf 1335443) (lf 1335443)) (node (lf 16644571321) (lf 138003206307928) (lf 16644571321) (lf 16644571321)) (lf 108203214782563847118798886) (lf 16107044888)) (node (node (lf 1543675923) (lf 7114276922) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182341) (lf 882806691430170636) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 131951865233436)) (node (node (lf 120956816408724) (lf 1103472077786349576) (lf 120956816408724) (lf 120956816408724)) (node (lf 5839167571) (lf 828753601907441700) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 131952938975276)) (node (node (lf 26941055131661) (lf 1130511268944838682) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950553) (lf 1071975465952673872) (lf 16711950553) (lf 16711950553)) (lf 3457381) (lf 868442))) (node (node (node (lf 11074084997) (lf 1008922871206674484) (lf 11074084997) (lf 11074084997)) (node (lf 4362592315) (lf 1130525565549002822) (lf 4362592315) (lf 4362592315)) (lf 66528037642341) (lf 136347495333912)) (node (node (lf 83417800140907063963435012) (lf 8855355995265201438784) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13356277897) (lf 909828289731313684) (lf 13356277897) (lf 13356277897)) (lf 8121147447) (lf 85767947190300)) (node (node (lf 53330676293657) (lf 1103472078054785036) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531272257522401300) (lf 1071957877524906022) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244337) (lf 105565330604086)) (node (node (lf 1062944631225090188) (lf 138003608223776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 794719) (lf 3424633) (lf 16643981418))) (node (node (node (lf 17716813828) (lf 1080989262411497524) (lf 17716813828) (lf 17716813828)) (node (lf 12953518256) (lf 666607513789169672) (lf 12953518256) (lf 12953518256)) (lf 7449960551) (lf 1008922871206674456)) (node (node (lf 117657878806662) (lf 8486511196778003169364) (lf 117657878806662) (lf 117657878806662)) (node (lf 113263389532298) (lf 7969786155846221561878) (lf 113263389532298) (lf 113263389532298)) (lf 206716307046488) (lf 1080949679992553500)) (node (node (lf 1351717) (lf 134702523645972) (lf 1351717) (lf 1351717)) (node (lf 119311441649815) (lf 8781623053369664536624) (lf 119311441649815) (lf 119311441649815)) (lf 3293511) (lf 15435874362)) (node (node (lf 3557187619) (lf 1130514568285077542) (lf 3557187619) (lf 3557187619)) (lf 123709958095064) (lf 85771235524636) (lf 94564040261676))) (node (node (node (lf 112711552868493) (lf 954868679756480570) (lf 112711552868493) (lf 112711552868493)) (node (lf 11953868503918561476612) (lf 101164197412872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132507124990128) (lf 1080987063388209176)) (node (node (lf 50031738724379) (lf 1080989262411497562) (lf 50031738724379) (lf 50031738724379)) (node (lf 1062970472097464460) (lf 101165404782618) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3162371) (lf 85769021243420)) (node (node (lf 1324114369164140578) (lf 134702523662358) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48934106603545) (lf 999917876880851032) (lf 48934106603545) (lf 48934106603545)) (lf 3424599) (lf 136353133035596)) (node (node (lf 135802102669463) (lf 1103489672657010736) (lf 135802102669463) (lf 135802102669463)) (lf 57731139264549) (lf 85765799510040) (lf 918834384642424884))))) (node (node (node (node (node (lf 548899) (lf 1035927976698888244) (lf 548899) (lf 548899)) (node (lf 9076653869361651925158) (lf 1130525564072607792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130307497435301) (lf 1080949679992307736)) (node (node (lf 7526974222789667537028) (lf 1116998268757737530) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15369543875) (lf 828743704692031500) (lf 15369543875) (lf 15369543875)) (lf 974931) (lf 10469408796)) (node (node (lf 10403070090) (lf 9150666047623862812768) (lf 10403070090) (lf 10403070090)) (node (lf 16040714443) (lf 101166210138144) (lf 16040714443) (lf 16040714443)) (lf 3482023) (lf 8855473069064303984668)) (node (node (lf 126456052375686) (lf 1130525562327777302) (lf 126456052375686) (lf 126456052375686)) (node (lf 53332287332377) (lf 107759119499332) (lf 53332287332377) (lf 53332287332377)) (lf 3473755) (lf 126458065109076))) (node (node (node (lf 872488965) (lf 963875879145439284) (lf 872488965) (lf 872488965)) (node (lf 532539) (lf 1130512370872401982) (lf 532539) (lf 532539)) (lf 135805726941351) (lf 1008900880973791256)) (node (node (lf 14161191059) (lf 123152416636986) (lf 14161191059) (lf 14161191059)) (node (lf 179227241136199) (lf 1071933684510949388) (lf 179227241136199) (lf 179227241136199)) (lf 2056371) (lf 7822194192156302082076)) (node (node (lf 270359) (lf 138001058430984) (lf 270359) (lf 270359)) (node (lf 14295916691) (lf 101166076461092) (lf 14295916691) (lf 14295916691)) (lf 3195173) (lf 13690830900)) (node (node (lf 97318390292621) (lf 1130534358689366042) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558295504352788506) (lf 1071978764487688286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3441003) (lf 15033253984))) (node (node (node (lf 11074183301) (lf 1117009263874179124) (lf 11074183301) (lf 11074183301)) (node (lf 12886466742) (lf 1130534361910591562) (lf 12886466742) (lf 12886466742)) (lf 1630361895557480490) (lf 7114014744)) (node (node (lf 954848892909928580) (lf 1008911876090445888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13289160840) (lf 81370840432660) (lf 13289160840) (lf 13289160840)) (lf 7986667575) (lf 1080949679992504348)) (node (node (lf 2886000675) (lf 1103489670241091596) (lf 2886000675) (lf 2886000675)) (node (lf 9003002018649834406036) (lf 1071947978161913894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522871) (lf 125356540198966)) (node (node (lf 167133284016172) (lf 1103489671851704356) (lf 167133284016172) (lf 167133284016172)) (lf 15034212558) (lf 3187075) (lf 918828887084269612))) (node (node (node (lf 1269899) (lf 1117024657037197364) (lf 1269899) (lf 1269899)) (node (lf 13356277955) (lf 828744803935240200) (lf 13356277955) (lf 13356277955)) (lf 16040902862) (lf 117653784674328)) (node (node (lf 48929945346069) (lf 8855473099850629562452) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535388921869) (lf 882787997316579350) (lf 44535388921869) (lf 44535388921869)) (lf 136905573990584) (lf 8486421093999130017820)) (node (node (lf 125905692565667) (lf 134700107169812) (lf 125905692565667) (lf 125905692565667)) (node (lf 122609976533143) (lf 972881985465417790) (lf 122609976533143) (lf 122609976533143)) (lf 3178833) (lf 117660629778496)) (node (node (lf 1387137825643986964) (lf 1103478677137915946) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1859683) (lf 1105978) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335429) (lf 112155286782004) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 138001461477438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074083391570215076) (lf 475160)) (node (node (lf 1695889) (lf 112157300195386) (lf 1695889) (lf 1695889)) (node (lf 14295867589) (lf 1071933684510359564) (lf 14295867589) (lf 14295867589)) (lf 1666396739890462770) (lf 116558702215196)) (node (node (lf 15944730714125) (lf 1103463281693196296) (lf 15944730714125) (lf 15944730714125)) (node (lf 62128917192781) (lf 107759119400992) (lf 62128917192781) (lf 62128917192781)) (lf 3178761) (lf 105564659515436)) (node (node (lf 94569476931722) (lf 1130493676758532122) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564384981) (lf 108858631127110) (lf 14564384981) (lf 14564384981)) (lf 3408225) (lf 14362034262))) (node (node (node (lf 1409392645) (lf 954875276826345524) (lf 1409392645) (lf 1409392645)) (node (lf 532533) (lf 1130525565012131902) (lf 532533) (lf 532533)) (lf 1071983720075411622) (lf 116553870114840)) (node (node (lf 14161240211) (lf 1117018059967332410) (lf 14161240211) (lf 14161240211)) (node (lf 15503777987) (lf 675621314945531924) (lf 15503777987) (lf 15503777987)) (lf 9224480056518695862450) (lf 774704904928591900)) (node (node (lf 516123) (lf 137997836746760) (lf 516123) (lf 516123)) (node (lf 1744981) (lf 882806693175001126) (lf 1744981) (lf 1744981)) (lf 3227943) (lf 15033172020)) (node (node (lf 97318390243469) (lf 16845832224) (lf 97318390243469) (lf 97318390243469)) (lf 14832804045) (lf 3482023) (lf 15301689444))) (node (node (node (lf 1122439) (lf 1117010363385823284) (lf 1122439) (lf 1122439)) (node (lf 1581121) (lf 134706147213392) (lf 1581121) (lf 1581121)) (lf 15906676941) (lf 1116998268757737496)) (node (node (lf 116558702747780) (lf 9150548943038434689100) (lf 116558702747780) (lf 116558702747780)) (node (lf 58829979623499) (lf 82470351667222) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975) (lf 8855256896282189807644)) (node (node (lf 15235063971) (lf 134699570495500) (lf 15235063971) (lf 15235063971)) (node (lf 1761367) (lf 972870984980430890) (lf 1761367) (lf 1761367)) (lf 3178821) (lf 12885426234)) (node (node (lf 132503030833297) (lf 134701181108260) (lf 132503030833297) (lf 132503030833297)) (lf 53332690018385) (lf 3383707) (lf 1008900880973856812))) (node (node (node (lf 42334217805837) (lf 100061598400566) (lf 42334217805837) (lf 42334217805837)) (node (lf 13624729795) (lf 972852292208558088) (lf 13624729795) (lf 13624729795)) (lf 62129856716849) (lf 1117010363385823256)) (node (node (lf 18143619751945) (lf 1117010363385856086) (lf 18143619751945) (lf 18143619751945)) (node (lf 1495237412451287052) (lf 972859988790345750) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007261) (lf 954848890023739420)) (node (node (lf 1026915284114751620) (lf 1103512760522489876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9076798002144061571222) (lf 108864000032838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375445) (lf 131954281152576)) (node (node (lf 105015777091763) (lf 1130512369530224682) (lf 105015777091763) (lf 105015777091763)) (lf 15504023779) (lf 94567328546860) (lf 963864884297777196)))) (node (node (node (node (lf 1204363) (lf 123151745237044) (lf 1204363) (lf 1204363)) (node (lf 136352328261814) (lf 16443179088) (lf 136352328261814) (lf 136352328261814)) (lf 61029942616103) (lf 15033171992)) (node (node (lf 11879456909) (lf 116555346772026) (lf 11879456909) (lf 11879456909)) (node (lf 15369543813) (lf 828759097855049740) (lf 15369543813) (lf 15369543813)) (lf 2007251) (lf 125354795368476)) (node (node (lf 86322065875085) (lf 1130488177992351752) (lf 86322065875085) (lf 86322065875085)) (node (lf 184725470445649) (lf 118754235842592) (lf 184725470445649) (lf 184725470445649)) (lf 3326217) (lf 125355869110316)) (node (node (lf 1417261) (lf 134702523695130) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 999910174930747466) (lf 16711885015) (lf 16711885015)) (lf 3375461) (lf 136353804124246))) (node (node (node (lf 4630814725) (lf 1080976068271767604) (lf 4630814725) (lf 4630814725)) (node (lf 434205) (lf 1130514570432561222) (lf 434205) (lf 434205)) (lf 62129454243941) (lf 125351036878872)) (node (node (lf 46731190542357) (lf 131948912394298) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023044291) (lf 81370840039444) (lf 127008023044291) (lf 127008023044291)) (lf 991351) (lf 918820090991247388)) (node (node (lf 778303) (lf 1130484879725854732) (lf 778303) (lf 778303)) (node (lf 1531272257522516036) (lf 972878685722574886) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195179) (lf 16107044916)) (node (node (lf 792728653582860428) (lf 16442327072) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332690034775) (lf 3252619) (lf 131956831289446))) (node (node (node (lf 1122313) (lf 136347495645236) (lf 1122313) (lf 1122313)) (node (lf 106115624272048) (lf 134705073422430) (lf 106115624272048) (lf 106115624272048)) (lf 62129856929895) (lf 1117004865827602456)) (node (node (lf 47832447000599) (lf 8855401042256591503444) (lf 47832447000599) (lf 47832447000599)) (node (lf 1486246157188948034) (lf 828753600967917590) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 1693419988264484952) (lf 85767947239452)) (node (node (lf 12013887651) (lf 137998641659924) (lf 12013887651) (lf 12013887651)) (node (lf 119311441748119) (lf 101166881570864) (lf 119311441748119) (lf 119311441748119)) (lf 3162439) (lf 737338)) (node (node (lf 131954281685136) (lf 134702523793446) (lf 131954281685136) (lf 131954281685136)) (lf 1585320401457315920) (lf 85771235328024) (lf 819749694074175532))) (node (node (node (lf 1207006484530167821) (lf 864791190053584950) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8338874188302428700867) (lf 828753600028393480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792259289136) (lf 1026943867054456856)) (node (node (lf 10330573011789929414664) (lf 9150666042126304673878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1062970472097464516) (lf 8781623039076013375510) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 210014640652382) (lf 963856089278496796)) (node (node (lf 1368103) (lf 1103472078725873686) (lf 1368103) (lf 1368103)) (node (lf 1777753) (lf 111063023288394) (lf 1777753) (lf 1777753)) (lf 3490133) (lf 126457528238156)) (node (node (lf 105015777091735) (lf 134701583761450) (lf 105015777091735) (lf 105015777091735)) (lf 15504007331) (lf 112159514902604) (lf 9150666019036560490540)))) (node (node (node (node (lf 1597587) (lf 131948912001076) (lf 1597587) (lf 1597587)) (node (lf 4228341803) (lf 134705074077790) (lf 4228341803) (lf 4228341803)) (lf 131407143526599) (lf 16643981336)) (node (node (lf 1812111379) (lf 131948912263226) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172895966150788) (lf 909828289194442764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023635) (lf 136349911810076)) (node (node (lf 120956816408716) (lf 1130493675550572552) (lf 120956816408716) (lf 120956816408716)) (node (lf 6107603027) (lf 765702103586127908) (lf 6107603027) (lf 6107603027)) (lf 3326221) (lf 136350985551916)) (node (node (lf 3020251173) (lf 1130512368456482842) (lf 3020251173) (lf 3020251173)) (node (lf 1117015867454570708) (lf 122052770775120) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3506533) (lf 16107044954))) (node (node (node (lf 13221568645) (lf 1026937269984591924) (lf 13221568645) (lf 13221568645)) (node (lf 4362592311) (lf 134703462809670) (lf 4362592311) (lf 4362592311)) (lf 1621361844068098150) (lf 105557411708952)) (node (node (lf 83418980732527781374738436) (lf 954868681233039424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14564253833) (lf 101165002522644) (lf 14564253833) (lf 14564253833)) (lf 974935) (lf 1008892084880834588)) (node (node (lf 1335331) (lf 1130496974353940492) (lf 1335331) (lf 1335331)) (node (lf 119311307530389) (lf 7453376409769309945894) (lf 119311307530389) (lf 119311307530389)) (lf 3309873) (lf 112162400469046)) (node (node (lf 1062946280693858444) (lf 16442523680) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376087639) (lf 3449251) (lf 136355548954736))) (node (node (node (lf 17716936713) (lf 1117018059967332404) (lf 17716936713) (lf 17716936713)) (node (lf 1597507) (lf 828743704423596040) (lf 1597507) (lf 1597507)) (lf 132507192058063) (lf 1026937269984591896)) (node (node (lf 963870385950048390) (lf 8855446078252865290324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112163810721930) (lf 972878684648833046) (lf 112163810721930) (lf 112163810721930)) (lf 136905775325369) (lf 1116978477548388380)) (node (node (lf 55528894275619) (lf 138001058529300) (lf 55528894275619) (lf 55528894275619)) (node (lf 122609976631495) (lf 999895881279586352) (lf 122609976631495) (lf 122609976631495)) (lf 3162443) (lf 868410)) (node (node (lf 3959873587) (lf 134701315129382) (lf 3959873587) (lf 3959873587)) (lf 123709958095064) (lf 85771235573788) (lf 1008900880973905964))) (node (node (node (lf 112710479093893) (lf 963875879145439290) (lf 112710479093893) (lf 112710479093893)) (node (lf 11953940561512599404548) (lf 882780300735184904) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132507124990128) (lf 1117015860944044056)) (node (node (lf 6107389979) (lf 126450951569498) (lf 6107389979) (lf 6107389979)) (node (lf 8707854107422429315212) (lf 828753601236353050) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3187075) (lf 1080949679992815644)) (node (node (lf 127005875298467) (lf 1130507970141470742) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526963769431) (lf 118759604682840) (lf 66526963769431) (lf 66526963769431)) (lf 3490135) (lf 117661971955796)) (node (node (lf 105015642841239) (lf 1130512369932877872) (lf 105015642841239) (lf 105015642841239)) (lf 57731139018789) (lf 1008892084880637976) (lf 954863182198259764))))))
set_option maxRecDepth 524288 in
private def p19768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d420d87b508b21eda49dc12f116e28ac1248255143122de0978a21061a05d418284e91276285423f89f1186628a44fd844108de088c45b49f194420c3427489f1142b04bc5108305186a32745148c2f1429327664e8a21061a05d449d830909d2110465088b108b611ec45b4ca18946126c2154c9d844624ea61ac12f144224ec18280ff186a28a41248255142930d6510830d09360c242518435025e05d422088b10836327249dc12f127630d46418c3313d930d6510830d09d224ec4f8c47f02ea0c24251849b086a03fc4f5841b194227524f5cc35116524ee097893b190627ac4f6493b825e28841868175060a0c2404884a3093610d407f89f1195224ec0d38c509277049449d4ca989d613a403682e705fa22324f8c9f113ba28a40c88c3504920734459488d911e11744464a3b861228ea653c0530125325e251849b192d172e184830d148116962d285cb0ba213da651c4eb06120f2c65183c698a713a46294ca587960f1c27584a30936119c2188ca386b20f92650c4e908de11fc22e88b69427289c1248255142532764ed8c9d0491327e13480970601327612a89d89937009c03a414f8392053c6084c9984ca0a92510c131025e28bc5108c36989f304429685030b8e104c29c846108d20722510cc4f1441325e2188466992b0bc416349eb985e27aa649cc5f177a269a16bc44105ad3246289856a991f00ac02e4c8d847a1cea02cc02b00b1322e0138058991310a42334c87805a016a642c3d3062d32060a58c8093d301441ad80dc8aa716dc2a941a780ca069c0c841ab808606ac0a5816a844b27a411289fa990701a46184c8180d206940c94c7f83ea096a324c649045218ea63ec229115931ee26a821c98f301c402d8c778a26147263ac321076e0e92639c31f066d21964328229116d31c6274847a8207019c27581d3012e040c637cc070146048a441c229045e220a5ebc04f00762f5a636c56d0a92147a635c097035e074a634c6c50db708a436d4c4b80ca025c0d78c4a8c8f08a43234c67801a00e40918104980b0c7c1c48c048a1314242bb480984522022632c4b709b1160e2e5858297bf0f645ef84da8b7b16fc2de4c639336303c4bf4c61981e26622bfc57f0b2a17522b8c5cb0ae1317e3af8c5d84521cd262dc4bf077613ea5ffc067004e00a44a289610146045c08245cd8b9e17345ff4bbd932611044d047f3977a245a3f8c7f3077e1fc262cc4e9061a314a62bc30d078d255e0518c0692a705240b546a384521a8a49bc95712a624dc085893892a7044c086895292af255c4c6810f1275315602784e900c6023c629c48308c9270602889c0936b26d40938980989b31344b8812512e931464d58125024e264c60789788a6b171c29a452f8b6e14ba289c5b70a25313e0fb824c989b049c096898c93bb277420d8a368a37172428d4c199322268420d8bd3133d165e201848f1832165a625c043010931261848c3c988f27740e38c42986b116445844ff804e140c02e817b0a1e001c27f85570549140e296853109fe140c287855d186a01722adc5b70ab53116298858b0ab9310e0a3817a9883301c00e8194987f05e4608813f032a27a261ec367079530ee03881c50a3630e62e4853a919b00ec03148cb919a1174465453f8a0614fa61bc12d0262261a61ac003054930ce124824d03ea09724bdc995025a25ea618c151032930be12a81f5048d30b60f4824f1855306e60d852c985707140a781789853171c2964c278b8e155a612c0670205308e253849b00a2014c105824c984309541244c1f812a018a60ec0a101b51406280851300bd306e2e3850e9833173c2d84c1780d206425e5c06b1795305601c80629827172c2d249c183ee036a0bacc13138105b60b6800f02e9304e0928127134e262c607c067181d30460a38178981f02a408345ad80a605240c045078a0e16b2606c09904ba0922605c011004205aa604c4eb094a124c1498344980f019c0834bb3896e2eca2a3c4b5051e0ebc1a2450b8a16151a0a9c15302aa12ba270c4b107361382602c339180715dc26d85098a12170a286c50d0b99300609d83d897ff12dc27d45418b961502286c50d0b72136a5fec4cd096208442724bfb896e136a5fcc14d004516461ec831d0b2215cc19c4bf7898213ea5fac5710b96163a5f9c31f067116ce26584b1072e13822c0c5b3091d15ce2df85728a47142429145458ade173c2c04505896213820f5c5050a8a07aa5f8c3a5091e16142df85b297df15bc2bdc5cf0af52fb60e8809297d7007400f83f897d3131c1c08be781ae0d525f2c4a3092a2ee25f1c4d717c30f5c5efc5bd0b7e16425eec4b3081213c41a24bdb863a0cda0c7c0690296063a5ecc04f17af02640314bd5814a031216cc26f05b12f4e035830304de0b825e8c0a101892f3e062801d02e1071e0e3814f8a5a171c29c414d829a053c2574bcd80d624cc5e5c30505c12f2602a84e10992132c15c4bc788f62f1618680929787029c1964bc1809e018a063c0a1018d139e25884e686e7155c2e3856685b301ac18182d886db0dcc24f836c977f13ac1f24bbd92560e844994bbb897a0e2c26d4bb9876613ca5dbc4d908062ed62dd85998b9616625d9c4d9176313e42dc8baf8b9e17325d6c4bb0706136a080c0af02012eae192832700452ea61db83210745) (ReplayFast.packedGroup 6 0x40c0988991132a053c4c98249049a065412781e900420644170414f834e04c44ca899105ae2f4c4cf82cd029e05d460c85031885053e081830704920934232824f03d211a40a742d785ae019c083801d032a0b5c60782dd02ea0d4e62f8c51088226d216ec1a718b204d660782dd024e04d44de42dd92ea04ac4c342d7834e040c0988991132a0b5c0348c17032a065c124824d027e30b216bc1311342040c16b89930492093412781e9029e3044234853108ca11842c5830b0826157464c899e85a30c3464b42a9849a07d409889988487092412682550415069e0818131094e126c124824d04aa318410541038262040c63181271361040e0818bd30262089418283cb12760aa41a7825f04d2303c4ce899f005a1e6c02e410382060a84098899f0266089462489708207069c62f810319060b5c60783528207069c08182430543303c15442438542126c2518435026213a44d38991083611fc12189ea855304cc0948974834f0dcc62981038262317c08181a71336318c0ba8067020e007c154844114520b841828135145d0aa629c81a7820613ac27481a70552320c27f82d700d60b741708c9f194d0aa61548103034e13fc098899f134e328c16842a98206069c09888ff07960d3c29682cd00d60b84010801f04be301c4d3899118320aa42ae858b0a6206540988c43132514b60d388ff07960d3c1e382a10206126c252852d181e2772296c131134e26444d082d70836099464082a9131e15740a0858b0a6205ea27fc4eb12010b5e0988c92834f04c40d382250122317c2e58ca3060a0b5c2208a36834f040c0d38091020e00740ca8c0f18be23fc18283538266262c4c0844112f1069e0988c5f134e069c6418352834f04c44d38c5f1322106c0d38353977a0c1416841a78262069c27f893885a313d44d24103826213ac081899b00ce3094083801301461e740988c631336019c08380a312c203945ff8307061a0c2c5148a2f144e09941a94103826213ac1b9890306e60b4409885f7116e14b4232813100a632246538bed133e073c08145f789d613a4033806500d624e417e85f7134123fe098822485a304c427588ff1336019c61281070026028c3ce813118c6266c0338107014625840728bff18be0c1c186830b145228bc1688a2691ff04c4275837311fe240e4d1890180ce3094083801301461e763ce809291ff0dcc09884eb11fe14b4644899f00ce30940838ca701461e7247fc373116f04c44d782248f3b025c09142d185a20d4e1a9805b0f370a8c2b0cc270a1d14e6098899b13da019c620452d82620dcc64b8ca304490dce098830d04490b5e098899f188227ba112c133026e261c60789a48393276c0ba84a3093610d4513841b11fd04c616b88b706e61584098817518662404251849b0eae1e7422e818b088211643cd8c4717a610d2098c561044a093409889e1040604b44c1413186e624042b0824d03d209241278225182214b42e38539039204c42348a1508c924062b08373044a09340f48249049e27cc0348c31182e065452589e08ac308942b04373844a0b5c501422585ae22dc274890108fe05d4112846f0f3d089611282d712020dcc619817513fe03ec098897b1892281a1b9c2d709d2240423f8225116e275448189f513aa0b5c274890108fe089445b89e3025e04b41b98ca093eb275416b84e9120211fc11288b713ea240e641812f02ea289c4f6846f17a6240a4fac9d505ae13a4480847f044a22dc4f183091941278e251849b148210d450549d585ae04bc4fd4901844a0b5c629830d061604c451e4373987a25fa112c2d7116e128c24d84e9054227d423f8225186605d421a8a0b1202275420d845911fd089616b84e913ea11fc4f188b71426320c1128ca102ea0f2c1e3846f14160d3c1e6837294270b5c27489f508fe0a8445b84a3093610d4097817513f6282e237890093eb0b5c62989e385ae22dc27489e3190627d4619847f044a04bc650817513da0c142378903945211044814225844a282c44e8459113d27d64f1830d194230bc61b49e385420b5c45b84a3093613a44f1847f086a04bc0ba890108de27d44fd49019206117448049f593aa284c20d850293c70b5c18681311942278c5038249049a093c0f48191189e27d20c8c091032a0644525c13f032e30aa509c24d03d2024461f89d485af284c16b4a15861a292a509c12f186927761c98370935f0f2c1e3834f079a28522fbc2e70bed0b5e16b824904aa04944d742d785ae15860978a2a85af04bc4ed8ca1116e0b5c1e583c7194a0d3c1e68175193a128c24d82a113ba106c21a855711fe171c22c8a1285af22dc184830d060a289c0ba8a290836099464c82d70ab217242b04ca980d60b72523c1cf01250b5e16b82d313da0b9c0d3894493bb0a8415182a704be099449d89dd148d32860978131145d284e2b3831693ff13a423f84a30936284c4ff4c9d944e3124096897e986b03ec0928c4d136230be101824c916f22dc51083cb078e13ac51dc39307c9286604b8ca6942b1194233846906e7104c1b9493b80d60b821b9c2a706e60c5a45bc12f1442128c24d84e906120c340ba88b7144e28ec49d89ff08fe30cc509c46f086a27c63db845d0f7524ee0978a210612284c45bc12f14420c340ba83090946126c27488b7145624ec23f8c3313c2)) (q (ReplayFast.packedGroup 6 0x142e26d850b0b89288611485dc942b0ee41d24a13804e016c63b8c9a89cb132c2724a0b846e17ca503c1510305055e0ab8159095d280e0a4818293ff2a940178ac293f717342dc49f587d62eda4f9cbb509b124ce499844493df11d4491c5070b810a9e49182a693db009c173807293d7011c06549e398ee01c22dfc0350b7d2786025802293bb0fd44edc4d1095d01f60e5845300fa06ea0e4c1c5039206324eac415054915de2bb85d50b0e159c22c8443090a13da4e8c1b3137b025c04449b58766020c09149b18e6e1ce421e8730935f26941dd856f13572ebc27b49a786f216424d2c31d06f20ce24cfc31d133d165e1f4859693470de44d0c3bb18b60f642c485d4933f0de462d83390ae6174a4cec3a90689041626684e2819f028c08240c9819e0034064499b88b213e24ccc49b09e5169e25484088abf10042af85a6932b1124241499387720f624c8c5710b3210042448336931f0c742b88336931b12cc279498b81060c024c3c4d306e9260e269820893030a4c4bfc323069125ee149834c92f30c8c1a349758532103a4b8c29317b92586061834a928b0fcc1f88022927f0e641ee4939839a096a49bc1cd08fd24ce2de85a6926316142de84da925f0c7c1d3492b801a05aa494c045010d156628d8558924f099415289238ac2017248fc4b302e1246e016805c922f0eb409149158072021a488c45305fd240e0478464920300cc1758074883f007c05280a7026a107c21284ae91ff0fe425748cd875e12d427948cb80ca048245bc3b109e522c61d582f68b0316042c283a282f3050402c8c1b02f11fce02880928fdf009c175879d80b631dc039479b808e2f4239ec00d17811bee22584f28dcf11340de45f7871e0c8c2a345cf87aa0c422e5c2610545001e0bd80070549172617580728b8f12c427941c7838e05ea2dfc335017d099e133813482e705340b945b78a2601722dac03d178116c613082a48b5f0a442278be5081109ae136826b095d16a601d8bc08b4716241eb420d81960ec408f40318062068c61d4205840a128410645a1988a0a922cec4b11791166e0238bce8b2b040c3f94593861e0bb22c5c051119916062df85808afb16fc2be455f8b7e166a294c5b70a5114862db85208013171c004454d8b8e157a2a1c54d0a8514962a685248b1316542c945778b2a16222b6c5950aed159e2d785a88acb16bc2d0455d8b5e15922abc5af0b3913f62e784fc8a9315242b645558a9215522a8c58b0b4514ae2c5852a8a7317242a845278b92149a247c5b5091d13f62d8848e801313f4004453789921382298c04717a902260328088881712cc205418180a6060216dc06b05b50b7e03582de830b014c0c2418380a6060a0c3c053030d064e0348192868f12d41a340db80a2036a070c05101c1021e0328086810b0194042408b80ca022a06fc05101bd037602880dc881312cc204441189661042206c4b30819103e259840e869b12d41a64349896a0d221a2c4b506890d2e25a834a89c712c427144e589621392080c06702010416033810480c70b34031419580d20652296c4c90a09140e081893289ff040c4984435820624ba1b9c10312550d4e081892285c3040c48f42dd8206246a16bc10312290b4608189108573040c48b42a180a23072121c03900a2307a0e4cc390a6d069e22982f6826b015415c406381fe129c24d8063181e090a031c0ff00c60932083c3bb0fdd018e07f81351846072404c810700d2018c0ca4107839203fc09a8c23020e069c275811f0132233449b8c68820f03fc6118106834f126c2538135041613ac25184e9023e069c62482d1086a05d4649844113a226ac49f89ef021a106c37d82cf05fa1b9a0d3c4eb01fe047c0e48099026a308c2748a21131a269449c82fd13460f841e982e7034e1b8a0e4c223026b308407fc0ff020604d415080fe826b24a44ab81c9009e13ac60f8134844b007c14f42238206249a0e4c03b00ce13ac63341358246309207fc1c9025e28a407f8c8313da08941118175088226c4081892900a6041c09a42239362320c4f684eb1456314c18683e1145e0e841e98223113509460a48170844b04bc07f82510206089449442a9856a0dc2112c4e908f60892128cca101fe040c186825108ca119c2348413025e24a451489b11456289c13282a50aae171c2b3831706260f541728a2d05822892128c30b1911089609980991906014c27481d5182a06f207fc0ff0393266c094898c81ff04bc07f8a2904b626c40e4817513f6128c24d84e908fa10b4518846d04a2232a0e4cc59136227ec51783a104b613ac51583e107a6094446341a7919a24da0c8c39307bd053e01c804f183d04d65158a2909d613a44a282fd023e0b9c08686e8826700f45ec4131991a1cf207fc131020603fc48b4131825e040c49480ff81fe01a40ca801581320054031c00f00c503fe251849b0262324c097812d194228a44ed89ed02ea25fc6248441086a289c0e4841b01fe22c2098c135133604cc112813112e104d6097812d194225fc098cc4905a1041e01c8c1e8207040c083824d040604c40a78c4d026a0c1427f414f820e30cc08141318206041c12681f5049209740988103020e09341018c8309fe0d4c09a830d02e904c608182a9020f0b5c0358131020e007c1708305026904c616b806b034e) (q (ReplayFast.packedGroup 6 0x20aa318c38b06fe18c2465c08f0785019e03388ca9a73023c0ea4d3788b2311a659c323076232ca2d2c2cf0b4934d61dd837f0b46311a699c323196534c61df8c469a5f27bc6324ce9889e33a22bbc321077e15dc1d14d2d829a05aa1d3c0fb074d16461bc859098030eec6004d2b84d20b7a2bec57d0b0934a626d85c30b120ee41eb471582c21c52693c4d107ee12ba692c3bf077223ca691c4f108f534862248bce9a3f012c023834a9a3b112c23d4c9b82c21e1249bc44d126d28de226847a93e711ec64d84808d4b27cc5ee459f946e167a119c6a504651ad60b0870e846708cc35a46a5845e08dc3524d1b84f6151219cc0b90671346613d89909a2f124424a842a9a2b1f2411c86b89857026461544fd877613da262c1d9098a13f2689c3e702ba102a688c4cb0a09343e26782b506d51a9611a86a48d6b1a8411886b49a030e742824c1989723402139c27318313436624842f194a16b23e2c3ed08ba110a119c2330f89342e11a86a69a130c1c04947c584721f12683c45508f534162f884089a07115423e4d01887213622c8c3bb0b2133fe13d8bda99fb0b0c01f82c899f70c1c23348858452221267cc2271029221e114888699ef08bc440c229110133d60ec81e699e70a444c54c0581723012678c21d138933be00f8011019509d613a893a8d7b08b435e4c4d87da12e4626493182b2052c20545d3896e0e144988ce28b7b16f42e94ced899e10aa675c4a9093a0daa674c291179d333e13c8bce891b123419c46e18dc2333a673c2370de133962dd84d891d316ec26e45ab982616ac23948e591ca23a2370c237045e1b82472c45b11c9239e22c845d11cd234e1dc83bb11a5206622c881899c70c7c5614ce1865612ba2a2c31f125e151419b4987865603644c34cdf932216ea66ec04b02e1336e05b8c0499b300440b84cd7839a120a66ac30708fd334e601833c99a3072c0df49fb93f608a4117887c93f7204411388248db727ec26d46c58db61b12667c6c7046620aa666c169081d332e14882c69993073465e4cc7817202ec2ff4cc5846e1bba661c5bb09ad29463688a509983207c11686c6819b028c066465986fe196252bc2290bf922964df8a5707a6293236cc45d11491afe35f823704521b6235fc817045a1afa4ddccc1045208dc369481d903a0f3c1ea89ba99831ae411688108be7159c2f9481988ba218236dc2370db51b46117823704521b42360c819045a1b02528ccc10466089c359481d93720f4c52846c5903a08b43624cc18d6a08b44064cbf870a0e1c31e4c1188723042512c4ed14490b4e13182d2935f12fc4d7441f8616107a2d2c4590b492ffe25a8bfe997b112c2414c79804e31e2515c3a91455319e0178c6693170ecc4c54c238152308a65dc09903a92fde11f8bf6979b02a406d410382062f3265cc30f07ad142665a8509175932de1cc83e4996b02e45144cb3871e0d12658c49f0a0916f62de8c64995f00740068170995b12ac2184953924613720bec03d12a5051e0a3817c8c5b08a4113862c9957011c0664ca787520d1a652c4d107de10aa651c4d306ce082a650c3d5062d245604a8914818f00ec06348af87ee008a42fc85f045222ba64fc15103253276342869702c21a1a64dc1d3089a075a64bc3ad189d23861be838107062382608c4b907d2304426c4c4d989a1362649c41b02f5323628e852902c932261d7834a9903125c24883748a1b143427b4c6984660712633c11300e51bee1d586fa98c712a41a54c61875e0c8c1a54c598976136a628c92318c914ee4fd8c648a4f149c29d4c4f889a13ca031c06306e5313627e85b898930fbc2054433895212741b8442f886612742174c47896e13da4c5c453131531162c483d898830b8c14f4c3f88921022538c0e314e1138e266821109c530f605c833c987308ec1074c378a7209f261aca7b01d6299a619c0e314cd2ace55980e901de2aaa559cab301ca2b2a4d5c9ab0b1930c627d85a38b461752617c451082130b61f7843097df0c746168bef17d130b605c89a498572f04007818098470d7406e4c2187620d1260fc3110ac716dc2b542d385ca0b4c13e85530ac5307613482da983309d42574c15801e0312375c049053e0d0c1644637845e207a2c3c5670b0d180631b8c150c0202e43754c15816a02ec32f46378c6e1b0405b883e982316ec2cc840097e3077c07e8bf097ff0c8c26984ae97cb0e6c2a3448b8916079a5eec3eb08012f461d683e08b4b0ee45e88489090e16942214bd588c205d25e8c3b90aee2b0a5e7c3ef08112f26269836a977b11642afc3eb0abe110a561c3b9074517ce22b83ed088517c614382970045089600682248bdf17bc2f985f0956315bc543c57b06a9292e05b8a2894830e5c27245ef845617ba51ec48f146f15b419b4a3180ca005c005806701960482517c3b305f928b65598ab1021a2a1a2f7c2290bdd28ae1cc8344944313c40dd45df80ca019c2ef45f3846a17ca154c4cf0551282e1d4838d12f117d61208bb28bc30fac20145df875a047a2eec20d0bbd176e16783a28bb30e1c5f945d78bae17742ec80bb0bb5177605b80b50be9175e2eb85dd017217822efca0b1442177a505c22d141528a618e837d0671083603280170016019c106811a944f13c408f4a25923e06f22e2c00b003205c20f5c1eb0ba5) (ReplayFast.packedGroup 6 0x10f421c878b0f0e0ad4215836b061a024c670c48301320b22661c0351bc524ce1f68457087624ca62dc1c1031122de25a88b6932326446614be388a206fa5ccc45108152e3667080228a4f050c0158199038a149c0b14b8b8772311a5a1c4bb076e2f8a2bfc31d097e316c1dd83790afd155e1d88556968336f413480fe9417282c1d4838d151b01241a245db8642176a3dbc30d08c9043e546810f0f6d2cfe227841095fb0ec41a54a8d82261eda545c3af06991ee63dc8b411716106c5cc47b98f722cfc20a8b428f73106420b8b8c8b43050413085a08f6f2a340858a8a821f043c57e47b38f6e1ecc3df84370f7137de3d9873902c21c7a3dbc7b70f6210ec3d647b7887210f43db4d2d807a34b261acc3501ea03a456f4df5803a03126f9c0a5018937c661282b88fcb1f5411487e48393050c0cc81c88aab155428f4def807a05c40b58451081105460a881809bdb02a406e4deb8076032a137c30304de04d26f4c2690ac9351e22681b89a5f028406f4bcb875224fa15bc3f5056e10c227bc4b908ba13da3f6c4ad09420dba313c7ed0c4e0e1431247ed87160e243f6456788b610ec2fa4257976634bc11d82568aaf2eac1a2418987d6155c2b3818908052ad622c8ab504b6070469745ab8b56110a5d1cbcb17450f5e2c785d107ae11ac27b459386f2164c6a38bda931f0dec4c74b6f8836105c5b74de78b3215c420281e5067537961a885ca9bc7098419a827c9bc30a4c2288bce83d712fc0f58c5a97bf12fc5ef46db84761b6a538c293187d142e0728a7083db076428581ec831311140ae81890371263e5fd898f0b75095e0e082569bbf1144631840e9bbb11246edc293179d34960ab8194992710a40c149118106244227dc3af09f525d6227897485f7114469242f985f613c417c45a1883616846494dd9807a2fe2439c1cb0125202640488729baf0c8407e83a49bab119c23d4a7b958229ec0728ade9ba706540de4cd180f2334217fc06500d60bfa670cbb119c137461f8828d0811109e21384ae9b9f13442184dcd84521cea692c3f302ce102a498c931032923ee091811f014627aa469cd2511a623ea6e5c3f31b8d35762698d5c8ae715cc6714c338e5a0b3c3934ab3956629b46198a5e9b930a641804dc78892102a43fc22910fd31be637811e956b08ec5d9492b811e074a2e4c0330b91228600e892a8fbf08d43ef485790ae08a44504a619b822ad453080e9155937160e681be9b870e143204dc194de29a40778acc94df038c0728a6e9b7f00746034dbd927603fa6ddc0dd04152e0625284f29637301c6b34afb9636049c57d44f596ce2df427a8b8099ab3354654487d89a22ec4257423f84561d8a098c23f02612096412822910f936e61058db7815a12ba670c4d319c12ec60f08bb08fbf08a43ef4bb183c6008a44dc46709011d3e114889a847f08fc120874e91df092407f48db896e2ec2286c4b70a19234e1dd88ee914f234c46d46d98db2229a6dac4e71b6713341094db189a60cac0f184ae9b5f0ec45d5802301820d1a6d1cda3044e08bc3914da39b461c92517c083145d21b61c2886c91b723541df88da8ccf199c33883bf0cd136b602480ca910f221c11782271041221e443882c814b029405384ae92230ecc4884dab843a081a2f3c2290bcd36a6051811e9b4f01e408f4d3f843a34fa6d2c2290ec5368e114874e8b7b16f46234da1875a13ca6cfc309059136761c1866291ef23ac341837d11ed15f62638321059e0efc51e857d0745366e06d83709b330b2467e8bc09b2f0eb41f24d95877e34da223c189059a111a6c9c21d041536461f5844286ab12fc1aa4d3b846a1c6a51ec3bf147923b618f831d11d91f9e69d87e697cf13442164a3d86422f9a45fc4c11479210e42188be89970eb451d439589960e542824d8f899a34026c6c4bf0afe13da421c22f108501de28d80769b1713246804d89846a1c726c3c08f079536161d883469b070adc2154c39899e12bc457c3f5115d13ee225828f05ed0d562bd8baf06420efc1aa84fb01a230e26c0c3890c2d35fe144834a8aff15fc1aa4d7d887a16f469b470f845e08d438746db896e1b6a543ca870b7125e61c789789af7112c1804d7998da0c425dacbb509b935de26b8bb5976a17826bac38906f619a26b9c4c703b2123a6b8c2b5085d041e08382351a7934ee1178d3a8fcf1f9c41549ab897e11644d583d89adf0ee41dd88ec820f0ee4083466787720eec333444587d611123f3c2350fcd35b618382731275161e2c3844285db0b3c1764a41842629026b5c48302660b1a6b4c36f06e20c241e34d67823a047c6b2c04101952ac618e8ab097632ec426d4d63861a0f0a6b0c0ad01bd2ea62be8ba89abf0c146544d5d865212ba2c2c4591a5d15ce2c2857318e52fa619083b717d1356e14b840c9ab3057413c84108acb0c1416d441d8b82159420e4d5787de353a6aac0fb0239176605c85d89a93133c6a44d53856a0b226a8c3ef0819353e15a8cec9a9b11246244d4b889210426a4c2b50861351e2ae857497c32f8426d4d45861e116423949db89660fbc4ed4d43859e174a50ac31f142924ce49984d897472f4c1b54b1797362c5c1e98ba29a830eec5f74d3f81ba081269ec3bb077221222bbc2cf0aed08c639282310e1518c631886350706212a69dc7d50462)))) (q (q (ReplayFast.packedGroup 6 0x7842f88c3e8feb1bc41fc8beb182919861488b3e8c730c143fa46038c06198405b80bb0c71198633080b51081111622c8444945f0b641624a2d823e010408e49af8082021a2eac4bf09fa36344d785d501c63112245c30f08e5100e2cc85410916100a47cc44d19ad23ce13d840091c30a6c64448d987de356a46ac3f51b051fde15a8c2c8feb09a449d47eb889a120a378c01f00220312337c66f016e02e4363466f8de202d4422461f8fee1fd418787ea8bdb2384337838907162352029c06b00a634220cec5ed0c3d06660ce8a991522066454a466f91c223cc470838711b11976235846f16bd19666b788f881e7196433f866506f219ba076ca7b01da2aac0798a6681db03b40738a5e8cb319646ba865c8cb30e1432c452b80a614aa31fcc350c7d284e1478a8a9423114420749e1893a127c4b849c78a4202fa4dbc229107926ce11d88da933312444cc48178456205a4cbc453145d1b0e255849d040d022604b804301122ee4625419d833a2d2c0d08b22833b068c0ce8b1e8a57052436141a5805a06920a0c14102cb00ac02e81650a5614524bac02b0dd925260a98182928f00fc5e046a1950a04943508a82800f1064353856b0ab614bc0034943860e1b8a213c421084d24f607a805a826b0c2c09a432d80a60804257826b015a2eac19642d584c60b523e4c0ab1b6d1bb660d805c8dc7013c04c80928d8709ac4f046a788e20c5a350ca85024e303c540410f821e28b231fcb0914da03b4565462d81da03cc07a8aa88c4b27244e382eb127916de269836e8ac7158c2db86a701721a822dbc0b5016e1f222b1c6250bf202ec31043a386420e8a1eec62d0c7e08bc31541a58ac637f2009c4b1039a087400989ac80b30c2c02c418d8966094202ccc930852008409a401380b20734392818d0026073c0e6844d0b16069427784b1043a37e450d83e507b9069627789e9034a053c1608df90dda287c1f08943142e048c180811305d60f4c37141a5896208720c6c4b1039a087436140598962073410e805882c70634114816280b3016427783e5002626b402c84ef128e0f8202cc5b7034a004c25a81cd08d226b46b28df901de0f7450d8a1700b2145c2a48947190a287a4a3c9e90d87049c4be45b7839a251c2db81cd032e31e408484b1096a08744a445b7834a00ac0e68197128e1b0c03885b70a391b0e25881090d8525260648df9022626b2376c4b10dd9251e258821d12851bb610e8a1085e3011425984b505e106964a48013096612d40e68197128e272451989b718d606940258ce512961bb46208a12928f252400984b5039a065c4cb894d12ea26cc4a38ce518f204240898cab12c525d625881cd12ea012c0d28013039a339425984b50dda0a7c1718cf10a0314042b54cf188d20c4a178c26905e125264a48997839a06bc4a6c4b119e125260e68997005a09e400984ef089a11a41808dfb129624f40d28ce50dda016c28b8549190a25244a64dfd85ca0c4a4a4c56506260b944a44dfb802607340cb84b119e200b425a8ce500b631e428881090226146c655890112cd339625a80ef13d637e24cbc4b112eb08744d6412f8e6608a43ae40138962073410e80130146265c0e68249025d1ad607489ac825f04bc50640138026005c0e780930d6a0734258821d096632bc4e28975142d1ad667281cd09621ad24bacce50056015c00f800d096612d422684691bf6016c28b854906260b8c4ba4dfb861611ea6fcc4b1043a25726f1c3171922016a1eec3dd00cd339600681cf039a33921eec4b11bc60f741bd87aa9bc712c425a837906fe1e32672cbc10e49289663683128e4b12c410e89248ddb00840088a248d8712d406486b5843a26b4077895c8c07180c37680b90d85169e39286b50ed50f6e18783da8533113c14c42ff8526169c5154299875e0a6417f497b852634ca373c3a9073225ea2c3c06500d21b9a1d1c2cf0b0e0e8a670c4531771333625084ab085532fe0138c3a995b13342704c9b88a206ea631c4a119592ef6046800b17812926191838d06e1263604883ca92eb0a7c163481d889e102238ac3af0532318c4ba42fd86020bf413c82cd17791c4e14783008ce711444c6465f88a20a74666464b837a025c04346018966180231ac27b17b918ce099825c8bdf0064034800b00ca28942f7462f8e2a1e8a300c1af02d9088611084b50e25088625984b51935019e033822101e226fa1eec4b50f05088611084b1066318f4114864a8443019c1bb84b1096a18043178cbf0c6a0cc41ee8633076a319429d85bb0b0618ac11083a48c0312d43088067066a0cc440e806706ee02cc27784b3096a180432f8331070a19dc63285bb0b060f741da867311bb35541d243dd89de0f7240ec4b71bce33923cbc14102f51ce61bb881d136e0f441ea8a4885e30bc414f405189da11ec0288491092e2f1c049830b06d51bce2768bc683230f040c8461f91ba0e2c33045ed870a0e2433c45eb8de602e43644055870a0e2433e40518922125c028805506e1175e27783e480cf019c25884b50c261dfc1c4879680cf0ddc25985eb0bae0e2430c843d08721874033861a8baf0ddc2f584b10e7202e430f40678922125415a842b092e0dac186837109da338402880b309de12d404980670bad17ae2598495092212c425a84ed092e17ac3c285ed0f1a) (ReplayFast.packedGroup 6 0x8741ef832908be115415b84d10bba081c10587f31b0e10ce11d83e306ee236a194c3df08f613c4226848107c20adc49583ca856f177415a839305920b0c2eb8cfd186a181c1128bc100420adc19488d5013210cc62a820117d9346636a83bf0dad34260dc8d25037533765238232994712a42118374975b03640624b6982fe235419185dd01b2008c6918a48951b10bc6848ca294932a341a34a0b896e34a21b1c4a906c6373a4b0cbf9069523d622f82b3085d238e142802287bf0f7c21e876109aa34623ccc3b1095a2ec414a89608cfb1e6447883830cf91e661c5837f0cd91a060608bf887bf13543d98cdd07be134c2ee82b5096e1a041d48d331416292414280d9004622bc6ae46818f3218643408cdb0f091e4e06c84328d0313543d983df056a33741c985dd0d2e18641d686810f0a34cc4bc8a0b050a306c6ae8bde8d0312dc3cc84d50f250f7e5b483df11ea12ec66e83ad0d0221746ad8cb711c51e4e60289b087bf1e4c25d8cdd0c3235945d687850b720e645d783df076a34dc3d74d6589aa18644d88c050f31337666e87a29abb05fc6e74cdd99ba31f442e4d5b980a23f21ebc3bb145215c41eb4d19845226c23b5c75b044e1daa2f1c0c10bc533763cc8619071612dc1dc850d08d62f8261cc4d1085a373c5b9c2b308c929be5378dba96d70eec1bf850c96d313544d88609846e1a5a1c6c38d0c11096612682589543020c1d9811e952b116454a43a787660e9a239c37f08e52a7e1918bec953b2a8454f82e705ca2a7254fcb6905d62a7a550caa116e60ba45b541d7837206f404b81d6979b053466e4b8d979a0472045c0970115178e2f18b8c8867178c2194a858bc62a125fcc5e317f105a62f181688ccb178c3324c1b8bc6306a519c5e3146522be2f188ae97db178c61c487d8bc621f24a2c5e312891bce2f186f28aaf178c2ab48738bc621ca5efc5e31b5d2ec62f18bb08be3178c2f84a478bc6291a5e2c5e317892f1e2f18bec9757178c5e340938bc6024a011c5e30045167e2f18baa88e70edc5ef42d385a611ca243c48911e5100613d8991090a121c2cf840091d30e2447443a78106244409082cd074d316e229808303792a562838c5b08e9157e167855e91d33464474428985122a525f3c17f17cd1f263e480dc8bcf098413e45e38bce178a5a1c37f1685355607480e3121d34f61be8bda973f114445b4b5d868636b220ec3e908391bd61bd8bda8d631ac411b87d481fb0efc1dc80fd0de902be057811c96330ec41a64443888611ca4b8c49d093e0e6c4b8428d87e2302c146840e96230fcc0a4840a8c5f18bc3974af989da11ea428c46b08e22d72425cd3d10962142547caf9024e2c6218acb1907aa2e7a03ac07506291c0658882eb151d1be638083bf0df110ce2698371086612942568a849a370b3c68d4c6d85ce0c4403acc6d00e9351e1cc83a906992e365d5834a950b35745c640f38bda03ca3b8c4bb150905f6501817d02921dc42108dee8ee3351c2d6803d0ee2280a6a3ca0302fa05242118dee80ef01dc2b44c83852605c2460c8c1045e21123dfc37b070a1e423b8c149194a05c2203c7bf0e3e070c3b84251811a2f020becc83026605f401e8251080e2f0404a81ba9a4f028406e4251807a0942499c4b9126534960218170989708b411486c8973b017462580290d412c4e1bd8d9c8ab3172c2ac890090970efc425444385ca110a1e8c3d116260f3c58b43d187a22c5a351c237046a1a8a303c03f053d02ee3378607017618ea5accb9d08da2d62686cc0f023505a6228816905f617c2684c4a1095610b260ec307183911de18784769a0b0e145f94a5b871e0322075c0eb14b505a60b48408816303640584169928a05a4208466585f634122fec6650bfa18aa332c0b5016e2042304c323133917ae30485eb016e02d442346098cca182405d863c99e3075c0db4acf956e142c567490789562522475c907070e23aa320c1f306e117f632086d3017217f2320c0bb016a1902672c21d1291330666086dd845208dc36e4cdf8942129c2568d2499af08dc11486d489fb12fc27e4cab8732365a16ac2e505a9235626788d4928701ac4a14c93875e35fa50cc065143122c622588b098f307346a34c4b804e017215bc4cf056d26061c78980988b11346e24a0b8646282a218c49b09461184218830b08c9013e0278dd894df078c6dc4a3d897e28f2073c0e714dd28ee1d58a3a988307846934a2182da05c40a58a2097f3011c5fc4089835e022261ac3ab07c930c6224845f0566343260dc0c3018222ba60ac44f05220bda4c8c27b070a26425dcccdf09b92d7e1dd8c309697113445b4b3f97ca127c2704b238306280c1f9840a899307444ca41df81ae077a133c4c9185a16b4624424180f2026a0f5c2cb04ce0b220efc24103be07aa58fc3ef0f6e10aa565c17f02b52a1e54384d693df27bc26c43a5863e2fcc1d280b31aa92aae1d48cb695530ad4267832306d50f7e1d683de921b139c6d9850492170ddc28649099212242c22e890c9213116422d89089533133c1b84a95875e0d12548c3710142366a4a4c94904152a2e5838ad701d229da2aac03304fa15540394a8586fe35da541c6c308592a061ad8dec94f708a43b04a6d84521d6a11fc23f0e3d299e1cc80ca8dd71bac163447988f213ca519c4ab03c6)) (q (ReplayFast.packedGroup 6 0x1354206839f059600f45e0817d120610b21b1c3ef09a2177415a8c2d02fe0d8c2f88b1f130d0d8e1e5840c85170f142eb8b15024e2bca102c2bb163d043e1f784d116222f9c1858c2c8153240c652406380c6018422482ff084612cc2ee8169001a120c0e78bc109aa23e410e8223192e0324145808708f6007c1ef8481026a0b1c13c836306ee2c8c22a850d11b62fec11d85bb040a15c4054810f1a321b4411486b887bf01842118c3107bd12062248393065603642db83c11ba9117e1c98d52853b003414e88831ba212cc2ee84090952128c24e8960851712cc68e8cbd051633ec0e688ef0df50a2e65e81cd1a3a12cc690845f05161bec1248dbc860f030457e420b871e35a2031c061089212cc2ee820b060e018c1498a711ba212a4251849d0d022bf21b1c9831b310d5e3b4822f0e5d0c1e1b184d500c2177451984490966104420582930952128c24e89db060e0adc1e2835719ca08741cf80a115822df4333884b0172229a1abc44908220a4c264839f0693375423d830b1b310c1e4ed8449141a1e62105c36300c2112426a8063052629c46e88d4b0952128c24e83f30416242c1a4837703060c1c10e86c30476341c46d430780c601841498a710952112426a83631ba2352c251849d0416242c1a4898106ee120446a893911420372105c5dd146612cc3df8ce480c70d8c26a80610892209c0478a1900c60e7c6cc82ab1305018e2ee8a330892134c031821d041603640b4892b0905018e04782b11b32134c22488f9132a11ec4508c0b140604cc18387bf00c60d5c4f94a19811e018422484d50822276c14b8287178228341cf89830591283604785dd05622eac4c349f3896617740a6804f0be20b1a4edc4490bba10446e585f0904f01841b187988fe71fcc3c1838b0c211fce1c28d808f7f177451984490f7e082c12a89948f3311246ea46d197b61b44295c827044e204a240c8f90992177422484b30812352c25484a3093a1e6469687f308f60c2c163436380c211245e784d11a9a26cc1f78ddd0bba28cc25984d50902087411189db06c629bc1cf80f30a56029405683c501da199c5be448198621324240406380c6265243fc87f104d26ce15e817d1859260e09a847a921702840628047110523d611b86989023134c19182028f7f17743df8c3f00962ec4408820e8f7f12ac3df48d58476095468188da8f3312ac3cc48838bba1044205829d128920462248b228f7f280c1074799893a082e591820a86c70fbc26884b30bba276c6d8852b06c6364a3b3cbeb1b611d3e1428bde87bf17742268a47090501861ef80610e1b1dac21c812e82df0084008816e87bf109c1ef44f5871e0ac46cc43f5846a0fd2240c5dd012501861ef8061084f23e4211c3f50452108611a870c87eb1c8c115870a8743023c1e3434787160dfc3094107820e1afa101c4b5095e13ac1a34201855e1b6a030c2490bba0f7c03084d507ea108c555848100b205fc22a82010b3e080c67e420187be134403084d507ea108c22f8aab0902087402c842108aa080410484a7084e080e1bb83a10405109e25a85dd058633f4142887c840312d4100842709d62d04693834a89031354030821d09a217741038c63055e1e645284423849213541ef806107ea087426885dd0846333421582091bda29441d88c1b0239108e1ef84d5043a120463880610bba05fc157842309a213541ef83f5043a13d452846db896a167c43e4533852a0b2c01d834c89eb12d41d88799095e08242cf8ded145912062688a8287eb0c8c1c7821d1a1e0fd45558c5687eb0c8c1c78d0f056a2a645b48a8c879705f416343a18a1a212c196c3bf07761d3a15bc7bf0efe0dfc3c14233844e2042030c3df04660adc1e58060856f0fd403083b5056a0adc2568201199a2a6422a890a856f0ad403082b709a20cb462b842a865b01841fa83df07420ddc19683b509a2135410e86db04110fd603082b70792134426a82b51b9e318c6c9832d856a177406c835b028f33f44574061856e13441ef84d500c20e7c0a3845f056623d41d0842a84071d9c46d823d0ea9051e03082b709aa03cc1cf821d028e0f7c1d0817f143a286c26885dd040601641618cfd065a0fd2101c4f504060fd656f812716110e862118421059233f45ec8480828f0adc26a8061073e08740798b79143a286c5be83df09a2104c23481e9166e0e845378cdf169a051c2998549190a2c221d0cb7d09a212ac1fa820b1bda2c0449d80dd16ea02841d0884b0cce2b0405c87808baf2f0c53086668867220c39a406187be0184119c08f08be27ca030c2b509a210cc03084ad04020dd2030c43302fe0f7c030842108aa135410e823306ee175c1ab89b31305181e0a781bc8baf177412485d70dc6088c2138a0d026e287a2ebcc53084e0ca6276848284670ad42ee8d0f092e12941944061886605fc1ef82b5130e13442ee88d519da008c651809300c212041638a19148e36b4686823288670ad46318dcf19d60ddc26a821d09a210bc103845513650ca667e8a84856f0adc19484550bae016421983b512160adc1648cfd1b0e2f02219c3df0652117c2ee8bd10866181c2788cdd0905181e24c84a707be2f4423c87eb046510ce19485d708420adc26a821d08aa13441f084eb09de1f2421982088baf135415b85d703c6092469f45d789aa) (q (ReplayFast.packedGroup 6 0x9e4125cc030495086e09c806109aa086c118835719d237840c082b7073e18541878b788c2b1c9c11787648a1321445ac40af875a36a448b40a589e213a425780a5015d04e603b81390cda044426a8cab0f1626c430e8d970a120e4c3ca413980ee04e43a681390c350e9e13c83a6827301dc26a87b300ee135408889b10cda18743d4838b177616e42bd86150f2a2fa409c4615977616ec2b884bd00c21f843c586150bb223f2336c4d500ee26c421e8a6c827312f432c84db0b86162409c83d88c6f18dc442882a8c6f089c31b461b887a01843a3454588b213f2299c43b00ee07d4299861b01d914ce1c98d57056a240c6cc44ff875a33a412e84ff189223644e88917023e028c06544ff91f613fc23cc1af13790c1e06f8d2f064e329a177c38f1551044603b84790bae11e439a830700ee018426a89b119d20fbc343853304721ca4393870b030211443958bcf06f609e437a872d0aea0b3c2ae854502220bba299c4b307320ea43738c0913c214cc6f9447980ee08dc23c869d08761a6223cc237060e01dc3428399075214cc33684790d2d1a162098235046e01dc030866d0d2e1a140c084510fd519b621e869c88f30e6425a86e707de30244f08df2866f2c4c46b83890cd90c1e03b8337060e11e42eb8de10fa511e63868307860e10ec47a8337060e11e46748de11bb613c44bd8237046a1c44356830f0d5111e61838237087a1a5a19bc0770dba11e403b84d50d4611e434386e508f21cd4183806104721cbc393870b061e060419b872a8dcb11e438646a399d226c2348c72f070a1ca223cc0770dba11e411b8307087a33a434b447980ee1b7411b8307087a018423c86970d46060415b447980c20c1c11b82350d1212f426d85bb0b8615c42c484790dca11445e7868f030209e45ed86908dcb1c4435683db997204ac1ed4479846e0c1c21e86e50e060c3c23c46af846e342a354c237046a1aa435783370d291fae11b868f0d221a64667898e8e9b01843a6476f909a0e0c31d46cf846e1b3a36ec5d70dba10ec47a46dd80ee1b742eb470d80ee133e26a89b088f312f411b8695077a2f8219bc4591a690c1e03b8cc0849723b419b413182622312123c4bb097a21e20e3c3a9099d060617d81810f7d04c6117884c80ef01dc3fc83070262209a0a8c38f12fd05061498d4a8263108c47c8077089a376c20984b500c2135410a87f9076221d40988247141e11e4226819708d22d540a8884b165a04fc0e3407780ee108c3fc8cf30ede1c3203bc7f90212108c0cb846900c213542ee88f9042a1dbc44184b302d20bec00f818505be092c07f8c970fd60504635813116ca2d8c54d82e700ee0c4a0a0c06104960fec6a587f302622d9c5968b250582050453c48838ede209e211870d91f21c323b7c7f908461fac0e7882706ee365c3b74827884621d422a88f9104d05460a88181029206e243aca370845212e0ca8d08904f04c446d481b90b20e1441f47f9884623e452847eb8fd6108a1bac36f05760dd2183c4490bba0ec45388293053a12a418389448be317c461f47f797a60b1a30dc3890c351f4e3e986868fc30ec426747d58faa08ac11487c08fab1f5c11a87f8899f133c15a838f06462a444bc413180c204c23b7c3770ede0ada3e9c239045a1f0a3dfc4cf0fed0fd61fa8685046e1c2a3b7c2b51b311db6145833c8ed3114c466470f9b1202b237dc80b045221d2368c4b5153d1ac611b86888d030324350448d8d62123411c86c68ccb08e411a86b28c2b02e41c484db041216ec1ff85711879182630487308c27028c51345cd812e26ba1efc3df0bad08c6387823089ff010c023812287bf08bc1ef448d846a1ac219ec7d30456206a145c23504521f8202ac05511be0e2c33140a9906e1cd4167885480c302a45558060840b31cc30a8d3d0f1d02b63ea822b103d018e114889880c3018c03080ad0bae03b42408389017212dc26d85bb0ae208240ae820505161042104c4db0b7615c42a0848d03cd081613c833c81db1e1c21d878a815b018414586d100c20fbc26880630bba03b433280ad06ee07d415a832b01b20dc20fac1f50efe0e0c30841f586f60e2430940ad89a21b440308bcf009612cc2ee828707de02b44d9827919d2081427f82df057603fc0fa8c2c840b21f418d8bfb0b7615c419b817f8e52043e114875281db2f3c02583ef02d62f9c0878464815b17740308bcf050e1b440258bb109a226cc1f7806309661a042f8820506ee088c43e817f014a02b4076861106f6184a102c4d10da201845e7804b0bba018c34085f1136601845e78061050e09e426880a900c60824275820509fd08262ee8bb100c20fbc26884b310fa05fc05280ad04122acc11d86110c2a184c63983bf0b9a15ba340c3ef0d0105fe1f784d10966177415a8a8502fe30b2053c0a71b591b4603083ef1732108a102c20507c11a060bf8c388baf1ccc21d873687bf0f7c3b743cb88a21992054c06301520f2a286c4f10811120630d843b0c390f7e21d876c87970d8c21d812e86c729ec39b40a980c202a46ed828b88a2108a054c06300c20f2c14b828b17820af4054428b80c2018c1f7836309aa0e7c16482b305161344232842c8517018425983cb052e17741f7828700c60d8c15b84d5073e13fc43e817f004602b414543cb80c2018c1b183ef09a2) (ReplayFast.packedGroup 6 0x87430b40a784921b0a052c12f09b205046a888d9189213c42748287052613441f784b3146221f45d880a7014a04720a0c4d908ea0a4c0a08451037a1d320a0c47505261364659814100ee32ac1a38244888f12a42238afc88eb136403b842311f211d40e087090c62136421188f908ea1c240e08077087713742e08507087511d62468422887710ec23a85850452223423b86d88b0b161439a443b89ba16e45d785c10a0e16ec2c1862310ca10ec114871f10b5149e2938bd08c6312dc0ce805508b627ba311c67d08ea018a30bc4a90946241a2b3c45b1709149e1da853a89b30fd426c81cd00ee1b1455a8cc089b30fd4246c451126206e222ec3b10186048a1f6c0ff04aa088a1a4c229067b08d4311424592a60912145c6ab0e69095e0f08aca848b0a2c38741c98a4e08a40e4412f848a01dc0978257028232ac40486fb067a08a4435887118a2351219ec6310691095e097845d067a114412b8077091a1a14624822907d91236097807704ae117440486fb09ba170c2c48349045221ac1ed887086931ff41a4880488bb368c47c833d8faa04be12b8423067a0504097443b9166227c454845d171504be228812f06c50cf66d1842304ae114419e812f80ee12f426c85c10a0e11a4624812e867b23e43c587bb0ef61e7c6a187a8825f04bc2b3861685170cf411482350fbe0a2c3f1843b0fb10cf639a848d0dfe10ec19e4257848a12cc1d687070e8e01dc6d1875d1b12095c69d475d8e6a095c39b470788a21c1c2794757956a1cd23a9c707173d1d361d88a11088e377a3a3c605048918c61d8897b0c611c7e0548ce310a91c2622884b31b421c1e2518b988dff1f1c115880e8d5f1f3411588148d572ad4422462b956a2152302c449096636842518dc6891b205c3e74349896e135c4918d44848b09143588349048b368c12284c91a9624a462287d2869309141a48da30d5e091403b84bd09ae16ec2b88d4b11f209e431543499b460ddc6a6844909920d22122c2450d561abc122848d19ce2112246c2450e6e091411b87090d8e076403b848d08a21bfc18f8c4d18921c1a122c2450d1208dc3904245848a08dc357868f048a12f411b871f0dfa3014302471f80ee368c12bc4d508b2086412b46cf88a23122122c73500ee12f426c85b9175e09144cd46ab8d9e202a315c621046e08d435545fb8c5608b42fd47138d0e1c4611687228d5731cc35543ed900a202c3fe88070e6a0fb440146af852630bc1fa45f98bf20e24310c6af1a2917e63108237046a17e2310c621047217ea0ebca0703ad1c3626984af06e207dc07f4703832a192a37ac38118011bce13584788dcf12ec54346dd8dba12ba034c06900ca023467846e58032006c1fc46dd82b6167a0ddc14f026606ea356c39f1b311aa634f877d00de1c7a23cc14d11fd010e021847888af0e2c6e143ed87da115a321c7530eb226443a845ab8712190a22bc457059e0c3c2d546a38e8a0c3c39f46178ec21d643af875d08761d420f5c1eb17950e0e38f82390d3d0d1e1a387910706185a34ecb0515aa03a453a45f1928a17c208ecc07023907ae6cf81ea8be715d416785f2810b0c04020808505ee023c13a42c5858a0bda342c86d10e11876225829e866f0cdc47b450b8c3a142c531467d91ce239213bc4ad04ed192e32581b88cdb10dc341466592122f52331c2d905851966475868285070a0c163461f9212234c5d341a18342187a15cc125024e0ae460782d688832e542208b4e8af715ec3de461d959e03bc0748aae8c372c3c53f80e915cd142e2858a6a8bc7233c1df88d08317062c4994415882a105c20c8b70882b2cc420a8b3c8baf2dec5b682eb154911062208ba48b272e9c5a88441172d14262848ba516b611bc5cd455f9ade157a13bc4ab04ed15ee3be82cf0f41157e47883bf0cb114ce5b88b3d08322e1227fc9dd115e21f2243c4871bcd0e9e5f98c7301660e9a0dec06900ca06f2200c3eb0d4a10042f044db910220a2162c26f05890ea61d4897a891709ec2af4481845e1832223c0c3018225120c4cd03031102ee05d866f0cc510ee22b848a8803057413c824687bf0fb426241ed897a07b21abc38508010d061158664814f0d04053429d811e0a7217fc32519250bee2748dd2856f13ac01c803b02450a7e1d78712853b0244379424b9a5e2e32123cc5b088e244210dc9f50e690826227840a840b020402483008303012414f413998ca2a542e0404d80fe0132098c15d1aed04461bb83e501e503b61cf8b7e80ef01dc09c842305f6114409881110bae0814104874d097a03b40c0861c8413175c030843b0e9212f43c38481030302e41c482091ab20602102c5dd05260ec46e8829d0bc6008a0c0c2050e9a03b40c0861c840b018421d874909021e1c0c0c4bd0712334a098c07700c2108c09c81811bc2135409884510222081415b8bcf04f2086c123824b00c7018c422421b89aa018409c8131084606042288111040a33a45e782791bc205fc17f82290ebe1d643a8875504361d5a17fc72b0e6a1cbc393872d04370b3c2c942059956086427f4131827201dc030821b046211441ef82ff179e060413c82051182263c098420580c212dc09c853309b616ec2dc85710af608143a086110efe28f43c0421b80c204e403b823108a20f7c6f08181179e086c46082470cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x25404b8a771656246c2388515034a1544599826f082601dc21f406d8e0e0aec5978359166a0bac0368b2b013229dc04d8b2f166a0bac383831103830f34465409b960e15ac2b485130a360d7437a406d80da070415f809a8e8f009c02b855b0a26322c49e8a8b01de2cdc55c80a11a4e0d3c2e58b5d165d1cde2388b3a8e3f043457f435d960e009c02b8c8b127a2a2c59b835d1a4d1c6e15e8a768e1304ac5834707960e1c160958b388e070b8c17386fe8dfb1bf455c46ff85b22cca37ec109021a033e0678afe8df7349c56b46f7951603bc1ad8d2715711bd66338ab88d1f25b44b584f285fb020c17e453b80c214ea0bcc0ef02f118463478729016a184215cc2b905b91b7e36f88b48ddf04ec32146e98f662e1236fc22910c5175e2ed85ea8b472a945bd8a7d0bae009c03a44fd96f627fc5bb8c6d154912e61dd85a309f9107625c841d18311b660078df48d9b135410bc0610ace085a365c46b06251b0e4a2881c861b0c341f046c182da37dc4e746ab80ee2eca2bdc0a70af5160619083bf0b01190e1c3864284cf2f3c15d82668d170574053426b814209ac5fc40a38246047c0518dea8d0b0e841b6462d809601146e9411d87623614193811c8bab2e041a5437993060b1a1b2c37907760c742ea435f8732284a0a6c36506be0532075c2e50621039e530862d01d6039c0788a6481d718b40758a5c8cfb0df41c087828c971d1406b8790809b030c02641eb873207aa2afc46f0abd180e05d845b0c05081e5e0817d181a081a0b3c1670c9628aa32fc293088e1022207c39b17f90fc625984a909460fc42074477878a24244698afa881f134c5d884770045059e22883f302ce103a325c4a90cbe167a321c99317ea2fca0c8c191012502c60f180b08ae7262c4cb8279059a15ca31ac9a517ea1bd20b0c71d02c21cda170c2dd086a0b842c285028c171cd40b0871a8c03180430546318f922fac06e427384e60b7a315c38f0aae188e061829515f9185e6258821046e1b7a14dc1570c95013614d804c8c0b2f7439a460182c218322fec3bf1bad17ee40c873481630cac05845578e9e155a2edc5671b45174e4d88235028116ae0a787f68a130a3c17c44418a12110458b89048b0f26d404183b3023e028c2298dad0601159e26a85668b0b0f4c3174567843209622a0c02119b113d60ae84f488af115c2d588948a4f05b405342af89aa0fec4d8421b9b4601dc10d4277855e09da26cc3ab196d086e1fa8c650b82086c22986c5152a330410d8453031112f63638855108a216c1c28d05142a042c4c9421b80ee136410d8527097a0fdc0ae8bb7046e0fac3744527846e1b2a26cc727043701dc26c823707ee057425b821a89eb2ed439a44d9896e0fdc0ae807718ca2edc2dd848907d616642a085830e6a1b342028cf5025e09e405986ef02a2351c37e86f70e0a2d0c1728ac287df0fbc6e943f7814e29421d1c3bf07450cee13d833a848b09142fd425787ee095a144c325051111d64b884e087af0e041eb420b8646082a1e8c08f09e90dce25f8b5e847304242fe41db876a0f42044c601011106760ec81db0e75029e03b819d00d2029c23a8239090e0d8c1b98c650b82141c246cd4518bd121e1148758847331f42438c650b82141c1148238890f08a4445447588ea32ac0538c650b760674243848d025e0dca246c789156a1e2a243c0a7033a01a411488ad156a22aa053c475084611340e680a71696335407f823b1a062eca053c48d08ea108c0ce80a7096e121a246c19d00d229b2243c2290c8511d6169819c88771784447437398ca16e45d784b70ef61de44cd81371af904be2cc812e85a708dc145c2290d150a1e1148750848b08dc52b419d80ee067463285bb0b8216646098507050e091439a8bdd0bc200dc145832f06e620cc41b8d7d08b20ee41698d9086e731942dd859917ba304c1f585c10a0e0dcc39b428b98ca16ec2cc85c10a0e10ec3934245850e108c0ce824518ca16ec2c18599075a11d4145873517ba2ad413c838d127e21341da85db0c5511d61438757106d0a2e63285bb0b321cd431a828a850f108c143819c8887340c5c540a7839a029c12d443b8c6a10ec6a2883c831307340c4443b90b60d5c422424598ca170428385bb0b320a1c39a83eb17ba09146098cc106e711642214287839a113463285c103121cd2122c6b7045a203a0cec077084606741228069106a1cd455a885d089a07346228b4b029e214c66a82cf06e50676034883518ca16ec2b8883f033a216440d88530ba6282c1728c72833b0914034819d0eae2172122c0690d8108e64518d451155075e6a28734833b0eb42ef844d07c233445e2893682831c5c21e871c825f09ec24340ed84f61012053c23b0a4d02962b18239193901a603486cf08e901a614384750ea605040528069014e01dc26a846100aa067410e856680d3050423a8451014e01dc0348a1107e610ec0e081d680d311d405284d5014e050403b812f09660a5c0348b9901da25120a0c475014e029409784b309aa371c2c38169093a050412280f28283029c23a858702d2371c052812f00ee12cc26a80ed893a050410e80d901d911de06c894883af06540dc40a788ea029426a8477025e2e64228821d03ae029a23bc605050d11d6052823087df01043814287814a2942122c0d90283) (ReplayFast.packedGroup 6 0xb60168ab900b62cbc01a8005166600bc598826501360f341ce8b3505ca0c442b5855b0aa62cec2d8827f08260fec03588b10631016e0028b33005e2cc4132802d1572026c00182c114ee2cec014805b0bba143c61382a5178a105202fc02f165e00145998b3505ca2cc459d805f062615ac2ad85b11ac6105202fc5dd000611ac5e28b3c805f0014599809b05760d645978b35057e29dc06383cd04c500160168ab9160e00bc0028a92805f00bc5838ca9060a1c12017c2f505e60252004c02d15720016089800914ee00140398b34801300140168ab9019a2cd4017800316760b045838b3707aa00242358471167a2cac4a18b3302160752004cb35000a00b455c8b07005e040402f80ce800b2cd459785c90a3a14842ad809b0fde29dc0168ab9005e043459b80050666027405e806d0b9214742a9855b0a320bac07582610b9616c413f80090986057c21b81dd0b2d02760168ab9013a027c56b8aff184637b40e08b30800b172428e8521005e03c400280be821b172428e8521066a16fc00280f0819b2cd40168ab9005e026c0668b37021a2cbc19a85c901e2147400289c6821b03342348b35005a2ae401780cf05c60b9c59982690aca2cd459b84690136000c59c83cf1bc6251c53b4101805a2ae401780cf05ce2ccc171812b0aca2ce2066c469166a00b455c802f019a2cbc075c2eb019d03361608469166a00b455c802f013629dc3f78b2f19161e7428b82e305ce1524599826b190a2c1a039cb07005a2ae40898072818f321c64880ea805b04340668115018e00b4080899d01910336066811506d20b22066c71b166a033454987030136322c28b8549005a0f3418840cd81360af453b8501018e2cd400189af005a0f340664115805a0694063c0c706a22a4a086c125160d0336171831080e701cc38240c786d2031c5978109005a29dc1e68b351676009c04d879d19160b8c17385171666152460e8b3d08d60c5a063c0c715ae042408680330136000c3ce858b14ed00b659a802d022a0a0459b402d80062c1c016858b06b900b659a8b0704de2cbc0248a77019a045c0168a92822f026c00189af05c6140418840cd94ee2cd45838709167209bc5978109022e01ce04d80271916144428d807313da0b8c289402d805a026c066871f0bfd09be137836914ed09be08a827900ae0b2a131c3090785045659a800304c6045404d826f165e2c1c08487ef022f045c549426f960e049c0508ad684d737a459c4115819200b6135802d09ca09bc151829316762cdc59a809b022a354c58383d50cee19e421c867e822b00b4137811505450c66329865708721952151cb37166a026c59782c305b22ccc172865105030f54583426f8bee09aa016cb35065e000c1a1833f165e0e3c15182e3005a098e2d48a7680d710e4336402d8136275c4ec802d190e144428b85390a92179c13e82811662097c1318b33167601ac13786cb07fe2cf458e841f084a2fe2151c343165e2cd4197809b06322cc4130836106d229dc01682a3190d0da600185a886c30d0c597800305d62a4c4d78351960e045e08b8125824a2bfa18cc39b06862cbc59d831905ca1bfa18cc09b00ee195a151cc370a2109ae04d83c50cce2ce20ffc5db11a506961cc80c88137026c58341158006251a050c0a116b9042e0cb8c6c80ab015432c40cf944a01ca04dc003013629dc0678ad701c616a455c40f185d61552067cb3b019e026c53b80f102162cd2078c09b14ee000c59b80f10b162ae2085cded069e308c1608a8116622cbc59c85cb07a6156c2b586a7190a0c44595846b05ca2cf44a18b32819f026c53b8003022a2ae40788b370e7a0b045978aff1572042c4f48b39166a0f4c067814f1525045604d8a770006162a086c2eb1669026e02b80f5166e026c38240db98ee2402067c2eb1af21722036c2bf1661017e17382691665000e02f8003018e01b456b40c7824e2c1a036c1ff0156036a02fcb0702522cb2001c06d1526017c59b800314ee2c1c07a8b3507aa025c59580c70e6e378a063c0cf018e2cbc583800314ee1c1c04689d713b200a40158ab9163a049c56b836906c209aa067cd870e0d031e02f800304f20b2a036c06d160d02564eb89d909e501b60018a77004e017c59b8707166a24f4288851b00da2cbc2a881a480db000c53b805f166e009c49e85110a362cd417585c918ce1bf2001c09515262c1c0018109022604340678ab8800702545498b3500062cbc175805f166e2c1c1ea80991656172428f85490e6e0c62001c003057a2cc2001c0951526017c59b8707166a01b45978551166a2c1c04a8a9300be2cdc2e7856b0ad2156c28d8c671572031c00182a3069e0d4437d40c7812a2a4c0d28b0680db2c1c04a8a93166a0bac01985cf0ad615a42ad85530a3637942f38cc300e62b5c1978ab90212031a02fcb3500be2a4c036809916562c1c08a8b2f05d600cc59d8471062615a428d81a4822b0b04036c05f00da2cc43838115160d07061a785ca822b2a4c53b8b350e8e10fc04d856b022a2cbc0e083110aa30b8c17385139bd22cca0d2cc670dfa01ca08ac1150fdd017e383809514ee026c02f8b350e0e2c1c21f808f0a2e15240d28317079a0f2221fc35b06bb049c56b41a5812e2cac39b8b3481372c1c37b8a7680db1c1c59a82bb06b22cbc59d806d1526)) (q (ReplayFast.packedGroup 6 0x7d20c7ca6915b20af420c8ae8831736d42704169827602b20b3c73500ee17820b0c611016e02e4343415f8c7e053630682290c1d04c62b68d72802f003400b412d816e1bba055c29302cd01b6055806c824b01cc433411b897e0f5a08bc38d04150456107823b0a7504360308c648217121c3974101864618aa078c9e31739022e22c84b8810f2ea45f4407580ea0e6c1984075810e01d4324408780ee021c53884a3089222dc12240878116021c30640df8892197a045c24501be0a3c4c5808a81bf0f741bb84dd0b761664306868b0bc2191a03ac39900ea19ec1bb838f0cd231642dc8baf1b2a19c2067c33d0c1901d61bb8077071e01d433584b709ae16e45d783bd1a6d01d61bb84b700ee135c2dc8baf0a8a16ec2c180750ce9026e34585e081170d2430640878452191203ac37f18ea0edc190812d0dcd01be22c873480db07cc06f404380da033c4ca80f117a20f3455583e3073a010c045807500de1aa4551406f80da033c4ca80f117a20f3455583e3073a010c0458075013601b4067899501e22f441e68aab07c60e740218075072601ba03ac077161a04ac5c1404388d2065c0e780c900ea01a403b8043026613f469585a280eb03240cb84690bd62afc2ee8169001a007c0438bc105be026c52f8abd004e0b9c03a40f1819e0f8c1ce80f111f20872078c0cf07c60e745e88aab019203c4080838280df1be43f8806f0bc5040603b8ab702562b22078c3410ac5033e07880cf0892361c5d540f18782033c3cc84491756120c04c845e819f2634224847b000a117c06740eb8c5208d431e406d852233a451d806d0cc1033e0488466819b37dc4e240c78c02186205fc3b308a60bf205ecd2f1ac23222056c381077626aa04fc3b112f502765588cb4813717ac3404095860e2a22039c0ad01362114039809508aa17ec04f8279131e355c426409580ee31942dc8baf0b76160c40f8855013621142de85f5171634c41da880b10b6213404e82cd17a602544978987075a03ec6b3409f80e611445e785fa813b01cc22884b30d5608ec07f8da1012b1b1c25b809b108a215466d863a80e7025404e884d013621141bd8c590b7615c4039885b0176269204ac09b108a0274426837b10ba31642dd857119fe20dc25d809480e70274426809b108a0dec42e8c590b7615c467f8837075618ec52586c717a20ed40398854813b133c04e885b10ba026c422863b11d228ec41b409d813a01dc04d8845070a217426e85bb182616641ab88370e6a0fac2f08bdd02ba09e437082470fcd027604d8845070a0f3442e856700c20d5c26e88370b76170c2b885831826162404e809f04f21cd41f5870f048e12f204fc09b108a0e1442e856700c22ee204ec09b108a0e1442e856700c213d204dccc1013621741d8809d12f6213204ec09d10b61c3c5b58de10bf5026e04d809d10b6027c05e884d0ace0184053815d0ee21cd205ec09f0ace018404e885b0c760e2c26e85bb0b3232cc13c8604813f027442d882b013e213431d813d07160abc26e85c30b120f641da8cb305de09e46088860813f20ac04e885b0c7604f42398854813b02743b7809f10ba0e3413c84b701531cd403b86a4813f0ea43b7809d813612dc04e885d0bb6018431b80a702621cd204ecbfb0b76304c04d873501521f144308de10159026e660807718ca16ec6098599096e1cd404d885d0bc210040b0409b99e61c3a04acc130b3201dc39a8401015901ce2b8858314520e94337406d932a04cc2248c3f1ad609c41bc405b863e0e9a017c05b13e100b64db889480131ec43d7875b0e2e062c3d640058bba00b4017829705820af400485b30966251c04c8219043a005c00284f107ca096c4e08684805f00243308c2f0b6601a411f402d801200bc016840d1aa20fcc0c1402d805e053c01680090cc201a42d982970582251c04c8be3193e01b4278825d07ca101c5ab8b211692068454b406d8816312458883f1030900be0a7802d0012198403485b30f7e00bc5e08947082230bc278897b0076028c2f586a90d4100be36f808f08c6017c3be82bd05b22a72016c0091a960a5c0178bc0801300f41288009007a00b42648bc080d7076c18a8b16805b0024016802f81322652016c009005e00f44a283cb03a62652004c02f007a2f04046894500e61024278897b09d20f2c0c786c302fa1efc04784630266053c2d984b300d60b0c1f282ad05b2008c0a680a3001201dc2fc802c8013242404d8009174101ae04a802f007a2f04046894500e61024278897b0796063c361817d0f7e023c2318133029e16cc15f839313d6048c0368909013601ac5d0409b92121df43d5869f0e020c3c09d868280db0d3c03b806d013601dc20484f10246180c562841b1575026e5c48b93154e2d845a9819b0ab10256017803d178202344a283cb02fa1efc3b64073805e00f45e0808d128a0f2c1498dad029e301c08d83f4802f005c00e879280bf017c001406d968a2e8420d8b8e80d72d1c20c8b9080bf2dbc299405b88b611643da4035953a1df2017c14f026600740ca8c9b114100b61f18440801301dc1c140058822102c14b8947011a2512001cb07025600b459b8b3500062ce40048a9300ca2f1459e802f166200145998265167611ac4ea855b0ad63282017c00300ca0c24049402d9672016c016843f00bd) (q (ReplayFast.packedGroup 6 0x32cc2fb815100160e3c0df89150542344410c815e806b085401a4023811e162a00cc00b0bee13ac6998d2b049a03fa005c32309a60114073800b0bee0e3c00c82850046128c10182df01fe134c024837506e20c24062859a8093012c26980d9021207dc1034023801612d402280e70032134c1918bcc803334cc0a88cb309d6011c5ff87f5071e0c8c5d682a88017039c02284d3064612d400580230032019437282fb095d008e005808119660a1419186230122030402f804909a612d401180a3140e054c10e84e90c0e088a051c05f0092011426982491b550206048838f064602041a28a490145020604885f709a60c8c25a84f109d60202048c38f0bee039c02284d3064612d44bc80b502a220446c284f109d60a5405881bd0da2030a02fc38f0bee039c02284d3064612d4005809117fe017c4bc80b51b0a13c4061405f8646134c048800b01ce01145ff87f5071e017c1b885b7056203166cb83c680bf12d404884d30bee011413983230016039c5ff86e50fea04040ab8c7902aa0ec40248c0f1b4e017c158809280bf17dc053805e81230e3c02284d3064613a425184eb037a080c1a28a490146030466881911ad2162c084400b871e17dc02284d3064612d415482b505de036400584a30406357c38680ff01ee30342c5400b871e0c8c15480d90bee011426984b513ba3104089800b020213fc52484f10101002e1c7832305520364177800b0122031426583c6822725e40a884f1052a06f4011405f88c21b7c02f87b90af60872084c0f704d22e8a040c08107dd03de11189c101fd039e2698981052632cc073879b022d039e1498cb3130217dc02280e717fe0fcc22883ee81cf13ac4bd40a381460312061c3f908f20206007829a80930e442698504808b012402281e303c20e3c0a88cb302120312024c04503c607840408c61018a039c5504045808a07840f188e3052607840f18045041a031407b8978808b0784040804900960114316810909e20e4409180c281030c8c229808111c2011c6e941098646292427883b10c5a25fc29883ee81ef13c40b881bc81cf078c60340c387ee185a05ac28502a102c60518c250161028e006801d0146320c06440a394b6032414783f71a22185a04ac0b90299021e63f825c80e325744af84f280db077c3e040339ac201b425740318192009e0a780a28003082c0a68001004e00cc1c0803109b21afa018c0710e5a01c4000868717fa1c84013820b0a6e1ccc23a873107d20c8401883bf17e21c8a038cbfd0416009c29b803108ea0004038823703b21a5c34c868d0d261a6c1f482cf0b0101c60008bfd0d6100ce01980c3004e021c00086f10db2082c1a78bfd1a5e053429b818500e21c8439980d715b203dc0cd82df15d9021e3b484a517c900ce019820b004e0534043824501ae2ff41a78aad016a2b34073813b0226053c04a872e81ef106420b8ae9026a2bda061c00107e9021e000807985161a1a013c14d00020584064820b069e2ff401380710e42035c0708aac80e300041694027829a0004105837d137500060a6820b0002009c6cb867c804f082c0a680010702042c1d883e48003000423a80010a5a05341058bfd004e1c8439980d7030e141424e803315ea01c456c8aad0832105c6778ae915ee0c2c2ce407195ea2b340598dc101de053c0c7850d024500ce105834f17fa0382013c10f17fa082c000852d006205340ce80268063130c2638748804f02e465a85790a86079c2b68229063a0fec2478145004e035c39d4027846a02e465a85790a86079c292816501ed00060ed8001050e1c9a000c0270002030c08e4001804e000401881db04a205345fe820b069e03842968505093a070401980471bd601040e7403381ce053c4a38a8915ca0ba43318aea804f00040188bfd04160d3c070852d029a009c0198dad01ce07044a3403384a22ff4105834f01c226142968187041a2d2c0b68505094212742ab8c1702b5009e000803117fa082c1a780e1004e32c461040278a5a0534065802701cd00c60ed852d041a0074006801f17be0894165802783822f02000c20b069e2ff407082510212139c127807104aa2b74043800115a200c40a78a69023206b40e48ada8003093c5fe84e704a2095456e8001032e04242da8a69023206d411d4001832e2b740848079151200c456885ad15b230ec0e280010066009c29e8ae50a5e05ec0c78af480632a240188adc810f0944043836280e30d8c1288071010f05b45688d9715de0c3c317407184b609444c28109029a065c0e581af04c22b44043873102c604640d981a915122b6c03881431919058e0a689470b522c6455680b90f09021e12d81cb048a09440a6820b02c6053c4a385a915122c64572891704f60ba43c080870059058e128814d130a096c1308ad1039606bc0cb8109023206cc0d48a8915b601c40a1851d0a3214a429a8162823305340738251130a076c45b85c719de060408c8ae515120ba45178aea84c3072c65785b50362039c45b89ea835f00945e08a690056009c56881af15110946105814d01ae09165fe8dcd0e4108ee65f8a8883b712c40ed8ce10845082e68881f58e5608a43aa41dd91e6122419d41db893614120e7ccef059606046d686130815070604781d11135069665789ea83430e041b9419b98661cd20cac3471556) (ReplayFast.packedGroup 6 0xac39c802d005e004c4b1402f896a000c24884b1092e0af41b580f280571b34529402989de0f82012c00d13f2288c1948053142d005625a80c88007000c006832880270dec03340038026003400a8413005e000c49089e713a6310c614850f001a12cc25a8c8f00ba270c0128029195e032c4ad4003805e00542098013001a12cc276802b02da32bc0cb8d09001e04fc023800313be05ec2978c290a7a143c0e2824f0095000e00684ed096605b4684800f032e32bc1b184ef096a11c4001824f00e2017401480cb0d1d01c628a853f0389000e25884ed001a12cc0b68d09027e003c65784130096143c614817b043a000a025c4b500ba00a40658df8808f01c41b1402f805e06ac0a5891f0096011c01284b302da065c1b1808900e2025c4a5805d01e2145429f8c68812f11c451a891b0a22146c480894e811300345008921128227f406d891a805f00542098013001a00ac49089c3005e274a015c363005601c64968471126900ae00983630056277c23889e4805700541b180710056104c376879680e3272423889ce805f25d43cb4015896212cc3d9802e8027003425984b109da05dc03887b3140e28245268013002a273c0dc8df70e3a1c6438b846f0839005600684b309da052400a40138966065c0b6801280e301c449a80710112025c259823102da104c68b8455149a28fc07a89cf014e00ac17182a716d6307a044c08900e210a45268a5908de0d8a04bc071126a01c451f80710826003427682c7012e06fc4e782f100560174522856119310226038800d141101c603884b1001a086463f821c80e300344fc841300e20d8c2368471149e10a451c82c70112025e025818c8113003425984b109da2724015892714860bc44a581bf034605046fb4071925a014e238836280a312cc24a8491096210ac3d940159a1205b2009c9f7033e273a006c5ef0026003403b8a22801b004c258821900c226fc06684b1043207a400a84ef096613b40fd80dd1a4e27940068caf0d1e2f644e781791269004e2588053096601446fb8013012601c43d980e480e3014c00a84ef096212d41598d17061a1ab2028c4b1029a005427784b500a20ddc1f285ec80a301c400984b1029a014c00a84ef0966124c25a84ed0126025c0448caf0b6a27ac47d80dd00a217ac09b4097802a13bc25984b1096a273c4e587b3073e0acc1868d1680e3014c258801509de12cc25a816d03aa25345e3811115f20c341cf89ca80a712c400a84ef096612d40478099012e044403881d10396014c050814d1bee26a448e80a301de349c4ac40a1896213bc25984ed014e0c0409580c70ba613bc2768935137e294c07780e90d1e02844c4412b8962273c10b89c480e3026400a814d096208744d6872501de01c46938df8823b12c43be405389661714439816c802b014c08e8014814712cc25a80ef01d225440d2897680e3028c4be40538256014c0fd8071137e03364c4814d09de13b407480e3126a2f5c34740718256014c0fd84b3096201840a68071002605b46fb89a912ee03a4071891d17ae2562038c4b1025612cc0308da51361014e00a812b1b4613bc2598495096212d42768a2300c2033400981cb13621e3415a8d4f029a02e403880c919de014c4cb80310dd5033625984b102da033209bc90f01d22552095c015092a04ac6158d48825712c410c814d124a26b427784ed01de03a403882a112f9047624a8d4880a312c425a89890162254200ac015096612c43d98051002a039207ac4b309621b02072c4b108c2242452c40a38d6a2492028c01500ee00be230802f14b100562ee801500a21b8c14e80a31901014625a80150132162c00984ef096612c40b680510582053c6bd81d30a4e37dc09189cf01622562028c0150132014200ecdf712b1005600a801c81470c2c57c401d8962004c27784b302da2534392821d018e169c4d680e901ea04f44be8a1b0c5e0d6c1f04015896212cc009816d002a124424c801d01ca028c6fb891d138a09544d4820f01ea272c1ad812b13990396009801d096605b403089cf0026007425a80e504421ca2072c061002612cc063838901ca16f409b88da81cb115457c401d896212cc0b68219138a159c6fb40158026005450184b3096a061c0c1800f003a032c072891d124a031c0fd89131aaa2462072c01301ca018408e40e5802612cc2588df7014627144ac80ef01ca07ec4b9411d8966288c4e781fb0a16031a00ac015030504661c38572822f02dc31a411394e62c0c0748ad28213042c3b5806113f60d5c30a4101911208a441740eb81d6108a07bc001121903ae47c8da281cf043411485b9046e1b541aa86d681b315146a28830818b113c6e440c389a2119421540b5816a1aba060ccf7102902d611482350fb902c62f580610bad022e187808a814703ac24088f90c9d0246041891681030e74000405f827a264a024c22b0e4501164b3895b08de25ba01acae3024e2c3200cc00b00320bbc0e383d1078d006600c80350016008e6d185670c2d006600c8b4b006a002c6d1856700460a4c484846104321ba201ac38f0016000452040239b460e3c68880230016086431982ca8047002c0248a41001617dc0a88cb3008a01241c786f1006a0b642b282db145e008c1b640358b9a0fdc01a4049808a05441c781cb0b520b2a022cd3309e2)))) (q (q (ReplayFast.packedGroup 6 0xd43fb82f6806b05bc17f8035051201d41bb832504be004400d8021000a00f400b84d9051e17dc17184e905ea00fc3d982c704e201041e28037164e2e0c586858516f500de19781fd0c361a7401b827d0a9e153434e83c5000e00e431781930772282c5cb859305a9010600184e91be601ec049403f8006004400f801b04ee13fa01ac005051e1fdc17c4005807a005c26c803f0bee0a3c0a782f9127600445e088cb05fe349c1d7827517a6031430e80c30f6600d4002861e807f053c0478bc108ba0fd201ec40f046100e61e2816d11a637dc0894017802e00e401d814f1782187448140398006005c14785f705960b1c19f8bd30616016427d850908620194020841f08c622bc6208200802f000c14783af0bee0d2c17f849f094a12b46b684fb0a12053c1638b730269004e0268c1b0db5003e69380dd064e0d2a002cc7b000a04342e1852300c2053c00780a70c3a17dc00b8bc1011e2aac1e4890300060a3c0a783af060213a45de8aab0c3a004c65d8057010e096c0f781f9182e1b74085814d0952151c64482bf0166066407c87e500720f4c32e8ba680732e3c5a28b871742168459440178006053c00780a70bee0ebc147801300c200ec01c834d06be0d2c38a82bf078a127c25484ad0a1235b4215863118de041c5474013829e114c14f400f8b6a2ef4555803d021a16e45d785c10a0e018426a80130e5e003c160838f008a23e4092801702e2052c03e803e808b05b445084c90d86049401fc0d90e69004e555803d029e00141148759001e0b041c7801302da05ac1f9840909e231bc1fa4013826605f401e8bbd029e004c00bc451126206ea009c54114422ec412d81f918de039a007c5b51556023c030800f079201aa007c00309a617dc19180190a4e30246964005800a003c1148aab029a0e2c3ac400f801e0ddc0a684570712365c4dd400f84520016002814f032a0c8c195860d1bd61a4448b8389137500160018195000a134c0098377021a16e45d78017055a0ad415e8767008e00fc00784af03e207cc02287ec801f053c0ca84d306ee018425583f9001e05640aa8bd9033206dc31383e3076a0d9c08a403f8bee32cc1fb401780062ef40ca800509a6004c1bb801706e200fc0f981470006003c161827904da0fe40ac86f317b2053c08685bb0b3201840cc81b70c0a1f42007c00f00220fe2022c3b50089011e00185b5011a013a022c1950e6a18341c4838b0e5e28ac62384f708aa35c4420403f8006134c32084ae802706541bb8003094a128c2538045093600fc009870d01fe0ac40fb8bbf078e0dba009c01317a630d45e483a10b69011600182bd179218e4386403f829e13ac274830109d631bc1fb403989d613a415b803f00720c041fb4031800613ca017c0031a3e05ca015c3ad08a602440418aa1040a36fc0b88dd2804b07342268443000f00942d9800680530c740988cb4800f0094003839d09ce001c012839d0002363c10940078056001c424872f0c1a200c0ef8814800f00ac003822910dd001e012800700020e6c3c7832d098200940008377005200b433880d7013900a60148d41029900a632d81df1125001e01583c50052009400388c3118e20a443b83bb0c9a0e0406b8bef13f60ec41cd824b15e500ae01480250056138c326402b805200bc018802b0776231a018c02900620092017c029004a00bc018c4e3118500be01480250056231c414802f195a2092017c381097e035404e402b89c60092014c22f19f1009601280c1004a089c26d4025816a00940158229005100ae00e88568053215c03b8025156a2272012c8f910aa08a444f401d8e6a01dc55a401580222f62009cd2b0cc5003622882670001001e00382290d79001e36b82371029000e0098377000e000c00684ef096612c425a84ed092e0054018847f003a0d3c15480670f661a3a00ec4ef096a004c2588110802b13bc00184b50062001c00684ed08fa004c25984b1002a1ecc52c8a09149a1a3c23780bb00aa132c19b401589de000c25a8031029e001c00684ed08fa004c2598495092212c46a7842d1bda0cdc070817d024201140fd89c5037e0292009c007001a13b423e8015000e0034009801d14a9004e00184b3092a13b416080251bde004c0b6402580060b040038029004a2962014c00700060afc0284025800600345048a4d08de090c4e78a35149a003450484ef09da0c040df894f05d6068c3f44015800e0034276847d002a001c52a800d003b2814529846d06c5005600a80071a2e0034276847d096612c43d98989024e26fa00ac2bf0005001e00184b309da001c01e816d123e004e0a581ba800f001c001800d09de12cc25884ed00260b040a781bf060237dc312811c8027004c00a8067069e02cc00384b1096a17ac0798003029e245a00ac0070006003425984b109da272c6fb814f037d004e00184ef096a00c4276800d002606fc00384b309620072003c455000e0ed42de80250962085a003c007096a000c27780268027053c0014007802a00a4001800d09de12c425a84ed00260ddc15f839f09063204068802b12b625544b4896712ca1a3c1e9800708e2018439781ed10f500ae25884b5016222940168cc70e5d004e012801500521154009802b005e26e409488da805f12d419a8739005900ae00a84ef09da1b343474013896a) (q (ReplayFast.packedGroup 6 0x74343800501021cbc306801f8032045c395401d800a1834006801910761ae4040872f02d21cd200cc02100090056002800109be340434a4009800a00340008007073a00841e28019019200542818df105a203f40044015800a13ac274800109c60b040a78301049a03fc12d801505bd0066275800d004e001427584e30042092c0038001073a0f14006850305ae006416e80e305a233bc00e89570b290076275893b05be0c0c64a8c6e801b00340024019877e0ee4334400f81ee001601d802d00090026004814c801b0e6c000400b89c60032002c00500620492002c005006a001c234800f001600640178025003a26c42454005800e00e4011801f0e5e001401781190299006601a8469001e002c012801d07d6006401b83a3000d00ae2bb8006801f00f40038451024a00ac39780390046003a018c8f90066089c018402b804a169401a802b19e600fa015c00b0b4a00d42348031045a00ac4d880be807f00ac012803f005e04b40a6403f8b4a001401a403d807a23e401d402d845200b2005c00b10bd00f600588868077002c11f40398016185a01bc00b109d00d600588388067002c416403180162082017c00b108d00b600587628057002c36440258016317445c401d80de0492009c31f000d002e005801d14da007416985af002600ac00e8025070a043a012c013005a00941b1402d80ee004c00e84dd0b86162411483db0ea100ae00e8013079a16bc04f8077068e13742e18589045217a43a880df07b60d8a00ec01d000a00ac00e85e50e26037c1b1807718ca17042838013091a1c9a015c00b0e610076005873100260f34348801d0e4e00ac1b1830f1416001a015c013079a1a44012cbfb0b722ebc6d180250845007638885af0d0d006e03c82370e21004e6d1800b00261cc43978043003a0d8a009cda30452108c16980170eb1002e2ed8061021a16ec2cc802f001600ac1fb400b8bb604342dd859900c2004c21183b1006a002c0b38403016600c40da8122801700b4256815d094a127c017801b0bb60184003800b09aa00cc21982cf043a2dda01ac02d094a22dc0094031805a004c19183b10bb604342dd85830b320184003831b0bc210140b38279080608bc0598d47006621fc46483b711b900b62ed8da3021a16ec2cc8061002600bc053815d080a09e40168afd02ce02cc201402d80c204342dd8599005e029c015c15d0bc21b12005c02d0ace04342dd8599001610f401780a702ba1784018400b8026108c005802b00462d2a015c02f00562242005c21b00c200bc1fb815d021a16ec2cc85e1111e001c10d810d0b76160c0098423001600bc11488310bfa1ada009c0130bb500b60178614802700bc01680130c2a04342dd859900c223cc2428034802700b408685bb0ae21664030801303ba09ec47980ed090a07940544013805e029c0178061021a16ec2cc801302ba10ea019c02f014d004e0168013021a16e45d785bb182600bc01984b7006a00dc11388bd1336087c2224037844e22ea01ac10d0b76018413d812f015100ce62e810d0b761664030802f013500b6016802f020100b60198013021a17042838061084627ec0318017005a075c08685c10a0e01840098063084600cc4fd8017005a08a46a2889680670184017810d0b7616641fb815d0bc233140b3401380c204342dd859900260574213802f006603b4030810d0b7616642f08167045e22ea019c42700c204342dd8599002605742f088428027108c01783f7084e113426a803300260874111814f056e2f640df4033805e109c1fd810880633174447402f8bb604342dd8c1300c2108c018802f0452166425b84010ebd00c6169802f8bb604342e080610846114c39a802f0312176c39a842300c2114c09c8072805f176c08685bb0b32059c0ae8c130e6a108c1f5806117ba09e41238a50805708a40394023857213ac0a78c6e802f005c67983ad0ce623e422880810046312403486648047005c2ef80ab075a19cc47d814f0571005e1d68017029e02bc48b83e50076299a00bc02317a20eb415c80170f6e177c120802b0126020412e82b3085e021c10c402b89962f4401583ad03d600bc18482c7044a2c6a017c0230482177c04940238056008c5e88d5f07d9008e6cb83ad006206cc08f800701f606c4040802b06ee0e64053885f0f1a1ef468d877c80430e5c000401f88a60eac0184003800600ca00dc00304e5005e0018c4e8027000c64b401180063382007c0031b41002611c86d301721aca002cb3f001200140114009995617dc00281ff078a001414785f7017a08645708127161500160028453053e0a3c1d785ab034d00161d785f709b20014004844b09f62f4c665816d006d00260018011000a005c26c828f075e17dc004829919d2113c60a82c5001e1754450893b1a720cfc4cc800317f210d408181750abe0d4a007c44f05320a3c1d782090e2a111c0424009800a0a3c3fb8011000a0a3c1d782f70a1213a4004800f00ca05b41fa807f0b3e305c12b400f800613441478065075e3224620802f00260fd2004c28f075e001401e801709b217dc1658075001e1ecc118816d08ee1a741b18009156a182a008c005002200d415582828023004400f801b0042001426c83af0bee112c2f8816f006f000c1e282e109e500d601a844f051900d6002828f075e) (ReplayFast.packedGroup 5 0x4c000400b804e007a001c00b03d2000a00cc0190045007e001800a803b00cc3854019861e0082005c00b005e00b400a8025006a042c01b800102fe007400f860d03be006200fc01d17de053200ec01f0452007201bc02f006a042c0168025002a0ddc0a6813d07b2163c2b880370e421d0c65a8740806f00b41bb814d027a0f642c68baf17ed00d6017810b005a00541dd81f4805f00bc016403383860d8a002c395000900c66c58004805f0e74002402d89ce0012014c5050009009e2668004804b0e6c0024001800221fa011c00110450086000882a803f00043fd401d800221a200cc0011019005e000852a802b0e5c00240138b660012008cd01000900366c78004801704140024009800a00041cd818a8007084c000c01900020d8c11488f9084100060068001021e0062000c019012a006411b801d029a000c0028019001200040098011000e002c34d85d9063e1a641ef856e8023001422880190022001c2ec831f001615bc2bc801f0eed0006002845100020ddc00a8017000e0c7c5f9800b0ade15e43d2801f8a86008a00ac015003d004e004830f000e114400c85d9063e15d42b785790aba150c67a802302ba1044367827905da1ed2004c005003e084400c8689002e0044003800b0e8a1cfc3a585d90be61d22001c005029a007400f82110026000c00b8011004a1a8c0028011003200041bb83390ae2163c0048021004e0c3c6a08772804f005c00c879100520fac3d34025800a00740018017002200640a6800106ee004c19c85710b1e0024012800500420534009801f0422009c3a1811b0e89009e002801900020ddc19c85790a86009c0ec8cf507fa22fa013c005003e084400c83ff04f633d439f4025800a008400f821100020ddc5638d2f15e2192c1ed80d30e7d00260028011002e00041bb87a307b61dd2001c005003208dc00f8211000607643444003800a00640008377029a004c19c85790a86079c0108005003e00340648019046e0004004821109be009434486090052035c1fe83e700062aba012ccd70031008e00c8cf51a26131200ec0050102001400c82290042033c00c82290eb2001400c82350452007c108801d0fae350400c401d803a006200fc00509c6096200ec229046a1f6a00cc01d0e4e03ac002873500320204397800106ee022c002873500321834000837709c6202c2be800680330064395401d800a00740088049003e02043e1872f0c1a138c036401f803a004400c881304561f2a008c02300210076002801d001a02046648d1d0e5e183422a86210032007c1b286ba803b001400c800d01021cbc306801d109a211408b86c6803b))) (q (ReplayFast.packedGroup 3 0x38c4d04007803a04f4129854b0b12017c003400f800a004c004872f0022161c007401183421caa007c009061e0064418882f027a268a006c01f004e00ca002c005001a1f52002c005001e0034400400f8012003c00687fe801f1cd425f800f09f200c440c400f86fa003c006880b00561ff2007c5d10036160c2b8805b000d002e012800b00221cbc014813d001e00540178591002d00be004823280530094005802f005200240bf80110e5e0054000803580de0d92019c377005100be004800b004a008442280110e5e04f43218006804b0094016c00d003d00960048487045e05fc00980010776267c09489a68047) (q (ReplayFast.packedGroup 2 0x6009800902fe000c016872f0002001401a8020800b000c000802d0e5e04f4001823d000a207a000c001047a204a002c0ad0e69000e0018009000e002c002872f108a0e1c00880131099001e004800b000a1cbc003817f016e0e1c00880130d75001e004800b000a003c006872f000e05fc01180118afe) (ReplayFast.packedGroup 0 0x75814d0012000400580b902fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19768 : (runProg 6 (evenMask 217) (s19768,get4 s19768 0) p19768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h20 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19768 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5318 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1381,(R Z6514 u104 104),Z1381,Z1381⟩,(R (R Z2581 u54 54) u58 58),(R Z4745 u76 76)⟩,⟨⟨Z292,(R (R Z5513 u93 93) u109 109),Z292,Z292⟩,⟨(R Z1738 u36 36),Z6884,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4891 u76 76)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5829 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1976 u104 104),(R Z7358 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3322,(R Z5034 u109 109)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6212,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2249,(R Z7765 u28 28),Z2249,Z2249⟩,Z3733,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5338 u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1450 30),(R Z6560 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2652,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z415 65),(R (R Z5564 u93 93) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1765,(R (R Z6996 u28 28) u104 104),Z1765,Z1765⟩,(R u121 Z2957 121),(R Z4921 u90 90)⟩,⟨⟨(R Z703 u94 94),Z5986,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 Z2095 57),(R Z7512 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨Z1082,Z6272,Z1082,Z1082⟩,⟨Z2310,(R (R Z7848 u104 104) u116 116),Z2310,Z2310⟩,Z3789,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5377 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u63 Z1566 63),Z6652,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2735,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z473,Z5614,Z473,Z473⟩,⟨(R u100 Z1859 100),(R Z7133 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4946 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6058,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2171,(R Z7621 u116 116),Z2171,Z2171⟩,Z3564,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1182,(R Z6348 u80 80),Z1182,Z1182⟩,Z2432,Z3862,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5409 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u1 Z1663 1),Z6744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4863 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5772,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7254 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R Z3118 u116 116) u128 128),Z4988⟩,⟨⟨Z882,Z6136,Z882,Z882⟩,⟨Z2228,(R Z7732 u116 116),Z2228,Z2228⟩,Z3663,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z6432 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z4084,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5323 u90 90) u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1390,(R Z6526 u116 116),Z1390,Z1390⟩,(R Z2607 u116 116),(R Z4749 u76 76)⟩,⟨⟨Z296,(R Z5532 u93 93),Z296,Z296⟩,⟨Z1743,Z6913,Z1743,Z1743⟩,(R u57 Z2945 57),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z652,(R Z5864 u117 117),Z652,Z652⟩,⟨(R u71 Z2021 71),(R (R Z7449 u28 28) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,(R Z5051 u117 117)⟩,⟨⟨Z1023,(R Z6226 u116 116),Z1023,Z1023⟩,⟨Z2258,(R Z7817 u116 116),Z2258,Z2258⟩,Z3739,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5344 u90 90) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6580,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2658,(R Z4782 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5569 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z7038 u80 80),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z2961 121),Z4928⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5996,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u121 Z2123 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3491,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨Z1106,(R Z6294 u80 80),Z1106,Z1106⟩,(R u126 Z2386 126),Z3806,(R (R Z5175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5382 u90 90) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z6678 u104 104),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,(R u126 Z2809 126),(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5634 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z7170 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u121 Z3046 121),(R Z4950 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6078,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2186,(R Z7633 u28 28),Z2186,Z2186⟩,Z3613,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z6382 u104 104),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R (R Z2452 u79 79) u127 127),Z3868,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5418 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1692 65),Z6760,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R Z4869 u76 76)⟩,⟨⟨Z551,(R Z5783 u117 117),Z551,Z551⟩,⟨Z1931,Z7274,Z1931,Z1931⟩,(R u126 Z3197 126),(R Z5008 u117 117)⟩,⟨⟨Z909,Z6158,Z909,Z909⟩,⟨Z2234,(R Z7742 u28 28),Z2234,Z2234⟩,Z3690,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z1341,Z6452,Z1341,Z1341⟩,(R u57 Z2509 57),(R (R (R Z4136 u20 20) u84 84) u93 93),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5330 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1427,(R Z6538 u28 28),Z1427,Z1427⟩,(R Z2612 u116 116),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z326 71),(R Z5539 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u100 Z1750 100),(R Z6957 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2949 121),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u30 Z660 30),Z5960,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z7467 u80 80),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,Z3352,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6244,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2271,(R Z7826 u104 104),Z2271,Z2271⟩,Z3760,(R (R Z5158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5364 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6596 u116 116),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2663 u116 116),(R (R Z4790 u76 76) u90 90)⟩,⟨⟨Z436,(R (R Z5577 u93 93) u117 117),Z436,Z436⟩,⟨(R u100 Z1796 100),(R Z7058 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4934⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z6016,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z2140,(R Z7590 u28 28),Z2140,Z2140⟩,Z3505,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨Z1115,(R Z6316 u80 80),Z1115,Z1115⟩,(R u126 Z2393 126),Z3833,(R (R Z5180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5390 u90 90) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1620 30),Z6690,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u126 Z2816 126),(R Z4852 u76 76)⟩,⟨⟨Z493,(R Z5730 u109 109),Z493,Z493⟩,⟨Z1888,Z7211,Z1888,Z1888⟩,(R u121 Z3059 121),(R Z4966 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6102,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2198,(R Z7685 u116 116),Z2198,Z2198⟩,Z3633,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩,⟨⟨Z1228,Z6404,Z1228,Z1228⟩,Z2461,Z3882,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5424 u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u65 Z1701 65),(R (R Z6791 u80 80) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2897,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z559,Z5799,Z559,Z559⟩,⟨Z1957,(R (R Z7285 u104 104) u116 116),Z1957,Z1957⟩,(R u126 Z3207 126),Z5018⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6172,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2239,(R Z7753 u28 28),Z2239,Z2239⟩,Z3708,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1369,Z6472,Z1369,Z1369⟩,(R u121 Z2541 121),(R Z4200 u93 93),Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5334 u90 90) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6552 u28 28) u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2623,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z366 71),(R Z5548 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1755,(R Z6990 u116 116),Z1755,Z1755⟩,(R u121 Z2953 121),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z696,(R Z5970 u80 80),Z696,Z696⟩,⟨(R (R Z2056 u8 8) u36 36),(R (R Z7486 u80 80) u116 116),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,Z3372,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z6256 u28 28),Z1077,Z1077⟩,⟨(R u100 Z2279 100),(R Z7842 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3776,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5371 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6634 u104 104),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2668,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z456,(R (R Z5582 u93 93) u117 117),Z456,Z456⟩,⟨Z1817,(R Z7097 u28 28),Z1817,Z1817⟩,(R u57 Z3020 57),(R Z4942 u90 90)⟩,⟨⟨(R u15 Z765 15),Z6040,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7594 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3545,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1124 u94 94),(R Z6334 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u63 Z2404 63),Z3858,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5397 u90 90),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6710 u116 116),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u63 Z2827 63),(R Z4859 u76 76)⟩,⟨⟨Z535,Z5759,Z535,Z535⟩,⟨(R Z1919 u109 109),Z7223,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4972 u93 93)⟩,⟨⟨(R u65 Z856 65),Z6114,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2220,(R Z7723 u104 104),Z2220,Z2220⟩,Z3644,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1239 57),(R Z6412 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z3988 u76 76) u90 90),(R Z5224 u93 93)⟩⟩,⟨⟨⟨Z287,Z5478,Z287,Z287⟩,⟨Z1712,(R Z6839 u28 28),Z1712,Z1712⟩,Z2908,(R Z4884 u76 76)⟩,⟨⟨(R Z572 u28 28),(R Z5820 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1972 u104 104),(R Z7290 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5027⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6188,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2243,(R (R Z7759 u28 28) u104 104),Z2243,Z2243⟩,Z3715,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨⟨Z1374,(R Z6494 u28 28),Z1374,Z1374⟩,(R Z2556 u117 117),(R Z4734 u76 76),(R (R Z5313 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5319 u90 90) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1384,(R Z6516 u104 104),Z1384,Z1384⟩,(R (R Z2582 u54 54) u58 58),(R Z4746 u76 76)⟩,⟨⟨Z293,(R (R Z5517 u93 93) u117 117),Z293,Z293⟩,⟨(R u100 Z1739 100),Z6885,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4901 u76 76)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5832 u109 109) u117 117),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u71 Z2016 71),(R Z7408 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326,Z5036⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z6216 u104 104),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2252,(R (R Z7766 u28 28) u116 116),Z2252,Z2252⟩,Z3735,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5341 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1455 30),(R (R Z6562 u28 28) u116 116),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2655,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5566 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R Z6998 u28 28),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u121 Z2958 121),(R Z4923 u93 93)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5988,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u121 Z2112 121),(R Z7520 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3437,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩,⟨⟨Z1088,(R Z6276 u104 104),Z1088,Z1088⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7849 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3799,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5378 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6654 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z484,(R Z5617 u109 109),Z484,Z484⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z7135 u28 28) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u57 Z3032 57),(R Z4947 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6062 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2177,Z7622,Z2177,Z2177⟩,Z3570,(R (R Z5093 u20 20) u84 84)⟩,⟨⟨Z1197,Z6358,Z1197,Z1197⟩,(R (R Z2449 u79 79) u109 109),Z3863,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5410 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u1 Z1666 1),(R Z6746 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2874 u87 87) u117 117),(R Z4865 u76 76)⟩,⟨⟨Z547,Z5776,Z547,Z547⟩,⟨Z1924,(R (R Z7255 u28 28) u116 116),Z1924,Z1924⟩,(R (R Z3119 u116 116) u128 128),Z5005⟩,⟨⟨(R Z885 u20 20),Z6138,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2230,(R Z7735 u28 28),Z2230,Z2230⟩,Z3665,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨(R u121 Z1277 121),Z6440,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5324 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1391,Z6532,Z1391,Z1391⟩,(R Z2608 u116 116),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z297,(R Z5536 u93 93),Z297,Z297⟩,⟨Z1744,(R Z6922 u28 28),Z1744,Z1744⟩,(R u57 Z2946 57),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨Z653,Z5866,Z653,Z653⟩,⟨(R u71 Z2022 71),(R (R Z7450 u28 28) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3339,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z1032,Z6232,Z1032,Z1032⟩,⟨Z2261,(R Z7821 u116 116),Z2261,Z2261⟩,Z3756,(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5349 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6584 u104 104),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2660 u116 116),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨(R u65 Z427 65),(R (R Z5573 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1792 100),(R Z7043 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2962 121),(R Z4929 u109 109)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z6008,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u121 Z2125 121),(R Z7578 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3495,(R (R (R Z5079 u20 20) u84 84) u90 90)⟩,⟨⟨Z1108,(R Z6304 u80 80),Z1108,Z1108⟩,(R u126 Z2388 126),Z3827,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5383 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6680 u104 104),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u126 Z2812 126),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5644,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z7192 u28 28) u80 80),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u121 Z3047 121),Z4955⟩,⟨⟨(R u65 Z843 65),(R Z6082 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2187,(R Z7641 u116 116),Z2187,Z2187⟩,Z3618,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨Z1222,Z6386,Z1222,Z1222⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3875,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5420 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2884,(R (R Z4872 u76 76) u117 117)⟩,⟨⟨Z553,Z5786,Z553,Z553⟩,⟨Z1937,Z7279,Z1937,Z1937⟩,(R u126 Z3198 126),Z5015⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6162 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2236,(R (R Z7743 u28 28) u104 104),Z2236,Z2236⟩,Z3691,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z6456 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2512 57),(R (R Z4150 u20 20) u84 84),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5331 u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6544 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2613,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5543 u93 93) u109 109),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u100 Z1752 100),(R Z6961 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2950 121),(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨Z663,Z5962,Z663,Z663⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z7481 u80 80) u104 104) u116 116),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,Z3353,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6248,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u100 Z2273 100),(R Z7832 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3762,(R (R Z5159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5366 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6610 u104 104),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2664 u116 116),(R (R (R Z4791 u76 76) u90 90) u109 109)⟩,⟨⟨Z440,(R Z5578 u93 93),Z440,Z440⟩,⟨(R u100 Z1797 100),(R (R Z7072 u28 28) u80 80),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z6020,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z2145,(R Z7591 u28 28),Z2145,Z2145⟩,Z3506,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨Z1118,(R Z6318 u80 80),Z1118,Z1118⟩,(R u126 Z2394 126),Z3837,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5391 u90 90) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6694 u116 116),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u126 Z2818 126),(R Z4853 u76 76)⟩,⟨⟨(R u15 Z499 15),(R Z5753 u109 109),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1893 u5 5) u39 39),Z7212,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z3060 121),(R Z4969 u93 93)⟩,⟨⟨(R u65 Z851 65),Z6108,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2207,(R Z7687 u116 116),Z2207,Z2207⟩,Z3635,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z6406,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2463,Z3883,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5427 u93 93) u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u65 Z1703 65),Z6803,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨Z561,Z5800,Z561,Z561⟩,⟨Z1959,Z7287,Z1959,Z1959⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5019⟩,⟨⟨(R Z915 u90 90),(R Z6174 u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2240,(R (R Z7754 u28 28) u104 104),Z2240,Z2240⟩,Z3710,(R (R Z5139 u20 20) u84 84)⟩,⟨⟨Z1370,(R Z6476 u104 104),Z1370,Z1370⟩,(R u121 Z2542 121),(R (R Z4260 u90 90) u93 93),(R Z5290 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5335 u90 90) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6554 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2632,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5559 u93 93) u109 109),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1756,(R Z6992 u28 28),Z1756,Z1756⟩,(R u121 Z2954 121),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5972 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z2083,(R Z7487 u80 80),Z2083,Z2083⟩,Z3373,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R u30 Z1078 30),Z6260,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2282 100),(R (R Z7844 u104 104) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3778,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5373 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1553,(R Z6636 u104 104),Z1553,Z1553⟩,Z2671,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z459,(R Z5604 u117 117),Z459,Z459⟩,⟨(R u100 Z1846 100),(R Z7105 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3021 57),(R Z4943 u90 90)⟩,⟨⟨Z771,(R Z6044 u80 80),Z771,Z771⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7595 u28 28) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3546,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1126 u94 94),(R Z6338 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u63 Z2407 63),Z3859,(R (R (R Z5187 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z5400 u90 90),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6731,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u63 Z2830 63),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5761 u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1920 u117 117),Z7234,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z859,Z6126,Z859,Z859⟩,⟨Z2222,(R Z7728 u116 116),Z2222,Z2222⟩,Z3645,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1242 57),Z6416,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2480 u46 46) u64 64),(R Z4012 u76 76),(R Z5226 u93 93)⟩⟩,⟨⟨⟨Z288,Z5491,Z288,Z288⟩,⟨Z1729,(R Z6844 u28 28),Z1729,Z1729⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z599,(R Z5821 u109 109),Z599,Z599⟩,⟨(R Z1973 u104 104),Z7291,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5031 u109 109)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z6192,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2245,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2245,Z2245⟩,Z3716,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨Z1375,Z6500,Z1375,Z1375⟩,Z2560,(R (R Z4735 u76 76) u90 90),(R Z5314 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5320 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1388,Z6518,Z1388,Z1388⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z294,(R Z5518 u93 93),Z294,Z294⟩,⟨(R u100 Z1740 100),(R Z6886 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2939 57),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5847 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u71 Z2018 71),(R (R Z7409 u80 80) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3333,(R Z5038 u117 117)⟩,⟨⟨(R Z967 u84 84),Z6220,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2254,(R (R Z7768 u28 28) u116 116),Z2254,Z2254⟩,Z3737,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5342 u90 90),Z35,Z35⟩,⟨Z1461,Z6572,Z1461,Z1461⟩,Z2656,(R Z4774 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5567 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R Z6999 u28 28) u116 116),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u121 Z2959 121),Z4924⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5990 u28 28),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u121 Z2117 121),(R Z7522 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3439,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨Z1103,Z6284,Z1103,Z1103⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7851 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3803,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5379 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6666 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5622,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7156 u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u57 Z3033 57),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u1 Z821 1),Z6068,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2183,(R (R Z7625 u104 104) u116 116),Z2183,Z2183⟩,Z3575,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z6362 u28 28),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3864,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5412 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1672 1),(R Z6749 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4866 u76 76)⟩,⟨⟨Z548,(R Z5779 u117 117),Z548,Z548⟩,⟨Z1925,Z7268,Z1925,Z1925⟩,(R Z3120 u128 128),Z5006⟩,⟨⟨(R Z887 u20 20),Z6142,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2232,(R (R Z7736 u28 28) u104 104),Z2232,Z2232⟩,Z3675,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u30 Z1305 30),(R Z6442 u116 116),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z5232 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5327 u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,(R Z6534 u28 28),Z1392,Z1392⟩,(R Z2610 u116 116),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z5537 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1746,(R (R Z6936 u28 28) u80 80),Z1746,Z1746⟩,(R u57 Z2947 57),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5869 u117 117),Z654,Z654⟩,⟨(R u71 Z2023 71),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z6236 u80 80),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2269,Z7822,Z2269,Z2269⟩,Z3758,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5350 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6588,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R Z2661 u116 116),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5574 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 Z1793 100),Z7049,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2963 121),Z4930⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z6010 u104 104),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z2131 u109 109),(R Z7588 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3498,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109)⟩,⟨⟨Z1112,(R (R Z6310 u28 28) u80 80),Z1112,Z1112⟩,(R u126 Z2390 126),Z3829,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5387 u90 90),Z87,Z87⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z6682 u104 104) u116 116),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,(R u126 Z2813 126),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R Z491 u90 90),(R Z5647 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1871,(R Z7198 u80 80),Z1871,Z1871⟩,(R u121 Z3048 121),(R Z4962 u117 117)⟩,⟨⟨(R u65 Z845 65),Z6090,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2188,(R Z7648 u28 28),Z2188,Z2188⟩,Z3620,(R (R Z5099 u20 20) u84 84)⟩,⟨⟨Z1223,Z6390,Z1223,Z1223⟩,Z2454,Z3880,(R (R Z5200 u90 90) u109 109)⟩⟩,⟨⟨⟨Z247,(R Z5421 u93 93),Z247,Z247⟩,⟨(R u65 Z1695 65),(R (R Z6783 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2885,(R Z4873 u76 76)⟩,⟨⟨Z555,(R Z5793 u109 109),Z555,Z555⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7281 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3204 126),Z5016⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6164 u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2237,(R (R Z7746 u28 28) u116 116),Z2237,Z2237⟩,Z3696,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R Z1365 u28 28),Z6460,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2518 57),(R (R Z4152 u20 20) u84 84),Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6548 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2619,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R u71 Z361 71),(R Z5544 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u100 Z1753 100),(R Z6980 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2951 121),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u30 Z666 30),Z5964,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z7483 u80 80),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3357,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6252,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2274,(R Z7838 u116 116),Z2274,Z2274⟩,Z3763,(R (R Z5162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5367 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6622 u116 116),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2665,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z452,(R Z5579 u93 93),Z452,Z452⟩,⟨(R u100 Z1799 100),(R Z7078 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4939 u90 90)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z6022 u116 116),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z2151,(R (R Z7592 u28 28) u104 104),Z2151,Z2151⟩,Z3517,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨Z1121,(R Z6328 u80 80),Z1121,Z1121⟩,Z2401,Z3840,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5394 u90 90) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1637,Z6698,Z1637,Z1637⟩,Z2825,(R Z4854 u76 76)⟩,⟨⟨(R u15 Z500 15),Z5754,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z7213 u116 116),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,Z3071,(R Z4970 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z6110 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2212,(R Z7688 u28 28),Z2212,Z2212⟩,Z3641,(R (R (R Z5106 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z6408,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2472,Z3885,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5428 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u65 Z1704 65),(R Z6804 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2900 u54 54) u64 64),(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨Z564,Z5804,Z564,Z564⟩,⟨Z1960,(R Z7288 u116 116),Z1960,Z1960⟩,(R u63 Z3231 63),Z5022⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6176 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2241,(R Z7755 u28 28),Z2241,Z2241⟩,Z3712,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z1372,Z6484,Z1372,Z1372⟩,(R u121 Z2547 121),(R Z4276 u90 90),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6556 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2635,(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1758,(R Z6993 u28 28),Z1758,Z1758⟩,(R u121 Z2955 121),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5974,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u57 Z2086 57),(R Z7491 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z1079,Z6264,Z1079,Z1079⟩,⟨(R u100 Z2285 100),(R Z7845 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3780,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5375 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u63 Z1557 63),Z6644,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2677,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z461,Z5605,Z461,Z461⟩,⟨(R u100 Z1848 100),(R Z7131 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3022 57),(R (R Z4944 u90 90) u109 109)⟩,⟨⟨Z777,Z6046,Z777,Z777⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7596 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3547,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),(R Z6340 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u63 (R u15 Z2411 15) 63),Z3860,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R Z5405 u90 90),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6733 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u63 Z2836 63),(R Z4861 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5769,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7244,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4976 u93 93)⟩,⟨⟨Z864,(R Z6130 u28 28),Z864,Z864⟩,⟨Z2224,Z7729,Z2224,Z2224⟩,Z3649,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩,⟨⟨(R u57 Z1244 57),Z6428,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2501 u104 104) u128 128),(R Z4060 u90 90),(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨Z289,(R Z5511 u93 93),Z289,Z289⟩,⟨(R Z1734 u36 36),(R (R Z6846 u28 28) u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2926 u116 116) u128 128),(R Z4886 u76 76)⟩,⟨⟨Z609,(R Z5825 u109 109),Z609,Z609⟩,⟨(R Z1974 u104 104),(R (R Z7297 u28 28) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3317,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z6194 u28 28),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2246,(R Z7763 u28 28),Z2246,Z2246⟩,Z3719,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1377,Z6502,Z1377,Z1377⟩,Z2564,(R (R Z4737 u76 76) u93 93),(R Z5316 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5322 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1389,Z6524,Z1389,Z1389⟩,Z2605,(R Z4748 u76 76)⟩,⟨⟨Z295,(R Z5519 u93 93),Z295,Z295⟩,⟨(R u100 Z1741 100),(R Z6891 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2940 57),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5850,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u71 Z2019 71),(R (R Z7413 u28 28) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335,Z5048⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6224,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2255,(R (R Z7810 u104 104) u116 116),Z2255,Z2255⟩,Z3738,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5343 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6576,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2657,(R Z4777 u76 76)⟩,⟨⟨(R u65 Z422 65),(R (R Z5568 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z7036 u116 116),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u121 Z2960 121),Z4927⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5992 u28 28),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u121 Z2119 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨Z1105,Z6292,Z1105,Z1105⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7852 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3805,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5380 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6672,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R Z488 u76 76),(R Z5625 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z7165 u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u57 Z3034 57),(R Z4949 u90 90)⟩,⟨⟨(R u1 Z823 1),Z6070,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2185,(R Z7626 u104 104),Z2185,Z2185⟩,Z3579,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z6370,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3866,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5415 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1689 65),(R Z6754 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨Z550,Z5780,Z550,Z550⟩,⟨Z1928,(R Z7270 u116 116),Z1928,Z1928⟩,(R (R Z3123 u116 116) u128 128),Z5007⟩,⟨⟨Z897,(R Z6150 u104 104),Z897,Z897⟩,⟨Z2233,(R Z7737 u28 28),Z2233,Z2233⟩,Z3689,(R (R Z5118 u20 20) u84 84)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6450,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2507,(R (R (R Z4134 u20 20) u84 84) u93 93),Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5329 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1393,(R Z6536 u28 28),Z1393,Z1393⟩,Z2611,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R u71 Z322 71),(R (R Z5538 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u100 Z1749 100),(R Z6945 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z657,Z5958,Z657,Z657⟩,⟨Z2044,(R (R Z7466 u80 80) u116 116),Z2044,Z2044⟩,Z3351,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6240,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u100 Z2270 100),(R (R Z7825 u104 104) u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3759,(R (R (R Z5157 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5363 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6592,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R Z2662 u116 116),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z5575 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1794 100),(R Z7051 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2964 121),(R Z4933 u117 117)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z6012 u104 104),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z2136,(R Z7589 u28 28),Z2136,Z2136⟩,Z3501,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨Z1114,(R (R Z6312 u28 28) u80 80),Z1114,Z1114⟩,(R u126 Z2391 126),Z3830,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5388 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1606,(R Z6686 u104 104),Z1606,Z1606⟩,(R u126 Z2815 126),(R Z4836 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5723,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1879,(R (R Z7200 u80 80) u116 116),Z1879,Z1879⟩,(R u121 Z3058 121),Z4963⟩,⟨⟨(R u65 Z847 65),(R Z6094 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2189,(R Z7683 u116 116),Z2189,Z2189⟩,Z3632,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩,⟨⟨Z1224,(R Z6394 u116 116),Z1224,Z1224⟩,Z2459,Z3881,(R Z5201 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5423 u93 93) u109 109),Z267,Z267⟩,⟨(R u65 Z1698 65),(R Z6789 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2888,(R Z4874 u76 76)⟩,⟨⟨Z557,(R Z5794 u109 109),Z557,Z557⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7283 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3205 126),(R Z5017 u117 117)⟩,⟨⟨(R Z913 u84 84),Z6166,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2238,(R (R Z7752 u28 28) u116 116),Z2238,Z2238⟩,Z3707,(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z1368,Z6468,Z1368,Z1368⟩,(R u121 Z2535 121),(R Z4192 u90 90),(R Z5277 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5333 u90 90) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6550 u28 28) u104 104),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2620,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z363 71),(R (R Z5547 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u100 Z1754 100),(R Z6982 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2952 121),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z683,Z5968,Z683,Z683⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R Z7484 u80 80) u116 116),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,Z3359,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z6254 u28 28),Z1076,Z1076⟩,⟨(R u100 Z2276 100),(R Z7840 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3775,(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5370 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6632,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2667,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z453,(R (R Z5581 u93 93) u117 117),Z453,Z453⟩,⟨Z1805,(R (R Z7080 u80 80) u116 116),Z1805,Z1805⟩,(R u63 (R u57 Z3019 57) 63),(R Z4941 u90 90)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z6032,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7593 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3519,(R (R (R Z5085 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1123 u94 94),(R (R Z6330 u80 80) u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2402,Z3854,(R (R Z5184 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5395 u90 90) u109 109),Z141,Z141⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6702 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2826,(R Z4857 u76 76)⟩,⟨⟨Z503,Z5758,Z503,Z503⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z7217 u28 28),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z6112 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2219,(R (R Z7692 u28 28) u104 104),Z2219,Z2219⟩,Z3642,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),(R Z6410 u28 28),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R (R Z2475 u46 46) u64 64),(R Z3976 u76 76),(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5435 u109 109),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1706,(R Z6808 u28 28),Z1706,Z1706⟩,(R (R Z2904 u54 54) u64 64),(R Z4883 u76 76)⟩,⟨⟨(R Z570 u28 28),Z5814,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1971 u104 104),Z7289,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5025 u117 117)⟩,⟨⟨Z917,Z6178,Z917,Z917⟩,⟨Z2242,(R (R Z7757 u28 28) u116 116),Z2242,Z2242⟩,Z3713,(R (R Z5143 u20 20) u84 84)⟩,⟨⟨Z1373,(R Z6486 u116 116),Z1373,Z1373⟩,(R u121 Z2548 121),(R Z4524 u109 109),Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5337 u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1449 30),(R Z6558 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2651,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z392 1),(R (R Z5563 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1763,(R Z6995 u28 28),Z1763,Z1763⟩,(R u121 Z2956 121),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5976,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u57 Z2089 57),(R Z7510 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u30 Z1081 30),Z6268,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2291 u76 76),(R (R Z7846 u104 104) u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3782,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5376 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u63 Z1560 63),(R Z6646 u116 116),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z462,(R Z5613 u117 117),Z462,Z462⟩,⟨(R u100 Z1853 100),(R (R Z7132 u28 28) u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4945 u90 90)⟩,⟨⟨Z811,Z6056,Z811,Z811⟩,⟨Z2166,Z7612,Z2166,Z2166⟩,Z3550,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),(R (R Z6342 u80 80) u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u63 Z2413 63),Z3861,(R (R Z5190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R Z5406 u90 90),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1659,(R Z6738 u28 28),Z1659,Z1659⟩,Z2857,(R Z4862 u76 76)⟩,⟨⟨(R Z543 u76 76),Z5771,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7253 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3107,(R Z4977 u93 93)⟩,⟨⟨Z873,(R Z6132 u28 28),Z873,Z873⟩,⟨Z2226,(R Z7730 u116 116),Z2226,Z2226⟩,Z3661,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩,⟨⟨(R u57 Z1248 57),(R Z6430 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2503 u80 80) u128 128),(R Z4068 u93 93),(R Z5228 u93 93)⟩⟩,⟨⟨⟨Z291,(R Z5512 u93 93),Z291,Z291⟩,⟨(R Z1735 u36 36),(R Z6861 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2928 u104 104) u128 128),(R Z4887 u76 76)⟩,⟨⟨(R u15 Z615 15),(R (R Z5828 u109 109) u117 117),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1975,(R Z7322 u28 28),Z1975,Z1975⟩,Z3318,(R Z5033 u109 109)⟩,⟨⟨Z958,Z6200,Z958,Z958⟩,⟨Z2248,(R (R Z7764 u28 28) u116 116),Z2248,Z2248⟩,Z3722,(R (R Z5148 u20 20) u84 84)⟩,⟨⟨Z1379,Z6508,Z1379,Z1379⟩,Z2576,(R Z4744 u76 76),(R Z5317 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19768 ok19768)
