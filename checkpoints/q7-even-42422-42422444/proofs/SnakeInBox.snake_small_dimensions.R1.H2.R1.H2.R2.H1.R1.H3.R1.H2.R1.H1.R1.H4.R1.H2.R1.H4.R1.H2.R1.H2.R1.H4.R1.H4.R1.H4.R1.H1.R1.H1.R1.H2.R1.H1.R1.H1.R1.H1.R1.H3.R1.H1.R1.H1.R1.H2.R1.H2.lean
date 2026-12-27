import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30133 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9060433978) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1117010363385823290) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 138000118136868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235950) (lf 10066984982) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017453136398098442) (lf 9150359765465805717532) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446957) (lf 126457259802696) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352149) (lf 1130514570432561222) (lf 14564352149) (lf 14564352149)) (node (lf 140754200232120) (lf 11811553316) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 5838725143) (lf 10469851164) (lf 5838725143) (lf 5838725143)) (node (lf 4094124077) (lf 1035951066711900256) (lf 4094124077) (lf 4094124077)) (node (lf 104576584816600607743361050) (lf 972865486348091400) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522857) (lf 15973417070) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 864791188308705334) (lf 1302559) (lf 1302559)) (node (lf 13490495683) (lf 693635714730115092) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076771388835266596) (lf 792710503452672012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533))) (node (node (node (lf 1335431) (lf 13422362635) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 868410) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939107644646129676) (lf 1130512369261789222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153054011731837104) (lf 828755800259641370) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 85767947239452) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 16846143582) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249018097) (lf 7453250308979743342630) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214764553) (lf 11543199788) (lf 2214764553) (lf 2214764553)) (node (lf 105565935485086) (lf 16643981418) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690034775) (lf 972874282441244680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 118760544075846) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 137998775910422) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 675621313334919188) (lf 127008828350631) (lf 127008828350631)) (lf 3473779))) (node (node (node (lf 13221601413) (lf 131950724382810) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1008911876090445888) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 16845717546) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7969786161343779700768) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1008923970718351446) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 675621309442588680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 109962706092076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695649) (lf 16844619784) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018385) (lf 108857020432392) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 123708011454609) (lf 8412724203990356328502) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 1130494776270176282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 891794094777729044) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557))) (node (node (node (lf 221195) (lf 1106026) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8855355999663247949896) (lf 7449600047) (lf 7449600047)) (node (lf 44535388905489) (lf 16845832272) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 10738073632) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 8412679153700431380508) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1026943867054456922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 909809593067159560) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326231) (lf 8191327243009885143088) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477261) (lf 11543461932) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909216) (lf 6493929530858903093260) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473755)) (node (node (lf 15235113123) (lf 1026926274868150330) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095304) (lf 792721503199559712) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676941) (lf 747680004066017302) (lf 15906676941) (lf 15906676941)) (lf 94567328596012)))) (node (node (node (node (lf 286731) (lf 126452897726522) (lf 286731) (lf 286731)) (node (lf 3288637449) (lf 7114276922) (lf 3288637449) (lf 3288637449)) (node (lf 927853687049044106) (lf 138001863180324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 720660605190799386) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 7527091322972686172188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 9150666034429723279432) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564237461) (lf 1130534361642156102) (lf 14564237461) (lf 14564237461)) (node (lf 1007675) (lf 1507364) (lf 1007675) (lf 1007675))) (node (node (lf 118209782210711) (lf 8412535047308448284716) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 131956428636256) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 12348325896) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 118760007204926) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 12214288438) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1130496974890811412) (lf 15369543875) (lf 15369543875)) (node (lf 15839568098) (lf 93467883945996) (lf 15839568098) (lf 15839568098)) (lf 3457383))) (node (node (node (lf 1597579) (lf 1026932874555457612) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 7896107289032050409536) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130525563401519142) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 85769020981276) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 123158993305676) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 693631310173929480) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952513) (lf 855785095410728998) (lf 17248952513) (lf 17248952513))) (node (node (lf 1261056276323024916) (lf 8265006130714777223212) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356260913) (lf 137999447662624) (lf 35738356260913) (lf 35738356260913)) (node (lf 52232909938719) (lf 108863999754248) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178821) (lf 130855440597066) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 918834386655871030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 138001058545686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 6125012668180596998164) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (node (lf 129753983303820) (lf 9150593972437638709312) (lf 129753983303820) (lf 129753983303820)) (node (lf 6375989319) (lf 1130507971886301232) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 12349341728) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 900805694495195164) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 14362034262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 891794094777597960) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 11409162282) (lf 3244301) (lf 3244301))) (node (node (lf 85772310036618) (lf 918828889097732140) (lf 85772310036618) (lf 85772310036618)) (node (lf 1153027620231119008) (lf 16845832200) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332287299617) (lf 13556596744) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 1008911880453079184) (lf 8855464076158700388406) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 138001058578458) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 108861583835156) (lf 7315742821) (lf 7315742821)) (lf 819740903416971292))) (node (node (node (lf 1269899) (lf 6715389547731715719196) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 963880278534307912) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 1130512370872401982) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 765703198936973348) (lf 2039929) (lf 2039929))) (node (node (lf 1243008891726479364) (lf 1080949679992815644) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136352328261814) (lf 1117018059967332442) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 1071939182068416520) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 104465953325118) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663780156267462668) (lf 8855446056262632734764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 6125012663782550487052) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 6778298373) (lf 12885426234) (lf 6778298373) (lf 6778298373)) (node (lf 118760746303684) (lf 1130507970812559392) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 10066624534) (lf 1957999) (lf 1957999)) (lf 94567328989228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1080987063388209210) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 138003608223780) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171728) (lf 765696601867190298) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7527046286980775231620) (lf 8412535038512355262492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 9150548943038434689100) (lf 132504104607917) (lf 132504104607917)) (node (lf 118761350267028) (lf 16845979722) (lf 118761350267028) (lf 118761350267028)) (node (lf 14020074998952721350716) (lf 108857020432420) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 963870386419851398) (lf 900814488306401324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356211743) (lf 1117018059967381604) (lf 35738356211743) (lf 35738356211743)) (node (lf 12839366271999406604316) (lf 765703198936973320) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3359035) (lf 108864805060676) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 8265006136212335362102) (lf 6375596055) (lf 6375596055)) (node (lf 13490495621) (lf 1130511268542185492) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 104463000387596) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 8265060184905422045248) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062962225558880396) (lf 138001058709546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111830139851395718072385586) (lf 765699900402073632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 7379562406379015110684) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 125358016593996) (lf 12416606357) (lf 12416606357)) (node (lf 122610110881943) (lf 765688905285599240) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 104464745218086) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702560) (lf 138001460928574) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025162911) (lf 1507336) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260743) (lf 122060286967896) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 8265105215404137693238) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211393167559) (lf 1130514567211335702) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 693635711844433940) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539321))) (node (node (node (lf 1237127) (lf 125353654567012) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 12885770304) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 138000521101360) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 104464342564896) (lf 8121147479) (lf 8121147479))) (node (node (lf 96767761850508) (lf 7896125283639350624284) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015777091751) (lf 123159664394326) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 720658405899026440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 12349472816) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 963864884297777196) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 138002265882632) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 14898937864) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244369)) (node (node (lf 3422855203) (lf 1116992771199942710) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852103) (lf 1130514567479771162) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194637) (lf 693636808403271702) (lf 7584194637) (lf 7584194637)) (lf 1008892087766876188))) (node (node (node (lf 42333143965709) (lf 7527046286976412385308) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 8412724213885960978504) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130525565012131902) (lf 6107619411) (lf 6107619411)) (node (lf 206716307144792) (lf 855777391849848868) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537312389) (lf 9150593952646429409308) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115755) (lf 131948912394330) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189211) (lf 101165404733448) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490077) (lf 972885284000301124) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181763) (lf 1130511268005314572) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 6912663591) (lf 1008916274136809530) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 87968782614560) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 8191120063133374562326) (lf 61030076833871) (lf 61030076833871)) (lf 100064886734902)))) (node (node (node (node (lf 1335429) (lf 1026926277485690944) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 15301640250) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 1130500274633703462) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303419363505) (lf 828753601236353050) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187979) (lf 864776894657544220) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880044) (lf 1035940071327088716) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 2056272) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105581) (lf 14496235556) (lf 2105581) (lf 2105581))) (node (node (lf 5972877333) (lf 1026915279751823404) (lf 5972877333) (lf 5972877333)) (node (lf 11732417495893667069982) (lf 136354743648356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810637) (lf 855777391849848840) (lf 1810637) (lf 1810637)) (node (lf 3522875) (lf 118760409858116) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 7896107283534492270646) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1130525562193559572) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219142) (lf 5682272796012252938260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 14362435670) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 8265105220901695832128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 1130514568553513002) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 1507476) (lf 13691076684) (lf 1507476) (lf 1507476)) (node (lf 118211661586583) (lf 76971182751752) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 8412616112101741101100) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744825) (lf 137998641561608) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926440472734) (lf 909834881834975240) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490121)) (node (node (lf 87046201075363972919820304) (lf 117659958689846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486173379) (lf 16845553686) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076801099) (lf 7010483405318030360596) (lf 61030076801099) (lf 61030076801099)) (lf 3391869))) (node (node (node (lf 4899086345) (lf 1080990363735162982) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 7896125307828606435400) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1130534360165761072) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 891800692518862880) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1117010363385987158) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 792716001010696200) (lf 15101272279) (lf 15101272279)) (node (lf 3326223) (lf 107763951239216) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025421) (lf 9150548925446248644652) (lf 33537051025421) (lf 33537051025421)) (node (lf 6644359235) (lf 2056200) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942040) (lf 7010429357724455305228) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490135)) (node (node (lf 11476983971) (lf 900825483422728250) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1130534358689366042) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 720658406167543830) (lf 7315497005) (lf 7315497005)) (lf 1116978478823964700))) (node (node (node (lf 42334217805837) (lf 8412490002516081475612) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 1026930673317609544) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 138001863278660) (lf 1728659) (lf 1728659)) (node (lf 140754200477912) (lf 855780690384781348) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1237015) (lf 1035913683316555804) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 16643981402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 10334978056) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 13557497930) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489084564) (lf 11543593004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 42336097181701) (lf 1130525561656688652) (lf 42336097181701) (lf 42336097181701)) (node (lf 1035953273856082082) (lf 7453205258689818394636) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 819750800901554310) (lf 13690830906) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 1130525562998865952) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 101165136740374) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064887128118))))) (node (node (node (node (node (lf 548869) (lf 9328869434) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 14362001466) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 138000520839204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 8191327228716233981974) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834161) (lf 1080973869248757832) (lf 7583834161) (lf 7583834161)) (node (lf 14161584277) (lf 138001997496390) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 104465953177636) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 131951865233436) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 126458870415456) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 10737680392) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 972881979022901310) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 100061598400566) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1130488178797658132) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382180388) (lf 855760899175383052) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539301))) (node (node (node (lf 1597575) (lf 13422911560) (lf 1597575) (lf 1597575)) (node (lf 95669055742090) (lf 16107044922) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871749) (lf 1130514568285077542) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541424) (lf 7010528444612839030810) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1302667) (lf 1008892084880883740) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 8486511192379956658252) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1130534363252768862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 93469628776486) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959253) (lf 7379562415175108132908) (lf 5972959253) (lf 5972959253)) (node (lf 864796144030826654) (lf 136355548954736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034767) (lf 11811553288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440961) (lf 122059079008326) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 918834385582129206) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 1130494776001740822) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 7969669061156398088212) (lf 135805726941383) (lf 135805726941383)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 136348770959450) (lf 13221666949) (lf 13221666949)) (node (lf 96768634470540) (lf 12885639232) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 1130534359763107882) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 96767761055776) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 7527172387765978988572) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 117654858448982) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 693635708220506120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 96768432144426) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 918828888023990316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 137999849668616) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 972886377069330440) (lf 53332690018337) (lf 53332690018337)) (lf 3375437)) (node (node (lf 864779649745649808) (lf 8486511180285328752694) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466154191170060422) (lf 765696606900404250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288167125515646877738) (lf 7305658332095684329492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325))) (node (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 9150503904843137646664) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 138003608961118) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 8191327234213792120864) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1035951066443415642) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 82468740972552) (lf 136903762043081) (lf 136903762043081)) (node (lf 3490073) (lf 118759067680816) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521677) (lf 8412724198492798189612) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 1130491476795719692) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691488) (lf 7969669056758351577100) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490139)) (node (node (lf 1017911383730471075) (lf 105560230330426) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12101460473106039078920) (lf 792721503602212896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676909) (lf 765694402843934742) (lf 15906676909) (lf 15906676909)) (lf 864785695783780396)))) (node (node (node (node (lf 286739) (lf 9329000506) (lf 286739) (lf 286739)) (node (lf 162730942447652) (lf 131948912263226) (lf 162730942447652) (lf 162730942447652)) (node (lf 113263389532298) (lf 138001997414436) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974385) (lf 6125039693076896153626) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 7896026204447548293148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 131954818023496) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832672917) (lf 138002265931850) (lf 14832672917) (lf 14832672917)) (node (lf 1007725) (lf 12751192100) (lf 1007725) (lf 1007725))) (node (node (lf 819742003734659206) (lf 9150404810258172526636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 118753161674760) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 122058542137406) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 7379562420672666271798) (lf 4228112411) (lf 4228112411)) (node (lf 13758963909) (lf 1130500273425743892) (lf 13758963909) (lf 13758963909)) (node (lf 15369781444) (lf 7010555458514021908492) (lf 15369781444) (lf 15369781444)) (lf 3359083))) (node (node (node (lf 1335443) (lf 112159515033676) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 8265042170506912530496) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 16845684774) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 12349292570) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1080949679992553500) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 1026932872340865100) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 720652908340805640) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248821441) (lf 891813892429758502) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056275651919880) (lf 8412580083304722071596) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356260897) (lf 137999850315814) (lf 35738356260897) (lf 35738356260897)) (node (lf 12913153249393756454942) (lf 12348686344) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 14496235600) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 9150503894947532996662) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1130507970141470742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 828747003763834900) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 129754184654988) (lf 123158187999296) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731143) (lf 1130511270421233712) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 855771895499833376) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 8855337961075482624028) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 8412724221582542372950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 972858889278226440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 118758665027626) (lf 3260685) (lf 3260685))) (node (node (lf 86871821664394) (lf 8855355984270085161004) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231053472) (lf 138001460477960) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944728738600517712) (lf 118753162035208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490125)) (node (node (lf 1008911880453062800) (lf 9150611981338590085174) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453701) (lf 1130507970409906202) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 9932767252) (lf 7315742797) (lf 7315742797)) (lf 85771235573788))) (node (node (node (lf 1400971) (lf 774704901707366428) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9150548940839411433544) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 1130514569895690302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264583256) (lf 101166210138148) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 1116978477548650524) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399019) (lf 15301640282) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930377) (lf 720660604922314760) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 999903583229689918) (lf 3326235) (lf 3326235))) (node (node (lf 85837127663781805736230924) (lf 9150593961442522431532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 6272586616372495335436) (lf 6778806339) (lf 6778806339)) (lf 3318163)) (node (node (lf 1368103) (lf 918844280247222330) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 1130511269347491872) (lf 13490503876) (lf 13490503876)) (node (lf 62129856929895) (lf 91269531746326) (lf 62129856929895) (lf 62129856929895)) (lf 1080958477897957420)))) (node (node (node (node (lf 1106053) (lf 1138746) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 1117015860944044090) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 2056228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171696) (lf 792718200034066458) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 253969) (lf 8855256896282189807644) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 117661435084876) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960373522580) (lf 1130534361910591562) (lf 120960373522580) (lf 120960373522580)) (node (lf 2105595) (lf 13288128548) (lf 2105595) (lf 2105595))) (node (node (lf 7896026205551422750854) (lf 918828887084318764) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576148527) (lf 15301689444) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 101166210138120) (lf 1843421) (lf 1843421)) (node (lf 3391803) (lf 909834882237677636) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 8412580088802280210486) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 1130512368053829652) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365639) (lf 909804095912099852) (lf 61029808365639) (lf 61029808365639)) (lf 3285391))) (node (node (node (lf 872488965) (lf 13691347020) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 8412634137495366893632) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 1130507971483648042) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056439) (lf 101165807468576) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 7527136358968959959068) (lf 1695919) (lf 1695919)) (node (lf 1507506) (lf 126457528238156) (lf 1507506) (lf 1507506)) (node (lf 135804250415303) (lf 792710503452475400) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 882796791798988838) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 105564659515436) (lf 32437673631771) (lf 32437673631771)) (node (lf 1441187618913386528) (lf 138002266234954) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269340878) (lf 999903577189629960) (lf 123160269340878) (lf 123160269340878)) (lf 3342663)) (node (node (lf 4362346513) (lf 8412679167994082541622) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 137998776270870) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 720657306655916052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1080989264223535204) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 9150666030031676768320) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130522265537675312) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7453367399271520305184) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 8412634117704157593628) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 9150611998930776129622) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 82465788182536) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 855780691592855600) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 8265105209906579554348) (lf 33537319477275) (lf 33537319477275)) (node (lf 5570601027) (lf 16844980232) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 15972810760) (lf 123710025179297) (lf 123710025179297)) (lf 3342673)) (node (node (lf 2886000675) (lf 12214681654) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 137999044706330) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194605) (lf 6272586621870053474326) (lf 7584194605) (lf 7584194605)) (lf 1026906486276390940))) (node (node (node (lf 42334217707533) (lf 7895981168451274506268) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 8486511190180933402696) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 16845881406) (lf 5839151123) (lf 5839151123)) (node (lf 141303956299961) (lf 909820588183601188) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312389) (lf 123155772080156) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 136347495776346) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 855768595756695560) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 13154844740) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 125355869110316) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715075) (lf 1130512367516958732) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 720652908609404940) (lf 15369789603) (lf 15369789603)) (lf 3473761)) (node (node (lf 88859811120685952352403462) (lf 1035937872303685690) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 137999447359520) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833839) (lf 7969786155846221561878) (lf 61030076833839) (lf 61030076833839)) (lf 918834388870463542)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 126450951569466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 138001058676774) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541484) (lf 7231871359099246788634) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187975) (lf 900805692213379100) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 112157300310092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470487) (lf 138004682096720) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105565) (lf 14898937892) (lf 2105565) (lf 2105565))) (node (node (lf 2214780937) (lf 94565114003500) (lf 2214780937) (lf 2214780937)) (node (lf 11732412989545260630046) (lf 15435907174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810589) (lf 11408850952) (lf 1810589) (lf 1810589)) (node (lf 3277119) (lf 122058944790596) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 8265042165009354391606) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 1130534358286712852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 5903633724897170210836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 123154631229530) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 8412679173491640680512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 138000118448170) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 91270202834976) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 8412580074508629049372) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 972854491231649800) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 11140726822) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 900814490588217388) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 137998775795720) (lf 106115691323553) (lf 106115691323553)) (node (lf 122609909481630) (lf 107757508788232) (lf 122609909481630) (lf 122609909481630)) (lf 3195211)) (node (node (lf 123708011454623) (lf 1026920777310224438) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044291) (lf 1130534358420930582) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076801067) (lf 720657309608706068) (lf 61030076801067) (lf 61030076801067)) (lf 3416479))) (node (node (node (lf 598025) (lf 15435874315) (lf 598025) (lf 598025)) (node (lf 7449468971) (lf 918844281186779208) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 138001461477438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 108862389141536) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 14362165334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 101165136265224) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 108863462883376) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 138004682096648) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 5682272791614206427148) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359067)) (node (node (lf 12013854883) (lf 918839882200645690) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 137999446999072) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 828750302432985110) (lf 16175177957) (lf 16175177957)) (lf 10469212167))) (node (node (node (lf 80999653353768227677749252) (lf 8486276978811053899804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 9150611991234194735176) (lf 4362477613) (lf 4362477613)) (node (lf 14430134467) (lf 1130522266879852612) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477880) (lf 891809487940616228) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3691175955) (lf 126454307012636) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 8855464099248444571744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 87963346403336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227943) (lf 118759604551760) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084556) (lf 9150666019036560490540) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150469) (lf 1130534357749841932) (lf 55530505150469) (lf 55530505150469)) (node (lf 59930162274341) (lf 7969714092754625363980) (lf 59930162274341) (lf 59930162274341)) (lf 3391845)) (node (node (lf 1035923583015338118) (lf 117653784674362) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 16845635616) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 972878684648833046) (lf 132507192058063) (lf 132507192058063)) (lf 1080963975456096310))))) (node (node (node (node (node (lf 548871) (lf 123154631229498) (lf 548871) (lf 548871)) (node (lf 2617548809) (lf 123151745499194) (lf 2617548809) (lf 2617548809)) (node (lf 113263389532354) (lf 16845832228) (lf 113263389532354) (lf 113263389532354)) (node (lf 131957436039342) (lf 118757322850326) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552835717) (lf 819740897981153308) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 1117002666804592712) (lf 7583703057) (lf 7583703057)) (node (lf 14832836805) (lf 1130525565549002822) (lf 14832836805) (lf 14832836805)) (node (lf 1007723) (lf 108863999754276) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 1117015860944126048) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 93461307228168) (lf 6510321755) (lf 6510321755)) (node (lf 3457325) (lf 999903577189777470) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 100062672142390) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 1130491477332590612) (lf 13758931139) (lf 13758931139)) (node (lf 130307497681093) (lf 9395535884) (lf 130307497681093) (lf 130307497681093)) (lf 3359079))) (node (node (node (lf 1204363) (lf 963882479503720524) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 16643981370) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 137999850012710) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663525040) (lf 7453250302382673575962) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1433739) (lf 1026906483658801180) (lf 1433739) (lf 1433739)) (node (lf 3959840787) (lf 1008918473831350348) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 16846274670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972860937) (lf 7896071249239915102252) (lf 5972860937) (lf 5972860937)) (node (lf 105015575691422) (lf 16845283336) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034719) (lf 1071953475719790600) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522881) (lf 130855172161606) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 8265060179407863906358) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 1130496975025029142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 82473304375316) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))) (node (node (node (lf 107762072780933) (lf 1106010) (lf 107762072780933) (lf 107762072780933)) (node (lf 129754184655018) (lf 8412724209487914467392) (lf 129754184655018) (lf 129754184655018)) (node (lf 6375989323) (lf 138001058758704) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 855785095008075808) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 900805693421453340) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161687) (lf 1080981565830021206) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 720657306387382280) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 12349423658) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 8265060173910305767468) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 869299194036617376) (lf 138000118136840) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 13288128520) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 1008894837821505680) (lf 8855446061760190873654) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466157489772093574) (lf 1130496975293464602) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 855785094202769428) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 112163608428616) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 138004682702958) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 118757993938976) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1026906483659063324) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1117015860944044122) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 972859988789870600) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 130853695766576) (lf 3162395) (lf 3162395))) (node (node (lf 85837127663781805736280084) (lf 8486511174787770613804) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 137998104821772) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 82472767504396) (lf 1859683) (lf 1859683)) (lf 3178845)) (node (node (lf 6778298403) (lf 1080969471201902650) (lf 6778298403) (lf 6778298403)) (node (lf 119310502125765) (lf 1130500274231050272) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906480301) (lf 792716001010810902) (lf 15906480301) (lf 15906480301)) (lf 94564040146951)))) (node (node (node (node (lf 548883) (lf 131950724382778) (lf 548883) (lf 548883)) (node (lf 162730942447624) (lf 136347495645242) (lf 162730942447624) (lf 162730942447624)) (node (lf 112163810721930) (lf 138002265882660) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856946257) (lf 828750302701420570) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 819740900128636956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (node (lf 120960776290500) (lf 1130522267282505802) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007677) (lf 107757508788260) (lf 1007677) (lf 1007677))) (node (node (lf 963857191810515078) (lf 100067101294636) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 294920) (lf 6510321693) (lf 6510321693)) (node (lf 3408183) (lf 891820483728162884) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 7896071254737473241142) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 138001058529300) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 96766418878476) (lf 129757741859012) (lf 129757741859012)) (lf 3391851))) (node (node (node (lf 1597587) (lf 1080976070084001868) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8855337980866691924032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 1130534359494672422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007715) (lf 909811792493494298) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 1116978477548388380) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 8855464088253328293964) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 76968229961736) (lf 119311441748119) (lf 119311441748119)) (node (lf 1157561459784024256) (lf 101166210482214) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1261056276323024904) (lf 8486367059599694495788) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356162593) (lf 138000118751274) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913148743045081579550) (lf 118759604551688) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 14898937936) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 112162400469046) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497987) (lf 1130511268676403222) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071983720075411622) (lf 7010456383720266088468) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1130512369932877872) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7969849211738563002400) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 9150485866255372320796) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1008923971389489238) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 9932275720) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 130853293113386) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 138001863180296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517664) (lf 655368) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178833)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1130511268944838682) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 118757188632596) (lf 7315742765) (lf 7315742765)) (lf 918820095219302428))) (node (node (node (lf 1663115) (lf 7084324429206577840156) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 138001460625470) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161204) (lf 11140382756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 10469720092) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 1117019159478976602) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 747682203089190920) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3375389) (lf 12752191550) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 138001058463756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 6493947545257412608012) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 3691307043) (lf 963880277192015930) (lf 3691307043) (lf 3691307043)) (node (lf 14497161414) (lf 1130512368859136032) (lf 14497161414) (lf 14497161414)) (node (lf 62129856929871) (lf 6494019608349008805910) (lf 62129856929871) (lf 62129856929871)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138821) (lf 1026926274868150279) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 15033172026) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 138004682096676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 101165404815386) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 647199) (lf 9150404801462079504412) (lf 647199) (lf 647199)) (node (lf 132504104607889) (lf 1008918473160212556) (lf 132504104607889) (lf 132504104607889)) (node (lf 120960776175764) (lf 138003205521488) (lf 120960776175764) (lf 120960776175764)) (node (lf 2056429) (lf 655396) (lf 2056429) (lf 2056429))) (node (node (lf 2214780949) (lf 94564040261676) (lf 2214780949) (lf 2214780949)) (node (lf 96111964126363120197550110) (lf 9150666049822886068324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 11140382728) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 972885277557784644) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 8855301946572114755638) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 1130514567077117972) (lf 15369609413) (lf 15369609413)) (node (lf 65428391780423) (lf 7969903243938975268876) (lf 65428391780423) (lf 65428391780423)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1008923970718318603) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1130511270018580522) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 972865486348124192) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 7896071240443822080028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489300) (lf 1080976068272013388) (lf 12349489300) (lf 12349489300)) (node (lf 119311441649815) (lf 882782497342062600) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 7527172396562072010796) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389105) (lf 137998104625160) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269340830) (lf 12751192072) (lf 123160269340830) (lf 123160269340830)) (lf 3424585)) (node (node (lf 6509830161) (lf 8486466144289054965814) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1130522263792844822) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030211084363) (lf 6125039689778361270292) (lf 61030211084363) (lf 61030211084363)) (lf 3219847))) (node (node (node (lf 1630343) (lf 15301959780) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1130525564072607792) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 882793493264105504) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 918820093004709916) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 125358687682646) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 747680004065902600) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 104465416306736) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 8412679162496524402732) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 138003205521416) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 666609713080860684) (lf 123709890961569) (lf 123709890961569)) (lf 3359063)) (node (node (lf 3422904355) (lf 131953610063926) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 1130525562596212762) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 828747003898052630) (lf 7315693645) (lf 7315693645)) (lf 85771235967004))) (node (node (node (lf 42333143932933) (lf 774704903854850076) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 9150593976835685220424) (lf 16040583343) (lf 16040583343)) (node (lf 1761491) (lf 1130534361105285182) (lf 1761491) (lf 1761491)) (node (lf 136905775325369) (lf 11408850980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286293) (lf 9150611967044938924060) (lf 1286293) (lf 1286293)) (node (lf 34638576050203) (lf 868442) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 891797393312530440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 108863999836230) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 126455380754476) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505150531) (lf 1130514566540247052) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 6125039685380314759180) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 100617059360931) (lf 109958276907066) (lf 100617059360931) (lf 100617059360931)) (node (lf 50032947060803) (lf 972865488697360416) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503521126143666798638) (lf 96767089967126) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 100064886997046)))) (node (node (node (node (lf 1138823) (lf 13422362631) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 15435874362) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939109294114947140) (lf 1130507971215212582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011731837104) (lf 7453232287984164061210) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302673) (lf 918820090991296540) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880016) (lf 1080976068271882316) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65427317907527) (lf 1130525566756962392) (lf 65427317907527) (lf 65427317907527)) (node (lf 1941725) (lf 15972810788) (lf 1941725) (lf 1941725))) (node (node (lf 5972959255) (lf 1080958476085575724) (lf 5972959255) (lf 5972959255)) (node (lf 105565935550638) (lf 136354877866086) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832738461) (lf 101166881308680) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 972886377069412422) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 900819988146356278) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 828744804740546580) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 125353654517850) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 8855401031261475225664) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1130522265135022122) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 6494019613846566944800) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 8855301932278463594524) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 131955086458956) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 9395339272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 8855337969871575646252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 137999044263944) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 972885277557686280) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 106113677893777) (lf 1116992771199811638) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023109831) (lf 1130491477735243802) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076604459) (lf 7969714097152671875092) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 1138699) (lf 131950724382826) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 8265060189303468556360) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 138001998348358) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 909815091028377632) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 963856088204754972) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 855766396733407240) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 111062486171696) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477269) (lf 94565114265644) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191840) (lf 675616912335618060) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391835)) (node (node (lf 15235080355) (lf 963875879145439290) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1130494776672829472) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 7969714098252183502870) (lf 16175177933) (lf 16175177933)) (lf 10469212171))) (node (node (node (lf 81000833945388945089052676) (lf 774704904928591900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 125357748158536) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1130525565414785092) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315055288) (lf 909823886718533668) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838659603) (lf 1080949679992946716) (lf 5838659603) (lf 5838659603)) (node (lf 94905178115550791936065562) (lf 9150612004428334268512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961242) (lf 765699900402040840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260711) (lf 1507408) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953832472922519257092) (lf 675621316220600340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13134604257418382426180) (lf 87970325725196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613)) (node (node (lf 1035927981061849222) (lf 1008923970718318650) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1130534359092019232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 12349259798) (lf 132507192058031) (lf 132507192058031)) (lf 12214951990))))) (node (node (node (node (node (lf 155659) (lf 125353654517818) (lf 155659) (lf 155659)) (node (lf 3288653833) (lf 126450683035706) (lf 3288653833) (lf 3288653833)) (node (lf 927853687049044106) (lf 138001460477988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 8781650060673777647638) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 7084369465202851627036) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 13422641224) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832836757) (lf 16845946950) (lf 14832836757) (lf 14832836757)) (node (lf 1007707) (lf 12348686372) (lf 1007707) (lf 1007707))) (node (node (lf 118209782145171) (lf 819749694074175532) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 15033253984) (lf 4362575901) (lf 4362575901)) (node (lf 6241869901) (lf 96760244764680) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 8191327250706466537534) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 1116992771199549494) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 137998641692692) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757741859012) (lf 7453250294686092181516) (lf 129757741859012) (lf 129757741859012)) (lf 3424615))) (node (node (node (lf 1335435) (lf 112159514902604) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 7527172407557188288576) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871693) (lf 1130522264866586662) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 765696604417376282) (lf 1007735) (lf 1007735))) (node (node (lf 1695883) (lf 1035913683047759900) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 9150593979034708475980) (lf 1499315) (lf 1499315)) (node (lf 103367511405016791359471638) (lf 666609712007053320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952545) (lf 96768163708966) (lf 17248952545) (lf 17248952545))) (node (node (lf 5972959241) (lf 864785692495446060) (lf 5972959241) (lf 5972959241)) (node (lf 1581121) (lf 137999045009434) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 104465953177608) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 999910174259544138) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 8412634131997808754742) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1130500273559961622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 693635708891643924) (lf 135805189808295) (lf 135805189808295)) (lf 3408249))) (node (node (node (lf 1105927) (lf 1138778) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 8855446067257749012544) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 855780694075883568) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 972878685319921696) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436088337) (lf 8265042150715703230492) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 1117010363385856086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 101165002031112) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149))) (node (node (lf 86871888846986) (lf 8412634126500250615852) (lf 86871888846986) (lf 86871888846986)) (node (lf 1153027620231119024) (lf 138000520839176) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332555735073) (lf 111056043720712) (lf 53332555735073) (lf 53332555735073)) (lf 3440973)) (node (node (lf 1008911880453079196) (lf 123157516910646) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489704943750) (lf 1130500273828397082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194667) (lf 8191210134026410508308) (lf 7584194667) (lf 7584194667)) (lf 85771235328007))) (node (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8265105225299742343240) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1130511271360757822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1117028512710705334) (lf 122056528871456) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 85769021243420) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 15033172058) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 10066509832) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663781805736280076) (lf 1008900881645305900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 1130494775330652172) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 693631310845132812) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 6778363941) (lf 1116998268757737530) (lf 6778363941) (lf 6778363941)) (node (lf 118760746303684) (lf 138001058627616) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080994217999302828) (lf 972859988789985302) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94567328858156)))) (node (node (node (node (lf 548899) (lf 136348770959418) (lf 548899) (lf 548899)) (node (lf 162730942431240) (lf 737338) (lf 162730942431240) (lf 162730942431240)) (node (lf 113263322349706) (lf 16844980260) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856716849) (lf 7010483408616565243930) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980976582794) (lf 8264961085922410414108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8265105227498765598796) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960776290452) (lf 1130525565817438282) (lf 120960776290452) (lf 120960776290452)) (node (lf 761917) (lf 13153894436) (lf 761917) (lf 761917))) (node (node (lf 963870385950048390) (lf 864785690750566444) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356211759) (lf 1080989262411546724) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241755165) (lf 130849265975304) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 7969885260326791331908) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 864791190053584950) (lf 4228112407) (lf 4228112407)) (node (lf 15369576645) (lf 1130507970007253012) (lf 15369576645) (lf 15369576645)) (node (lf 15839568068) (lf 7453340366678639755276) (lf 15839568068) (lf 15839568068)) (lf 3441003))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 1130500274902138922) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 118757591285786) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 10469457948) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 9150611993433217990732) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 747674506507681800) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 12349390886) (lf 3162371) (lf 3162371))) (node (node (lf 1261056276323008520) (lf 8855301941074556616748) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1441187619047702576) (lf 138000521404464) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025162959) (lf 122058139484168) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227975) (lf 15972810832) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 963870381855916086) (lf 6509830173) (lf 6509830173)) (node (lf 127007083520195) (lf 1130512368188047382) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 7305604288900155785236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506553))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1130514568956166192) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 8191210140623480274976) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 9150593984532266614870) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 693636807732150280) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 112161729380396) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 138001997414408) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 14496235528) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1130512368456482842) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194661) (lf 5903651740395191353366) (lf 7584194661) (lf 7584194661)) (lf 85771235835932))) (node (node (node (lf 1155085) (lf 7379472334386467536924) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 13422510152) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130522266477199422) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 792726996127137828) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220755) (lf 8412724189696705167388) (lf 1220755) (lf 1220755)) (node (lf 33539064422427) (lf 15435874394) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189267) (lf 765696601867108360) (lf 52233044189267) (lf 52233044189267)) (node (lf 3440925) (lf 891820490707484740) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 1026915280154820652) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1130507969470382092) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 3691372583) (lf 109957203165242) (lf 3691372583) (lf 3691372583)) (node (lf 14497161412) (lf 1130514567882424352) (lf 14497161412) (lf 14497161412)) (node (lf 62129856929839) (lf 7453250300183650320406) (lf 62129856929839) (lf 62129856929839)) (lf 11543863340)))) (node (node (node (node (lf 1204357) (lf 1026926274868150283) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 1117018059967332410) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 1130496976098770982) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107185) (lf 6272640667264605274138) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723245044590002182) (lf 100066027552796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1026932871938129996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 138003608223824) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 999917870841004068) (lf 2056413) (lf 2056413))) (node (node (lf 1543675913) (lf 1008900880973905964) (lf 1543675913) (lf 1543675913)) (node (lf 11732417495893935505438) (lf 131956697071716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304989) (lf 792726996127137800) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 13153992772) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 105565330604086) (lf 10805829783) (lf 10805829783)) (node (lf 13758931077) (lf 137998642053140) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 8191327223218675843084) (lf 61029808136231) (lf 61029808136231)) (lf 3375473))) (node (node (node (lf 2483101701) (lf 14362001419) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 963875879414054976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 1130512369530224682) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 10737713184) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 864776896402423836) (lf 1187857) (lf 1187857)) (node (lf 1458324) (lf 1117004865827848268) (lf 1458324) (lf 1458324)) (node (lf 122609976631495) (lf 909804095508938760) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 891803991053746214) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 7896107278036934131756) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389089) (lf 81372115009544) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269275294) (lf 891820483057057800) (lf 123160269275294) (lf 123160269275294)) (lf 3457353)) (node (node (lf 6510092321) (lf 8855401025763917086774) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151171) (lf 1130525562327777302) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030211084331) (lf 828750302298767380) (lf 61030211084331) (lf 61030211084331)) (lf 3375485))) (node (node (node (lf 139273) (lf 126453166194790) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 16845766704) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 8855355975473992138780) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 126458199326806) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 765694402843820040) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 8781505959779352690736) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 8855401020266358947884) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 138003608223752) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441441) (lf 6124985642184786214924) (lf 141302345441441) (lf 141302345441441)) (lf 3424599)) (node (node (lf 6644129827) (lf 136351656640566) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 16845586458) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 7010456384819777716246) (lf 7315693613) (lf 7315693613)) (lf 1080949681804935196))) (node (node (node (lf 42334217674757) (lf 8264916049926136627228) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1130512371275055172) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 101166881308708) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220741) (lf 125354795368476) (lf 1220741) (lf 1220741)) (node (lf 32439015923739) (lf 16107044954) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 84667764260872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 13289062470) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 1080958476085968940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 137998105182220) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7010483400919983849484) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 127005875298467) (lf 13422362682) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829040083011) (lf 1130522264463933472) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143398363182) (lf 855785094336987158) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1026920779927552054)))) (node (node (node (node (lf 1204359) (lf 13422878792) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 136347495776314) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 1130511269750145062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990128) (lf 6494019610548032061466) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433745) (lf 963856087936090140) (lf 1433745) (lf 1433745)) (node (lf 1080969475564863632) (lf 13690945612) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641372183) (lf 1130534362850115672) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754267504860) (lf 6494019617145101828134) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5972877321) (lf 1116987273641410604) (lf 5972877321) (lf 5972877321)) (node (lf 105565935550622) (lf 16107044970) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 96762392346632) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 13288210502) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 9150485880549023481910) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1130491477466808342) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 9329000538) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 117660629778496) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1130525563669954602) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 828759099197227040) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 9150449837458353291292) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680279) (lf 136353133035596) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571222) (lf 1071933684510195720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 122056931524646) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 9150485875051465343020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 137999446966280) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051153) (lf 13153894408) (lf 53332690051153) (lf 53332690051153)) (lf 3260747)) (node (node (lf 123708011454621) (lf 12214550582) (lf 123708011454621) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 137999044345882) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133265261609034) (lf 87970862596116) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789))) (node (node (node (lf 106507) (lf 136348770959466) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 918844282260521032) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 138002266783818) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 111061412429856) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 8265105201110486532124) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 136353804124246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 891795194289242120) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277079) (lf 11811815472) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521685) (lf 1116987273641672748) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 6272568601973985820684) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440987)) (node (node (lf 12013887651) (lf 1008911876090232890) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 1130496975696117792) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177901) (lf 87970996813846) (lf 16175177901) (lf 16175177901)) (lf 10470121500))) (node (node (node (lf 81000834017446539126980612) (lf 8855211860285916020764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 9150620998433449492552) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564352197) (lf 1130534361507938372) (lf 14564352197) (lf 14564352197)) (node (lf 136905708208312) (lf 999895880608120868) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3691241495) (lf 1116978477548781596) (lf 3691241495) (lf 3691241495)) (node (lf 4362575931) (lf 125359358771296) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357895706) (lf 101165807435784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457321) (lf 14497022040) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489035404) (lf 136350985551916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713432342723) (lf 1130485979774369812) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604257418382426148) (lf 765688905285795852) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381)) (node (node (lf 1035927981531652230) (lf 1026938369496236090) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 137999849668644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 107762206408726) (lf 131957436235982) (lf 131957436235982)) (lf 112159514787898))))))
set_option maxRecDepth 524288 in
private def p30133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c64046bd8e66025c35e86d88d6f1adc7f2c6d3012d3f8e228853a9fc30d5424f83aa9fbf00ac1134fd985763f6418e4fdd9f7a2f927edc4bb0a753f6619b8c449fab111c2258fcf989e3dcc62646b58b7a0d5427b8402818b3dcc6424005800a3f3c7e0803b018a1ad46184b6d888230ea384c0d301b21f9c5e246b58d6a00ec00280c51f9e1c245b64287850e025a384c22d0d2a1a4c3108c610c1e25f235ac03b000a3114062cfcf1f8209c4029869705a2245419281f9014602c40c081a7033e00bc0e6817b081e1c240628be5178e2dac6018c2f18aa313c0a884f7045e21d2062c04b1faa1ad4062822b045a2d9235ac04b0d6a30327eac69702f62da46008bc517be30e461f823502a213dc43a47098346028c7e08fd517491aee36e87a30da50a1e36b82870d761c227ebc189031a2eda7e4c5bd17613e9e030806317892d465e38189174d2d2603381731f690016002827100a618fc7d381f88fcb127c08240058d2a09c40338fd3048a00ec00c802b005e1f9c5a4809d016206040d38199011a02242078411029a00140d187e4800b00ac3f381cd0d2a09c47e9824500c6096c7eb804b000a1ad45e38c55189e036422684f70b7a10047e4813e8dd31e4c37446b5841208ac5a880c584b6018c22385bd12ba086c38186b50da2025c0628bbd09ee2fe2002cc03177e2f6c6088c0d01b203140024b4984e20c941688c05188a08245a44fd78d2a09c47e982451faa0c9416882d917513f5601587e7005e02c40d381a3081e2e9c5d08b9d17622edc11585bd09ee25723f2c7e517493e9e16882b298cb1a4c04e80cb1f4d30266048b41079e302a3f2cbdf185e2f1461f8c39018a095403080d9000b113427b800480771a543f2803b00ce2d6c1388c65048a3f4e0ec822698cb2d6c7e38c649fa316441d54fc7866a0b4418e4b5b982a30b41028b5a9f7b05bc7e2403b8076028c7de403b8fca1a5401d82489f7b1f947e782671f8e0c82358c7b50dcd00ee5bd87e51f9e3f2c5fe80bb1f7a099c02f8229044e3054015802f00761f9c5ec815100f61b1435886e51fa20c8405881a70346103c6518bbb1926036427b813e9fa31f947e38fcf8d2a092a7e6c20718593d662088f73084a322463f8c9b009e10f41a883cb0e7e328c22885370a7614f424b8f588e7f10f4027818d012e1b3c36986b10d6e1d3439784670a420e9235cc7b50da1001609f86e70dd21ad435c86d10e7e025c00283fc9f970664133833b06411f963f28c649f931ba43c9873e9f73025c7dc86f49f8b01a40a34fb79f6e05440338b7a9f5f18fc319805100a60b7c7d74fbf813a0a5a48ac199066e0c823f3c19f1f491bf606d810a8dbf1b7c3c986fc8fcb3efc48a82e30fca3f046218321013a0a5c3f34fbf8fca3f0462182670fcd24563f28fc118860c7419a87e798b208ac60a47e58fca245463282e30fce0c9248ac7e50fce0c823f2cfc50fc91f9e1388267185a31641018c148fcb1f9c3f28fbf1f82310c31e8633013a069c0d1819f0332328c5dd8bd901b224546498f731912130c24f89509f8b18f431981a70346067c6518bbb17b213dc6498f731f8a32227e3c33518c93f16261849f12b53f060358fc09ecf01b47b3478d8f761e327e1c2d302153f0613682229f7f3ef45fe8fbf17b206245dd8c6505a60cdc18e4fbf9f7a2ff40c08069028e052c0b680df17362eec08b8b5a9f7b06040c1818517b22eec7ddc06901be052a7dcc7b30d9d24565ec8bfd1f6e3ecc03084f712ba245410a813f0dce1ad43688097018e326a7dbc14d029e05445cd8b7b1f6b00fc0444fb3889211147d8cc891ee6324a7d7c0a901560c927d6c20918293eae04e8fa9813e0c923ccc2e50cf51afe35f87989f4f0d341904fa580d2052a18fc4550a750c7618f80af06393e8e05883209f430e2c387c51909191b0e361870e9f3f137433e4f9d83b607743234f9b89d219e27ccc50d035e153238fc71f06613e5e09c81649f0f3e1c3884f958caa0e7c2514f93854e0ad27c8c6a10cf13e3e23a84dd1f153e3623a851b1f1703d42474f8986620b243b1c71f0e171f1438546e382060b22360c6c10dc51c5e3b187770e2d1d6e3e2875a9f0f1f143d24f85819e0a5a7c1c1bf0ac51d563e287549f030a5414680b49eff1964264810309493df613582209ef7139c35186789ef319ac2a58f778f521eac3b84f758b0e1a74246440786c6101a7b9c06d089e0d8c2074f71813a028429b4f6f814202c40e247318e621e4c36f4f6d814e02b40184f6b8d221df43d587bc9ed3015422783be9ecf11442074f658c3618941348f6388b202d27b0c51508653d7e31a8641097d3d7621d846a8ecf1ecc3b341cb8a2a10da0e3c1cb013a071a340c4eb0d013d6e067833d05393d661d28f5788ce3d5639586078f661d3229ac2690c0d101e036844f080d14ce29a80b10a653d4e348832f0f721eec390466f8ca613543374f518c7a147434f4f4f89f61a443ad8f4d8f8a1eda7a5c6490cda15fc7a4c7a70ef71eec3bd47058d221c143cd87be9e8f17947a2c5150d3d3d0e343850707f214027a0c50509f93cfe32486530cdd3cf679e82ff060e22aa79ec8bd0606279279dc307061224ba79cc8bd060a21fa79bc47708f200c279ac68905460c3417f82f89e671414343852108e213ea335c6490cd5) (ReplayFast.packedGroup 6 0x30ca860c3d308d942fe17a8a04a17b42f412f8261183942f6616825d18e942ee61682051829429e8538c28818b031464750b99782081c5e350b7840a2d92846c59721190cae2cb8c2485871a0c17a8317141e0c6c510832b09ee13d427885bb0b6e308c59982bd85860af47a650b3a1662fa285ac5bd141142ce5f782f50b7a13dc50450b189ee42be2de8af4a0eb41d45d15081888e112c84050ad8b7a30ca855c19b034e2fa2854c0f509251e7e3dd879f0c61429e1028c10a14b074c17a90a38452086284fcbd503362ef284ec9bf061a283a84dcf730986280a84ac229203942161028c04a0ef125c615c53d0a65304e0d08c2a976b164430441a1840a304a0cfd077210a06540d08fbb016202bc82d909b106a42540cf48358d2e18cc349863d00c601945ef8c3920263dcc24f84c30abe30ec2a28834833f416c8428195033e046c5ef419fa10a06540cf8fbb0302028c024909d176a046c5f4909f170a096401980dd012e0524367814d0f661b1403d822f17b5428612c824f1891427e5b18171170942760ca907ca13742140ca81a12133046c5fc5097816202bc2218447190a328c2d2c5a50c1141de83b8c2aa12b113421f84491f66424e30485a519053f461308c42981302c40518049181a3dcc2078c0b069e0d7424f8c090749080605880af0152028c6358f73081e31a4017834f093e3f441005091893e280a847c0b1015e02a405180491ee6103c5d7802f069e0d741008bad0b2242361e783a6a11716440fd50898a8a11b2843c3190c160c9c14e50859f762ee2841c20718070814601507f889a3eca83bc195040a068483b8fbb033e18fc31981eb05c241fa840cbef1ee62fb283fcbdb0d2e1a4c6088c0f0abe15144e3507d817e030c5f95077833e41dc160907b840a301a83cc32704520a5a83bcfbb20eb08145d05033888a10fc2249032a05f099c81746b98022025c35c86b2a0e709a4304506da0da2f62838c40f181941be02881a509620432836c2f5188541ae06d8fc2a0d31c74399423d80ce08f411150679fd6025a832cbff1831418e3688096a0c3025c23686070d9d417e82d8c00a0bb30bc17a8c48a0b701ac7dc4fd38c7e0aca5dac1171fa52cf65da8b3c971b0bd409e4b87822e2e3201ac035170d416628284710a4213f282bc52115fd41560cf905384ce0c820a3c0690d2e099414b809d019a051c7d280dd02fd4106182827b06652f965eb80690c7e2f940ca814702da0ada815c263044d2f962ae8be505c640aa389c7bb0e252d7603481470d2e3e9406e817f00de3eec5ae502b97ae3eec2ae863f0c6640ac16e4b5d96ba2dfc7e9c121173d2f965eb855d1f7601a431f86330d2a414c5f2812102362dfc8208fd3174d2f967dd80690c7e18cc34a8be5173e045c5c287e71fa705c406e82e10296099404e8fd304920a5a829c20917b6046c5d050518e3a1b32827cbc1040a2efa826c7a90e453ee60ec826b044d2e0e1e78bcc968b09940fc4b438cda2cd634887a70f761ee237fc79b0dfd157681d8b83144215740348fbb02e203740a48fa5029a05b4057818103423ee459a811b00b6274c43086330c7a040c1608adb150e2f7426183b503fd2cd634a8b3513a60b045a18fd316822d14124822f12f13ee65da8b3d16be2e7c5db8b3b00be02ec024805b1f722b6c54384df160e15145d94fb9a06e274c1898af50a42149c5fbcfb903712ed65da8b9f024e2cea5dac11f023a2cfa59ecbb517ee046c5aa455d970640dc4f1855d173a2cf408d8bc9177a0cf48248bc68abb014406d810b021e065c0d28bbd17aa1574583854517a5157634b86930aba137c59e805b150d412e7bb854ca09308245df5047866a0c7281dc63f056d40268048c188ebb1eec3ae4b83a08e294443088630c7e40ec15b80e720922f2c19b8b83177a046c59e504981ba1f9c0a4904302da2fa408d8b4aa07718fc81d8c5aa08f0c9c38fc31d18e51c4638887c50e3d1ea63d587a8a08b1b5c04b504397963eec5d54b83a082068c7dd82d30216036c5c15041973a1f9c5bf503f975240f67dd8bc8a0770ad43f38bc8a073103c6355037864e40dc51049e393c640de4e9830d14a140d60df834aa0674004635503198d6111c63a502f833e0c92816cb4906993eee0ce8fba82e301a406e817102912d260658b4896bb046c08b8b851f7a2d72815c7e7056940a65e285bd17a1409e349869508b240963128604a047036435d47e5849e094460b4709809630fc61b870903221f92810cb590412304a80fc1a305a60c925ffc20917fd1f9e06e87e6a03b02740518fb4a037406c80e8b5d029e2d8280ec15b02a22e0a80dcb85177a055c5b14fc380a2068c7e150198c0218243058439050d3ffe7ff8b9d03062e7a80bc18117be060c0c28bc51f762e9280acf731915404e61c8f73186d40460e9859703e5403e3d186faa01b2e945c48117168940260029008a01716f4611500997fe08245a150078882309235dc04b012e1aec08250058f8a1c42801c0b1064940067b98c829fff06140c48bbc9ffb053409f4ffb8c7e18cc0cc891505be0c927fccc230b2e32027fbc7b50d8d3fd65e08bd10b2e3dcc5e74ff3896a15627a6c6310d223d343ce4ff199063f6c64b4fef8bd62bd27f6c1bf06993f6e22a8fda9fd71b3c3d986c49fd301040464fe7888e)) (q (ReplayFast.packedGroup 6 0x30ec5ef8b85210230fc2a2852a800300040cf8c1320b63e9c81c81810092315c7e880970da21ed438186e705ea04f4006800b043208a486983d319312e160cf8c1320b63e9c81c81810092315c7e880970d9e1ecc3a680b1014630ec5ef83d3210230fc27b85451872119c01ac411081500060cf8c1320b63e9c81c81810092315c7e880970da21ed438186e7058a027405780a901460534000803520360e1c17a83510286002c06b8219172208a40208088870f2f7c0a78b88806b00040a6819f1826416c7d390390302012462b8fd1012e1b443da87030dce0274051803505ea050c5f5800d0016436410c82290112434c1e98b76806b05340cf8c1320b63e9c81c81810092315c7e880970d9e1ecc3a6809d014630ec5ef83d302a22da401f808b082206bc2334001829a067c609905b1f4e40e40c0804918ae3f4404b86d10f6a1c0c09c8beb070e000401b803518022d9484a8218870f1a5c34983870abe06945c286930d2e0e1c2af81a51826416c0cf8fa718ae3f4481c81810092025c36887b50e0604e45f5814d21bd438e2088466870f304c82d819f1f4e315c7e890390302012404b86d10f6a1c0c09c8beb029a0e1c0d290df170b438c5cf81171709438e0a7811b16fd437e0cf8c1320b63e9c870811b16c62f7c86f8bdaa1c32e945af8ba121bf4074851c1cf21452fae0a88bdf17b6073c1178218870f315c81c819f1826416c7d3818100923f4404b8139026e053436887b50e061acc18580b10152028c34b86950c7a06a45f5814f02a2437c06d90d9070e436c2468385081e00c421981cd203a00441148355043230e286fcb97173243762a28a14870f304c05880af0152028c34b863f0d2a4364159848921b60b541c3842ca1b702c404e80a30816022c5ba84f716f14366609905b18ae3f4481c82c5033e3e9c0c0809d015e02a4021803f16d20d445b84beb9826416c62b8fd1061640e4162819f1f4e0604058809d015e02a40518bfd17be2fe41a890b317d6435e1ae840ea1ab12747a650d3833e304c82d8fa7207206040248c571fa2025c36a87930e361b4c3d1872f058a027405780a9074e41e62c8831583fe0a5c15d832706290d4602480970daa1e4c38d86d30f461cbc36887b50e060f3c1a883a70b2207ec0ff81cd0576086483c8314a1a30c9c14b50cf803207ea866cbb717322de406c81570279431631e851f0c660e742618a0f140613dc858c49f1761427e609905b033e426e5f2902917b1423e2de8402a103304c82d81a520c3046c5d2505f8302065c0cd8ba5187e127c27b852c9fa309647e850498da61e8c397834f005e01241e7908b074d40e662b9037889610f464d4c5798ae10f464c4c57816202bc302860b0c121644609819f20b63e9c0c080a30092315c6208c9904b20f4c04b87510da611a43d184110e5e102c1d3835519211d463a887530f461c7439786d9074e025c1a7835504b240ce2078c389f673e9c5e28bd304b215148304c5798e606640d18bfb02362ee25c1d0ab18e206645fc4b6d9f8e318a2dccfc717510b161628c568b6b16f451044a186123d321fdc25905ea0034007814307f6087a1c3c40f065b00bc0fc42c5816202bc3498695204a0cb40cf8c1320b63e9c0248005218640cc1968fad058a0ca62238386858b067c609905b1f4e001486181810092025c36a87930e360b1418b83290412417a194c19f05ea4122162cc1320b60014861832d033e3e9c0c080b10146012481c82c517b22ff4836819703362eec65180d91f66025c36886d30f6a1e8c373872f028613dc6498f73081e32241a7835d093e0e941e78c7e858b01240cf8c13065a001482d90c320720ca47d381810162028c81b84a10b6e16f42dd8387012e1b4c3d1872f058a2ef484f8bd1032e3dcc2078b9d179e0d3c1ae849f17060e921c3d081089a42c2162c2f5141e0cb40cf8c1320b63e9c0c080490c661a0c31e80970da21b4c36a87b50f461e4c373872f0e360c6c15d83870b6a065c0cd82c501b204f428482bf09ea11c484d8c8e8b6b416c34a8bdb048a08ac49042c59826423c5d842bf858a0afc7a643878162028c31d86950c962ccc50c840b081e0e1c2c644a19f4e060431986830c7a2f7c5e28b2d16da065c0cd8097174a30fc36886d30daa03643da87a30f261b9c36e8769093630e48098f73093e130c082830d1405126e06c84f70b7216d40a1813f0a5614b4179850d0942126c7a650379f4e06045eb9037057643145ef8b6d032e066c5d28c3f01b21aec24f8af509ee404a862c2f5144142c6225819b018941c67b98c8ea073416c7d39033a1562fa45e58c75186631c40cb8bab01b242c4100c1812066025c36987a30e5e31ac1008f73057631a44f1c49f0d75086e609905b1866067c7d380b10146012401b81cf0022086c1a785bd20710cb619682832192304c05880af0c0a001434981ab06960cb413e905b2186067c34a90cd13c62f6462182452189278e60980b1015e02a40518209219e07e482f89e3005e16f483850cf833e304c82d8fa70302012486780970daa1e4c38d82bb0631433e2f68a5094ab09ec52a432d982602c405790c90c0a001434981ab0696295419690cd8412301a7f3cfe71912110c64950cb98e206945d550c98d261a5431250c78d9e025a862c32d05ea243a861d0a104a6) (ReplayFast.packedGroup 6 0xca47e381a304350ca636a87930ed21b443da873b0e061b9c7d381810652050409f800d18ae0bd46348c751ee6423c6354c578daa1e4c3b48bdf187e14ac2a28c3a8653060404e80a3029a0ca41968b7f18d22fa47b9814f02a231ac5c78b6f0b7a00fc200841101152dfe17a8a0e865b2ff463a8fb705ea08a40a1800b04310ca65ef8c3f035e14aa15fc001033e304c82d8fa7030202c405780a90146012419481970332066c09a8b8d01f22e1417a80970da21b543da87930dce1c6c2dc832d1ee62dfc5c182bf01b204f215fc2f50d0614246088c8f166613d45108317063616dc2dd8307057d304617a85b497072edc27b8bb096ff328c27b8fb0865b416c07c82f5190a13dc640831b081e0aec19643298002304c05880af1706069c0d28b8d16fe2e447b985a51822046c1944c119776111c5d84b91834a2e425d0d05b186e16946084b8d971a096412d8c690b4a31d25c6d05b186630dc2d28fd096ff2dfc5c181a5034e00040cf8c1320b63e9c0c080b1015e012404b86d10f6a1b9c3818b8d1ee616945d48ba1027a002c06c821f1f922eea5d0cb831752069c28f82f517422fa25d4cc1320b642045ef4b8d975e30dc63480d917192dfe5c181a516fe16e45d4832986522ff25d4c00118ae110422390011751315e7d8843b19353046809844718852dfe5c181a71826416c2dc8b7f17d73f445f54b7f970616e409c814d0002067c609905b1f4e060404e80a30092025c36887b50dce1c0c39d8c0718123dcc5bf8bfd21562fbc1fd85bd07fe087420880790452023c5b14b7f827205340d2819f1826416c7d3814f02a2046c8708b7e981305345f6814f02a22e4c5b9901d2146302a603cc131803416c6204b839706300484c8bb698032e0c27b8b911ee62f9e5f78ba982362ec25c8c00117da046c5d74b83982600045c2905b01f2067c7d381810092068c09a82f504b2025c5c186d10f6a1b9c381813d00160864114819f1826416c7d381810092025c36a87930e360b1404e80af21a20c5a5c2c0b1015e2e1483f8c85212e41c25c2c5a5190a10fc6414b83829a304c82d800101f2068c09a825905ea067c7d381810092025c36886d50f6a1e4c381871b0b722e0c6428ca317f23dcc0a78151191e2e645bc85bd203a08a410e4b83826a096417a84f71f620c5c0d68bed1ee642ca2dcc001182602c405782018b4a321a09acc6918e23dcc27b8c6a81f3404c27b8c3e8003067c609905b1f4e06040248c57207200045ec8bc5170a096c04b4001840204d450780f9000216e40d390ab02362eaa2dcc20101f240e462b819f1826416c7d38181009216e45f380968d6b03645d245b98d6a080607c800118ae0e74609905b0c6618f40d5819903362e0c6198c7504022eac261849f18d616f427b8ac2826b04d407c80012072315c0cf8c1320b63e9c0c08049175216e404b8c01073a18cc31e84c303522e4401d45b981f20004162819f1826416c7d381810da21ed4373813f01b216e45d54ba981f2000481c8c57033e304c82d8fa7030201245d4809717ce30060d38beb9866096c63a4be79826416c0cf81a90076096c5d6d06117bd2ea600086b50a3e069c8558ba18236432a35ac0f9058a304c0cf81a91f8e2f9c08d80f92072304c05880af0152028c5db84f71762103c824835d175903e6000903918ae067c609905b1f4e060402480f90346432c6198c7504b6025c36887b50e76080435a8c6a8403067c609905b1f4e40e40c080490002315c63a8c3304b6025c05880af0152028c0ddc40f20920d7463341358002315c1ce819f1826416c7d380490c6618f409c8135037606ac0cb819903362e0c5d584c3186631d424f825b158616f41004b9184b62d7e5d28c3f06a3127c56441bb8376068c1628c131f8e086e5f3811b175106ee0a680012072315c0cf8c1320b63e9c0c08049186631d45f4825b029e054404b8b8f16de1b4480e87b5180e08a435987030435000681c8c57033e304c82d8fa7030201247e880970da21b4c36a87b50f461e4c37387030e5e1da45c28001032e066c0e781bb06a204f45c8800b01ae036410c8b7f04522d245d0822f16bd0d460cd81971826416c05880a300920bd482f8c3b174a30fc61c83d3093e103c1a783a4839f283c17a8ba5187e127c29641bb829a067c609905b1f4e40e40c0804918ae3f4404b8b850002066c0cb86d30f461cbc36887b50e061b9c09c8b9103760d446008c09045208645f581cf17413026058809d01461a5c34a8089011e006c020840f0859300631e8633073a130c866909116bd2dc615d831a86a318f4319839d098601bc0ab90cd21222dfa0ddc0a9015e02740c08c13033e416c7d382c52072315c7e88049012e2e14000819703362e441a886d30f461cbc36887b50e0602c405186970d2a06ec86c90e121b62fac114901d16e2435c2194beb833e304c82d8fa7043208740e78c15182216f460441bb815e304c1628c57033e416c7d39039030201247e88097170a000404e869500de09245f581bb052d2fae0cf8c1320b63e9c81c81810092315c7e88097170a000436a87930e36071c1938316972318f4319839d09862e948488c3e970b40e462b8c13033e02c405780a90146427c207904906ba2f32000c19f1826416c7d390390302012462b8fd1012e1b543c987690002))) (q (q (ReplayFast.packedGroup 6 0xc6c15d8317064e13dc34b869318460b0c1608bef170604447f981c8857f029c27b82be803b1cfc00e806d1ee6114c205840f190a10441a7835d18fa0f3c64b8fe9087a030c30286090c1616442348f5520c1007639f801d1fd309a4139908a803b1cfc64b8001003a3fa461f908103163f5c0c18c7117f20c947e582d9211731541038c28a10318242c8873f191e000484a8c71064a422c8409049887601241aa9048a12b18242c8843b018601840248259012e1b4436987b50f461b9c381872f07f64184840cc850b4a429a830c04920930f4c1d34fe98e7e412200ec73f191e325c05380a108ae32148408c71207230fc00e90611fad00760008321064a0f4c39f8c8f06aa10ec061801d00c2012484583a70b2218043058fe9049e3154848c33518c53fa621d80970d9e1b443d987b50e9a1c0c7f4508b991e10ec061806100921cbc3d186d3012e093c12b8c5518523f2c16c8bf902362e0a840c73f08ae32141e983550142029c21d80c3003a0184024818b207230fc12c80970d9e1b4436987b30f6a1e8c3a687030e5e0e9c2c886010c163fa6234841107f2104c20a821d18fa2de41148fe89897012422486b718952dae06080b916d5312e024872f074e0f3c60f8207189540ce205840f08220d3c5d4473f8e7e09cc134824d0166029427b8b751ee6102c2078411069e40ca83ec18d00c20124061843f1752025c63b86cf07b21ecc80ec74d08d13ed66128faf840e31425bad01b189d1cfe00086970d261a547da86050e7e01b42058b75081d31e61e78c788e7f3ed4302801d0e7e13dc00086970d2631ac645832121923f2c7d7855f17de1514402501b840e308a7d7cf81066a3eba7dac01d0e7e13dc22b84531902406c862473f80021a5c34986950e7e01b4229840b081e18145bac02306ba407405a473f8e7e09647da84f7031a007403080491706322c06c80c3087e025c36786d10da61ecc3da87a30e9a1b9c381872f0df604f45ba86050c12182c2c890311902169461182c103a607ca5bacc8b087e029c05680a108ae32041e98b9116ea086239fc4f7170a1cfc03684530046103a7dac051003a000434b86930d2a1cfc12c8fb500da114c205840f016a18141ae901da03a10da819d03320e3308482fc207189940ce5d48c0f981e08146124fb589ee063403080491916030c21f80970d9e1b4c3d987a30e9a1cbc7da86050c12182c2c89031190216940cf5031887e030c02483d308da14841d44fb580c213dc64580c3031a012421f80970da61e8c39786d10f6a1c0c37380510002029c050845719020f4c5c8821916ea04f4069800d18cb0e94603c49702192e4602481cd001e074c1d3908b18452dd60a686970d2a08a45ba8089011e01042164b758d2e1a542198b7500f227e248ac14d0142029c0a78151172a3ed45ba473f89ee2e147db8b9120250076632801d0e7e09d482f8c708e7f2edc82f8c7102362fe448a8c62803b00740308c0700da114c205840f08220d3c818824d04ea31b439f8134a0631a54603806d08a6102c34b840f06ba10dc0119030980f007427b8c65170631ac13a811b17de245462f401d89ee0bd46038021003a008c05580ad044e40ca632cc6520be31c413a9061a03e318a82fc2f5187e412603590399f72429a632c051180e40e409a827500020c8480f84f70d2e1a5480d806d08a6102c20780b50c0a0d7414a8c65086d40e627b8051180e406c03684530816103c208834f2072093413a8ba918d940e634a84f7203601b4229840b0d2e103c1ae843700a240c600086930c0a02d480ec0cd0c49406e6358275203e317a603c4f705ea301c07c806b1f72067c7dbc06b04de089c0178453081d301e17a8b9189ee000434b8695170a01b4229840b081e1044017834f06ba10dc5c88ba9187609bc1134ba980c21cfe06183d30e7d2e461268253016a089c0668c2e970b30e45afc06b057f3ee40cfcc23030308146064001833e00040618bd3057e283c0c081990002030c5af82f518d92d7e609800101861ad682d8c3a857f0afc00080c32002322c0c084f70002030c0cd8c968b73328c24f8bba858b18f4319839d09862d7a15fc63d0302066c3198197073a130c0cc80010186304c82d8c3b176631b417a9091192d060683e80019826067c05880af000206045e78f730b4a427a0c0c001033e304c82d8fa7030202c40578049057e0b140cb819903362e345c280970da21b543da87930dce1c0c39d8769172216942dc813f180e1ad22dccb911ee62ea42dc8c0901b2050c17a8c87a15e31aa2dccbbb0b7231d25d4c683165a30cc8098ba5187e310c06c814315ea0c0c24d4b91975e30dc63485b981b20ca617a8142858b0afc000819f1826416c7d38181016202bc02482c5034e06945c685b906522e447b98ba9180e1b9c3da86d11f6e025a603c13f0282036417a8baa865316e416281a7057e00046038329190e3dcc7dbcb7f2061321e6448fe7065b11048004329980e16e405780b11826000416281a7171a069415f819f20b63e9c0c0809d0092025c36887b50dce1c0c39d832d06523dcc60480d902860bd408d8be898132eac5d883fb211d0ca663482f518110b16609905b065216e405780b100022e3401d825b058a315e7e38c30865316e460982c500022e1415f819f20b63e9c0c08049012e) (ReplayFast.packedGroup 6 0x1e8602480970da61e8c39786cf0f661d34036906120620d3c305840f06b3028414e42c381f20af400e835905861e8406080c318da099c62847a1803a0af407c835905861adc03680b3081e0d741a7824d1ee641fc0c680610092025c36987a30e5e1e8413390711896165c80447a1803a1adc0248135183a423463342c380da02cc207835d069e102c208824d0c663dcc31d85b320fe0634030804905ea0b0c04b80c32002326c1958a1c85870934319863b0b66063436a87930e360b0c18d8a1d144217ac83e81f118490b0e36a87930e3618cc31d85b3058630b21acc7a106b22cbe05f80c1018631b462885f99f962fca1acc0f9003a1e8435b825b0c660af47b9863b0b6641fc0c680610092025c36987a30df63fa48388b8320fe01840c686b704b6012404b86d70ed61e5436987a30e5e1b3c3d9874d09e213d4341909f0b2e40c450e85f9040e171c17b82ef165e0d6284fd00918393fa600e907f00c2063407c87a10d6e096c02480970da61e8c37d86cf0f661d3431982bd1ee618ec2d986970d26427c7f48a1d144217ac8558bed98d23f2c5f6855f21b942ae1e98597211230747e58bdc9fd301840c6825b0092025c27884f502720bdc1778fe9212d429e634832121470cd462e509f9706320a7f4c6cf0f661bd40008fe9102331a44088fcb0a8a2fb284bc001182b307460a83209fd31b5c3b587950da61e8c37d872f04b60004024868303a6165c7f981f3166231d615d83249707096c0008049184a31b40e98597064a0aec0f9481198d20c847e5832703722fb23d0c01d0c660af47b9863b0b6603e40c6806105ea09645c18a1d1022030c3d04811944218cc7b9863b0b6628742f58a230d261a54310907f0092025c36786d50f661e4c3a6871b06360c5c193881100da000434b869518ea102c20780b51eb30d74066843698eb18cc7b9863b0b66287483f80a11eb2165c63a8c249eb307c46104c75944217ac000859707a611b4844853d03922f725c1cb830186326a5c1cc2d04b218cc7b9863b0b6641fc02480970daa1e4c38d82c3943a07c418d40f9803a000416180f920b630cc1388325000a0b647e58bac81f30b0c07c8b8304da098c5d4cc1d040e31225c1c0f9003a0b0c35b82bd00022e0c5d490bd04aa097c1908c19182b0cd460d4ba980da089c017840d0822088c11486331ee618ec2d9907f031a018402480970d9e1ecc3629081182a109411e8f588f4330942cb8c828d6f00ec63a40f985860af47b9801d20fe063403080491886305c619825f01f22e0c35b8ba881f300746218c1704be03e415e806d0166102c2078411069e1e825d4c6dd00020c9415d8709174a407c61842c3857a01b416180b3049a102c2078411069e3fa482d8ba89fd30af403682c30166103c0178fe904c6425c11250998182030c6285097803a18cc15e8f730c7616cc036840f06ba102c8198f598d2e1a4c34a84370c42021c7ac8139144228742f58a22a06730b41038c589fd30af403682c30166103c1a7840b082209345d4c0f90f432ea461d42c3857a00745c182c320b603e482d8fd100da13c427a84f718760bcc050903285e7416c61d907f00c206340248fd1012e1b543c9871b18861a4c34a82f3063218847f48c2e8633416c7e88317064e1a4c34a861b05390bce82d8c3b07a641fc030818d00923f4404b86d70ed61e5436a87930e361b4c3d1872f0d9e1ecc3a68c43165a1a0c349869505e60bb47f985910b26165431887a10f361e4418c8621185e183c58f84690b96170a18cc05300da07fc0fd82bb005e0c64206832708220a7430584689fe717e42fb85c706b12e0e06080b9018630ec628823d16ed0b0e00e830b217a18cc15e8f730c7616cc036907f031a018402486930d2a025c36787b30d8a0b0c5c18223044e08a4017840d08223fcc09c8a21143a17ac5118621047a3054840c03300fd3fce20882290092025c36787b30d8a18cc31d85b30d261a540408c15047a021c3108f59920624042f588fa982b42dc5b34b83803a41fc030818d061642f402480970dae1dac3ca86d30f461cbc31982bd1ee618ec2d984f109ea1a0c07c8b2d182e165c58d8a1d0bee0bcc17685c718760d6602483d320c20ea41ac90d4858701b403080011886088c1138229005e103460a84111eb200dc03f8b7a857f324c31d863317050af600e84f720fe063403080010092322c06182bd049a025c36a87930e360afc61c82c318d609c41338b748587027c05584f71916324c349869505ea0b0c1328ff2858713dc64982f50c7618cc1618b838b661cfe7fc8a1c857f02947dc826316e90af627b8c8b0186007464984f109ea41fc0c680610002012415f8b5f1872096c04b86d10daa1ed43c987030e360af4029873f18d60c9400282d91f962e0c08d8bee8e7f322c64986930d2a0bd440980b50e7e033c7f9c621189e3fa63078a228e7f322c34b86930abe43745f742bd8002308c15e8c6b18fa0c8215ecc2303a6096c599818d00c21a0c17a8219043e0c5c18d85cd060a16ec15e42bf89ee322c061801d192641fc0c6806100020124050845b073a0afc61c825b012e1b543c9871b0e7e04d4192832118fa308c1688c5e98fb081c62f8335189d1cfe27b8c9304b6322c0c686930d2a0bd418b83270c36288c307829d189d0b0e17a818d04b6)) (q (ReplayFast.packedGroup 6 0xfec7f98fb4a06f073412c80610316012404b86cf0f661d3400e8001206e09946298c9308b2181429b860b191614f48604c5380a6073412c80610316012404b86d30f461cbc36887b50e061b9c36787b30e9a0bd400e800107f6314c1e99049183e0e942c8841107f2105424b90cf1016087429d8229014211640468b7aa06f0e7400e863b0c6640dc649845920ef09a42d78608a06f073412c80610316012404b86d30f461cbc36887b50e061b9c36787b30e9a0bd400e83fb1fe6314c1348c9a9fe7000402483d3183e0e941fc8497043e14ec0e984591859314e0008049189614ec24b83ab0b22182464d4c4b88b2326a60fc04907a60e9483b8466839b062c00e8061039a0fc460f8c4b1f6e40dc196c32d1f61312e1f89013087a30ea60fc00108a214ec24b806d081e0d741a7802f1ee60c2c0248c4b1f723edc11390bd04c6025c36987a30e5e40cc8388049074a0eac1e78597183d312e00084510a6e14f4036840f06ba0d3c205841107e2404c61a8c53079e1cac3d9874d08ce30ea0e6cc4b039a11042238c8a839b312c130818b003a01840008049012e1b3c36986d50f661e8c3c9874d0e5e1c6c0e6905b1872303461b8fdb08aa2e9429d84af1f5f047c61e4c0da0b601241aa8c53181a30ec617860f07a611b483b83a498a70004024853b092e0e941e98c3a981b09941aa905b00a6098402480a118760f4c82483a50b22125c299853d03fe11b415d9086839b312c130818b003a300403d81cd003a3034613c00118423f6c22a8ba30a7612bc08f8c26981b000460680b30a76417c7ed84af040e314c08f8ba6981b01ac00086970d261a5411182270042092c82f84550a7614dc05a84af0196158a0e6c261031604d65ba806120ca012404b86d30f461cbc2cb90491f5d01ee03580610092025c00e800104c608f41118227045200840e6807b16ca04d46404b658d2e1a4c22a853b0a6e02d42578137819e158a09ac6d10f6a1acc36787b30d8a01840248c0b16e600dc09b407b80c2012404b86d10f6a1acc36787b30d8a04d401b820518462d9c1aa807a826b1b443da86b30d9e1ecc3628061009230345b28355006601ee09a807a98030984030818b0092025c36987a30e5e000461c8c171fd230dc7ed845518022e927f4c597209230ea625c01d16e22e0a600c53b01b20b0424b86ba97db0f4c64d4b83988601ac7dc90ba96e33004000845905860fd45b6cc17040e30ba598c443087a322a594c25304ba30621fac6930d2a09bc81242c388b214ec24b85370316018434b863b0c661a4c13486090b5e01547ed84af0ac6033c05a806b1872305c61d8ba504ba10ec15ec0d901f30b0435d401d803a03e415e8b29062e31c416183f4862f2cc4030818b05ea0c5a598c0c3192d0c5e651831718aa325c404c6930d2a183c3108a22862f3dcc18b8ca3190a112c12d8049012e1b4c3d1872f0df6202402986d50f261c6c1328c97166241842c88b7103fd2cc6132806d069e103c05083189013328c12d8c8508960004024863b0c6630a42d981d30b2e07cc40483a905760b0424b8111176d2ca607c82bd165230fa18bcf73062e3212594c06d20710c5e1e98c96857b007407c8ca3191e0af405f80c101722fe462a8b791f9631c411e8316863716cc2cb8a1a847b098c11e42bd803a03e464782bd18e20c6c1facc2916da001218dc0f905870b0c000826721220c8215ec01d01f2328c15e905b062f304461f42bd803a03e4651844700c2062c0248261012e1b443da870318520af461f85bd05ea074c10f42bd81f230a400e8ca3088e01840c5804904c2025c15e82c3840e315215ec06b0da21ed435986cf0f661b1407c80610092098c11e8223044e2de411481cd006604de840807b07ea04d609b801081f3007415e80f905860c5c09a80bf018631b42fc8004826b03e400e82bd05860c5c35b825b20fe06340308049012e1b3c36986d70f661e8c3b5874d0e5e1e5418d8005189204d463685f58c1e13d42fa431b803a41fc030818d01f20af416183170d6e096c02480970da61e8c39786cf0f661d3418d88111ee61a5c3498a2117da13d6036804907a613c42f58b2889e30f4c03680491fd10c6e030818d04b613c427a813905ee0bbc18d881198da1bd67e38c608637099402480970d9e1ecc37a8f730002204402480970d9e1ecc3a686d30f461cbc132806d07a60c6c2ca85930c1a2ca623684690a4210441d2834f0819183631986830d2617ac3068a871e9a19245988b211f8e13a433e431b87a6012404b86cf0f661bd436987a30e5e1b5c3b587950d061e847f983a9064e2cc429081b91f962ca218bc18d00c20bd418d826521320c6c132825920fe012404b8c4b0d9e1b4c36a87b30f461e4c3a6872f0e360c5a18dc05704b2084483f8049012e1b3c36986d50f661e8c3c9874d0e5e1c6c18d8c4b062f0c5c83e86930d2a18845c18c50a0fb28847b9806d20fe012434986950c42288c2f5860f189a0f4c7f4d06107520d3c2908c67a1c61032625d07f04b2012404b86d50f261c6c349869518b2188418b8b838506288a18dd07f0092025c36b876b0f2a1b543c9871b00a6312c18d831705760c9c5c186950bee182c14e80cd04920a62625d07f0092025c36a87930e36014c7b98c8919360c6c18b82bb064e1e845c1c59103fd) (ReplayFast.packedGroup 6 0xf4c17783ff049a165c2798c1d04b63f2c04b818317b90936024807b003a000429d84970a6e14f405b839d065a1adc1e982ef07fe112c319863b0b6601841268a1c89e70e747fc859700da103c60b802f205510161d48f5508d90ffe225839d0d9e1b4c3d987a30e9a1cbc23383a5075210441a784051ff10bbe1e980b7073a01ec19686b70896007400085370a7a14ec24b806100920d541d2872b0e5e1ecc3d1874d0da6119c1fc8a21049b04ec04b824d04be425a03dc0b7003a115422c807b18d20bbc62680050637081c61042ef800202cc05b801d08aa429c03dc0b7003a116403d8c6d05de314400282f7840e3092177c001016602dc03d8c6d06420cd4630407b816e007422c86b708a21a4c34a807b05de188417b800518d631242de860f163d0bde00e845905de0c6a0ebc6d30f461cbc36787b30e9a0f4c024835520920e942cb8497183214cc30781d685df02dc00e845107fe0bbc6358fc718bd0bbe17780b7003a116435b85b500f50bbe1ff801d08a202cc05b800105de31ac1928fcb05b22f9a177c43900c202dc00e84590d6e01ec12d80490276025c36987a30e5e1b3c3d9874d05de0bdc1ff83d309f213cc1aa9049074a164c2ca84970a6614f4306846c87ff02dc00e807b08a202cc00083ff0d8e31ac190833518bd1b1e00e84590c66115431d85b3016e1adc05980010b7a286c2cb8c1487ff02dc00e84590d6e01ec12d8451087202cc0308001009204ec04b86d30f461cbc37d909703a6165c82481f318ea31aa03dc01d08b202dc03d83ff20b6001461943ff803a116403d831b816e1adc2288455087218ec31985b3026a04ec12aca1d0b2e202460c4135826a073612a825f183104f61038c1680f702dc03d905b18ae30ca03dc0b7003a116435b845108aa10e403080490c7618cc2d9813d0e7e073403d823d1866305c7e5825f1fd2405c35e407b816e2dbc03d8fcb03062d8a0e6c6970d2a01bc20a843313f104f605b801d087202cc0308001027604e409e803300f608f46198321066a30c203dc0b7003a116435b845108722da403d8b66827b02dc00e84590d6e114421c8c39184601ee12f807a806700cc1aa841500fa1b2436387a30f6a1cbc3a78c1e816f0074000813d016e030405c80c318a22cc417a8b7700ce073418d8b9120020c6c185851f0c7e18cc6418c8b1fe20ffc612805505c20b0410f89850b7a326a18dc4551905073600e813d017e02e40618b7700ce03046288b3105ea02dc000863b0c660e7418d853717220cb40e68c9b0b66102c5f98c25084a154c2cb84a107d227ca5c8c05304ca02d218dc01d08a20c6a0e6c39d065a322c64d85bd03992cc65bb823d18750cb631d863320ed0c6e09e80c30172030400e8c4b191631445bb823d182230ea0e6c39d0c7618cc18d8c24827b0074000813d07e2114429b81cd16620cb448a900116671a4c34a844118a63ec2196c06d003a11442078f730002008c610832d043e417a196c3f106592cc60e6801d000204f422885370d261a54225843d19362cc4139891520492cc60368451081e008c000821f1f6912861ea83cf18f5073600e8001027a114429b853d0a76125c036840f06ba0d3c20584111ee6073412c818b00c2012404b86cf0da61ecc3d1874d0e5e128463b900107b2119a48ac06d081e0d74011840b0d2a099405a80cd039512860248c1f18f20e9209ec1cd05ea0074000813d08722cc42508c811fb624542d28c930882322a2d2c2730b4924565d8830b0c7e18cc61182e105822622250c01d027a2cc421d8001087214ec28f8001190612bc1ff811f1929087e31d863304d218245b285ae827b073400e8001027a087c6088c811fb611545d8853b095e047c646421f827a073412c801d0002075429d8497057e0d5c613821f057a32047ed8bb086af09cc1009026857f00040ea853b19120d5c257811f193d08061328200843f007400081d50a76125c0e6825900c2062c02480970da21ed438182f5184e074c10f83f9057a0d5c15f908287ff3fc45d942bf84d20afa1abcc891fb62eea15ec18b00c20af215fc049012e1b3c3d9874d193200040ea85370a7a14ec7ae84670c160f743028c9f095e32220eac45508b2322209ec1cd04b201840c58049012e1b4c3d1872f0da21ed417a801d0a3e00043418bed18222ccc0ea853b092e087409e83a4843b0f4c645413d8e061b9c030800d001e0d5c09e821f0432142418485b71e9d07560e6825900c2062c02480970da21ed43818bed1822075402985e90da61e8c39782f50166322c1e98b91043208a410e8809189d08761e980a10166014c030818b0092025c36a87930e361b4c3d1872f0da21ed437386cf0f661d3410e907920c1087605080b300c2003409e814d122a0a6c5f7860b1ede075e29e846c83ab2fb42f4839d039a0964030818b0092025c36887b50e761c0c37382f5057e17a4319839d0c7616cc17a82590316018434184f909e60fec2de83ff043e286c10e85d90016074c0eb81d50b2a04f459584a097db00743498695206e3fcc5f68c9308b2314e139902497db073412c80610316012404b86d30f461cbc36887b50e061b9c00e800107f6314c05982730a76125c5f683a49fe740dc5ba81cd04b201840c58049012e1b4c3d1872f0da21ed438186e70d9e1ecc3a682f5003a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c36a87930ed23dcc16d874f07ba0f2436b876b0f2a1b4c3d186fb015a1a5c349834f001a003c0a182f507f6125c1e1859103e608141868c05148617dc19e84650b2b157c57343fb831610e405980ad014e0af42968bb7187e327411384b50b29050636887b50e061b9c0c580611f622e0c1fd814085b7062c21c80610d062cac6148c23185a14b45078af50a56125c176853d0a8a126c5ee82db17451d3e00e86930d2a1d3c0a08af514de0ecc57785eb0c362bda0a0c6d10f6a1cec373818b08720284053801d00c23ec45c183fd05ea10442098415028231fc5bd814d0082022a3a7c6d10f6a1b9c0c580a1003a0184000800d027e08140a68c050e661cfe19e81c28e671a5c349855f17b606bc57346d9839e3082364c18b087202cc053806108a6115c6408c2104ba025c36786d10f661ed436286e70e061cec2fc83fd00060fec306cc37047a088c5b9822900fd17e612e80a1014e01842088413082a31dc5b9823d008230dc852808c839f081460540b7803a18ec319839d016e0cb42d981cf183a075c35b41cf873a02dc19690bd07a610f400e8061000201240c580970da61b543d187930e5e1da42da84970bf2033c306806d081e008c01680b504c604340e7460d8da61e8c39786d10f6a1cec319839d0c7616cc21e801d00c218348308ca51ff2165c1fe86c7a11e105460b823d16cd18361d08aee8bf3012421e83d3073a0cb436987a30e5e16d436887b50e761b9c36787b30e9a062c319863b0b66007430685f900da102c2078411069e11a47f790608bf31a4c34b855f07a610f41ce801d00c217e48308ff90b2e100c6148bdd0bd64222306c6930d2e157c00e8ca317fa2e0c2a290be8bf30074030800d06aa0e8409f8bef035e2b8a2dac39d074a0ea41a7835509e63fe464940b7816e31ca1c3c5b303af165c57740b787a610f41ce8061000201240c581d7217a116c04b86cf0da21ecc3da874d0dce0e1c24b85b5016e02b4053810d05b600b429e8c66816f02b400e8001016d16d6030818b0092025c36a87930ed2029c00e81cf2072127c83a43878da61e8c39786d10f6a1b9c36787b30e9a062c05080a707a610f400e8061000201241d283a9069e00342068143027e104417a814d08ce2e0c29e81af0b2e07145ee41d7831602cc05680a7087a01840008049070e125c0eb809704b209746148c17093e089c5d18595805604320ebc387092e075c22980b307a610f400086cf0da21b4c3d987b50f461d34373872f00f641842c886010c1611b409b853d05b70284056863f0c6604440e4833d05b50e1e229818b0166029c1e9843d00c20124177809704b209745c28c1706aa08f411183a516ce08a4399841520a24202177c0490da21b4c3da87a30dce1cbc03d83a483af114c0c5843d003a018402486970d261a542af81d7012e096412e8b851852305c5ee823d0a8a10cc5b384151529075e22980ad07a610f400e800100921b4436987b50f461b9c397807b074a125c05b81379942127c5dc40b7821a062c05980a700c200ac06980db044e050c09f82f5070d01ee0c5801d00c200341aa814305ea2e1200ec0b7165e00742da807b0b2a09c4813800480f7075c09b801d000201ec29b853b016e0bbc34b86930bf2320a2dac1d71f6a165400e800100f616d22fcc4af0ac5075e09b807b016e075c2fc860d000a1652306c0b700f60074000853b0a6e04dc0eb85f90d6e110482d849700c21a5c34982650b2a0c947e582bb05b210142b184af186e2ebc12d90228bf30004349869504e616943028c690642428c31241d7826e0074000807b0a6e14ec24b80b70d2e1a4c0eb86b7088216542da81cd20e23f6c25785630bf2081c61345f980c204c45a88ba701b23f6435d45b58a6e14ec34b863f0c661a4c1338fcb06420c942b1833509620b7a2cac137003a000403d853b016e164e6348fdb095e2eac08f8c6e83af007405b807b0276075c27cc6930d2a0ffe13a902483af02dc5d4413b800214dc29d86970d260cb425785631f9631ca09bc07b016e04dc09d81d704aa001463642558d261a5462941d7827604dc7da413b826e0074000807b0a6e14f429d8497016e0184024843d07a6075c82d824d0d6e00146198c4904b6183c23687530e3a1b6404b813b10110936139824c83af0f4c21e8137003a000403d85370a7a14ec24b80b700c2012410e86b7039a095409d809703ae0ffa12ac633073a18ec2d98254843b0f4c024824d04ea2ea209bc0b7043a04dc40844058262060c7ff8be906570b641924137843a0994000801d00f614dc48a905b0a7a14ec24b80b700c2012421e83d3049a1adc09b8c6b18723f2c192825b17de0aec16c818320462ec209bc0b7009201ec00e80010a76125c29b853d043a09941e9824d0d6e10f403086970d260d541d2872b0e5e1ecc3d1874d0da6119c20a83f90656025c09d880b13ea2e4426f81368657416c12d8b6910c603345c8424d887a1814304860b0b22101210ec39d00f602dc00e806100920cb435b844b049a0cac10e872f0f461b4c04b818305de17e45f442ef9f9631b210ec44b073a000429d849700920bbc1a7835509e63fe410e83a889e701b4207432b84be3092177c44b000214ec24b804906560eaa126c0b7073a01ec19686b70896007400085370a7a14ec24b80610092) (ReplayFast.packedGroup 6 0x8041d482f2840304ec100800e837704ec007905b003a0184000804907a606ec1778beb012e1b443da873b062e30cc35b8c7105b614dc48a8c6a862f1b4c3d1872f0da21ed439d86e7001e416c00e80610002012418b853b0a6e125c48a83a50bf200341944317803a01846518c3f062e0b6c64742ef87a60e74007826520b609341778c70849b0f4c00080490a7614dc24b853d04990bbe00e8c3f212a0bd41bf8c8e837704ec007826520b6014c00e806100920bbc5f580970da21ed439d83a918661adc16d8c6b00da06ea1d4c13b001e0994029801d00020ea436a87930ed2003c82d801d141e14ac17a854517bd0bbe09d800f04ca014c00e80010d2e1a54177840117d2033c05a806700da2dbc2198c6b0937105441344018a3e1002177c00f04ca04ec30485910c0a182c82d8053003a000417783a9819e211c05a42ef8a3e0f4c1ce801d00c2012434b86930abe0ea41778bdf012e0bd403d837f900627bc205840f06fe0faa1d4c545211220ec3a8413b801e0994000813b04373f2c1928fc705b2086a18ac45718b90b6e1aa908e82830e940068355020a2ec209dc2db0276062c2c9845518d104ee16d800f20b604ec00e814105e730cc63486b71ee6321a0a0c00f20b604ec5f580610092025c36a87930ed21b443da86e705b6028400e800102820bcc5bf8c3f08aa30da179d05b00a60184341852d141e2bd4295849705ea0bb429e854520262cb424d8bdf174a04340e280d31ff90b6e09d800f003a0184000804907a60bcc0c581890b261adc5d5845118d60d5416d873d0f461cbc1d442f3801e416c09d8beb003a0184024809705e61b443da873b062a31c435b845118d60d5416d4315801e416c09d8beb00c2012404b86d50f261c6c36987a30e5e1b443da87030dce0bcc050826500a6007430682f50286003400590610432164411483148c1b416c61f84510bf31b543c9871b0da61e8c39786cf0f661d3482d8b83181a30e2179c3d30276003c00e80610002012404b86d30f461cbc17985f907530ea462d45f98a3e0e74319863d09860d445d542f380c2012404b839d0a3e116c050801d16fe1b543c9876907e2003c132801d0a5a14ac24c853f05e50ea6132805305aa2d140ff802b0b22044c24b83a88277003c82d801d08b2115c2c9813b0b2b31a45bf8c368b27062c0c68c7088031a5c34981ab0a8a165209dc13b001e416c6188c5b070f00745bf413b88a61164050800f20b60184024813b012e310412c8c7285df2fa412c8bde827704ec00783d304ca014c00086cf00f61ecc2c8874d0c0207fc30582d508da14f4177833d03910bbe5f48bf9173e127c177413b801e416c00e806100921a5c34981ab0abe04ec04b8ae70a8a31c412c8c3e8277003c1e9826500a61b3c3d9874d00f6164430081ff0c160b54844811b176d01ee36987a30e5e1b443da86e72092418403d8c6a801f003c133800106420cd460d8001001e099c1908335210902de03590ad107d003e607800f016e0e1c21c843d088210ec09d8fb0870f02dc60e800f003a0004200853b02761adc2c9863b0c660e741c34401803a018422a845908a231a435b8c6b0b2e0d5482482db057b1cb40c0c7b50e7502de007801d000202dc21c843d088210ec0c08fb0816f062c007801d00c2000402486970d2602dc29d8537092e060485e80970da21b4c3da87a30dce1c0c39d872f039e100415f8c2700aa3dcc7ed84af057a30242b18c01019e16d6035826301691006000853b092e00740c080610316012404b86d30f461cbc0e786d8858701b420541cf80920f4c2da4181865a09a402a8f7316ca0b0c17a8802816f062c007801d00c2012422a845908a242f404b86cf0da21b4c3d987b50f461d3439d872f016e30846118c2d06aa1b1c60f40b780c2062c02480970da21ed439d87030d9e1ecc362845108aa02cc053801d016e0f4c0ea8c810bf210041fe85bd0006183205bc63308b218ec22a85b308a202b40e780610316012404b86d30f461cbc36887b50dce007400080b705ea050c50380d3001a03642cb83a5180e2eea05bc0610316012404b86d30f461cbc5c1859720920602007c0b707f6003c83d8c1c87f710fc21d80c4801f062c00780b7003a018400080490e9e42f404b86d50f261da4404805507f630a450788470a560bd42a28c1717ba098c06780b487f701840c58049012e016c00e873316fe3dcc02a86d50f261da436887b50e76062c00e806100020fec2958a6f0a821cfc1318b5f0d920ff42318af68e7f404c61e83fd07ca104c61a47338da21ed4373818b003a0184000800d027e08140a68c050e66033c39f48098c7618cc64485b315de283c57a88450bd60bd457b8c3704c61b223a7c01d00020cb4134860500aa1b240d08b7f182d1b260358223052602d2007c0b7003a018402480a7016610e40078c7118d206347b9845718d642f435b80970d9e1b443d987b50d8a1cec16d80030d9242bc61946c9847a088c5b78229082a01fa16dd08f07fa30cc20a823d16dd003e21c80b7003a0184000804903161b2485e80970da21b543da87930dce1cec3b486d91ee60b6c3a7800f16fe1a5c34a83fb0a5611741fe8a9f202608f421943fb991e30fc1fe823d082a2de2007c0b700920074364843900c2062c85e809702821b6400086d10f6a)) (q (ReplayFast.packedGroup 6 0x15436481a1182d075e10d8269001a029c229845908ae075c09e81cd0066097410c421b8172030c5984219887209a402b8c98827b00340008bcf027a30da0ebc00d00022f0409e8c16839b00340008bd1187204f67ef814a80af00345f283f9003900ce0c78193176e3eec5ea401d80ca0f4c024800f012e164436786010f66182c80e400f8092019435e9048801b015c007801d027a003401d80050066081c803400d801e003400e843918a2095417b40b7a13a290a03dd015190500ce7ea8c58803b003c00e813d0066001403d40359ee616ca019c13d003a0034007800104ea0c9401a824f00660aec0308c2505b209545d980b7026603640c489e2827b00346368387006b003435a8034826b402c6164035801a3094019c207003b00340078c50801b003c00e80010c7e18cc0068439087a110421d83fb1f622ccc27c8fcf006a3dcc7ed8c6b184600cc5b84035887a0c6a019c2e117620bd41608982801b003c019800d000a00d403dc207201100d60078033001a0014177400d801e1a4c34a80330c42007401a8141006601ec82d8beb00c2012400e800d001e1a4c34a8621006a04f40c580970da21ed438186e7026204d209ec6b718d230cc3078f73065504d6621906d043101ee01a801d0066003c34986950c4204d201ac00f003a0bcc007806b1f720bba019c00d001e00040198275064a00d412a82d1062900d6007807b006a13e203dcc4d08ae13e2019c00d001e0074019905b04aa115c2ca4033801a00cc10d801d16fe003c0068033006a0fd409e403588ae0c6a019c00f003a313422b83f505e50036007801d0c7618cc3498695073a00343108033000a2d6c2d9814103ae3062019c00f0d261a540068621003a01ec82d82f30066062c18b4033801a01ec82d8beb003a003c34986950c420bcc01983d300c2012404b86cf0da21ecc3da874d0e76073435b8c330c1e0b6c4208469006a31aa0e6c00d00f6416c5f580610092025c36887b50e061b9c00e800f0d261a5431082f3039a0bd410c407b801e003400e86930d2a188403d813582823f3203dc39d0c6618ec2d98c1903ae3162006c033001e1a4c34a83ff001e00cc12a8001001a062c2c9853b0a6e125c29e821c801b0f4c0078061009201ec85080970da21ed43738703001a04d417a821b840e307209ac00f0d261a543128218801b0184024800f2142025c36987a30e5e1b443da86e704220074000905d1002050c069800d01b20e946038ba680f7003c09a807b1652094460e407b826a00cc0308049012e04f47db826f176a01ea09ac00f189230bc7db826f043500ce007801d0d261a54019905b026a001431082f3057e062c2c986b718661144307832b98d616f457842bf803a003c019905b026a001434986950c420bcc5f580610092025c36887b50dce1c0c15f821905ea0c5e0a086b68433007403081431416002c13e821885e7417450742bf8d261a543108c2f039b310c0a0c60f15ed04d601980b30002116409a859306563f5a09ac45308b200cc82d80b307a60e74007801d00020124319863d026a0c84192832705760b4416c84c3039a05041278201158608544fd414187a6003c0308049012e1b4c3d1872f0dba05041008c6306ae42c2100cc55093e2e9a0e6c39d187e30e45d283550e12127c3709069074904d622980b3001e018402486930d2a04d48508200826b114c019905b0166003c03080490d261a546198c2f04a60802019c00f003a1a4c34a82bf0c4200cc0c586b715ee183c1774033801e0afc0e680b300c200040248097026a1b4c3d186fb00660c945ad82bb20224022019c00f057e07340198134839b07345ad4135801e02cc05382bf16da089c01780610092025c36787b30e9a0bbc17981351f990bce1e9840d082211a43079032857f003c22c82bf031a422a15fc459001e422c00782f304220afc3f2825718310afe179800101660afc190832708a60f4c00780610092025c36987a30e5e0c5c1ab8c7d18450d5e0308049012e1b4c3d1872f0da21ed439d801d06aa41242018591065340641098a0e862f02cc0248c4f06aa0e94622849f203e2e9a179c2bf001e0184179831704a22ffa18bc00f05dd0bce05980a700020c841938b6d044608a42298049012e1b4c3d1872f05de40642c882072092308a177cc0318310afe22980b3001e2ea410dc00f00c2012434986951652080604b807b0b2218943004033801e0e1c5d4400f8002003c029905b04ca00cc21c8201057e2e84849907f05de1adc223821a85df41fc00e800105e60bd4641880316c90afe10084390886112410dcc971916245429b4201887210f4220843b07f63ec429b85a5122a32020ddcc9b016f115c64140338066003c37a80b68277025c0c086d08267116464b40b7806631b400e8b7f00661ad40074033801e0994029801d00c2000409d80b7031606242028fcb019e164c5d580b50a7612ec033806d100631a45b78c6b026600ca05bc0b7001e0004132821a816f04ec007826500a6007400081bb04020bbc15f86b718e231a47b98b65016e31aa15fc26520b6014c00e800105e614ec29b82bf122a0c5c17a8a09100616f45b28c80862f30dc25d84af1f5e2e92179cc85187e328c7b982f5216a323a177c5a506ae3212100c061009204ec007826503762e3404b905b003a) (ReplayFast.packedGroup 6 0x18f47f380f9033e3eec00f82e10986098c09a8063017216f47fc8c8f027a2ec205cc0690002052c0698fbb001a00cc5dd85b9185a0b0435d80bf0172086207cc057073a3f9c0068033217a01ec5f28001009218fc31980c3026e01a47dd814b003e0b8406e8263026a03e403180970da61e8c39781cf028e127c7e4413781860e747f3800d17b22f045e88597001d007e34b801e816f003484d407b80ae00345f280b703aa00cc09b905b1fa2075c0dd8c3b0b7a01ea0ebc0ad20b6067c7dd80a70002052c01580d303aa10e45a282bb05de325c5d98c3b093e018c35d419f801a2f4a09bc00d016e075405980a700ae00040cf8bd31f76052c01580dd044e400409b41d58166029c0068be50002312c2288bd31916052c2de802b044e30ea0cfc63300ae18ec1ce85b3016e003431e8c9b17a6309464b85971f762ecc261813d893e2b5a09ac6330c760e742d981d7033d02de0538057001a000405b813d0066075482d8fd1026a3eec0a580dd049e416c0068be51882329412cc5bd1921075600680b7027a00cc02b90bd04b104f605980ad014e00345f2800103aa2d94228813d0b7a320212cc0b3014e000409a8fbb029600ac06e8227026e093e7b9823d85b22eba09bc00d17ca40340a385bd043d04d606184390166029c0068be500922f3c5ec8f7320522f4411e822300ca2efc5b08229012e00dc20a8feb00fd02de05980ad014e015c0068be5000204dc7dd814b005603741138fd1010207ec2c880b708a204d4126c0c30872003c10fc24f176102de31f863300ae04dc7dd8081015a029c000814b00560e7405981fb168a0b742c882271fa200b41e980c308720034024803308b6103420880b7058a018c04b86cf0f661d34234860b1eb62d7205bc39d08b6003401980b3014e000409b814b0056089c7e880dd1f76030c21c8049016e018c04b86cf0da61ecc3d1874d0e5e13c45db8117173102de05980a7000204dc0a5802b044e3f440618439001a00cc31e8fbb0c660e74261845b187e2eb45d2833d093e20dc3d040818166029c000814b0056089c06e8fbb001a2f9431f863305c2020422880b7026b063c5dd8bb10b7a2e9205bcfd1001a2f9405b81d7026a165c0a3cbbb022e2e6a05bc39d0c6618ec2d980c30872003c6118147176102067dd863f0c660b841ce863b0b6602cc0538001029600ac1138fd101a600b47e2814d07a6030c21c800d17ca0124019845b081a104407c80b7058a018c04b86cf0f661b143a6846908ce1514507821301022bbc2f5821997fa3ef45bd40f9873a18cc31d85b3194630a45db8597028d02de7e883d3018600345f28049016e075c03180970d9e1b4c3d987a30e9a1cbc23384f50a422eec07c8c2c83af310c2cb8c16816f0e74319863b0b663f440618049033e018c05b419f982e2e940a3c2c1139d04de0618439014202cc0068be500921a0c5938bd904c204cc82d8fa7178a40a42dd85b708a200cc5ea80970d9e1b4c36a87b30f461e4c3a6872f0e361da427a83190a5614b417582f10a7e127424c8f4c8267003482740b7812e1b3c36987b30f461d3439784f080af087c134800d00021a5c099819f0266015c00681d7026e02dc1348605001a000402985a517223e045e780cf0526051a05bc2690266181402b800d000218fc319832d00aa3e0405b82e11f76413a09bc2690c0a0bbc1ce843d07a60cb4126813683af1a5c34a806900ce01b45b0843309362f4209bc00d0066416c029860b05de00040248b911f02033c149814717aa3ecc5de413380ae0034319863d08b2115c10c813717a604cc7dd81d7176508660068457014e0b6a09bc00d08b2115c22980570c6618f409b8bd1191e3eec5d881d789860d4209bc13720b6003422c8033087202b405382ef04d2000415f8fbb029600ac06e81fb0b22003c12c81cd83ae2e9209bc00d08b200cc2298439014e0bbc1348001026e308c0e68bd1191e09740318218826f003422c80330872029c1348001057e3eec0a5802b044e04dc12c825d182d04de1aa806507a60bbc02480970da61e8c397813707490afe0068bd680af015c10fc00d0437410c5e58069000206860a580dd022e2e3a02bc2ef04d200340008697057e015c0cfcbd3003f01a47e2814b003e037410d80b480af0bbc15f800d00021a5c02b819f0b4a2f3c0348fc502962e4406e821a833f0bbc15f800d17ca1a5c34a832d1ee6067c034806717a210cc1fc8832833f0bbc15f832d1ee6015402b82690c0a068412c8063001a0004024821f016a00cc1fd80cf012e1b3c3d9874d033e182c177800d17ca0fe47ae8ca10a8a2fea02bc26905de0afc302860b0c1216440d0825900c60034024839d087a0f4c196824d0066025c02b86cf0da61ecc3d1874d0e5e40c42348bd5191e1044034840a85df003400080bf0172030c5f98b771f7a2f4a15fc00d08b200cc22b84530872029c0d0825904d2000417782bf17a63eec0a58bb301ba0bce08b8b9685df003416dc001179e3eec0a58baf01ba0b6608b8b92857f0034000805717a23eec0a58bb101ba093e08b8b94843b003422c803308a610e4053800100ae2f446478c2304333eec0a58bb101a60b044f141a18342416c10c421b819a033c0bf4219801a2f147dd8ba500d200040a580dd03af045c5c441a184d200040eb832d0c0a))) (q (q (ReplayFast.packedGroup 6 0x191a04bc03f02e6025a007c05f001d11162228fe0800b0014804449d8d0a170a24dc6850b81126634285be88db1a1c27f44698d0e13ea09fc64b0b010186030813e828701840a143a5809e0e921d5c04f075507ce02681f2820b012c08243fd80ca0ff203ec05f00f9100e032840288b7192433642f98d120be2225c6870a01112634384fc88731a1c7a042fd8d120bf217dc68905f5103e3248670881b3cec79c440b8c96160a204c64b0af91016325857e88031eac3c343ff8f561d5a1fdc7ab0e690fd63d5877c85bb1eec16e43c78f761d121e2c7a30db50f0e3d990c684ab1ecc12a43c18e4e1c921dfc7270e310ea63938706874f1c9c38043878e4e1bca1bfc7770ee90d5e3bb875886a31ddc3a5434f8eee1ce2196c7770de10cae3cd879086531e6c3c4431b8f361d2218cc79b0e6d0c5e3cd877e857f1f1415f43158f8a1e2a17bc7c50f090bce38e875285e31dac3ca40118f6a0042177c7c30d210bae3e0869085bb1ee434842db8f6e1a4216cc7bf0d210b163de8690857f1e7431842598eca1442008c6b300210956357801084a7014c5a2424f8d0e4162126c65b1f3508f628d8f8e844f19747cf422580d63df2048c06701210236033808c83f3014c0fc422380da1022110c06d081907f602981fc83f7014c0fd41ff80a607fa10fc06b044d08760358220843701ac111421980d60892100c0550781042e028810a82230144088411380a2044a045c067011502260338088811f019c047410f80a2043a086c051021905160348144829301a40a441d780aa0f0a0eac0550789073e02a83be839b01ac81541bb8cb63e420d0c3631ed100060008b56833f00045aa414b80022d4a0a3c001169d05060008b4c827b00045a0413780022cea09ac001167104ce0008b2481f3065c062c0510df903063538624812f032c033808b0112071404b81c2817f1aac7a240b980a2065c08540b789c6197433c40978d563d1a04ac5e50859024e2aa85570d3d020602a83c680ff1c743a0407b8f661b9202bc3b5098100ee06d82b68067000459f401f80022d1a00ec0011695003e833807e801b2d64000c00f0002304c00680810009003601982be8003003c00e801f0fce003c0008271064a0b445c3800f000209c419282d1001a40fa019c001001e3f2c5ae401f801e00740008271064a0b440068bc8803b00345f2801d001e04cc00f826d04ea03e401d8b6d0b7a406a00fc0011f76003c7fd8b5c803b003c00680010c7e18cc1338321064a0cd481e82de801f003410d801f001a0004024800f00da3dcc00e805320b601ec04080570126025401984510a7613cc20580b9092e0d3c1ae84111f7612c45e38bcf17b212841d28bd30e56181c09b40579ee601b41f8800d0002012431986930d2a18f402b8fb11f9e2f3c80980c11f76052c031802d081e103421c84510822025c6418621018a130c367860f02821ecc56e874d0a4211aa02bc06d0002012405f80b70296015c01680dd081e103421c8451082204d40a3813d012e018c02f8ba5187e2da47de8834827b1b3c3d9874d026e0bcc5d9413787a6183c23440b7801a00040248bc7173a3e9c5ec80c10896025c36786d30dae1ecc3d1876b0e9a1cbc3ca80b709e60d3c1ae8bcd079e0e9424b849f0a762f5205fc00d000201247dd8bc71f4e2f64060844b012e1b3c36986d70f661e8c3b5874d0e5e1e5405b84f3005a0d3c1ae8bcd079e319205bc00d17b2112c5e380c10d261a542288bd30c422f542fa81408103114c12a401d803e003c7b983f1003a0c6c7e7401d803e003c05b8f7300da000431f86330c7a00747dd814b05c200b4207808108a22ecc6128c9709860b0424f89b8816f0034000845309e600b47d290b8801f003c05f905b016e01a4000814b01ba3eec10f800f017e416c05b80690002052c06e801f1f7600345f280f9001a2f9482d8fad0b7a403209acba7022e2e2a07ccc4f185e16f462c400f803e003c12a80bf803e419400f90828173003400086330c7a063c0c38033173e14ec29b85530981015e00080bf01823f745b5401d801a42e2007c01f0002029c22b800f1f76052c06e823d003e02cc0538001001e052c015822700f603747dd800d08b200cc056801d03f6164402b407ba142430c6174057849a326200ec01f1f6a2dd41aa8439003e2ca4006845900660bbc02480b3014e0004007814b0056089c7dd80dd201a018c04b86d30f461cbc31f863305c22f941e9824d043a0e942c8909d06520802007c00d08b200cc17784570872028405980a7000201245e38bd117a62f545e7825300ca007400783d3012e104420984150b221b3c5e68b610c021ecc020808d0c161d34114846d2112406429e8bbd064e072200fc00d0002007c5e5904300d2068200fc05700021a5c34a807b0172416c132801f016e01b4205840f1eb22e4205cc07b001a000405c80f900da3dcc2078bcf005a052a07cc05700f600345f280010266007c13190bb04b230e40348001029603747dd800d17ca16f40e640b980f6000405c853b0a6e0e74319863d02663eec260855316b902e631980570c760e742d990bd00f600340008049006602e41f8806d081e00b41a7835d1f4a2f345ec8ff5079e112c1d3885b0e5e1e8c36982ef012d02e631980570c760e742d990bd00f600345f280010c7e) (ReplayFast.packedGroup 6 0x9dc19a833d0f4e1eb43bd86bf081218541b785c10836054c0c242f98f221f2c401850900ce01ac12887af06fe090c12481af09aa0a442f28551101a118c3ff405d80ba204a178c06700d21ed2128c65308b5015e330805683db144c26c86d480ef111c2fb82f1208901ce6d981511aa901763b287ab00ba01dc052802703f208a40358e6903da01cc73741ed80d201ac70880a5004e07e419a87490f4101de052802703f208a403580771d460294033806b040a07b466b8cb1066a1d2468c8cfd058205443e4407780d601a43c54073840e341202ec05d0eca0b9c43387ab014a009c0fc8229042601cc19a874900ed06166ad8d69058235c203bc50306021a2432487f90faa1dd403b80e70a3220ac2ec807905de0e1c0b4407780ce01a43c2875080e7017434d80a501461eec033833700e61e4a02ec05d067a01dc3c980a5004e07e403580691c2e387c1038cee80ef0cf4052802703f201ac03b818503da34441048e9e83db08141018d16830b029401381f900d61eda03bc337067a019c039c2f50f8a08bc1158d8a80bb1d9417388670f5600343a587150fca0c0434482290fce01743a98073027220ec3fa850d0f8501ce180868900d61f243e887d70ca609f422d87c11c7a1eb42a386f280bb1f9c38a87e5014a009c0fc806d00ce017403586a90d3e17742ed877505f2079c737879b1ce635fc7348e311bc609443e487c70f9a0fcc1fb807300ee061406c81ed0d711f9e38a87e5014a009c0fc8229013201ac19f833505361a7c2ed82f903ce1e863d0879b0f910be6052802703f20be43fb47e584261dd238ac7e704261c543c9c7e50f251c5611480a50132019c034833f05361a7c2ee85db10561f5438a88508fcf029401381f904520264036806700d601a46b58dd31c2e389470882351c3e0cfc19a829b0d3e388c2ee8e27058210543f947e580ce01a4117822b1ad91f166c1822d1cf11f0e32987c0886701b403384328f8319245a147bf8ad210123dec21310c51eee192834a8f37019c0358d7f02a238c23a5c6ab014e028c2b1855f09b214ea38ac07903ce359a17cc22901320a8c3a580a500da01ac17c83350536176c414883d0f36214217cc2a30e960d2c185806700d20be410987d510561dd403c87931ad2081465442f98546194c18082f90e2a1ee63d4845a8e9708a432480a5013217842ee829b06960c2c3dc87d3107a2144284874a8f7301ac0f387930eea084c3dbce6f1a0a081c73447758eea1f523dac517037e05ea3d5c51b00ce01a43d547b3966a19ba3d5c0f502f91e8e2e6882a8f4339c46f182c11cd11e761fc84688dc71964371479b84260fe47638def05823a823cac56904260fe424e479380ce01ac0348d671c2208b4709479180ce01ac034824304920cf434e817a8f1733bc1028e168f130b0466782051ba11e163c282c11b32373c0ad8d5a8f0f0cd419e8dd71c1e046c679478580ce01a47058da902b635a227dc68900d601a417e8bc309f5091e2ef82468eff0b6418b84088efb091c3bbc0a501320a723a5c68906021d2a3bac139107d1dae32182b68ea71d4c42e85d30fd11d4e2e385cd0fd51d4603380690ea21d4a361c6530d851d463a88db902ae35da3a9c7531c1d1b0e164866b0d861ec23b4c65d0cf91d9601280a302151d66052809905351d5e324866b0f4e1dec16e862d08091d4e6d6815b1ae11d460a781511ab11d3e13581d903f51d36020808c8e97173410982db200a0be20efc1df03c2191a201cf33098e14841d5c75d0ede153215ec44306aa0eac15e84028e93033c19e82968e8b387420b8e1a8e83104c20d8d8e88471454211869e8e7f033c0cd80b48e7b3bc41ec8efa8e77115c0ea47399e6e1c9a39bcf4908b51cd628b84d908ea3e2a09fc569027d1cce35f87ac84cf099c14b473186fe0baa397c27103f11cae0728fa48e4f15d433186468e4b028404f86048227067406f81128e3b11540ea46fd889e1bf214fc241019a023214cc29f013e0a6238dc56708091c66289869e8e13144c30647078a261232381c48d0e0319042c346fd86c6080237dc6a10d3d1bd62ed86248de71afc30a46f18cf218d42c446e78c861632372c6a30d3d1b86282854c8d07172434146dd871e1b6e23a84908db31aac2ac46d78d4e158a36ac475091d1b4e1ca858c8da31a9c34f46cf8d5606fc1a446c9865a0baa363c76f0a951b161c78f748d7b1aa434f46b786de102235ac5730ae200c2359d04d06611abe07a82b68d232cd4335466d80ca017c336468380ca018c31846718f521e3a336c463083d18ce3d4866a8c6315a424e460d8d561a7a1f2c35b07ca073a303c041011517e67fb872c8beb012c24f84450e6204122e1c51702fd17066bc841b1ca515860ce80df0289156e2b0869b0ab5168e0ce810a82db03740ca816d0289167e2cf85a30c8d16fe033817c8b77146c34f45b986ce0d9432345b78a2a10b21a1c3430d3d16ce19f869e8b4b0a9c159459585361aa41a4459388aa02022c1c1a5021516063b1832e8aff09a414b457d815e070a2abc25b1fc914fe2ee869e8a5b146434f45118bbe092227fc1a709fd140626d84751f4113fe13a8f6289fb027c04e832089f7401416d44f9805e0e6a1e1c3c3203913d61ad808089e30d6c10044bb87820bba250c2ef07820cc21afc36106be)) (q (ReplayFast.packedGroup 6 0x33c0e181c9052e0a7428b86a71055087606d82cf021503562ff80b30c0101462ea84088027193c2b3878b08b5004600880130fe5011e1748023854e0ada009c813002201441e98e008023204c00983cf07a6004478b40218a32124a009c813106a00460088807022e3532008c807022a204c1e983c9105a1f2400880211a0602a404d8023002600343ff81c510ba011c1cd84850d3e178c0468cbc808f0cf400680530a3a1a7c2158caf1966080c65640218022204c1e9882d122a00340108cbd0aaa10ac0df8852804320b41e4881307a6008c009839b197a003404d80130aaa02340df85e310a5004640983d3105a201c06a87c901ce00e442d898503da340c2a9801107a635243f58415093e2092008c553017a01bc02f843d07a602ac029804700423d842f2821d1a2a352468d87eb06aa095c008819120c5261648a87ff067a0f4c02989839a2a348c1018d0c922b0f4c681485d86821ffa42dc023015a13ca398c7310aa1216600890628aab02a404d80130386071404585550856183242bc281060a0cca42acf1107b23c7a429c0930ffd204e02a80531d72204c02a82051d2521460ad88508023018c0e9801090a302ec03e48418c82124a41ec4ed1023146423a8492900f201c40880551a8a20d669f83cb1a99204602a8053102220f41ec88351d6d20fe7a8851d092520d641e83d91022015441a483d9022201c02a8f1090230f4c1e788071021203624482b6900f20b42448dcb100e0f4c6664807901a201a41dc2131e692036244882c8f93014c3e48d2b101a3ab23e4c7c907a634c23e4c0551dea01543e48d289073191431c84c2906f1944335482d80aa202641688091a8920b641b882d1a9d20de1ea83d31e5520d61028e90905b0f446a6482b8bbe1a7a414c00d0d3d209e6a384171971204e02a8d448f93015402983d30f923aaa408c0531d660814746480d840a3a1a404cf1f07ba3c82403c0551992014c6e182051b8120162b485c90809200e3208635098116c61e78f168b5b16c431a85ac9003146436a47ff81521ff604d81c88ff717940438436827704ec1fe47f98a3642a23fbc7f5198a329c0a88cc28feb1fd4655815719d51fd60ad814f19511fbe3f78d288fe7014467347f18bb6161a205c5d7081503ee07f80fb0d711fbe1e983d91ddd17e62fc807c8fd70f4c6a847e985060cca3f3cde71a16046c71a47e59a5a047466d47e1822a336a3efc7df023604846ce47df9b6e045c6ed410583e61b7c08247d7823604846d047d581ea0ae23e9c207040a39da3e8c5e30dce0aca3e7c5e30b1d1f361028d4c8f9715bc2d747c980aa34a41028e84831706240c58f888ec71d8c19847c78c8219140f147c588ae08023dece43040e38ea3ddc0b1014207223dbc0a1013e18223dacf9d03f1050e27b81428f67062406c81048f470dac32347a184ae07ca311c48907d9187e30f86990c451e6e359840e8f2b0cac3b04793821a0b823c8c05303f6009c05a478b8f4e1dec204478988ea1e1e33286468eeb17543ba47858ad210223bac37708111da62b785868ea710741a887808ea30aac07782b68e9717ac2b684988e2b0e0c1c980308c07010404844fb8cba13ea105c783074e082a123c0a5004e07e40bd824700ba180c3fd871510b1180e0bd824700ba029c052806d00d61d2c7628ef90c06215c2de8f008e9702940bd824700ba029c30180a5004e07e438a8f010bd61fe238ac1f11d5d0bc632d84fa82f7204c0bd87ef05e21f7c02e884702721ef403580691c4105ee38a817b10cd106620c85888817079c20547418b961e5238ac05d0d4a1c543a0867a8e93159c3258f4c8e83197441c47158e2a1ff424b805d0eca029c05280a3064a14e43a047458cb619ea3a0c06b00d238a477582f5020637c238ac84f0a42211a384c02703f113ee352867a877f191415a423389c21da20bdc7fd0eca003402e87ef02f61eac3ef84fb04661c2441d42338c920294033806b004e01a4284813905460c043448e211ade375411982ef077e0bec16081f91c3113ee3f7805d0f561f7c151830100ce01a42e288470a1204e427d8d6f045e385220cc64305650be62ed869e82f71fbc0bd82f90602192434487ab0f9e141433787a705ba17343ea42f98f561f220bdc05d05f21fd409c814d0a7a028c04c806902f50be63f7850d05f219243f783010d12175c3d942f98a1a0c0432486890f6601b403385c50bb21e8c42a8519072a10d2176c5db030b15bc2c4417b838a06bc706405d8eca0b9c433805d05f21fbc3fe854702f6029401381f9066a09dc2fb87910ca61a2437985c50bca061418187c10a1e142441341858ca61a24036806700d21f4c3e687d508b615a43d387ad0ef61afc20486150832106c3a087c105da0612379c06700d609222fbc06700d60c5a0bdc0a5004e07e4123806700d61fec0bd83178bc609220bdc24700ce01ac4298249048e0cf419a868900da019c03485c50d3a17940bd882d10ba1f5c2b483030a1e17dc18b840906de210409c81850e8a1e243c345f78c920b622a3c06700d6090a1fbc4e50919091e033806b0522091a17cc76505ce219c3f8805d0fc21e443e58653001a0294036806700d6009c03488030d0e14240fc82f9100a1aac289869f0b8a17942f185df0ffe202c403880d07f215a4121845b0f82) (ReplayFast.packedGroup 6 0xc2622cce7093e3512621c27303f531067658f0905ea38ba61ec5db187a00343684c3f81ea30e261ecc3d09da03d428d85db091e19042c44c3d9f1a12240234c2998522e4261dc45d0aa130e63a882b7055200c261bcaa907f22b9a61ac2090406344a619c1e1043d1b4628b86d0808f011c15c4c319d4a1f4c68e4c2f855e0ada616c5170dc930a60cd817882ef07240bb4c2781c2130256bc6510c9e2b5a612c0870491308e28b860c9843145c26286ab1f05307e22a83ec8b0713042c184bc983b15a43ba4c1b8ca22b7260cc51707163e8424a847718321a6421b842d02e63d9c2ad4c198a2e158c2ac81731ece10ba60bc35b03ad30560818dfa98270dbc0094c118a2e158a607c2e90565303632d8c0b8d4613ac33c4c09814214ea205c3770815301e28d848e9597133c56547958f2a3d0a4f9c64913e52e3e3428507171d301633086470bff15d42ff4c038bba0e2c2164c0196e600c25c4c36f17112ffe3298b5697fb0e142494b578ad217245ab47bf8b921efa5fdc4db0da91126238844897f30ed41f3420f84fa083a5f9c47b0aea2d923c7c78f09351efe3358f490f7d112632c810308912fbe17482b4889314842244bed8cb22b425bcc4e914dd11265bc844897d70b941594be9869e1e025f3c4dd0da92f9620980508a3b14745ec47998d42197c3cc43ab8a0a13241d58f3297bf19742718f9097bb138c33f4bdb95ee093c56e4bd98bba1bea24dc56909352f563428f6b0f092f4e0f88eba97a315b432b85eb03e2166a5bccb790949114e22987a309e52f3e3ca849892df1e041a783e2928f251c4b74b7f88e22dfa493c1e7124d2dfe2908b7f049d2f362dc8080979712fc26084550a6d2f2613987b4978f038c0874bc58506248a5e1cb791e650e362f0838d0b1d1b1e28286c708d12d3618281b7169a0bba5e0c65d177f0b9433f4bbd8bb616225ddc47b0c8d2ee679f89c6976f09f43994bb587e210b25d9c2e51f252ec607882b6954b2a94020817c969f11c42908f7e8f2f11745a743938726162a17bc2f70f2d2ebe34c834c975b1a145904b3588a2088a4bbc56f166904c6098897697570ed41f64ba98ade162a59ac3b516692ad62ed858e954b05e40be80cb0119259e3428ab4928b259c2e585cd1289259e55285d912cd2e9e13d832e974b3cac73285451e612e8e329864f139d2e8622e894a973f03d428d8b9d89262e6e32282b694cf133c26b8a6697332e6478285491c9d2e662a185411c952e5e7268f030a8a3c1a2dfc0690b7d2e562b981e2972702cc050829a972305e40be80cb03912e3e16d875b1e85253e5c785cb0b9a253a5c7c9790bb22ae24a5c5210d8e3cca4a4c9490b9617342e3894a969f134c5a74b8d8bb61bea5c5c63708fe19e25c4c46f09192e1e23a84dd09192e162d785ab1707115c0e74b2b8bc22caa55ac68715e925de0d581789293252455a85d912ed2dfe3af83ff1efd2dee1ae8220929317442e989488947128c5bcc3ff0ebd2dde01f808896eb11c42344b738cc615dc3234b71807e2dbe066808891d723ac572850911e123ae282850d11d52db602d812e916f22dc28288b88d2319243484b6b86de1cda5b4cf490cd52d9e021839a9567193c559413f86de04fa5b2c6610c8d2d8e2e485cd10f123665b188d90a1623c25b1c50f0a1a2a9a550caa10a1614344694b6196c228c428788b896c3142c28688b295432a8428788ee96bf2d7c554850f11e52d7e285850d11b52aae2ed8aaa8aab177c2aa47378b921cdc3c24b5d8bae0b725adc5730b192d661fa872296af079c7a54b558a2a1562265c39f099619ac3d683290b312d4e2b3864f1e952d468398624969f06dc3984b4d878241025a5c0cf0afa0a5a5a3c5e90c351e8e1b487a295571a8430d49478b92251a4b7c96f0bae17544a4496f92de176455549478b9a172c4a342398e0a08e25a2c1b109412d0e13b82449683172c2e48aa0967f172c2e48aae9677172c2e488d2967317540094b358cc216a2599ca431e6628fa202cf6b08092cc60d788ba965f3ddc335478f8f1e0fd43c24b2d861a282a40fc011103d1c5e38b82fc93e719444f946c78eba1b1a318c5c90c611d2e1b584f283c307842c446718c9e19c43a54b2b871a1da2594c37f0aa12c9e2298604964b0b743d3840e88cb11943984b0f88fa191a39ec73d1a592bc62a7876d8eb61db2561c6a70abd2ab605781c8952b3ddc2074a1b871a1632505c6b31e7d15561488554941306c43984a078b9e0bba4fdc7a70cd527d6137860493e7131c34845f5832217d23c5c3030f15050e0c681428cdb174433649e38bba1892222c04f08890fde28983f6859b076c1664851807221423fdc51d0ff504fe2e4813e8e97171c3a545a381be168a337c6490cdd08ce3518232930b1a7434c885c922b115425783e490bb13942ac485b89b6123238dc1e70bae1c6a42ac26503fd0b3616681fc8ce319c433548538c8616ba399c6150e66103a41ac33d08551e860e987a0905b0bfc18188b4904b238c1818a029027204c41285d10b9e2aaa412c813161e175455a48138b8e172c2e48aac900f144c24747ff8caa194458e47f38cca198c0eb47c987a6215225bca810bd62a1a18fc4b7063d1e2e2848f968c03191c1af85ff8aee00c22aac6a90c4108960ec82248aa70a5c2ef829c8857))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214a038c18901b20d54221849f09ee17d422282bd0e5a1ac40c0814300c20ff410a821700e201d407d4cb19962341411a8d16997f32fc69282351a1d331e31c82b29987177c37d48418a320e5442086d299231a142e5850f05b92da65b48784940b3244502850d11413246284850511452906476850d15cd22de45b850d0a122902627c249184f03340454bf78d0a171c348443d8612143416e43a5887a3d5c1d245f9817a0e9420a85f897ab17245ea46b38ca61aca5cbc66305c12e4610982fc9703331c42a861c96870bfc1868f35065e08445a14b358d120bfc7a949ef984e160a4f5c27103b707e40ed82b2930709c43da436986d213ca11bc301046d13e600c84f8922b00fc048485b84a6214615482b28fcb0a643cec5e303091c262f185888df3039c02346f78a320e5424646cd989e00c2317c9830c5e081c1028e808c5f39b41048ea68c1f19442908f788b8707b428984d909ff010c246446b88e21e72233c5e10b1d108e28d8492878b11d442d42f382b6053c6b4426f842627ac1fc89ee837309bc10f41838cae07c464341638a32125209ac62f094d04566ab8da902a236d2074c7090169037e3f28127023637ea069c0d3024e046c6f940d381a6336202fc05f024e3242069c11d1a41017e685811d19a5013e0ff81fb05ae3e7201cc029073500460d580110d56144c2448562802306ac35585130ac6058c05d8135007214f41938115170207b402f8b91122a004406f8b9920de034c027818303721be41e280e8809f33d46788cf7009e10f416982d519e633b40c3825d17ed004605d806f03561aac193853d19c604dc66f86d1087a1bdc0c3818319ba333c19a806901a2170c2118ce1082a214436682f308ce11ac008860f09fe33a2211c42316691bde01c80bb03721bdc7fb807d0822105459a8ce0972306ac35585130abd2e060908163835604d435585130ac613940b18ccd0d5606ac2af8563122a2cde6e583d31b91058e03784fd119d04d60d586ab0a26158c27284e7026a2a340d586ab0a26158c2af8915091213640a8815b1986037c666811b0fae0f4c6cf413582b606ac35585130ac6122409a869f03561aac2898563091213640ad816102c605445cb8b370d56144c2b184d91702194c32882e313712e062e286ab0a26158c262869096fb005c5c84b37966e2e0408d80df16f9330e6d78db107a6330a17dc2a305f52e5e5cb80df1b552e660d28110972f06ac3684b91805a0e6a135cb99172d07660ec826b03f1113e5c8819d832e05e206fc0df03390d8e2278363010133be0db81af116933ae6758a4b035e2302675c1b7035a23ca672c26906b214d259ac35d1669336e025804d0595335e34c82449997177c1224cc981b6043a663c27303fd1b8629086e089c31a8c2704bdd8cba2f7265cc5130d4e2172657c575077616ba3abc5cf0c961d5c3148627080932ae07a8f929953191431c84be994f146421b4ca585c63e4a651c50919430c0c16e4c9f85c61692642c32b190932761488c9b8d520d2a64cc6490a1e0c1c5924c9786061cc255bcb110baa2ada64acf9d03f9324e1668081179a00bc16b81fc874b110c1aa83a49923046c6f34c8f8272093a646c38f0fe1322e08b8c89822a340a16fc6430c6a0b7a643c2a3061a0b1a642c49b04220912641c64709020ada640c1df043d100e282840289c31974270449b8b92126a601c51918051e162e487848da71784369466d8a1619b239cc5e318e910c6017873881f7012c07d407780ca01da0c5c183031510be218869d085d2d763258b5c98ff141c16244e189c219e2359c6b308b52d465a8861a98fb092c1248289043d31ee05780b10c0910d6033806d086931e60838c778982314425f4c4f855e313a0bbc06900ce026405181768b0f15c41c485868b87048408a8cd889fb06fc2e141e18cc616ba0bac17503c213f24f9c50b13e531d62b98588955b027c5564c73832a3e9261ecc3d14ad07862ed824903c21f7a5ddc573177920a63328bba8ffb3a646a782051d791f863db86208fbf0924125828b043d1c061538726846f084c11b46d18fbe33fc3f08cc689fb13f42dfc5db0da218ec2c444fd905213f40ba85db01ea16fc0be817f032a1ff461f8701092530fe1cc8c3e98e30e2423b849298df08044044b0f8cc22c3a636ce971b2e08d47704c6b8132029414b4c69819e0722633c263043531660598c5889fb1a6c27e86f4833b06740864c65815e3efa27ec69b1052176c0c2857f18c9099e27e82668aff1edc2bf4c5981420a5a414c6a9105109d662c8275200531962ed861a98c331846de8ccb0236368a5d8c291049520a62ed851b01ea40ec34f41759762176c4148175056e318e321858898c3317c67281211bb9317e08a81171a0120a62ed86a91051007e810801e974f0c145d34c09813a302262cc2750c11314622a8200989b31444bf4c3d944a0c344eb4bb18bb630f42c685730c863164033881f1762313262ec64916491e1e153878698b330f42ed85710b19315e33182af0c8d31561ad8c4a9863142c3cb47d3986234243e98e6a94cf13545334c5381c6191a628cb21042628923f5cf230fd63cb2627c665161d313615b80eb81d600c2625c2a9055600c261fc389187d0abe15682ae989302c41004c3592da2584290895a986330d461842af855e) (ReplayFast.packedGroup 6 0x112c09c8a1484b716e40eb42318caa0e7c2b6884d1092172c3af876107f60ffc200832b094e126424e80fd04b6016c1ef83e10b3a0dc41bc846110b10836238846b0ebe1d741ff876f1f2a2c0c22e81af0a9d01460b080bb090a146428985030d361a742e584c50ed2014461b8aff06ee083420e842108be01bc03c8b0912da32cc30d81c70bf60b0c67585c0841b15a43a383f50ee9014622e81af041a2bac2b4837700b60f8c5f48050841b0fe42908af11e6505860ac80bb0a32144c2628b0715722bd459084e909ba2a1c56d845d035e14842a7876f0eba093c09c8a2082b302ec4b384870a32144c281864902b22c1c4308ab915ea218c0d781610ede288465185d504722c4a0b0c4c518761b8454384db15b5056605d8967090e1464281815904620a1c0b08ab10b920832143c4c50cd614644b38231090e2a7c32487a702c22ac42e48ca313f108c61fc85cb0a26146461b8649090e140c2628231137e329452183070f2e27cc18d423187f2140c2898519186e06bc33787a70f5e08c43bd837f15d615442b48be482b3144c28c80bb02b20a1c2e589670a06131416c8a7709b62b4432886910a260c0c50a42d9817605644b385130a320a1c2e585030d361a7426281af06320c6c1a884db104a192416c87310d220cac682862909322d1c56e4351898a121c2e583510ca626846528c99145d0d462818cfd13ed0c6e53784db15910c660d785cb0a0619442018cfd141d0a1e54f8aa914ca136c54981af080505664b384870a3205644188833050e172411c8ab0850f14642438503098a0834348830313f108362628653135a31741838ca51469058628c8833106208e20acc967090e140c262816108ba05641068aeb04632114423823882c3172c28985030d361a740b0845f161208c457f856906ee1dd43bc8781062a0d4424c84210bd201e4310896d0522326452542318a26213c425823882c3172c0b0420d8b961d4a0b0c513109e212c2818161083a0ddc11c8afe82c319243a3831b0f520b641838a4b194a2ee20acc9670a06131422e85cb0c92083420f81590c5619ac34887af02c22ca20acc5cb02b21cc40a88b8e82b305840ac85510eda3d0a106c5cb0c921d1c3a1831b0f521d6c3b982d90cd615440a9862b1e8502ee4b385190a26140c47988db120223b42e583f9017623dc2b4820d119e11741bb86e6841b144c28c88db11da0fe447985030d361a7426284db11c611c4290894b06aa118c2f4861b120502ee2898ba1120a146446d88ed07f223cc05d88cf09b6340447140bb9742241432485130a32236c47683f90b961f6c3ee88f3090a140c34e84c508ba152c292852300b6103c59287a70f5a1ebc1e3878d0dfe0c641bf841f07c2154405d81b7041a1da447d420d8ce215b424c849d0be6165c118828704192e8628c88db11da0fe428988f30a06131427484dd119e2e84471475386ee15a4373c7530ee908e634e82390dce0ada684cc4b1a0f00343234d0588c61b2c5494d01898e194479986330ebd33f634483030d2133de35a858a99eb118c308436b86d60882679c51917b133c62ee86a71e8933b67608ce99d3a08146a947cd8f9a38dc74d85451d291f363e68ce9040a38ec2a28ebe99d3340c2a28d508f9b1f3475d4ce3861a06b43594cb38d52177c14886248ed71dac2c54397872e0082597c62d1e950e4e2b7839291431a6c21b479b835a1e6a094c40f02521b043d744df89be2eaa3d9ceed1d8a0bd471546f7876a1f2a300c653137e0a9c423864f15de194456488450c9a136423a81ed0b861c1c077800d0c011bae02d8d308d8f0c1c17f88a08a971414363854b0c562cba374c97b12d6118c4a646cb8a420eaa116c22d1b1a36141158d888d770a441a344f799c20f646a140df81be32ca1fec4750ded08e61c48399091630e2117c3090bb201e4287823882c70e2c0b140bd860a2d7203fc0f7056d01f634d86990859000e21f80bd082a13dc03086eb0dd201fc36583fd000601f2116c22d1d8608bc740422d846a08b473a45a786b6073a0f9cc9f10a904167ce81fa801716842d386468013144c2494007831e012c16080071fca1aec807800b03e5001e003800902091b7e0f986df0f65314e0708c5288a31164302436988a20da2670cce11a7a0f4c78a4ce187960f3c6a54a1d84123a624e7ca4f143a0c344e74cdf939a29341868a1899bb12cc2558646999f24cc486830d124132ce7238cff023e376a658cf3f139932b62b3859c824b047c09281271b352fc65f8822f045635825f8cd5d045a37925f5c109179f199425f4143860e2fc40a14b659d123abc1028d308f7b1ef46814a0983f60b8244dca0313720c3451f486f945e0c1c17f889a90a71a244fb480b860a0c1c437472d9d76081474a471987a60f2c69f46fb8b962e3a36bc47516c91ac62318550893f178424f406d9e7e3e1c79a406980da019c035806900f2361c6b583f90272202a2fac6a70e31144627286d6893f14641ca843488d30e3c1e2444580ce01ac288444389ca201a1aac3f90b962f3c23442f185ce0bc2190c00d014a026414e85530df50af631c86430b51045e08b8dc4842f0a9c5f5407380e6369a0abcd731c12055c6d94215814a028c190418982ae35d20c0ccb1030232b41158cb2830308b41178d068287143450440758c72)) (q (ReplayFast.packedGroup 6 0x31cc0bf41cb8bba072a075c05301e203aa35ec6a70c35036e06d810c8a8b314c086435586aa32d2215c4e7043904a62868756815b133c09440a98bc202fa04dc6ab1fd9014e40f80530855015607a86af0c8a123a029ca5500a6015426d862f01360cf442580ad0152014c29c87cc832733fc69785451a5503fe07f81930d850ce619c869e8627177435e41ef854607bc18982c6815702ac15b4a5589ca0152215c05316c902ae3228806813702ac04d805308560a5e14b862e90373dec2738637100d10ae0558a55001a02a4215881b00a62bc671b8d03040a38ea40dc81b036e212c5788b258bbe00342fa4a5595e2177c0608a5495e302ac04d8053152b0a743174a55903602a404d8053109607240db87bc9417178c2dd49f3835a282a1d4c0f5075125f63438c7e80ab01541f643bf81ea0efc211485d8a2621724bdc5130ab125be28483188a23144c288471986020c0c44045b18e3235342d88f1e857b190c31c863f0c8a16bc5e482bc8f9309b43b447198f921c646a24907920e0c244424703871e13a433c86990d361c0a309cb8103e2345217bcbd105ee184a362c6790c6a162a1d4c51b0929056e31a863709d21b120abd05b048501ce039815702b6053c6b34237875208da4a6ce670a923cb2220c441089a111c793494b94aa25f244ccc090ab5200e33284c1100618f432286cc82b3056472f486b84f60a0c4bd475f8ca21d7a432c5df0181218e27285130929218679b849290532b741418a3e8d9b20a4366445988b214ea42cc56303361562427cc451aa1045e08b8d26882b105445747978a4229b22a1c7971ebd15062a185411cc12136025804d1bd515062a08ba48a87150c5d2459580f235920d1c0af013a068c0cb859518c9212631c86430b551dd63ba8aaf0bb225c23bac5d70baa25323a4c5d50e9116062b3877483070c342c08182908b192c5ea4711861a1c4417d483789a62db201cc4630c29005600a80388a6314c45f54833823a3302418c5d10b9e2ac23fac1fb0e9e0994121479798a2200a20ac7971181003e20a800e887711d4383400f8876003a3f7c50d16891f7e18684a08fbb1a2462e47db96460a0c52b47cb853a090a17dc30d05f51e5e18688968f1f36fc6458dde8f17172455c4773836e06b445147719a4e3a0c10482051d9e2154754476d916206dc46347698c7218fc3228c808ec3190c31c863f0c8a077c82d81b90b55039607281488ebf194c4dc453f8a3214fa3a9c65913ad128e23884a308d51d1e3288ac880a3146c028432185ce0c8211bc5cd046d11ae283846a8e87193c656473189ca3062382c51917f916de2ee85b68e030a4466546ff8cc232ba36ec4db0db905ce2ef8bb0828705cc0a145c388ea170a218c02908611b9e2ef87de8997194426544f78ba62eda08cc11918bd10962e4878e87ab0ab45b943d186b60d94249435d80820d74212839a879b13dc67083d507a20f3469d44f789ee1b9c1ed83d71a811b9e78683dd1a6d13de27b8f0e8dc31fbc77a46d58a26139c35185588d9318d4321863b04b51aee3538b54843b1a9410e46b189aa2a547cc467d8a161ac2085c4dd0216089a338c65d09ba19e2337c5df0b7518b6186854e8253040c094445d88ba1702310d04b106d185e28d83c48b831dd41bb896e849f093c0a986e08b530fbc27a83ec8b3b1c6c5ac90408b2f174467a457d8ade1f2c2d4827308a1153e15186e2897b1aac6084101876a198423a84bc81fb040407e86b88a970c242e982c48a53133c60a4527860e0b1227bc4f71e39149635486ba8a472bdc09c8902893b2c7459185eb164108ee18480790a1e1c1411d44998aee087a1a8c35117e2357a230c4c101b6160a210c1f10597040c1654361863a3b3a10ec2e7056618e433e41a589060ada085c4750daa1234021839b005a0d841ad84bd09820694085821d001a1e2220fc68905461e7a024c04b009204b220eca8d14ee131c53644039f02326a200c2051d690ffe08d811d19750fee0fb81e287c7186430b869e87c30f8443682ff10d50f86182830111310eae184830712510de61848303123d0dc602a8c5486ab34ec20a8d3886a301bc5f88de3046a37b2195c5b9039d0c6e04f857c8197032c04743198d12328216cc40707d10b0e1868a2e850f0b14316840884630a9c3808c00841b17542e58b1282c30c0c364878a82b335f420b8e5682a3397471681511b25050e06580bb807e022a028c51902b20584028820d01760fe457c84dd159102ee28c815900a2083405d8485090e144c0a18adf10ce219458584db151a11741188f6f05863c4c1bb8239163108c658581af151a0a1c11882c2850f2c2c0d78e5c846302c40508f73044200b400d8dbb1caa39640a2808b079e1fd20a1c1610a320564028820d0b9602ec243851309d213745688a6d08ba13140a182e70571050e56881af12ce071c0a18a3e841b2afc26e8a9280a3056405d84870a32144c2628051153e2afc55484710a4206bc5d989ad1efe0ffc3b886e080a3144c0b081590176014410683f9050e08c4585428789d229dc118c521035e0eaa106cb7915f101460b085cb092e02ec4b384870a26140c26283c900a213b41068ae708ba06bc5d989bf02062b9c11882e71486071c0a14231856a37e4155810e841b0fe4238820d0a4214a42938b030462) (ReplayFast.packedGroup 6 0x332c24a46db876a198423a84610db5332e23b87348a531394403852899833304452830912313306180830310f132ee65d88a5060e278265dc2ff060622ea65bc51319492b2e26a8aca93e7146c4f94b9185462e4254bc38f173d23f62948a3c897b139425e8bb0900f043c6648479100d224e23a84db0cc20ed44f784610569040626d810090ff224c47e887f117a20ec45548d391a6143c54b4a11899e26ca4dbc4cf136d27160d7855080c327145238061142132d626d86da85e70e3c55a41898e6a011a08ac11505e6062470549b58c9e26d24b2c4d512c927ce07a8bfa925727cc49588ba995f0c244904cad87220e045b94ca58cc20ed426d847508c22fea4f7c64513dd03c615982b901e22dca201c0eb056d06f604f809d014206f419284028a17142c286850f1349328e1c58c2518052d5618288828a172224285888e8def198437b49b58ca2194c4da4ae38a0e142c5714a9d970a073c52fc0b303f110ee2b7866108ea13642e1843b07122e0249ec399071200c249ac93d0612232a2ecc5d9126a172c49d45d98b9a176452f4a798a1a233a49cc85314ee233c21e894091d32d5449c85cd14f114b62f2852c91af2a7446b850711d12a7628785091539148e2918a2299430e2415487349347143c28489a291a7239428388d292570c244954a978a122a5a64ec37105792a0e64e8a830b9a24f264ec5c70ba624ea225c2a30895326e1ad880893c71a9c4f1406d842601b264cc5fb077a16b263fc49100a631e628984ec98bf2fac2ad4c558e9e31521f3cf7307cd315e2f1824a987f15c461f4c5583f609941224c538a5e2d42625c73516b123ee47d85090a1e2a62298c47509b214c2624c1a7179531163328c78986f199423a8c36987f15cc39a4c3b8ae2150a4f9c305060e21e2487c60307dd0f861f089f306060c244874c3988ea130a4b9c8f712e601e45584c378c8e1a5c2474c259ee60faa610c51907162e7260ac307113d304633480468df704e437d4c0587220fba24cc307192109b6136849896bb010c15b4431803610c252dc6410aea27ee39a848e93db133c26b89ec8e6b03dc39a49f3860e0f8227fc4ff091d23162e184d9073610ea461c4d714d921be26784d515a1207e1c0803081bb03740a4480385c632aa3f7c107100508ee2ec823a8e6b03bc01841e183ee078206cc1b101b11c4623d8b8e8ddf353c3fe8a1d04a63b8a376ca5b11862312361ca5f0a1e2322319c083073511b60b28a8c833306647d481c4846f144c11b42fd86de09be26c843a846f13642ac416986122d720b2c9a10ca63014361823710a629f446789d902ca29dc28689f30f8105964fb82a313b2233c354851302d213142678a6d03da207c21d80e70ab229bc28f8509001a0594376875b200a11b417e882b19e225041378a8682d3276446789f70ca61c440b481ed103e10ec0738a6f0a12059431986ee82d329f45368a6f02d227da388c9f714fa13645368a6f02d3194c324847113f6107c2b48a8682cb059400881688d8708dc60282c3134221bc324885313ee29f44678a2f0d8629dc4f987ee8d8728bc467865310a61b0c262871103561cd453285d50a1e1f02388c81f0e211cd6353873493e71724543481f827229ba39ac5150ac51b0e46789f3145d08de11b881f0c9227dc53e89a1150e194c2b4866b0f4e107c237851b01ea124c1b78b68846f1cd460289a113ee29f45438237061630843614237837e304464e82771282079c11b473585861cd44d04bb181ea2ec4403473593ee28bc39a8a7709aa0bfc0db8b2c8e6b27dc36184cf0e691b0e15186c302061cd639a8a6c980b2a344d08653180a30544298a7d1516233c2e787c10a1229ba60ccbb1091d305660289d898231aac81a4c0581ea146c4d0865314fa2e741b78737150d27664fb8303119d12f60df84bc858730044c58c0105862762600c9f7061a2682225c21308951e56325877e8e2f04e4238879488970fe423881390e2e112a06cc4c701b11e563ca874086a30d4408f8180889304e42244bfd88ea2e3a52dc5090a1e296a5f8c48101de2fc2461c50711852fc62ff864697df2fbc287850d14b92fbe463850b11852fae05080b103852fa60bf8041053d2f9602f8be51c6a047c6ec4be580be33ea413c11b040a38ca1aac355104e104c20d8cb68eaf1d5c0be4bd59a9e38145e4c11b1cc92ee62628054926f133c49b40558a36015252cc4cf14b1034e0698e408ec70c340db87630a9d183e282860e976f31240624b29848a0924066829c92232ca44ec83051221113e2d1844e976303d43228bee90c319443e0459d835a1672029c05310c1200e02988028d9b014c3664ba180a633da2ffc0530bfd2e3e0298c048473014c11c4b8180a63422118c0530461100e029840296f3014c62b46b580a61ad2074c05301d12dce0298c4a96db014c61f4b5980a630e2157c053055d1c5602987148b6b014c2da443180a610c239fc0530e7d22c60298f809017014c7b240b580a602d2018c053006118860298f3683170c1c0d6833281b31484310407b901622c4184892280c30a8c17d830d0d86062c19880d902aa018403d825896ab175c2e4893a846f08dc4024b478bca30925a2c71b03ce09ec11bc2370f052ca618082ff124529560488603007e124a425c4cf14d9207e26a8a768eaf))) (q (q (ReplayFast.packedGroup 6 0x55603086530cd61e9c3bd878506de09bc25387b1078205540f7829305062cb20f7c6530cd61e9c3bd878506de15a433482e90c92095413785130cd20ba40f789dc84ab107c23783f704a90a4e33482e9105a011c08188a882ab0184329866b0f4e1dec3c2836f04de144c40285c9094e01243d883c10f4a1c2c389868505263cf43e188d703ce05545ce85e501ce2d0c56e88aa82ab055448e429384de144c33482e9147a07be08188a91739073633482e9039a28ec2948254839b136477f40ff88de0fda030c66905d2012425381c701fe073433482e90ca619ac3d3877b100a17243d883c10f4a1d543d683290d0a01841418bd1031607bc1e78773066507be17f86c7114e2044449816480c3194c33587b107821e9c3898f3d0f860f3c03088aa81ff19a417484a7038e03fc0e6c7531c9106d612481cd049503fe33482e90092129c329866b0d0a17243d3877b100a03fc0f481e50f1a1a0c3c2856903de06d412ac6eb02c907be2e486850c9222dc16e41b58792194c33587af06fe1b043d2870b0f5a1afc3d386850cd219244ef80470566039c1508cdb0f3e0d4c0da88b306fa1404394882d08e609520dac59708c619f42f785ed0c2a06d407dc0fb041204aa07fca471e7a111c45e40f38bb61062076c5f7008e1f4465082b281870e245b9408b89b234b2038ce3304ee080c12281d91c71012602485db0cd20ba420c406d81e603b435a40498ca6012433587b10782129c0458a4d00e22294036887880e301c40d690411231022e33482e90bbe0e8c02484a70116194c33587b107821d4c65d8cdf0661022e2ef866905d20e8c40a8817103222ec32986690cd61ebc1bf86c10f4a1c2c3d3860b05d219243a98a450d6214342a8843f1976278464882a303de28cc07f808b01ce239c15a408b825e20dc06183c2809319a4174865316d20dbc254826f00ee0594163804880ef139477f4049894e022c32982930f7e0f8479f87a50e161e9c38986850b921f0c5b4836f095209bc0aa87b107821ebc360878d0ef6182c0b28049183a164444e8077122512a634285c90526129c04586530f7e0f843e18a05079f3cfc3d883c10f4a1c2c329830d190e080c19742938116129c14942c78b6e068437083cb079e34aa149c6530cd61e9c3bd88050d0a17241f0829318ba1424493429383ce21b2045c4a70b921a1433482e90bbe022c79f87a70f621c4c1e0804705662d0c31f82a905261b9c05d8cf1140a1f0c18388ae8117177c25385c90ca61a1433482e90cd61e9c3d287af0ef61c2c360878506de011c15980e70c8a18fc15082a90dce00fc2fa81c70526022c38788b7063a1f044ef84a90a0205941638837035e1052254c9df0eba19a42768c0307e22cca149c5df013e0a4c3b48244894f19a417487d4858f0b1c16488271a4d111e2868c5c875b08240c543a39fa617d21b9c5cd0b8e24ba188c5c70a4d0c3e46987c2833b18e44f783ad16e5012e025812a822704440898cc90339065e70281111992065c6e68d4f0242399213fc30705fe221212cc307060a21a2115c955107627fa0b4c685124a22d451d81690a1228da09dc56d0be20e8c2cc41358da6127c61f88408093059409a804900e22862024c9b50cd61e9c3d786c10f620f0409a8649060e3244342878d0ef620142e4837305ba14243418307035a1e6c199804906220c3c09d8cce80ef0c1c0d6879b06660124188830f04fe08ac3188077093504d646089b50cd61e9c223816516c619ac3d287550e161e9c3bd81350b0218b209acb550ada1a1429e87130c920b740aa889f073e040c26581350952129c2f8831109de14ac3b38258888f1c4c43d883b114d04ee13f822b0c62126c223813a8ec73054443462d91c222ec31688a48b0f17dc2f185870e72163c1cc8c4a8ea734640d68b3114890e5e32283968d1715bc61d460f85fe1d8a0b2c66902c9131e3288752831b189c0c64287898e183a07ecb6d173d012e02580fc84bb192c14341618d120582085c65d021501c617f8ce280cb0194038418d8d162cba003c25d000d000e0c680028ad717dc11c437386e615ac2044d19917606dc4774c15836e223a454ccc91bf921f643e8309060222a248dc30310d121f648d830310f920b64168c151a31204626b868f060e0bfc3b988a3110a103c32987af16d21b041bf836f06ee154445983d91022039c0974d139a26133c69243ab875622e2692c925061222d2690c9810606221a4efc8b90606277a68cc82d13b91b1e18382ff1146221444f8b4f0d8d02b60d780ac96db1eac5b64d13860a0c1c267887293b70c1c17f84cf113d22ce68989db060622ca68bc30705fe22a2689c30705fe2272688c5df0be9343e48089d314a2338c51047058c8a0ac43824d0b92ce3172684c1a10b61341633083b508ea136c2c14d018906191a67fc44307ed33ee26b86ec99ef11d40f685c301de2e3a596c333165a0cba030c50d0a12143c0304add835a02b456e4cf58f5633865cf8cad0d5d2cb60d6841495370dc45c74a419482141428488f291cb141428688e491cf1914382c705072d2356448850913751b8e3e189c0872f0aa439a839716e504d608181350dc5153e2a788e70a0e23522a7c5090a1e2a6a221c39107021cd4310844285f71d7c3e0415580da0bec1868b2d02aa153c4394ccb891a) (ReplayFast.packedGroup 6 0x12241c280768787134c2668ace877f0b8c02e8b5887570adc3228490874712dc545437d9a623bf41e98ef686e7190c1b643638c8615d42bb83538e6a0ad2198c45f0b810c7e58581af12090c461c78ba8861f332467342fd82721572163c6a5058d0bee03f8bf085931a9417382c7998e19ea157c6b5055e1e2215fc27f153e142446d42a195c62a642828aa284ff141c28788ec84bb145435386bb0b6e21647f142598a261c1c3538cb907d2216418f4255899e256a115c4cf15a9087e10f850f0a0e21d210fc8710a12250a0f7c7270bfe2de20e6c413083636520bac9a31112141c446416986c610b20afc45b0f4e1ea43bd825c82bb06343e0415580d6019c3be412b8d121f0a07fc1750d5903c66388b9d07322d62076cae10a1223ba05ec09f043d022e342856908122e2415f407b8ad617dc3e782b718e20e645b94077872e0ad2024c07b0092135426b8077160e2a1c137836f0a26140465b846915722c6c59c8b1280f701242678adb00ef129c02484d509ae133c03b84c500f6022c05e80ed0a2611a44d040ed87fa1a14447899b0a162694183838f0b961b6c3e0864f138502f626a84d7099e1a14262888b133226c4183838f0e0e26bc3208509191a26dc2e382fa811726344c589910a2611a203dc4a70092135426b84cf00ee13144cb808b00f62684137836f0c92140465b8ba308b61cdc3d388910932269a03dc6851382223c4cd807b0b920c1c28188450f820dbc32786db1385022e267888b011614244d7408b860e28442e4868505f501ee4e089b11336172465283c51826270a03bc08b0ca61a1402484c50cd2133c26b84d500ee02f407880ed0a2603fc1fe84690bb22ec403d86ed0f8103fe02480bd01e227b4024808b099e135c26a8077017a03c4076865308b61ec41e087a90d0a1314324838f0e0e19043f880ff1a2604ac2e687c102aa06b428488571589055646e897d026a2342095c68512a221cc4ab8509062103fe02484c50cd22ec2076c685098a27f41fe894513e20e3c23486170a061f0c183830510ed02f603b804909aa135c267808b0ca61a1426280bd0a2603b42348a2e81db194c3348649124a28a41c787070c8228dc3f88a3d08b61ea407f88b50a12152a05ec685125203b42e685030a360eac3e040778092135c04586530d0a1314334864908b61e9c3bd80ff017a01dc137836f0f0a05944958501128e234c16e40778092194c095845b0f4e03c4267808b02aa01dc4f641558e2608aa03bc669017a194c03b40bd8cd2012426280ff0ca604ac22d87a709aa135c267808b0c92055405e88e9127102f63428501128e02f44958aa10dc502f6329845b0f4e1a1439b836f078a140c05e87c3060e21da0aac6850092254c56588df017a1424560412b8092135426b84cf0116194c26286690c92116c3d3877b025603fc0b4826f06de1e14526412b945628e42808f8d14620eac64888b8811704ac02484c50cd2022c2fb80ab0f9e3284607408b8092135c0b286530116116c3d3877b025619240aa830719220574137850106de1e14558415d8092133c56a812b0ca619a403bc0770542303a0aac6530116116c3d3877b009203c409584cf094e1a140aa889f04de14041b78b3b0f0a0c3a0aac65308b61e9c3bd812b094e05540458049094e276a045c04909ae022c0968a2e8117012426b81650ca6129c02484cf0256022c22d87a70ef619240ae8c9102be09bc280836f0f0a28ca0afc12b0092133c3298a3b00ee0a8c4ee415d8116116c3d3877b060627740aac26f06de1e1465d408b916a022c45d412b8092135426b84cf094e194c324812b01e2116c3d38155026a04b452e8499118d055653b86530d0a05544fe850116821f0c2818aa116d60f120aac307114504ae02484d509ae133c2538653147204ac515412d871e1f3a095c50116c228c42e5868513be1f0207fc51b01ea3062078c65308b61e9438582ff05460c34164811d0d6503b651c84691455022e17e873680ef116c3d386850c9215a439b879f00e30dbc07f4049894e01c40248d171a1d01c6528804980ee103c3d883c1094e012413d8ba703161052024c04900e2129c03b825910d2333c3cd40778092265a038c077094e0124038840f0f620f0444b818b05062752038c5df00ee103c3d883c1094e012433482e90746071c045827f00e20cca045c1ad0ec501de25380490c92221c03b8995081e171c3d3898112de263a03bc66905d2177c1d180490cd20ba425380ed13261724443868513223484223404981e2194c33587b10782022c024825505060f84596406196e60aca024c08b01e2018402482550532194c33587af0d821eb4194866905d2055403b8bd1039a23040f786530fc6248c21d805b124a040c095812d02ba057c5fb41558532071c0aa8ed11c9209f4149c1af125105560aa886c8117022c078804904aa194c33587b107821e9c389887f1296062a0a7c56f0dad022e078804904aa103403086530cd61ebc36087a70e261a1445e8373125e111c523866905d20a4c516805b011628f4081812b025a053c5c889e48527144c2728469100e23f212ac0610cd20ba433480ec83df09f4517805b1a39073614c892d02ab09f476840f180c219a417483bf0f560e24078406182aa129c0308049039a194c33587b107822c5c141818b11ed)) (q (ReplayFast.packedGroup 6 0x145c04d86cf01ea32ac8178178828f004402e81470e0a1aba0a3c01101ea146c02e80f10022045407a84ed037e13f435582e3001a308c5cf804109f20a7c2de411580aa0042068cd6307fe35ea036c06d0ed500565448a6308c629d2008c147022a005402e82e705c6052c28980d109120adc07882a90e0a14a4236825303fa180c0084253857a0d6c20540d1822a1aa40a58513028e005402e82e3015632cc2b18859001a0cf45a480d104a60be60fe862e829700541718147022a1aa402e82e709da0d140cf82530b32052c24782f903831cd41ad8550832f142c1dc81f88297005402e8115028e0b9c27686a905c61a74245823908da20241ad8526828f045400a805d05ce0b8c0cb8147098a0d14289870708ee11b41a284c50295051e00a805d022a065c17382e3028e11b2068c61f0bf617f405a81c101a1051e08a8cb3022a0054173840909da0f0c0a385b1069a073c19e84551585051e00a811507860b9c20484ed1a1200340a383e90ea22e740178219001a03dc048848105620b8c087805d0bfe0db42cf800b0c3e0cd4160c5c108020b041aa84151351102600a83c3022a0b8c02e819705ce123423b856b029611b21e1c01505ce144c276856c877f21f43df8cc083430b9c171846c832f06840cb430f9f560d2a129c6a90a7e006401784f9077e122c17c41a18bb62d6a0a3ccf10b6e06840a341978bb6163432185710a4904562348253002a0b8c08a802b021e0aa4017801905ce0efc24483c302ca267c53581031bd20c3c0cb8209024e10721e1c489090600ac08780190e720e542b9858901221a54323864d078610244d0840d119a29ac531893f02061652206c8530c92116c3d387a908be24dc67d840c8787353c70283c3067a2f22234c253022a0054171802b003201741738ba108d9117e53088cb126a3242206c54b119d102636184a687873b8c50e8d4e84a7005408a802f00320efc12984890916120c15482e7081a20241a28c17033e002c3fe4253822a00bc00a82e704a612641a2851302971aac0a5880884a70054173800d09da0fa400a81150032003401783bf09020aa41e181150552005400c800d0aee00bc1df858103c618bc11f8263053602840e785b0822b094c08a8408883b377c19e8df48813005402e82e705c61d4449e846c822b094c08a8075002a0b8c204801b01ee0adc31c8643153a0af2204c115002a01743a88253193600c208ac01505c6094c173800d09da122420482b7022a006c020840b03fa0046317833d0021102e3218639057a2e1452f83e4822b017415b870505c60dc415e81fd0c5e0cf414f801180b60042039c073040a0452204c01505ce13b4242860c84a7005402e82e705c61d441ce846d002a0b9c02e800d04a616642ae84ed07d300542898b9d05620b9c1f485b0873b1dac07b8ba084a7005402e859905c60b9c5d4800d08da094c382839d0b2d0f0e00585b0873b005402e82e305ce2ea42368253001a166401080f70e1e16042f283c284a70054173800d00ba16641718751021e157426284ed083a1aac289833d04a60cd42d98b9d01ee0ac439a85ff053e11a4326840b051211cc1ce855f0a3e117c2e082c1080310242008e8e88bf26fc4e989ad094626e2205cba9081613dc4eb423b83ce08ea205c66b0f4e117c20584f789ee17022e5ce0107b237fa205c77b121a102c4d645c19d163ac41028d3488bf170422f84f780b60b0667382c11a29117e4d389c91212117c27b45c192e636422aec491091a1a742ae441d802a01742cc841c8b7b142c31745998c8a11dc292c735056d107600a82e70a4a03dc20e8b9c8a4b0054173805d0a4a0ac400685978b62002c317455d802a0b9c2c087070ab9160600a82e709da121c306456b893215aa292c62118fd107663c8490802b327c15980150c7e18e432283478d560d1c5b2435385f20f3a1a3c85b13060d1a0a5c14b0ac50d362d88b830c3d06660cc834c802b0acc15482b901ee005464f817b06a61074244835b194208742a844ef91d6257c485891f12d625642248880883b160410e834505661914246869d0c86163464f8524878734241fe43458786107200acc9f05660aa400a81fd16c901d660b8808802b0ae415982a90c7e13bc64f80150d563d1c3b08075069a050c12140758c8618e4144825300ea2e1200ac2b901ee0acc1a2869d0bc617942c08645193e123400a8c9c8b030b24276434585660aa431c863f0c8a31f42c082450f9232041dc83448b030acc15482b901ee019c1a984ef193e0a2412980748adb08742ae856b883a10ec2998f3086a72dcc1a943cf879e11b22aec4990787299c1e14551901211b2295c5b108d914a638081b90aa9149e5c1861a8a4b1cf4236450b84a61cbc1a544ef8e0214943e482b28297073c0a58f6e899726d434844a990fa342a253c853119229a449d8a83133a2a1418486590f8112666a78f1907b23caa1dcc09f015e071203ac84900ea0ee430244738aea16b4593836c88d316bc195c5b91eda0caa21dca6f0f2e29da20cc043057106660cc8346882b352468d85bd1aa5103636c880908aa169a02ec2e300b910261ec872c87fb179c5b7842e87d30b8c355871d0d9225ec3338c8287970f4c79740119a06004465e414b88aa1b620a3c14b02820f2c0a343cf9dfa34c41ec8ef280ef) (ReplayFast.packedGroup 6 0xc27d801081370e8c7804015802a000c42d8b6480fb07f43e9401580060ae40018015013605ea00ac0b5055218e4077807d0006004439a80d703fa00541ad839d079d005607784750b0612241ce801481af0eec15e40b580060aca04dc06b0132028c12281c5175d01f603e800300221aa4113407d993e01f414686a9000602d40588f6f01360d2205ac003016a0ae205cc41906e102d603e800305220a3414a817b016a068c00886a901ae0d2439f80b919520aca06bc07d00060a44146829502f602d40d186a90676037c05cc489090e0d4a041c25f04ae3b3203ecc9f0d520664001c00d0106017403e80b900063e34008408381060cf4001807d0a3616cc07a8be88107000c07e800300ba0b8c03e80d701ea0adc31782cd02ae0af4041837081af0b8c06b800300fa146c5be801101ea11d402e85e7056e16ec1a0862f02fe0b340208a9b0579035e001807d0a362df407a805d05c61aa44158aa501ae31cc1a540d7866e05fc0de874c80fb000c008803d88ea1fe2001c00d00fa000c01e805d017312240a3407d80fa000c19f852d00fa0cfc001803d00ba0b8c00880b90006200400840b98562010c3a8853f070a2ff45c9885504022024039c3a3008b0354676403d8006119c001807d067e14b41e1800300fa0cfc19e82e705c6004401e883d08da14540cb403d802201f41e1800300ba0b9c1718b710a5610bc25984ab0dfa06a40a74003807a01cc244800300ba03c201ec00300ba1dac003cc3f0b15000e03e801100e6001c242833f0d3e0b8c19e848916fa0b9c236803d0482003c2d1906f096a000a01ec07d00e6001c2448011007a12d419e800e807b01cc003807d05c60b9c2368b7d0c06122419e82e3001e168c83780038fd62dec0018b37024208da001cccd1a9a32f467c87f71a92035c001400f822a052a003c01100fa01cc19e82e705c60394147846d0b6212d407c8007017602e2003c2e305ce01f419e833501ca11b42d8800700e6004425a80f9051212ac25987b5017216c437e84b5109a03e42598229056216e43e285c119da063c13084011a1a340c6a68cbd1a7e352401e80c7001d001e171807d01ca0a24008807305ce0a44147846d0b6212ac25987b5077a001c05d82b70c0a2122003c0110b6212d42578335067a01741dd82e3051212ac25987b501f2101c2e080450b2216c424b82b10b3e33b4220805b1a2a340c6a680c7000d039617182e700fa09dc008833f00e603940d085b1096a03e419e80b9090e179c34f4045856e01145b941a984ca1ed20d0c85302ca29ec4668a63127e192c11d40e5834216c4039807d052a023c00884b3095612d425782e3051a1ed407286fd067e01740d482b7008a124c5b9869d076e2d420d4c75105c60a343da85b1052a023c19a805d0562121c07b85b907c600c40ef82c081cb01f419a833d00ba004464c88b10352037407282b6829f1d441a680f7008901ce0e0807300fa01741718011047216142ed85e301e20ac40a7838910aa035439a81e304c60a6c05082011012094e1d18cec847316240c28238838301cc17180110b162ea411c407380fa0cfc19e805d05ce0b8c00881c1056e18e415489ef08da142c129837103da010407286ef00e60d520e0c05d05ce0b8c1e184f903810f0e17382e304a50db63e68a7680e701cc3fb435589a6135c47842379cc20f4c72d4115822a1e3a0a5cce71912333208ac1210236369207cc5cb19cd02e61b6814b19160f6466640a9961e1c4401840158b6205944cf801517a629fa03ec07d017203e400f80a881f301f400881ed00fa004426c82b1017201f4355805d05ce0b8c008811501f2050c3458c5712ce2ef42c5858912921a544bd8475071233dc6288647101219343768a8d13b21f0208ac01100fa02e415886ab00ba0d2c835868b0b121a5423a8cf7022902e603e801109b202e20cbc3550abd02e603e801103da01f400680b905621aac02e82e705c600443a882370b8609bc5fe852f070a065a05cc07d002202e40f6425388da06fe24c81bf07b60f5c6a641bf9a7e0f7478b40b98562003403e805d05c600443a885c304de2ff40df407d817204d403e42398c82190c31a85710d160adc5db846080fb02e402e807d028f1c1415b407d85ce051c34982b10172017417180110ea203dc5fe807d09120e1431781ff0166065e637846c80fb00440a386930ea203dc158805d17fa02e4171862f03fe07f4059802f09e601f205cc2e305ce094c02e80b901e211b426282b7055219140cb86990d361aa4249862f059a07640fc82bd048a09cc3018f73045a251c10f82390dd2016c20a84a88473353474a82091dbd03c611c80f0832f094c15b82e30552065c317436d9a9a1f5c73040b985c6004412982b70c720aac322848f0d360db41a580b91952066c5e5436d8c7219147e18c4919510d5625785b0869b198437f85ff1701094e1298147828e0ee4158805d002211d43a880f7001a2e3c027862e85f307fc31742538562017417382e300221a64349869b04a6122423a875101ee2e3c5d0862f03fa077466e852a84a711d43a880f7091a2e3c0df86b50b1106fe27c82f88297395c69f811b1bfd051e07b8751002211d41a582b100ba007c5c781158c5e09c4027409b993e0c92008c01101360b9c3ea409b822a00440a384ed037e)))) (q (q (q (ReplayFast.packedGroup 6 0x5764b6890d110602b44ad4013800605ec6708012817b057462a403f807e02f2156c4cf11850a6e0598fa284e307dc17041bd8a4606f212fc6ab0a26157c2b184d91811087e15683fa815302a401886450776130a10cc4d714b107d644d82c3073e273a0cfcee71dd20f4c69341758c4e1ee20aec74f03ea2ca205ec0bd033100562c380148293190c2b885730805005607e80148273327c608412b99d61ef200fc2990c5d005600f8ba9002a327c00f8135129e259c1f08649025609bc6758b5f18ba1f0416e83bf0c9e1c848208a4e825700541538c9f003e0adc07b80ef0b160a9c31a86b50796028c10a8792803f00543348c9f054e04ac331856f05da0a6400f8d01008d04ae00a838f071204d464f812b08ea04e42628c45001a0e641c482af0146052209cc475002a0e3c1cc8389026a253c4b38c9f07c204e426c8531188a067c157814998d60f3a09ccb5f053504ae4b38ad7129e0f840958cfb0f8104ae15f894f07c23172048c1ad1469005600a8669002601241c68002802b05ec0244013802a024402480e5128e04ac009813881cb039465788ae8027000c28183c506de0cd400988fa827304e434487c10c52194c0a381e7121904e64c489210ca6079c0ae412b928e33044698a1902562732072c3010606220a048c01508ea012400187510dba0e3c26d80f70d6a3dd200ac175002a0aac0a4810f01ca024409c414982ea005415486430c8a030c7ba821900a2124c48a8cc9029105d60ba80150092190c15582a900061c542c54149920a2afc4bf80d3189a01e46af40158ea20052072c905157e25fc06980e504a900560878149002a087c09c425580f2357209cca25120a2be406980e50272374210fc01502eb251c3af81750d1e330443e8b5704aa248467e888282eb1d7c4b389470f8205d410f88d317fe153a10dc75f12ce1f0200ac015181e0c4400140e59632079c4bf401584360d0400a80e505820c542648ade802b251c12f833b0ebe19ac3d287af0eaa0dfc1aa834d186a005210dc341056e199c07b8c0f0d6a000c1c7858d0d2a1a6432382710c421f1c10d8c671f820d4a1a0cc0f00060f6c27283dd068232e21eec513001a179c30643db981e000c1ee82b701ee0e3c0a586b5172a16341ed81fe87bb303c00182b701ee0e3c35a858d04360f6e05780b30a7626121ebc0a3079f026405280a70f2218ba1e5c1dd0d6a02940fd43c380ce1b9c0a2425f9542097c0f3821e817b02f405d43bf8f82193c4b243b9813e02ea0a2c06b00ce026405287ca8183176c06040918122023c00b814486e721ac529886b06e50ede5578ae907f22c421cec4bd00050e5e59f8ab6870b118c26a89c486f3241c180891a86e709f4498434983ce051a00ac967002a079c1a4437190a207f21b1c3c9000503660768993138222444dd80d913650d3633587a70ef6079c38d83bf031a201447c844716010b061608ae9142e04e447a433b89de0cec0f3834c81cb039456581e709aa133c4a94349869215341a481af10ea21a45a7887286ab259c6608aa118b909c642a81ff04e20d4a08dce371bd2046c686433b8172234c19d435387720d2a18ac35312d5039656584d506aa20143bc831501ca133c4a989fd0e822b021aac4cf15990d364a3825f069a02e4277833b06a60d541b1877910090d8e3858363137a2bb45068ac70546195c2104363862a1d541b1874113562d3c5484363930e2d3c5004355943e2b644e888ff08922bca1a9cacf14262b9458288f10e2e2a9a1a6c94712ce26d41df84ca81db2394076425f91b2097c5504349922e33f443b434781ee2ff2020c75700822a9219ac7511a0908de19a88bf0606279a0e0c2370381058628481608683307c2d4433f957e143c48242278a26089c4bd433b955e2c4450b88f513962ba44b8844b15a50cde0a18562866b0c1c17f88ac85832bf45748ad316fe272a0a2c09d0289022621b803f011210b4050874a8543159435b429b8c921a443278ab3149e2a046188b02844f3024113428d836e0a3214ac629028d0a3e2b3859a83832bec2e98962808301040e0428d835a21da144c1b7035a23c20d1c9e9060623020c7c18f1262063c0d142638bba09861c58ca684bf2d4c1504257995a124211dcb9b091d08d61c0873481a72b7c08189d681a303443f3823501a508e639d861a824310ec09042378bae173c4b4422790b2070c2b1414b81ee052a090cdc71c9e048469940c38732030a109c5b91eda2f320e0c757011a02747d241bd97b62c220d0c64506e5053e0a781a1162906a650a8a4b061a271a0d1c307110106862e785d5157506666278244832f1fb4109880e831f0c2418288be829f17442e78aae8297188467f41478c96101208bd05715d504565858af90a422b7a072c4cf09aa2a3a06fc521152502d62dc84c08023045c6fb400380061f540018fd3193e000c15986390c8a0d1c0018fd3016a004206bc1af11d9004664f801081731c641bc88ac80ef3c941e58d52802b0efc3484011802a000c0088519062601dc06f80d70dfa146406f82b9056604d407b80b9085a10bc34c85e507fa40b206bc3bb01ad037e06f817a81af0d8c1cb86d680ef000c00a80d70022000c1598135048e11b431c89ef00ee16c206fc5e50865035e15e82b2802b327c00a409b81aa026a00ac015016b) (ReplayFast.packedGroup 6 0x1a741e842118562122412b41fd80be01d603a81be8243000c17484e701fa202402f40fd8e3a317c0ea405f80060ba407e800305d2013c350805f1056144c21d85330a3614b42ef80f70332076474d8d51040a3afa02fc00305d2013c02f81fd0242147428d82b7154a0b343178c650e55048600181fd063a0b0c02f82e9009e1a845c5881b024219d464a862f18ca316429c82108243000c05581c70a6604820fec0f500be01ec00182e9009e1a84244848b19e613e40fe80030c5e319462c8b4b0ac614e41b6405f80060ba402f80fd85860c7440d85330421017e00182e900be19d403d8b9f1282000c7bd81c7090232543178c6518b214e43e68a2b14e2231c2ce8a7280bf2e7c1d5804f00f6000c1748cc912821a8433c86370e0e14cc21d81c700bd013e027851b00060ba407a82b7059a03f402a881b0cee1a7c3178241039705fc0e5817c81fb03d415b82cd049d034663480af044d027e0ec88550485013e02780fd013e000c174881b04a1027e60b8489101101ce3178ce504a5013e00182e9009e206c161831d038e33ac728404f800601ec07e82e90912120c02780730ce614b427c8220809f03f42418cc900060a644a082590c5e0764027809f16ee0d44068425986360be2039cc9500e5095e12d85b0849f000c00f40fd80060ba407e84e7049e09460e382b70556043c007421f863a14cc10f424f80060ba407e86750562120412d8c950b6201ca07ec0fd0755089e067829c844307f403940fd8562000c17480fd0d4619cc299825b079a0c7410fc2c3042310ec78540fd80060ba433c86370e0e071c29981bf087633ac733405f9cce1d4c0f3805e80f7000c17480fd0422087c244807b0d42000c110421f80060ba407e86a10bb61bc207ec0fd0422089c244807b0422089c00182e90cea0a6423f821e844f084411380c3056d089e2c380030532084417482270d3219cc2c48641043d089e66480030532035460b83950906122c52a880912820e8c65f822707460354299843b18da047c7034221955615fc37a421180060ba410886750b1e162c55a85e30c820a6410fcc950c5d0846108821b8d32163a108c0030d8a0ba2106c76d03a306bc0d68a2a839b071c0074197832e217a0e5c19518d106f60e58b7113c506d607783468347035424e8ee483431e8c110418d83be0662054c6650bfe07dc054417b8ca220920bac0af016218220b5c21108490586056804882bb1aa42ee838b107d02b6056815b99ea000a004c641001103962eb8348815b01240378003015a14043af40ad81ca01bc001864b08b61e9c3d287af0eaa0dfc05686850b9214044378a410f8229043ae81d1104a056c1278319141d02b6072806f000614641c58501173a039c583890113a602b456d415b912e2d3c4764129875e0682072c06f01ca1aac0068f4681cb058409480e5000601bc39b836f0a3214045ce80e716ae0572094c6290c4e194c48689c7112e0de42eb850d069103960b0800300de1404437815b01ca25e44808b07163e079c094415b82c2000c037850110de1aa429f8a41144224040ad84a882c3000c03786ab02bf14541c5885d09ca0fdc431856306d22d24217415b8b92175c17e895c82a3292c18388f28277139412c406f802a01bc558813b02a2004c02482a7002a01bc15b80e70c9223dc5758a19035a05820a8c015041904ee0098015149a01be037817b02be01ba01fc03f0369024613782a10f1101be09d815b054e01bc009864913f2236c04882b701ce058454f413b80de1e2a06ec6490e421c8c0ba82dc80df06345af815b031a175409d836f002633ac0e382a70c92259c0d182ef18ba0e1c262886f056e11d407380dd091a05ac34b806f0836105c3c4836b02a1068e47988af09aa1f720c6c27f0baa04ec1b7826f0c92259c0c687c10c5619443a38a030df62b6a0c6c8af11c61a24430417b860e0bfc457415f8026068a0adc013009104ee324815f0c52189c3bf40fb80322d6206bc6550275022e2bb821e80bb056c381404b8aee296a01cc51f0a81004e0018cf50096000c64f80150c922d7c0bd808b08b61e9c0098abd11b627e4418831880270054025817b193e000c045845b0f5e0dfc0e687ad0d7e1e9c1e3877b16be004c32485d503a2017426a80e701ee035c33680390cfa09dc0d7818d1202084439b880501f6225a06bc9030632288a02ec649193e000c045845b0f4e07443d7837f0eba0adc15c864500ba095c26284db037a086c41284630cfa0a1c06b41d191e60c6450a41cd96be2ac447b8b17070a2bfa0bdccb30025012e0018c9f0cd212f43558003193e004c00a825f02f6144c27288130156039c19b808b0c92116c02587a711b627e44b78a9e81172e8c19a875e80971394289864908b61e9c3d687a50f5e1dec3c686bf0d820944148868301161cdc40281d106de0dd41bd826f05b2012c4dc82a31405012e26781cd0e66184413c8285041217b4025429195ea24044b78a2084a32bdc481896f144503ee1ba81e503d209443d786c10f4e1e34318849b07e6104c2f78733050a03ea12fcc9f002a19244e688f711a6194c12f8b171062116c3d383191431097e0bd8012831b066434c818c84af095c15b418d848602ec0a1830e82f70a4443240cb831a0a543e04013993e004a047c0cb04be023a009c6690025)) (q (ReplayFast.packedGroup 6 0x1cd201cc0b50de61cd409180390cca0a9c0068789016a031c23a857703be150c37e8249048a121c2168b9f184d049e78d8f2d07b23542091c0390cca0a9c170800d0f120b7c05a86f308ea130461c8487034e1a7c19c873503be414c66b40b5854e00343c48039018e09bc33280b5090e048c16f82e106722e7c67581c715e1048e00682a70f1215d40178c54818f1bcc153866508ea12242608bcf06b63144006809788ea03bc0f740398de6079410b82a70cca11d424b8107021204e42448043001a1e241af81ef073600c40ef81dd168e092404b835d000616947e18561018e31442ad8039142a048c62084d7118e074457840c78822202457887fd024e35346a48d450a92031c1d24139801a2e7c137866508ea00fc38784b50962000c2d281c705aa16c457887cd027100fe0c6803e83cb0a9c15b82a703ca1e242f186f3187d09ce2bc818d8032063212ec3811969011e5d98046833f03bc617411d97aa04740cf40e58ace0392115c4c715bd08666768855016d07fe0ff80b3192503065e380c10c8d067e67381271bbd05ee61e819e81bb0054115827510de05ec0b0827301ba0ab4267802501ea209206ec60b0b921a1442287c101ba0dbc3288b9f193e238c414818b04f105ee4378161098a09fc0bd8055193e3cf20bdc2190e6e047c0bd4219898a0dbc09d825d10960ddc10c427f8b921a1413988450f820dbc60d813b055909e62678a3e84eb133c56d42739772133c4718509159109c647988e30a4223b211dccef035e08ea12fca8b04fa2f120c0c3010d12060212dc2f10fc9096626e84e9044d095e34482ff0fbd094e18384bb0315094623a8460849f0a34149886c84832424056890a8417144c2218cca8077171c01d40ab84f6079c105402589ca02aa002d0470009005e00b80248437200c1ce40e185760582060c0e1018107862bb81e081f7009c07d40b588f602d20cec2a7033907ce1728c0d09c201020e6c23d00821f520d1cbe703371a6c338400584ea00120c0c5d305d505d61c5850109ca057c0e68b77169222620a6c0d5093a068c74e82031d81052e0008312821f2f0c5a740f3993e02b2067c3d50e690336289810a81830b3c08740938182024c2898ac281830304066845905da05d2066c6a70bb60bb462940c18bb61af2049c093177a1a9c2ed86f109c213ac31a867b0f320102049c0c101e60cf406785db008e16fc0e18b4b033603340f28092819b176c35d8bbb007d02be00a8a8c815303343f0408d8512295a030c4e5015603dc0a5802f00c1019632f8bbe80a30dc45b2403b8bd60a0c17b403785e607cc5d4838d16f600ec00a80510cc20e4c2b786f712ee09cc1c181850d2a086c23e80af044a0ed42c88497079215f43028c7b0e4a2eac26f8b93011a12b4054832516463e9401b8c3d05d23bb201bc699069607140a6803704fa25fa01bc065030200dc6c68edd1dbe17e476d41819a3e060437440659cfe37947098d811cde39ec0328e7c84372de43da41f383e600ec12041f383e6035405b41f3815e0a645c9853503e633b205bcee51aa6082474e40af8076178c39c87090ade315400a8045893a0112028c06b00ce0c5c033806b0eb208b43f64039807225345d24025804a00ac3f7403b8076138c1f6403b80a202dc34c84e3015e02dc34c84b9049e318c05b865d0d26191c01d85730eca1c5410d424f89c62f02057cf5f0b1101461da83b1016e1a643528bdf09c2163c63a838d19ea3dc429b860700a202bc0fd862e8483005424e423b8206221a0a4c149177908e635087448417082c38d41e98b5616bc22b89f483cb18ec38441b3987a058466f406380c6155a0c3c0030639035e06b87b702ea035439d85e914da1ffc1538a81104629f45438a8d0ace172422d8f4b16ae1eb44a083290bbe0a3c15b8c85040a036c30c880b109d035e53687ff150229f45438a8d0ace172422d8f4b16ae1e9c3d687b103ca07a44a083290782035c156800d04720e8c2f985df030e1ff42fa84ec830f0a9c15980031502159c3258a2f1042207442981eb05ae1d3c62a8743048a27dc7ce83a104ee0bfc237832f06661e7c0c381b3054a1ae211ccce9051d089e17280408443196c3cc86a1008219ea10fc6450c6e09c2108c45b0c9e2a020fec00305d1073634c88a08273074446340518d320a6402885b50491047e07a813902c100d62298034822f045c56a411d823a047c68141638bc2286a008c31d0021049627281628247140453a805b00063e340e38a490512340a08cc3b50cc21182028c0af00a1017e630812500be04640918cd080bf04944198cc480a3027414e4041801a000c17481cd00be010432d82b70c8a190c15e805106b60f945c280b30f6901460288b9c83f30af415b41cd80be000c17480410cb619e4090c69b047501ee5cc855880bf010400182e900be009c05281f900f6121c190862e80f7009c05281f9013206ec54a405f8562000c17480410cb60bec158800305d2010432d86790d361a8c0258647090606fc10f404f81660d62020c00d000601041eb80a5013231ac222829c8083000c174804f0d42017c28e8b9f01ea19bc28d87510081017e00182e903fa19d4090805f009e1a8403d8211044216c4242882b044e17743128c6502220732113c6a10442000c2d88b7d021e0732110c1d70472) (ReplayFast.packedGroup 6 0xa9c59e8d0100bd010e021804680130024017802d054e00a41b2801b001a07bc1b386cd03aa02cc0fd80b101421c742dc865f000606fc276851300a603d40e18ac3152900260df85a500120b4c16882a700060aec14d8201039e164425584af010600343c3859f1d7609b47008d4d009a0644093404d809a049c7978ec9089a1e84807805900c5020e0df800300120a6c0e784af0956125c10085910b4a0b4c16882a70576003466e859f04da020c04b801304cd025e76c8d3f040e3ad2041c3d901f234546a8884d032210fc6a980831a361e840e9900f0dbe018c67c80c920aa348a004c1bf012e073c058800d0b4a0b943f984ed013a151406d8008813b025c0e780a7001a075c3f982a705c2002c0fb8598812f1fcc15381bf096a12ac170809d001a025a04ec201001a02cc0824097854e12d466e85a1172d01a639c85db186606e4145861c8077025c57c8217007602744b089bf012e2be404f8a6f108e303432d8ae7049a13a401f86930d3619fc0258ac90182040c2648e04807702744b089bf00d2290c57780ab03b221541228af50bbe00ec57b40ab937e2bbc0f880691486283c18e830d1d6102764df80691486025c57c809f14de027404d8bdf15de2b240f880ab15d6024c0564097816e02d44b0803d012d02d605a8747013e00fc53740b5816e2b9c04f8a6f016a0054575816108b60a9c64f87af0f62290c15b86c10782039c26a81b719ea04bc1d688ec816b005405a8aea816f005457580b701e6290a05bc0bb15ee180404f8a6f0506116c3d88cf5078202da05dc601013e29bc0498aeb15ea1cdc1b7813a816b116c3d3877b100a2bd204fc09f0792000c5218af9016a103c3d786c100b602ec47681ad0df204ba05dc0bb004626fa05dc0bb15d6027c0708af88177027c00a8af8813f0f24001809f01761e744b0809b013902ee05a83c915d6192c05d8af70b9e0d8c52180c7044e096411e84e111da29040e38ceb15ce0c1c5fa8464818f016c1b18a4301762bdc14180b51a5a348c27384dd01a22b9c29981928177026c04fc05b15de027c1e48217137e02ec57b40b7831623b204fc6a1016e027c57740b795de02dc57585670196031c4b040cb816a177c2f28af706622a7a063c69915de02dc5758567016a0f2438d8781069e031c57b85dd153e0ddc22e83df15ce0e7c0668ac8818f1c6c3c183a703ce083a05bc0b715ee016c06389bf05ca34c2063caef079202ee57a803b0006290a05bc05b15de1a842ed809f813e0aec30940b589ae134c2668af915ce138456440ad95ce183c507409f8f3226fa03fc5d3036210f403f409d948608a414c8af7013a2b9c2e9827b036e027c0568a41038e2f845f18b4c815b096402a409f9c7e1f540e3409d84f63b44182827b05ca26fc0f98aef0306283a04dc23904b206ea034c2bb013601a457c409b857602b404bc01515d501a617382f100a1001e0968a97000e127c3f687d9108620bc0cb8068800f03c41c7800680ff1c8442b407d860a039203bc30901c901163258a06807b047c01e402381ea008a01ec1610bae08a40f38c9f07c229040654039807e004c23a851b008a08f407a81ed084605f4043803d0cc201dc174844f18523f4c261807f06b600e203bc03f000500f601f823d002607f403b80450a3603d40bc8013007a178c7e98739068601f201ec51b01ea11d401f804502fa021c01c83d100ee3f4c01e837d013501de23a80f5008a146c0be8087007e07b411e801305d2113c6148fd300fe00e41e888390569011607a803f0006004c01f80450026012428d8be705d207b418e8c3d18b601fc03b85e5010e072c125407f8a362f9c0f6803f01fe282a03bc0130a362f9c174847503da00fc01c81cb02ae1f4a022c51b17ce012417481ed08ea108c2d1838906b601140bf8aad032a0c8c0bd846c808b05bc368403f80ee0e441c08013066a01145ac8013066a011403b8381007e1cd2022c099014a151c37982470aa500fe4f980770722136c280801308ea009c03f803f184e02ec0a1809d018a0114174865d09c22f2a022c0131f560cd43db89f30a0201bc03b838f06de136c10e834b0aaa2c6466b849d02d62c8201fc02700fe004c19a89f3001a136c280847500de011432e86790d3200fa022c09f05d205cc022407f89b603dc0ce82b280ef136c1f7403d8d5219ba009c01313e6004c01e8c9f09b61404153847500de01dc24684ff06de0e04006878900fe025c2bb83c280ff085c5d6850103ca0a9c33284750f12159413985df01aa12741cb81a1067e3ca411b8795076d01de009803d0a02199423a869d0d2e00fa01ec4db0a020794153866508ea2fec12e8cb5186e301c34e86970722067c3798bfd04e500e6319842280270a9c15b81e5054e199423a80390d2a1e2401e80131f3a01dc2bc801b06be177c2f287f5188616c414f83a3016d01de00180390bbe0a9c34a81450369004e01e80390bbe179434a81e5042e0a9c23a80770e4e23142d68c7b0e4a2d943178269053a114441a80130f9a2c2a03bc039042e17942ef803d01ea0354037849d00ee2a3201ec2a700721a543c485df0bca1a740f282170cca11d42dc8b67091a12d403f80b505c200f40778003042a08c40378201009e053205ac5b91f3a002c2bc4039854e01fc379866508ea003405a80391f3a))) (q (q (ReplayFast.packedGroup 6 0x1d741bf8aff0a0a10e4098854c803b0c7400e401b8036045200ec2e903663baa00dc161022d003e34382dd0ede2c2c7cc89048017007406c4001801e17941c58049001e179413080850a320e2c21a80950ff614045958035173a0f9c274853301de0a9c01d848103de05c47e9814117ae04cc00082e3038e045408b8271027a00cc005857b02a6014c3d3400f8036003c1318c0309e602846108cf516ed003e00785e1093e0e2c28c8163108201b4044400f8716309400d82170716146421680470d2a003c0108023193e0a6467a81c7004e00ac00f40218716019c0678020803f019c2cc400f87161464023801b004614041f783eb010202840588045003e120400781c51006072200fc0570041006e651838b0a32006c612842c8037016423b801b005a00bc1c585010d2a109c01483eb00c618e415982d7193e007a031c695054e084a014c01b005a00a409481ee80b30e2c612842e80af03d45bb4051871613a41f7404987d60e2c28c850102d1008e3988022808b036c0868479092500f60018048806f303401b40398012010201ac0090bca10cc33182a709ca082c0258fa1071607dc31e80350129008e0ba8124803b0aec0244015800e0022008c0050012016c61e831d1a4d001600e88cf000628bc01c8057000a08e4545802314fa004435180591fa61a7c2818853002900e602b822700ae1384008401d8012000c008805900ae30b4161871e802300240018a2f14ee268401c8a7d0c96004454385c9036e095c4fb4011803a0c9c2818c01002100e6002802380b2061200eca77064e001402b8853119e06c400e8a7d007a1e7412d8a8b1282097c03f81c717c100760d880230a1a214c01c801d151500e63f483c10089007604d80568023015c11e80f5044e044c00840059502007400480050b22015c0288039044d0016467800500470c1c0114005950e0074002805910a600244d0806314fa192c2e482dd05b61c848028003145e2d0c4fb40638006015c01e89f7151628bc14182ff00c5007602b801d007a2a2c011894105020c144fb8063830600244d0401d800a29f4011885300fa2502002c591001226840f880090006140c02c805700a2089c002869f0dca19dc53b8f8d14f1001600282c30039016602c80570d2a1a746618a8b0006018c1418a2e80c701642f1800300120b0c53e864b0bca17140118a6513ee2cd4283803a80b3250402c806314fa000c12f829903ce0024161831d1cf1018e0018a2f12822a1c02c8a7d00c627dc02b8b4515021384110406380c6015c02c80030f320b0c18e80570f321a7434a8bd900061a6408581cd044e08340e38e4480c7000c14c825f00120b0c18e8ed480b3000c488869d0d2a015c5c685e10532097c02c800900062a2c2e2805710a60b0c18e8ecf188e3b4c11380631ea6289c2318a2a80c7015c11e8bee80b31a7402b8695171a2a2c001829904be0024161831d006e035425b8ed680af02bc546800902c9014e343850905b90136448824111aa152a023c38b085d00f616482ed008e00f42bf8aaa808f176c3508624807b178c2c486a10bc615bc03480470bee05242c7803d062d011e35080690c76178c2c7882b08520c5a01ec0a90c0d00de35184e1044e1d12005c40f01ba002c0f6800901ea1404037400b8016005e01b80088017004c20784c508b6193c02384d10016005c4ba803d1619011e57f803d12d9005e23a8101076a015c0f080170212011c0538536808f301440f8bf88087252c13e8283126500ae0fb87bc8047000c51740158b9e192c14182528017014c53e4009802a00240068d110015002601582a7002a0adc00480030046010c03980bd0fea07ec2f283b8808700ac00a821700121ce400980d6805700540058003002a0a9c15b802b001a10c40a2866319ee1cd40fb8577170900ae00680151a2200542ef86f300120a9c15b80030046071c106803315e210c40fb8734802b011c10b8009002a18d43328663177a035a00ac0430006002415382b70c5e319413382e101b601340068047042e319c00a82ed01162fcc53e802b01d62a3403781bd00a5005600482a7001a085c5468015042229f447487a700a61dec0484043842e002454685a505aa0024001801514fa01641328f850086046a02cc009002a29f415382b70b4a0b541128941045a079c5a4811a80a700f44a04047842e0024001829904be2a3400a8e8114fa010e0f3894080170a9c15b82170566000c00980f509da0d140e387fd05aa0472004c00b001216c2018c1e7163100ae1af8734804f0234127803d0ea5002e153880d10120026013800906b60a9c0018751001608545ae8030801700241ad8003054e1fcc013800b008600ac100800d05c2168436b40438ea20d6c00687f3054e000c021832a805702cc14d83bd1411002e004835b0fe60a9c005802b01c6341a015c047097200343c3400b8012002c3a88046801712d40048027020e00ac1ad8201054e190431d800b000601940098189009b31ac317402b86b6000c0218f6c804f00241ad8003004e15dc0ee81d7040202cc0508013052d009e015835b0fe60a9c01380470972341a023c5a701620432013c02706b6122407d4027804e0d6c1538003008e013428d8f8d01ea123c2d38c170536087a026c00317d6071c10081cf001a33da023c35b0fe6) (ReplayFast.packedGroup 6 0x88c0d283a9121e00540ec80250a66399c0ac8034804b0094116804e802b009400587bd00820054027402f803e1a6c0118ccb195a020a00cc01f075e0004008869b006200ac34c802319ea012c00c859913f5006600c819903b207a2007c02f07220e040078027008a2d62007c02f001e123c31b803c805f0e04006800b005e02042c9803f0071000e0ff8002806300c400140238046000a017c623003d002e001800b005d00d606f8aa8805f00bc01a8033004e03d401781210069016628285071551015e22a801b801e003404084f508ee123200ac1e700360052029c01b0eed002e12c800a80a3006c11d404f8036093a026c01b009d012600d8150808f006c0aa4045803605da021c01b1135010600d8752807f1b54005403d9816002a01cc01b0f7500de126800a806b19e400540338d46002a018c673001500be32d800a805b13a4005402b8d42002a014c01b0639009e00d81c6804b006c14c40238cee002a010c4e70015007e0068008803b002c00684e9001300e40014005803600240c381a9000a34d200dc2c90015000e2d2800303b62d92001c00313d62d92001c00316ca099400d400380160b1c0088003000a34c2001c2b900162f7444d800303520c2c00e8cc9003e265c0db8e49131205b43d9401f820637f200ec1d916c9000e00586a30d02002c01b800b0012000c18e823309ce015407e87710012000c0fa80051a51006e6938e8304123b3a00bc00f19922f1c247400f80161a6c33c851b043a144c0e3865f0cb6003400783ef0b52122c058811100bd005614c80431d01004e26485211cc5004610b800a801f002c33c865b00e9002e006800f001617dc00387cf018600e4159400b801e00440498025000e0054005800d05d20d140094011801e001c00a800b009a0a64174801706c1003e0058029004a00840088023001a009c03e800f0c96018c016802b0baa00d416d875b191e00ea008c0250042002c031807d001e00b401585d500220074325801f0a2206ac01a802905d61284196802f003600c403c822f05ea059a017cb25003f009400f802d80020046005800d002100963ea800d19ea00e200fc01d0042002c0318057001e192c03e803505de0f0400581ad00920cca00ec00b005d005e00580408027002c00684ed002d002e64f800b002632cc02240138006001c0058cf5006a004c034400b80060004005801f003a001c0ad807d001e192c01a806500a20b6c3ad800d004e00ec006805b08d600aa00ec0030002001c032800b001e192c6598cf5006a01f40068027005600840398023005200b42648c9680170034355800309ca144c03d806f000e003c000803300a6007403f804b055200f40128061066e04dc306803f003e003401380290546011c02c870d001607ac10281e3047e336202cc5690c961dec20f80710f09011e13b82030412090c82d8cd4807f2f94669833d1bca090c103905b1bc100f602e8021000600040158007011e006c0188254802f071c0368e468027005c007400d807e00340098003007a0c7417480051a4d00fe003803f00b200fc00983b503f100fe006803f001e136c0348f8d008e1a3400b4047801a00fc018800d09b63e3403e800f00d2159c000803f008e00ec343814680b3136c00984750231005e03e801b00ee0082006c65d09ba08740098475047a016400b84e1007e2f7c0e3800d05323254095401780b21374009865d0346094423a808506b6005c278405980b202160cd8b8680b31374009865d034609441de847501de03dc0068a9b01461d9425f8f7b0a6d005e05880c518ed004e00b8217193e003c009800913e6085c02c8013042e00c401d864b001227cc23a8013042e01f400080470d0e0b141fa80850f0e15940a340858d2e007c09f83c4805b00b42318022806300c400d4045808a035478082e30431020e11a82b680b7008c2908026800b016c002407f89ca082a02ec42b0435001e02e80068083002401e401180120104008407d80761424010407580ea0012007c00f163101ce007831e802b003c00a4011801e0042018c00f0061001e007800680df003c115406d801e0232034c00f16390196007839680c7003c11b4059801e063a02bc00f029d014e00780d280a3003c05c404d801e0dca024c00f0fb5011e0078774808b003c24e403d801e30f201ac00f175900ce0078866805f003c52b402d801e2c8a015c00f157d00a60078a24804f003c56f4023801e2c2a010c00f1209007e0078b20803b003c4eb401b92fe003e00d8cf5001d006e007800100dd003e004803c80030144000400b8cb20b2a000c001003e003c0b0801d00760e2c28c85010ebe008409a8acb01da006c33587a70eba002c2f2842d07e22dd456a400b8ebe2b2c33587a50eaa1ea43d38b17001603b4324803b0d0e330402682dd15aa2d3c0e04021871a140400f85330002003c0b0801d0a32002c00d814a801f007c00e803b00020e2c28c850111d6001c08a8b0b15be132456f80210b8a179405c800f0c962c62010cbb5021e1b2c0d78894803f007c34c85e502bd007e1c583f70c8a18f400080bf181d007600084bd152e14641c580f5092611e42378495098a0004280803b0a66006c00e815d0eae021c00f8b0b0a0a08ac56f8b231632034c4bf8a25094a192c1ab8180803f058465887a70f5e)) (q (ReplayFast.packedGroup 3 0xe01d801f005a0004014826b001a007c01680170002010c26480131c0606dc02a8050800300340008003002a2b42001c00d00062b42000c0050002000e010800b0a26000c2ac8057001a002400783ea800b0054000c01d142a1a2401d847100aa271c02482a30006003400289c7000e00dc0008bed15fe2c0c55480590e91005600185130042158a001c023003e0fb4011801500360034008802b009a1a4c001862e802b007c008803300561a6400583b3002a01ac0338099014602943d5804700a603a401287bc802b007c1d983af0016000400380110d361a4c01980310056008c0068019009600bc15486470076) (ReplayFast.packedGroup 1 0x880010a7a000c006801d0012003c1d4802680070004001800d1855000e00f802d000200a413580030002003402185210075))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30133 : (runProg 6 (evenMask 217) (s30133,get4 s30133 0) p30133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30133 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4390 u93 93) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5557 u93 93),Z969,Z969⟩,⟨Z1895,(R Z6356 u82 82),Z1895,Z1895⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z7285 u52 52) u104 104) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z271,Z4935,Z271,Z271⟩,⟨Z1197,(R (R Z5701 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u106 Z2166 106),Z6632,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R (R Z7520 u52 52) u82 82) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1509 62),(R Z5843 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2320,(R Z6789 u68 68),Z2320,Z2320⟩,⟨Z3515,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z705,(R Z5418 u93 93),Z705,Z705⟩,⟨(R u106 Z1740 106),Z6107,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2585,(R Z6948 u82 82),Z2585,Z2585⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4511 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1949,Z6424,Z1949,Z1949⟩,⟨(R Z2928 u104 104),(R Z7333 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4971 u93 93) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨Z2208,(R (R Z6704 u52 52) u116 116),Z2208,Z2208⟩,⟨(R u126 Z3301 126),Z7572,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2402,(R Z6835 u68 68),Z2402,Z2402⟩,⟨Z3615,(R (R Z7828 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5453 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z6180 u82 82),Z1779,Z1779⟩,⟨Z2655,(R Z7048 u104 104),Z2655,Z2655⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4640 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z5625 u109 109),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R (R Z6488 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4990 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5789 u109 109),Z1358,Z1358⟩,⟨Z2239,(R Z6731 u68 68),Z2239,Z2239⟩,⟨Z3337,(R (R Z7632 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z623,(R (R Z5257 u63 63) u127 127),Z623,Z623⟩,⟨Z1651,(R (R Z5976 u68 68) u82 82),Z1651,Z1651⟩,⟨Z2459,(R (R Z6864 u68 68) u104 104),Z2459,Z2459⟩,Z3670⟩,⟨⟨Z804,Z5488,Z804,Z804⟩,⟨Z1814,Z6244,Z1814,Z1814⟩,⟨Z2741,(R Z7088 u82 82),Z2741,Z2741⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5660,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2043,(R (R Z6552 u28 28) u104 104),Z2043,Z2043⟩,⟨(R u121 Z3058 121),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5023,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5817 u109 109),Z1393,Z1393⟩,⟨Z2274,(R Z6758 u68 68),Z2274,Z2274⟩,⟨Z3430,Z7727,Z3430,Z3430⟩⟩,⟨⟨Z666,(R (R (R Z5291 u63 63) u109 109) u127 127),Z666,Z666⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u104 104),Z6906,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3738⟩,⟨⟨(R u65 Z856 65),(R Z5515 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u52 52),Z6305,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2815 126),(R Z7202 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4402 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u117 117),(R Z6372 u82 82),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7293 u82 82),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4955,Z294,Z294⟩,⟨Z1210,Z5705,Z1210,Z1210⟩,⟨(R u106 Z2177 106),Z6652,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z7529 u28 28) u52 52) u82 82) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z538,Z5216,Z538,Z538⟩,⟨(R u62 Z1520 62),(R (R Z5851 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2358 62),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,(R (R Z7792 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),Z6124,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R Z6980 u52 52) u116 116),(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4532,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5589,Z1076,Z1076⟩,⟨Z1968,Z6440,Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4975 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5737 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2214,(R Z6715 u68 68),Z2214,Z2214⟩,⟨(R u126 Z3305 126),(R Z7588 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5240,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1608,Z5894,Z1608,Z1608⟩,⟨Z2414,(R (R Z6841 u28 28) u68 68),Z2414,Z2414⟩,⟨Z3632,(R (R Z7842 u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z754,(R Z5460 u117 117),Z754,Z754⟩,⟨Z1790,(R Z6196 u28 28),Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z7055,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4669 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5636,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),Z6500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4998 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2249 12),(R Z6741 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5264 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1655 u94 94),(R (R Z5992 u28 28) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2472,(R (R (R Z6872 u52 52) u68 68) u116 116),Z2472,Z2472⟩,Z3675⟩,⟨⟨(R Z809 u76 76),Z5496,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1818,(R Z6256 u28 28),Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R (R Z7156 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4922,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5676 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z6576,Z2053,Z2053⟩,⟨Z3071,(R Z7489 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z5033 u109 109),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5826 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u106 Z2282 106),(R Z6763 u68 68),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3446,(R (R Z7736 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z677,Z5295,Z677,Z677⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6919,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨(R u20 Z880 20),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6316,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2825,(R (R (R Z7213 u52 52) u82 82) u116 116),Z2825,Z2825⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5569 u93 93),Z1023,Z1023⟩,⟨Z1924,(R Z6392 u82 82),Z1924,Z1924⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7308 u82 82),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z298,Z4960,Z298,Z298⟩,⟨Z1223,Z5723,Z1223,Z1223⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6668 u52 52) u116 116),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7547 u82 82) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z5223 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1559,(R Z5858 u117 117),Z1559,Z1559⟩,⟨(R Z2370 u42 42),(R Z6806 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3589,(R (R Z7801 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z5436,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1753 106),Z6140,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2613,(R (R Z7007 u52 52) u116 116),Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4550 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1084,Z5601,Z1084,Z1084⟩,⟨(R Z1973 u104 104),(R Z6456 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2948 57),(R Z7399 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4979,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R (R Z5742 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2222,(R Z6719 u68 68),Z2222,Z2222⟩,⟨Z3318,(R (R Z7603 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z599,Z5245,Z599,Z599⟩,⟨(R (R Z1629 u28 28) u64 64),Z5918,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2434,(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),Z2434,Z2434⟩,⟨Z3647,(R (R Z7849 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z774,Z5474,Z774,Z774⟩,⟨Z1796,Z6212,Z1796,Z1796⟩,⟨(R Z2664 u116 116),(R Z7063 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6516 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R (R Z7459 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5003,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1372,(R (R Z5801 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2259,(R Z6749 u68 68),Z2259,Z2259⟩,⟨Z3384,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z5277 u109 109),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z6008 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),(R (R (R Z6881 u52 52) u68 68) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3691⟩,⟨⟨(R u1 Z819 1),(R Z5504 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1823,Z6272,Z1823,Z1823⟩,⟨(R u62 Z2786 62),(R Z7174 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4096⟩⟩,⟨⟨⟨Z262,Z4926,Z262,Z262⟩,⟨(R u71 Z1172 71),Z5687,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7503 u82 82),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z5040,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1458,(R (R Z5832 u109 109) u117 117),Z1458,Z1458⟩,⟨Z2299,(R (R Z6769 u28 28) u68 68),Z2299,Z2299⟩,⟨Z3456,(R Z7744 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨Z1713,Z6072,Z1713,Z1713⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u20 Z926 20),(R Z5525 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z6329 u104 104),Z1871,Z1871⟩,⟨Z2837,Z7235,Z2837,Z2837⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1044,Z1044⟩,⟨Z1935,Z6408,Z1935,Z1935⟩,⟨Z2913,(R Z7322 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R Z5727 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2200,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2200,Z2200⟩,⟨(R u126 Z3201 126),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5229 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1578 u63 63),(R (R Z5862 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6820 u68 68),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3596,(R (R Z7813 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),Z5445,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1758 106),Z6160,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2634 u52 52),Z7037,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4620 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,Z5618,Z1101,Z1101⟩,⟨Z1977,Z6472,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2230,(R (R Z6726 u68 68) u104 104),Z2230,Z2230⟩,⟨Z3324,(R (R Z7616 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z609,Z5252,Z609,Z609⟩,⟨Z1639,(R Z5960 u68 68),Z1639,Z1639⟩,⟨(R Z2452 u127 127),(R Z6857 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3658⟩,⟨⟨Z782,(R (R Z5480 u63 63) u127 127),Z782,Z782⟩,⟨Z1803,(R (R Z6228 u52 52) u116 116),Z1803,Z1803⟩,⟨Z2731,Z7073,Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4700,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1143 7),Z5654,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6532,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z7469 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5812 u117 117),Z1384,Z1384⟩,⟨(R u106 Z2269 106),(R Z6753 u68 68),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3390,(R (R Z7710 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z660,Z5283,Z660,Z660⟩,⟨(R u1 Z1675 1),(R (R (R Z6024 u52 52) u68 68) u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u104 104),Z6892,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3722⟩,⟨⟨(R u65 Z849 65),(R Z5509 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6292,Z1831,Z1831⟩,⟨(R u62 Z2792 62),(R Z7188 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4116⟩⟩,⟨⟨⟨Z267,Z4931,Z267,Z267⟩,⟨(R u20 Z1189 20),(R Z5694 u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6612 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7513 u82 82),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z493,(R Z5047 u117 117),Z493,Z493⟩,⟨Z1469,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1469,Z1469⟩,⟨Z2313,(R (R (R Z6777 u52 52) u68 68) u116 116),Z2313,Z2313⟩,⟨Z3471,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1725,Z6092,Z1725,Z1725⟩,⟨(R Z2556 u117 117),Z6940,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z6340,Z1879,Z1879⟩,⟨(R Z2851 u63 63),(R (R Z7252 u28 28) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4392 u93 93) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1897,(R Z6360 u82 82),Z1897,Z1897⟩,⟨(R Z2874 u117 117),Z7287,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z290,(R (R Z4936 u63 63) u127 127),Z290,Z290⟩,⟨(R u20 Z1200 20),(R Z5702 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u106 Z2171 106),(R Z6636 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,(R (R Z7522 u28 28) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5055 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1510 62),(R (R Z5846 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,(R (R (R Z6791 u52 52) u68 68) u116 116),Z2348,Z2348⟩,⟨Z3519,(R Z7787 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5423 u93 93) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z6108,Z1741,Z1741⟩,⟨(R Z2586 u52 52),(R Z6950 u82 82),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4512 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R (R Z2929 u104 104) u116 116),Z7334,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4972 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z5733,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6708,Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R (R Z7576 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z559 12),Z5235,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1604 u127 127),(R (R Z5872 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2403,(R (R (R Z6837 u52 52) u68 68) u116 116),Z2403,Z2403⟩,⟨Z3616,(R (R Z7830 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),(R Z5456 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,Z6184,Z1782,Z1782⟩,⟨Z2656,Z7049,Z2656,Z2656⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4644 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1990 7),Z6492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z7442 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4991,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,(R (R Z5792 u109 109) u117 117),Z1359,Z1359⟩,⟨Z2241,(R Z6732 u68 68),Z2241,Z2241⟩,⟨Z3339,(R (R Z7641 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z5260 u109 109),Z625,Z625⟩,⟨Z1652,(R Z5980 u68 68),Z1652,Z1652⟩,⟨Z2461,(R Z6865 u68 68),Z2461,Z2461⟩,Z3671⟩,⟨⟨(R Z805 u76 76),Z5489,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1815,Z6245,Z1815,Z1815⟩,⟨Z2744,Z7100,Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5661,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z6560 u28 28),Z2044,Z2044⟩,⟨(R u121 Z3059 121),Z7483,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5028 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R Z5818 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2276,(R (R Z6759 u68 68) u104 104),Z2276,Z2276⟩,⟨Z3437,(R (R Z7728 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z667,Z5292,Z667,Z667⟩,⟨(R u65 Z1698 65),Z6044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u104 104),Z6913,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3739⟩,⟨⟨(R Z859 u82 82),(R (R Z5517 u93 93) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1844 u52 52),Z6307,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2816 126),(R Z7203 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4408 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5563 u93 93) u109 109),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6376 u82 82),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2878,Z7294,Z2878,Z2878⟩⟩,⟨⟨Z295,Z4957,Z295,Z295⟩,⟨Z1212,(R (R Z5706 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u106 Z2180 106),(R Z6656 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u62 Z3181 62),(R (R (R Z7537 u52 52) u82 82) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z540 u76 76),Z5220,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R (R Z5852 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R (R Z6802 u68 68) u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3572,(R (R Z7794 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z5431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1749 106),Z6128,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6983,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4540 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5591,Z1077,Z1077⟩,⟨Z1969,(R (R Z6444 u52 52) u116 116),Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4976 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5739 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2217,(R Z6716 u68 68),Z2217,Z2217⟩,⟨(R u126 Z3306 126),(R Z7590 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5241,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1609,Z5902,Z1609,Z1609⟩,⟨(R Z2425 u63 63),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z758,Z5462,Z758,Z758⟩,⟨Z1791,Z6200,Z1791,Z1791⟩,⟨(R Z2661 u116 116),(R Z7058 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5637 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),Z6504,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7456 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4999,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z5796,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R Z6744 u68 68),Z2250,Z2250⟩,⟨Z3376,(R (R Z7683 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5265,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1656 u94 94),(R Z5996 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2475 u64 64),(R (R Z6874 u68 68) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3677⟩,⟨⟨(R Z810 u76 76),Z5497,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1819,Z6260,Z1819,Z1819⟩,⟨(R u62 Z2780 62),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5678,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z6580,Z2054,Z2054⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7491 u28 28) u82 82),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R Z5034 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1449,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1449,Z1449⟩,⟨Z2285,(R Z6764 u68 68),Z2285,Z2285⟩,⟨Z3449,(R Z7738 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z678,Z5296,Z678,Z678⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6920,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3756⟩,⟨⟨Z917,(R Z5521 u93 93),Z917,Z917⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6320,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2826,(R (R Z7225 u52 52) u116 116),Z2826,Z2826⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5570 u93 93),Z1032,Z1032⟩,⟨Z1925,(R (R (R Z6396 u52 52) u82 82) u116 116),Z1925,Z1925⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7309 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4963,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R (R Z5724 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R u106 Z2187 106) u122 122),Z6672,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u126 Z3195 126),(R (R (R Z7550 u52 52) u82 82) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z545,(R Z5224 u93 93),Z545,Z545⟩,⟨Z1564,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1564,Z1564⟩,⟨(R u126 (R u106 Z2386 106) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3591,(R Z7803 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z5437,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z6144,Z1754,Z1754⟩,⟨Z2625,(R Z7022 u104 104),Z2625,Z2625⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4552 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,Z5602,Z1086,Z1086⟩,⟨(R Z1974 u104 104),Z6460,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2954 121),(R (R Z7401 u28 28) u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4980,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5746 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2223,(R Z6720 u68 68),Z2223,Z2223⟩,⟨Z3319,(R Z7607 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z5246 u63 63) u127 127),Z602,Z602⟩,⟨(R (R Z1632 u28 28) u64 64),Z5930,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6853 u68 68),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3651⟩,⟨⟨(R u12 Z775 12),Z5475,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1797,(R Z6216 u104 104),Z1797,Z1797⟩,⟨Z2665,(R Z7068 u82 82),Z2665,Z2665⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4684,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5650,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6520,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z7462,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z5006,Z387,Z387⟩,⟨Z1373,Z5805,Z1373,Z1373⟩,⟨(R u12 Z2260 12),(R (R Z6750 u68 68) u82 82),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3385,(R Z7700 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z655,Z5278,Z655,Z655⟩,⟨(R u1 Z1668 1),(R (R Z6012 u68 68) u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,(R (R (R Z6883 u52 52) u68 68) u116 116),Z2487,Z2487⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6276 u104 104),Z1825,Z1825⟩,⟨(R u62 Z2787 62),Z7176,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4100⟩⟩,⟨⟨⟨Z263,Z4928,Z263,Z263⟩,⟨(R u71 Z1174 71),Z5688,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z6596 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3104,(R Z7506 u82 82),Z3104,Z3104⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5041 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1459,(R (R Z5833 u109 109) u117 117),Z1459,Z1459⟩,⟨Z2304,(R Z6770 u68 68),Z2304,Z2304⟩,⟨Z3458,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R Z5302 u63 63) u127 127),Z689,Z689⟩,⟨Z1715,Z6076,Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z6932 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3761⟩,⟨⟨Z943,(R Z5527 u93 93),Z943,Z943⟩,⟨Z1874,(R Z6332 u104 104),Z1874,Z1874⟩,⟨Z2838,Z7244,Z2838,Z2838⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4466 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5577 u93 93) u117 117),Z1046,Z1046⟩,⟨Z1937,(R Z6412 u28 28),Z1937,Z1937⟩,⟨(R (R Z2925 u104 104) u116 116),Z7324,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4967 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),(R (R Z5728 u109 109) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2202,(R Z6688 u104 104),Z2202,Z2202⟩,⟨(R u126 Z3202 126),(R (R (R Z7564 u52 52) u82 82) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5231 u93 93) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1579 u63 63),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R (R (R Z6827 u52 52) u68 68) u116 116),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3610,(R (R Z7815 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),Z5447,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z6168,Z1761,Z1761⟩,⟨(R Z2635 u52 52),Z7038,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4624 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z5619,Z1102,Z1102⟩,⟨(R u7 Z1981 7),(R Z6476 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R (R Z7421 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4985,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨Z2233,(R Z6727 u68 68),Z2233,Z2233⟩,⟨Z3326,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z5254 u117 117),Z615,Z615⟩,⟨Z1640,(R Z5964 u68 68),Z1640,Z1640⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6858 u68 68) u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3663⟩,⟨⟨Z794,(R Z5482 u109 109),Z794,Z794⟩,⟨Z1805,Z6232,Z1805,Z1805⟩,⟨Z2732,(R Z7077 u104 104),Z2732,Z2732⟩,Z3875⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4707 u63 63) u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1145 7),(R Z5655 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),(R Z6536 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3046 121),(R (R Z7472 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5011 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1389,Z1389⟩,⟨(R u106 Z2270 106),(R (R Z6754 u28 28) u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3415,(R (R Z7716 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z663,(R (R Z5284 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z6028 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u104 104),Z6901,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3733⟩,⟨⟨(R u65 Z851 65),(R Z5510 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z6296 u82 82),Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z7192 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z4932,Z268,Z268⟩,⟨(R u20 Z1193 20),Z5696,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2123 121),Z6616,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7515 u82 82),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5050 u63 63) u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1470,Z5840,Z1470,Z1470⟩,⟨Z2316,(R (R Z6779 u68 68) u82 82),Z2316,Z2316⟩,⟨Z3501,(R (R Z7759 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z702 u94 94),Z5310,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1731,Z6100,Z1731,Z1731⟩,⟨Z2579,Z6942,Z2579,Z2579⟩,Z3776⟩,⟨⟨(R Z966 u84 84),(R (R Z5551 u93 93) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R (R Z6344 u52 52) u116 116),Z1888,Z1888⟩,⟨Z2857,(R Z7253 u28 28),Z2857,Z2857⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4396 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z973 20),(R (R Z5559 u93 93) u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z6364 u28 28) u82 82),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7288 u52 52) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z292,(R Z4952 u93 93),Z292,Z292⟩,⟨(R u20 Z1201 20),(R Z5703 u117 117),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u106 Z2173 106),Z6644,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7524 u28 28) u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z519,(R (R Z5056 u63 63) u127 127),Z519,Z519⟩,⟨(R u62 Z1515 62),(R Z5848 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),(R (R Z6794 u68 68) u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3531,(R Z7788 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5427 u93 93) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1743 106),Z6112,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2592,(R (R (R Z6957 u52 52) u82 82) u116 116),Z2592,Z2592⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z6432 u104 104),Z1957,Z1957⟩,⟨(R (R Z2930 u104 104) u116 116),Z7337,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4973 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R Z5734 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,(R (R Z6712 u52 52) u116 116),Z2212,Z2212⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z561 12),Z5238,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5874 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2405,(R Z6838 u68 68),Z2405,Z2405⟩,⟨Z3619,(R (R Z7832 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),Z5457,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z6188,Z1787,Z1787⟩,⟨Z2658,(R (R Z7051 u52 52) u116 116),Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5632,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),(R Z6496 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7444 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4994 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1360,(R Z5793 u109 109),Z1360,Z1360⟩,⟨Z2242,(R Z6733 u68 68),Z2242,Z2242⟩,⟨Z3372,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),Z5261,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1653 u94 94),(R Z5984 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,(R (R (R Z6867 u52 52) u68 68) u116 116),Z2463,Z2463⟩,Z3672⟩,⟨⟨(R Z806 u76 76),Z5491,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1816,Z6248,Z1816,Z1816⟩,⟨Z2772,(R Z7128 u28 28),Z2772,Z2772⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z6568 u28 28),Z2047,Z2047⟩,⟨(R u121 Z3060 121),(R (R Z7484 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5030 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R Z5821 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u106 Z2279 106),(R Z6760 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3441,(R (R Z7732 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z675,Z5293,Z675,Z675⟩,⟨(R u65 Z1700 65),(R Z6048 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R (R Z6915 u52 52) u116 116),Z2507,Z2507⟩,Z3742⟩,⟨⟨(R u20 Z868 20),(R Z5518 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1846,Z6308,Z1846,Z1846⟩,⟨(R u126 Z2818 126),(R Z7204 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4412 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5564 u93 93) u109 109),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6380 u82 82),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2881,(R Z7297 u28 28),Z2881,Z2881⟩⟩,⟨⟨Z296,(R Z4958 u109 109),Z296,Z296⟩,⟨Z1217,(R (R Z5707 u63 63) u127 127),Z1217,Z1217⟩,⟨(R (R u106 Z2183 106) u122 122),Z6660,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u62 Z3183 62),(R (R Z7541 u82 82) u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5221 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1554,(R (R Z5856 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u62 Z2364 62),(R (R (R (R Z6804 u52 52) u68 68) u82 82) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3574,(R Z7798 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),Z5434,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z6132 u28 28),Z1750,Z1750⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z6990 u52 52) u116 116),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5595,Z1079,Z1079⟩,⟨(R Z1971 u104 104),Z6448,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2942 57),(R Z7383 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4977 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5740,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R (R Z6717 u68 68) u82 82),Z2219,Z2219⟩,⟨(R Z3315 u127 127),(R (R Z7592 u28 28) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5242,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1614,Z5906,Z1614,Z1614⟩,⟨(R Z2427 u63 63),(R (R Z6844 u28 28) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3644,(R (R (R Z7846 u52 52) u104 104) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5463 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1793,Z6204,Z1793,Z1793⟩,⟨(R Z2662 u116 116),Z7059,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5642 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7457,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z5000,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5798 u117 117),Z1369,Z1369⟩,⟨(R u12 Z2251 12),(R (R (R Z6746 u52 52) u68 68) u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3380,(R (R Z7687 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R Z1658 u94 94),(R Z6000 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2477 u64 64),(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3689⟩,⟨⟨Z811,(R (R Z5498 u63 63) u127 127),Z811,Z811⟩,⟨Z1820,Z6264,Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R (R Z7168 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4924,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5679 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z6584 u104 104),Z2055,Z2055⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7499 u52 52) u82 82) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1450,(R Z5830 u109 109),Z1450,Z1450⟩,⟨(R Z2293 u76 76),(R Z6766 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3451,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z679,(R (R Z5297 u63 63) u127 127),Z679,Z679⟩,⟨Z1706,(R Z6064 u28 28),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6921,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨(R u20 Z919 20),(R Z5523 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6324,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2828,Z7227,Z2828,Z2828⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1038,Z1038⟩,⟨Z1928,(R Z6400 u82 82),Z1928,Z1928⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7310 u28 28) u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4964,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1228,(R Z5725 u109 109),Z1228,Z1228⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6676 u104 104),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u126 Z3197 126),(R (R (R (R Z7559 u52 52) u82 82) u104 104) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5227 u93 93) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1574,Z5860,Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R (R (R Z6816 u52 52) u68 68) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3593,(R Z7808 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z5440,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1755 106),Z6148,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2630,Z7023,Z2630,Z2630⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R (R Z5607 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1975,Z6464,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7407 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4982,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5747 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2224,(R Z6723 u68 68),Z2224,Z2224⟩,⟨Z3320,(R (R Z7610 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z605,Z5247,Z605,Z605⟩,⟨Z1637,(R Z5956 u68 68),Z1637,Z1637⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z6854 u52 52) u68 68) u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3654⟩,⟨⟨(R u12 Z776 12),Z5476,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1799,Z6220,Z1799,Z1799⟩,⟨Z2722,Z7069,Z2722,Z2722⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4692 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6524,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z7463 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5008 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5806 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u12 Z2261 12),(R Z6751 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3386,(R (R Z7703 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z656,Z5279,Z656,Z656⟩,⟨(R u1 Z1672 1),(R Z6016 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,(R Z6887 u82 82),Z2493,Z2493⟩,Z3716⟩,⟨⟨(R u1 Z828 1),(R (R Z5507 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,Z6284,Z1827,Z1827⟩,⟨(R u62 Z2789 62),(R Z7178 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z265,(R Z4929 u109 109),Z265,Z265⟩,⟨(R u71 Z1175 71),Z5691,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6600,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3107,(R (R (R Z7510 u52 52) u82 82) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z5045,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1461,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2308,(R Z6772 u68 68),Z2308,Z2308⟩,⟨Z3469,(R (R Z7749 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z696,(R (R Z5306 u63 63) u127 127),Z696,Z696⟩,⟨Z1718,Z6080,Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z6933,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨Z954,(R (R Z5528 u93 93) u117 117),Z954,Z954⟩,⟨Z1876,Z6335,Z1876,Z1876⟩,⟨(R Z2849 u63 63),(R (R Z7246 u52 52) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4509 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1047,Z1047⟩,⟨Z1945,Z6416,Z1945,Z1945⟩,⟨(R Z2926 u116 116),Z7326,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4968 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1233 u84 84),(R Z5729 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2206,Z6692,Z2206,Z2206⟩,⟨(R u126 Z3207 126),(R (R (R Z7566 u52 52) u82 82) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5232 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R Z7823 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5450 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z7043 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4628 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5622,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6480,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z7423,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4988,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R (R Z5751 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2236,(R (R (R Z6729 u52 52) u68 68) u116 116),Z2236,Z2236⟩,⟨Z3328,(R (R Z7628 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z620,Z5255,Z620,Z620⟩,⟨Z1649,(R Z5968 u68 68),Z1649,Z1649⟩,⟨Z2454,(R Z6859 u68 68),Z2454,Z2454⟩,Z3665⟩,⟨⟨Z798,(R Z5486 u109 109),Z798,Z798⟩,⟨Z1808,Z6236,Z1808,Z1808⟩,⟨Z2735,Z7078,Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨Z194,(R Z4712 u117 117),Z194,Z194⟩,⟨(R u7 Z1146 7),Z5656,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z6544 u28 28),Z2041,Z2041⟩,⟨(R u121 Z3047 121),(R Z7474 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5021 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5815 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u106 Z2271 106),(R Z6755 u68 68),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3425,(R (R Z7721 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z664,(R (R Z5288 u109 109) u117 117),Z664,Z664⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2503,(R Z6903 u82 82),Z2503,Z2503⟩,Z3735⟩,⟨⟨(R u65 Z853 65),(R Z5512 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6300,Z1836,Z1836⟩,⟨(R u126 Z2812 126),Z7198,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4933 u117 117),Z269,Z269⟩,⟨(R u20 Z1195 20),(R (R Z5697 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2125 121),Z6620,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3120 u122 122),(R Z7516 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5051 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1472,Z5841,Z1472,Z1472⟩,⟨Z2318,(R Z6781 u68 68),Z2318,Z2318⟩,⟨Z3503,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5311 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u42 42),Z6103,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2581 u52 52),(R (R Z6944 u52 52) u116 116),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778⟩,⟨⟨(R Z967 u84 84),(R Z5552 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z6348,Z1893,Z1893⟩,⟨Z2858,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2858,Z2858⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z976 20),(R (R Z5561 u93 93) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1919 u109 109),(R Z6368 u82 82),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2876 u127 127),Z7291,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z293,Z4953,Z293,Z293⟩,⟨Z1206,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1206,Z1206⟩,⟨(R u106 Z2175 106),(R (R Z6648 u52 52) u116 116),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z535,(R Z5208 u93 93),Z535,Z535⟩,⟨(R u62 Z1516 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2356 62),(R (R Z6795 u68 68) u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,Z7791,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R Z5429 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z6116 u82 82),Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u122 122),Z6976,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4524 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5587,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1960,Z6436,Z1960,Z1960⟩,⟨(R u57 Z2938 57),(R Z7338 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4974 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5736,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2213,(R Z6713 u68 68),Z2213,Z2213⟩,⟨(R u126 Z3304 126),(R (R Z7586 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5239 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1606,Z5890,Z1606,Z1606⟩,⟨Z2412,(R (R Z6839 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3620,(R Z7834 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),Z5458,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z6192,Z1788,Z1788⟩,⟨Z2659,(R Z7054 u82 82),Z2659,Z2659⟩,Z3859⟩⟩,⟨⟨⟨Z88,(R (R (R Z4648 u63 63) u109 109) u127 127),Z88,Z88⟩,⟨(R Z1126 u94 94),Z5635,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7449 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4995,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z5794 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R (R Z6738 u28 28) u68 68),Z2248,Z2248⟩,⟨Z3373,Z7654,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5262,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1654 u94 94),(R Z5988 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2469,(R (R Z6869 u68 68) u104 104),Z2469,Z2469⟩,Z3674⟩,⟨⟨(R Z807 u76 76),(R (R Z5493 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1817,Z6252,Z1817,Z1817⟩,⟨(R u62 Z2774 62),Z7142,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5673,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6572,Z2052,Z2052⟩,⟨(R Z3069 u127 127),(R (R Z7486 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,(R (R Z5032 u109 109) u117 117),Z440,Z440⟩,⟨(R u90 Z1433 90),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u106 Z2280 106),(R (R (R Z6762 u52 52) u68 68) u116 116),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z676,(R Z5294 u117 117),Z676,Z676⟩,⟨(R u65 Z1701 65),Z6052,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z6918 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨(R u20 Z877 20),(R Z5519 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6312 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2821 u117 117),(R Z7211 u82 82),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z6384 u82 82) u104 104),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2888,Z7298,Z2888,Z2888⟩⟩,⟨⟨Z297,Z4959,Z297,Z297⟩,⟨Z1222,Z5718,Z1222,Z1222⟩,⟨(R (R u106 Z2185 106) u122 122),Z6664,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u62 Z3193 62),(R (R (R Z7544 u52 52) u82 82) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z5222 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1558,(R Z5857 u117 117),Z1558,Z1558⟩,⟨(R u62 Z2368 62),(R (R Z6805 u68 68) u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,Z7799,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R Z5435 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1752 106),Z6136,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z7003,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5597 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1972 u104 104),Z6452,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),(R (R Z7393 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,(R Z6718 u68 68),Z2220,Z2220⟩,⟨Z3317,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5244,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5910,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2432,(R (R Z6845 u28 28) u68 68),Z2432,Z2432⟩,⟨Z3645,(R (R (R Z7848 u52 52) u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z771 12),(R Z5473 u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1794,Z6208,Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z7061,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6512,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7458,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5001 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨(R u12 Z2252 12),(R Z6748 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z5267 u63 63) u127 127),Z653,Z653⟩,⟨Z1659,(R Z6004 u68 68),Z1659,Z1659⟩,⟨(R Z2479 u64 64),(R (R (R Z6879 u52 52) u68 68) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩,⟨⟨(R u1 Z817 1),(R (R Z5502 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,⟨(R u62 Z2783 62),Z7173,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨Z247,Z4925,Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7501 u82 82),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z5036,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1455,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1455,Z1455⟩,⟨Z2296,(R Z6767 u68 68),Z2296,Z2296⟩,⟨Z3454,(R Z7741 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z5299 u117 117),Z680,Z680⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨(R u20 Z922 20),(R (R Z5524 u93 93) u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6328,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2829,Z7232,Z2829,Z2829⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R Z5575 u93 93),Z1041,Z1041⟩,⟨Z1931,Z6404,Z1931,Z1931⟩,⟨Z2908,Z7320,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5726 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2189,(R Z6680 u104 104),Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z7561 u82 82),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5228 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1577 u63 63),(R (R Z5861 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2390 126),(R Z6818 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3595,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5442 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1756 106),(R Z6152 u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4619 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R Z5617 u109 109),Z1098,Z1098⟩,⟨(R Z1976 u104 104),Z6468,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),(R (R (R Z7409 u52 52) u82 82) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4983 u109 109),Z334,Z334⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5748 u117 117),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2226,(R Z6725 u68 68),Z2226,Z2226⟩,⟨Z3322,(R Z7613 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z606,Z5249,Z606,Z606⟩,⟨Z1638,(R Z5959 u68 68),Z1638,Z1638⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6856 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3656⟩,⟨⟨(R u12 Z777 12),Z5478,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1802,Z6224,Z1802,Z1802⟩,⟨Z2723,(R Z7072 u28 28),Z2723,Z2723⟩,Z3873⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4696 u117 117),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1141 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z6528 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R (R Z7466 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5009,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5810 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u12 Z2262 12),(R Z6752 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3388,Z7704,Z3388,Z3388⟩⟩,⟨⟨Z657,Z5282,Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z6020 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2499,Z6888,Z2499,Z2499⟩,Z3719⟩,⟨⟨(R u1 Z830 1),(R (R Z5508 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,(R (R Z6288 u52 52) u116 116),Z1829,Z1829⟩,⟨(R u62 Z2790 62),Z7179,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4112⟩⟩,⟨⟨⟨Z266,Z4930,Z266,Z266⟩,⟨Z1182,(R (R Z5692 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6604,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3116,(R (R Z7512 u28 28) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R (R Z5046 u63 63) u127 127),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1464,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1464,Z1464⟩,⟨Z2310,(R (R Z6774 u68 68) u104 104),Z2310,Z2310⟩,⟨Z3470,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z699 u94 94),(R Z5307 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,(R Z6084 u104 104),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6937,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨Z958,(R (R (R Z5531 u63 63) u93 93) u127 127),Z958,Z958⟩,⟨Z1877,Z6336,Z1877,Z1877⟩,⟨(R Z2850 u63 63),(R Z7248 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4510 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R Z5582 u93 93) u117 117),Z1049,Z1049⟩,⟨Z1948,Z6420,Z1948,Z1948⟩,⟨(R (R Z2927 u104 104) u116 116),Z7332,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4970 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1234 u84 84),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2207,Z6700,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7567,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5233 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2401,(R (R Z6834 u68 68) u104 104),Z2401,Z2401⟩,⟨Z3614,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),Z5452,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z6176,Z1773,Z1773⟩,⟨Z2651,Z7046,Z2651,Z2651⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4636 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R (R Z5624 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z6484,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R Z7434 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4989,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1353,(R (R Z5752 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2238,(R Z6730 u68 68),Z2238,Z2238⟩,⟨Z3335,(R (R Z7630 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z621,Z5256,Z621,Z621⟩,⟨Z1650,(R Z5972 u68 68),Z1650,Z1650⟩,⟨Z2456,(R (R (R Z6861 u52 52) u68 68) u116 116),Z2456,Z2456⟩,Z3666⟩,⟨⟨Z800,(R (R (R Z5487 u63 63) u109 109) u127 127),Z800,Z800⟩,⟨Z1813,(R Z6240 u82 82),Z1813,Z1813⟩,⟨Z2740,(R (R Z7080 u52 52) u116 116),Z2740,Z2740⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5659 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z6548 u28 28),Z2042,Z2042⟩,⟨(R u121 Z3048 121),(R (R Z7477 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5816 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2273,(R Z6757 u68 68),Z2273,Z2273⟩,⟨Z3427,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z665,(R Z5290 u109 109),Z665,Z665⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u104 104),Z6905,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3737⟩,⟨⟨(R u65 Z854 65),(R Z5514 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),Z6304,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2813 126),(R (R Z7200 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z4934,Z270,Z270⟩,⟨Z1196,Z5700,Z1196,Z1196⟩,⟨(R u106 Z2164 106),Z6628,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7519 u82 82),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5052 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 Z1504 62),(R (R Z5842 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2319,(R (R Z6783 u28 28) u68 68),Z2319,Z2319⟩,⟨Z3512,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5312 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1739,Z6104,Z1739,Z1739⟩,⟨(R Z2582 u52 52),(R Z6947 u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780⟩,⟨⟨(R Z968 u84 84),(R Z5553 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z6352 u82 82),Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7270 u52 52) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4380 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30133 ok30133)
