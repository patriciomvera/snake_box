import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 8781587017975575740452) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 8043681241621995257920) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 1130500274902138922) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 900825483422728203) (lf 122059347443786) (lf 1269899)) (node (lf 62126769446929) (lf 1035945568885194792) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820701) (lf 9150566955237920948296) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 6125012661583527231496) (lf 3547567) (lf 3547567))) (node (node (lf 46731190509587) (lf 1026938371845161046) (lf 46731190509587) (lf 46731190509587)) (node (lf 175926223011888) (lf 8855392013067104190508) (lf 175926223011888) (lf 175926223011888)) (node (lf 130307766132901) (lf 9150666041026793046100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 12751831052) (lf 3424567) (lf 3424567))) (node (node (lf 120956816408716) (lf 819740897981153308) (lf 120956816408716) (lf 120956816408716)) (node (lf 12175256455500754599946) (lf 1008906379203444790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 138001461116940) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 8191120065332397817882) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597575) (lf 136347495235595) (lf 7674728331454972461094) (lf 1597575)) (node (lf 58827831894059) (lf 11543085096) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232641372183) (lf 8265096213702441074752) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 1130517867491098672) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 13422362635) (lf 130857454518382) (lf 385041)) (node (lf 3691405347) (lf 1117024657037197352) (lf 3691405347) (lf 3691405347)) (node (lf 6376087583) (lf 119860995244116) (lf 6376087583) (lf 6376087583)) (node (lf 3260687) (lf 7674593206973476683784) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 1080983764853276683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 9150666019036560490540) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1008926170412744794) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 104463537012756) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 1026906483658801180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302214727) (lf 13422362682) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1130511268676403222) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 792723697592205344) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 12752126000) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 123151745237032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711950549) (lf 9150566950839874437184) (lf 16711950549) (lf 16711950549)) (node (lf 761917) (lf 122058542325854) (lf 761917) (lf 761917))) (node (node (lf 3288473613) (lf 14362402902) (lf 1044957172897398858) (lf 3288473613)) (node (lf 1396180759362289686) (lf 1026915279751823404) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1585320401457348640) (lf 14630600794) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277083) (lf 130851011411976) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 1117018059967332363) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026937276696404162) (lf 864791191127326774) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899593) (lf 9150666047623862812768) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260753) (lf 936830091722801172) (lf 3260753) (lf 3260753))) (node (node (lf 6644097059) (lf 109961632350236) (lf 6644097059) (lf 6644097059)) (node (lf 53331750363153) (lf 16107044922) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057660081) (lf 1130534358689366042) (lf 132507057660081) (lf 132507057660081)) (node (lf 3506557) (lf 13153894432) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 1080963973643681803) (lf 13557547082) (lf 581639)) (node (lf 1062946280693858444) (lf 1117002666804314152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287405265141786) (lf 136352864600136) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952513) (lf 5534653800828964536328) (lf 17248952513) (lf 17248952513))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 7822320301741961707564) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6913024035) (lf 8412679184486756958292) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 6272586616372495335436) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 1026906483658653724) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 131953610063926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 137997836664840) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 96767089967126) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 131951865233436) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 1117012562409111610) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 16845668388) (lf 974899) (lf 974899)) (node (lf 864776894657298443) (lf 747687702794911780) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 155659) (lf 1105960) (lf 855780697364103206) (lf 155659)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308434414017740820) (lf 9150485886046581620800) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 138000118366250) (lf 991351) (lf 991351))) (node (node (lf 80999653353768227677749252) (lf 954868679756480523) (lf 130855843250256) (lf 80999653353768227677749252)) (node (lf 91882494649641645491159056) (lf 1008926169741606952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101305045) (lf 9150593976835685220424) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 792708304429383688) (lf 3227913) (lf 3227913))) (node (node (lf 1220755) (lf 117654858416139) (lf 1220755) (lf 1220755)) (node (lf 12953567408) (lf 981879283881033772) (lf 12953567408) (lf 12953567408)) (node (lf 1062977070778040484) (lf 9150566962934502342742) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440955) (lf 114358605185036) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 7822239228152575868956) (lf 2214846491) (lf 2214846491)) (node (lf 120410416439491) (lf 1080963973644107830) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 1130488178797658132) (lf 7449960527) (lf 7449960527)) (node (lf 3539307) (lf 10335338522) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1071947978161831974) (lf 1335443)) (node (lf 94569476931722) (lf 94565113888808) (lf 94569476931722) (lf 94569476931722)) (node (lf 12618104419007622332438) (lf 8855392024062220468288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1117028512710705334) (lf 2056382) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187975) (lf 963880280480464968) (lf 1071964470836248644) (lf 1187975)) (node (lf 1466515) (lf 100067101294636) (lf 1466515) (lf 1466515)) (node (lf 123710025162911) (lf 14227947604) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 93467615510536) (lf 3195157) (lf 3195157))) (node (node (lf 12282224791) (lf 1026943867054456843) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 954863182198292534) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 1035947768177016922) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3227975) (lf 91269397528596) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777233) (lf 1116978477548388380) (lf 53328528777233) (lf 53328528777233)) (node (lf 7449731143) (lf 1008916274136809530) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171696) (lf 1130525562327777302) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3424633) (lf 11140382752) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 122057602613296) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 136347495383080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1843401) (lf 9150593972437638709312) (lf 1843401) (lf 1843401)) (node (lf 2056413) (lf 1130517868833275972) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 1116987273641410604) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025212113) (lf 126458870415456) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 8191237149027105013768) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 131948912394251) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276495052932) (lf 8043681236124437119030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461640) (lf 1117019159479009382) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391829) (lf 1044949472692011028) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298454544) (lf 1080980466318344250) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419117745) (lf 138000520839200) (lf 141303419117745) (lf 141303419117745)) (node (lf 3408255) (lf 1900576) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 475147) (lf 15973466222) (lf 1122313)) (node (lf 3154468903) (lf 15301640232) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 954873079279550536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 76974940848136) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 900814490588217388) (lf 4094124061) (lf 4094124061)) (node (lf 15504007363) (lf 8486484175180238897236) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 747674506507845644) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025429) (lf 6715389547731715719196) (lf 33537051025429) (lf 33537051025429)) (node (lf 1477220814650114056) (lf 8265096208204882935862) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584194661) (lf 138004279656456) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 114359276273686) (lf 3490145) (lf 3490145))) (node (node (lf 125905692565637) (lf 8265096193911231774748) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839151123) (lf 1035953265466703930) (lf 5839151123) (lf 5839151123)) (node (lf 13651122103079349665842) (lf 138004279885860) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 954848891969896476) (lf 12752027684) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573224) (lf 11140644902) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1035913683316555804) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832804037) (lf 123158187999296) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 138004279935018) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 1008911878707740736) (lf 936856487383924804) (lf 95118293049477)) (node (lf 132503030833297) (lf 1035951066443415592) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 9150611991234194735176) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 90169080578056) (lf 3178765) (lf 3178765))) (node (node (lf 14295474325) (lf 1117010364661170262) (lf 14295474325) (lf 14295474325)) (node (lf 17181450416) (lf 1008900881645305900) (lf 17181450416) (lf 17181450416)) (node (lf 1892455) (lf 8855464093750886432854) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 882782497476739084) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8855256896282189807644) (lf 6375596059) (lf 6375596059)) (node (lf 119860593516682) (lf 12885426234) (lf 119860593516682) (lf 119860593516682)) (node (lf 110620845065368920025317422) (lf 1130488178931875862) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408241) (lf 15570518042) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 11409080362) (lf 1089541)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 16711868629) (lf 8412679173491640680512) (lf 16711868629) (lf 16711868629)) (node (lf 206716307161204) (lf 16846143582) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 1008916277022687304) (lf 936859778536783942) (lf 1695883)) (node (lf 1458340) (lf 9150404810258172526636) (lf 1458340) (lf 1458340)) (node (lf 1008928926708908190) (lf 123159664394326) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 792708305905909768) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 1080987064931844192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953868501719538221060) (lf 1080963973643714614) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404901) (lf 9150666044325327929434) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408201) (lf 792714902975676436) (lf 3408201) (lf 3408201))) (node (node (lf 10625756967207516225552) (lf 7896071240443822080028) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16040730831) (lf 1117002666804314170) (lf 16040730831) (lf 16040730831)) (node (lf 141303419363561) (lf 1130493676758532122) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539321) (lf 999890383049900064) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 963870384875814966) (lf 936853187909517360) (lf 13221601413)) (node (lf 130303739125901) (lf 981890277923356712) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 116561655005256) (lf 1794139) (lf 1794139)) (node (lf 140754267504860) (lf 138004682096710) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 9731940489) (lf 868359) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7896071249239915102252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305041) (lf 15301689444) (lf 15101305041) (lf 15101305041)) (node (lf 3326241) (lf 999873890375745544) (lf 3326241) (lf 3326241))) (node (node (lf 120407194837147) (lf 819740897712603164) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687883331) (lf 9150485880549023481910) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084331) (lf 1130485978969063432) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359063) (lf 855768601662275606) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 132505178546321) (lf 1026938369496236090) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107209818288) (lf 138002668584992) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539327) (lf 936856480001851424) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205152083120300038) (lf 119856096297018) (lf 15570862148) (lf 9740205152083120300038)) (node (lf 35737416622121) (lf 981901273039798312) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224362949183415074970) (lf 8486466154184659615816) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 7231790284410349322248) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1080980467862077524) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 119858310889516) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382426180) (lf 1008922871877861460) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506477) (lf 90169349013516) (lf 3506477) (lf 3506477))) (node (node (lf 51129505521677) (lf 94568469331996) (lf 51129505521677) (lf 51129505521677)) (node (lf 13490495625) (lf 9150539923744552026166) (lf 13490495625) (lf 13490495625)) (node (lf 16175177901) (lf 1130488178260787212) (lf 16175177901) (lf 16175177901)) (node (lf 3424613) (lf 10335027226) (lf 3424613) (lf 3424613))) (node (node (lf 30239321546787) (lf 9150539909450900865052) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 1080990361923141690) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 11141029926) (lf 2023603) (lf 2023603)) (node (lf 981870486713761803) (lf 122056797306916) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1335429) (lf 126453166161960) (lf 15570616358) (lf 1335429)) (node (lf 1333091880732491784) (lf 9150666010240467468316) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990909030104334484) (lf 131954281152576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 104465416757296) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907479523466) (lf 105560230330379) (lf 127556906369098) (lf 774704907479523466)) (node (lf 131953275011216) (lf 1080989262411497512) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510338127) (lf 1080973869248757832) (lf 6510338127) (lf 6510338127)) (node (lf 3326221) (lf 855775197792616456) (lf 3326221) (lf 3326221))) (node (node (lf 14295474325) (lf 1035947770123173978) (lf 14295474325) (lf 14295474325)) (node (lf 5570601027) (lf 1035922479409578028) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 1117010363385987158) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473729) (lf 1071984264059142156) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 10469457948) (lf 14966579355) (lf 14966579355)) (node (lf 5436465227) (lf 1008911876090232890) (lf 5436465227) (lf 5436465227)) (node (lf 131957436235982) (lf 1130496975025029142) (lf 131957436235982) (lf 131957436235982)) (node (lf 3359091) (lf 909811792090808346) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 981879282806915083) (lf 909831589742592042) (lf 4630585349)) (node (lf 59926672416811) (lf 109955995090984) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843415) (lf 8265123235300205346880) (lf 1843415) (lf 1843415)) (node (lf 140754200477928) (lf 16845881414) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 927828394321723526) (lf 109960491778120) (lf 127557308121158) (lf 927828394321723526)) (node (lf 1343636) (lf 954857684640153644) (lf 1343636) (lf 1343636)) (node (lf 53332690051153) (lf 136353804124246) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326231) (lf 111059801817096) (lf 3326231) (lf 3326231))) (node (node (lf 1220745) (lf 1117015862219309152) (lf 1220745) (lf 1220745)) (node (lf 125908377182403) (lf 7822284278442500816950) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404873) (lf 8855473106447699329120) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244363) (lf 909831588266197012) (lf 3244363) (lf 3244363))) (node (node (lf 3422855203) (lf 8486367050803601473564) (lf 3422855203) (lf 3422855203)) (node (lf 1071978771065200842) (lf 15033172026) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 141303419363505) (lf 16845586458) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391869) (lf 104465416192032) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 1008906378532012043) (lf 1071953475719970864) (lf 1105927)) (node (lf 130303739076749) (lf 954873077803057192) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765570287955625001034) (lf 125357748158536) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018097) (lf 138004280246352) (lf 17249018097) (lf 17249018097))) (node (node (lf 14026940553) (lf 16107233392) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220062870) (lf 864785693569187884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913040483) (lf 136354877866086) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 1044949471886704648) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615114) (lf 954848888546983964) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217821735768226848774) (lf 123157516910646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 1130496974085505032) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391835) (lf 82468069965846) (lf 3391835) (lf 3391835))) (node (node (lf 55528357437477) (lf 123155772080156) (lf 55528357437477) (lf 55528357437477)) (node (lf 1080978823360086160) (lf 1026940568519524410) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958547) (lf 1130494776941264932) (lf 958547) (lf 958547)) (node (lf 774704907143184412) (lf 130849266253856) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 221195) (lf 136347495383051) (lf 14898937926) (lf 221195)) (node (lf 62125695672361) (lf 1080980466318344232) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869909) (lf 8265123239698251857992) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 6124994647185017716744) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 11543593004) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604257418382180388) (lf 1035944469642133588) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 93467883945996) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 8486276978811053899804) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035209) (lf 8265123229802647207990) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211051) (lf 1130496974353940492) (lf 7584211051) (lf 7584211051)) (node (lf 3359079) (lf 91269800181786) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 9150548916650155622428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134419) (lf 1117024657037197370) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1130514568285077542) (lf 1859795) (lf 1859795)) (node (lf 1026906486276390940) (lf 909817289648947236) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 93469628776486) (lf 155653)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995625029) (lf 8265042170506912530496) (lf 51132995625029) (lf 51132995625029)) (node (lf 958565) (lf 16845717546) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 900825487919087680) (lf 15570911306) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 117654858416168) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305051) (lf 8412724213885960978504) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 84671522357256) (lf 3383707) (lf 3383707))) (node (node (lf 46731190509573) (lf 1035945571099918422) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223011872) (lf 9150539918246993887276) (lf 175926223011872) (lf 175926223011872)) (node (lf 128108474179749) (lf 8265123247394833252438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 107761535320076) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 7084369465202851627036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175328513094792527882) (lf 9150593966940080570422) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960551) (lf 137998105100300) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 1044928582373425178) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 136348770959400) (lf 909818389160575014) (lf 1204363)) (node (lf 58827831861283) (lf 963864884028997672) (lf 58827831861283) (lf 58827831861283)) (node (lf 65426780905495) (lf 8412670166292385923136) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 1130525564072607792) (lf 16577781975) (lf 16577781975))) (node (node (lf 385055) (lf 13422911560) (lf 909834881834991684) (lf 385055)) (node (lf 3959840787) (lf 819749694074175532) (lf 3959840787) (lf 3959840787)) (node (lf 105784551419033653416149022) (lf 123159530176596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8191102041038283653128) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 1117012562409111563) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 864791188308705334) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 8855446081551400173658) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227973) (lf 936830091722489876) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793629) (lf 1035913683047759900) (lf 53328528793629) (lf 53328528793629)) (node (lf 6375989323) (lf 954873077803057210) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946257) (lf 137998776188950) (lf 62129856946257) (lf 62129856946257)) (node (lf 3252619) (lf 11006148640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 100059450884107) (lf 107763951239216) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 125351036928040) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1843413) (lf 8412724209487914467392) (lf 1843413) (lf 1843413)) (node (lf 1711431637323710524) (lf 138003609010270) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5435957261) (lf 14630469643) (lf 1071984269562069086) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1035922479140782124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12986944728738600452128) (lf 131956025983066) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375389) (lf 936853185225162760) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 126453166194790) (lf 50029725442067) (lf 50029725442067)) (node (lf 954873085387358340) (lf 9150449851752004452406) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803273) (lf 1117018059967381604) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342673) (lf 999880487445512212) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 12396644407632502259728) (lf 16643981370) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419314385) (lf 137999715434528) (lf 141303419314385) (lf 141303419314385)) (node (lf 3539325) (lf 573472) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122439) (lf 1080963975456096310) (lf 13960200272) (lf 1122439)) (node (lf 3288719403) (lf 14227767336) (lf 3288719403) (lf 3288719403)) (node (lf 121510733439179) (lf 8043735289215570313288) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248821441) (lf 5682227753418909384712) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 8265042159511796252716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 963886875604074580) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 84671790792716) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 85769020833820) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 136351656640566) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194667) (lf 1130514566271811592) (lf 7584194667) (lf 7584194667)) (node (lf 3342687) (lf 855780696290361366) (lf 3342687) (lf 3342687))) (node (node (lf 15369281699) (lf 136349911810076) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 1026943867054456890) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 138001461313572) (lf 811091) (lf 811091)) (node (lf 864776899690758172) (lf 93469494558756) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 286739) (lf 327691) (lf 792724798580326438) (lf 286739)) (node (lf 126456052375686) (lf 1026906484061798428) (lf 126456052375686) (lf 126456052375686)) (node (lf 102762974726246480931749908) (lf 116561118134336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887580933094851559428) (lf 954868683447631936) (lf 15571075166) (lf 9887580933094851559428)) (node (lf 91882494649641645356941328) (lf 1035947767908483112) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101304989) (lf 8486529204579442917448) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 9127067656) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 1080981567373705302) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922736) (lf 8855419034664868462636) (lf 140750441922736) (lf 140750441922736)) (node (lf 1044961022799544484) (lf 1008923971389489238) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 122055186694156) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 7896026204447548293148) (lf 2214846487) (lf 2214846487)) (node (lf 119860593516738) (lf 1116992771199942710) (lf 119860593516738) (lf 119860593516738)) (node (lf 7449960495) (lf 137998641659924) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 111061009776666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 900814492534374444) (lf 855780697632538666) (lf 1597587)) (node (lf 11544125578) (lf 1116987273641295912) (lf 11544125578) (lf 11544125578)) (node (lf 14967038103) (lf 9150539929242110165056) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 2056262) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 963880280748900424) (lf 8191291225207982391364) (lf 1302673)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708973774) (lf 131955623329876) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 765686708141637640) (lf 3227925) (lf 3227925))) (node (node (lf 14429708439) (lf 1035951068658057312) (lf 14429708439) (lf 14429708439)) (node (lf 55531042021443) (lf 963870381587251254) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108013067185963174) (lf 8855473103149164445786) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260743) (lf 747678906701889556) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 7379562406379015110684) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449862223) (lf 1026930672914726970) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792527724592) (lf 138004279771158) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3449251) (lf 91264163037216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 900819985864507403) (lf 15570698288) (lf 13221568645)) (node (lf 97318390292645) (lf 12885426216) (lf 97318390292645) (lf 97318390292645)) (node (lf 2040033) (lf 1035933474525855808) (lf 2040033) (lf 2040033)) (node (lf 2105581) (lf 138002265882694) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321425) (lf 15033253984) (lf 15101321425) (lf 15101321425)) (node (lf 3211553) (lf 1044942874816839688) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 136348770959466) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276696404100) (lf 8412616117599299239990) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117020816129425608) (lf 9150666050922397696102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 1044957169273520148) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 8412616103305648078876) (lf 11476983971) (lf 11476983971)) (node (lf 132505178595529) (lf 1117009263874179130) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014928) (lf 2056224) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3441023) (lf 12751257632) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740061023700435124228) (lf 1138746) (lf 13153910852) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 868392) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675210) (lf 8855392028460266979400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 630578719320277000) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 1026937269984591883) (lf 5570224147) (lf 5570224147)) (node (lf 4362575917) (lf 9150485875051465343020) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 981901274113589332) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 9395503116) (lf 3326251) (lf 3326251))) (node (node (lf 18143888187405) (lf 774704901707366428) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399365) (lf 8412670160794827784246) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 1130534357481406472) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 15570485270) (lf 3514795) (lf 3514795))) (node (node (lf 15369281669) (lf 8412670146501176623132) (lf 15369281669) (lf 15369281669)) (node (lf 102157552558725185994768402) (lf 125351439925306) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439)) (node (lf 954848888546885643) (lf 11006427172) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1106053) (lf 123154362794024) (lf 111061815083046) (lf 1106053)) (node (lf 26940786647049) (lf 8855473069064303984668) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832803989) (lf 125357211287616) (lf 14832803989) (lf 14832803989)) (node (lf 974935) (lf 1130534359763107882) (lf 974935) (lf 974935))) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 999906882167226436) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 123152416636968) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690034775) (lf 1035937872572366920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 738665110377365512) (lf 3195149) (lf 3195149))) (node (node (lf 1220741) (lf 1008926169741606923) (lf 1220741) (lf 1220741)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 9150611998930776129622) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 1044942875085275148) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 119860392116362) (lf 954868679756480570) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192058063) (lf 137998775877654) (lf 132507192058063) (lf 132507192058063)) (node (lf 3457393) (lf 909831588668850202) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 954857688062918700) (lf 114360618450986) (lf 872488965)) (node (lf 26941055131685) (lf 100062672109608) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761493) (lf 8486466149786613104704) (lf 1761493) (lf 1761493)) (node (lf 141303956300009) (lf 2056424) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302663) (lf 1026930675263766600) (lf 999910174259494982) (lf 1302663)) (node (lf 1458324) (lf 864785690750566444) (lf 1458324) (lf 1458324)) (node (lf 1008928926440472734) (lf 125358687682646) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 12751798280) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 1080987063388209163) (lf 10134659209) (lf 10134659209)) (node (lf 11953940559313576148996) (lf 1116992771199549494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 1026943867457142880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424585) (lf 107762072190996) (lf 3424585) (lf 3424585))) (node (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 14227767354) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074449) (lf 1130494776270176282) (lf 132507192074449) (lf 132507192074449)) (node (lf 3187075) (lf 1071947978161569824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 963870381587218443) (lf 1071961176730878000) (lf 11074183301)) (node (lf 97318390243469) (lf 1026926274868150312) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398278171) (lf 117661166649416) (lf 51133398278171) (lf 51133398278171)) (node (lf 210014640652382) (lf 1130517869235929162) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11879456909) (lf 868363) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161190) (lf 8043645201829859950636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821457) (lf 131956697071716) (lf 17248821457) (lf 17248821457)) (node (lf 3178789) (lf 127552476200968) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 85765799608348) (lf 120407060603027) (lf 120407060603027)) (node (lf 98530627489893313900199942) (lf 116560447045686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930565173291) (lf 1130488177992351752) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424599) (lf 747680004065984534) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 1080981565829988410) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 138003608223776) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 109960223064075) (lf 127556502716448) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 900799099506311300) (lf 125351036928011) (lf 130855037943876) (lf 900799099506311300)) (node (lf 62125695688745) (lf 1026937269984591912) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 963880278534307912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 666607516339306504) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 1080980466318344203) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550622) (lf 123156845821996) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604257418382426148) (lf 8855446078252865290324) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 91268860657676) (lf 3522861) (lf 3522861))) (node (node (lf 85837127663781805736280076) (lf 7822194192156302082076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595131529) (lf 8486466144289054965814) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 137998104789004) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 104463939665946) (lf 3457381) (lf 3457381))) (node (node (lf 30239724216359) (lf 8265105201110486532124) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916691) (lf 1117019159478976570) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 16845684774) (lf 2056419) (lf 2056419)) (node (lf 981870490002604060) (lf 15570599972) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1597573) (lf 9329000488) (lf 130853024677926) (lf 1597573)) (node (lf 1400875) (lf 94561892663336) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 136352327729216) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 138001461411888) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 1080969471201902603) (lf 999913479236993104) (lf 774704907278172292)) (node (lf 131954281685136) (lf 126450951569448) (lf 131954281685136) (lf 131954281685136)) (node (lf 6510338079) (lf 1117002666804592712) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 7231871349203642138632) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 1035947770391609434) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 8855473077860397006892) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 9150666042126304673878) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506497) (lf 84672327663636) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 954848888547131420) (lf 12819095703) (lf 12819095703)) (node (lf 5436465223) (lf 1035933474257109050) (lf 5436465223) (lf 5436465223)) (node (lf 16108085454) (lf 1130500273559961622) (lf 16108085454) (lf 16108085454)) (node (lf 3391859) (lf 936833390257684506) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 981879286095626284) (lf 127556100898858) (lf 1409392645)) (node (lf 24741897609229) (lf 475176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761481) (lf 8412697187890150195264) (lf 1761481) (lf 1761481)) (node (lf 2056411) (lf 111063426048074) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 1080973870792310856) (lf 1071971067906097222) (lf 1187857)) (node (lf 1499191) (lf 963864884029112364) (lf 1499191) (lf 1499191)) (node (lf 53332690051105) (lf 123159932829786) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162395) (lf 114358336749576) (lf 3162395) (lf 3162395))) (node (node (lf 10067542152) (lf 1035953267681312868) (lf 10067542152) (lf 10067542152)) (node (lf 125908377215173) (lf 8043645207327418089526) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 9150621011627589025888) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178833) (lf 882786895523250196) (lf 3178833) (lf 3178833))) (node (node (lf 6644080675) (lf 864776897476165660) (lf 6644080675) (lf 6644080675)) (node (lf 1712209) (lf 15301640250) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 138001461231642) (lf 132507191877809) (lf 132507191877809)) (node (lf 3416479) (lf 96761721258016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 1026920777309929483) (lf 1044949474571059248) (lf 73735)) (node (lf 1062946280693907620) (lf 963880277192015912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12765570287955625000986) (lf 126457259802696) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 1130534362313244752) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 16107044875) (lf 14027202705) (lf 14027202705)) (node (lf 1414163272303001642) (lf 8855301941074556616748) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 7181475939) (lf 16107044970) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 81373255860236) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 963856087935942684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217821735768159698950) (lf 125356540198966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535279146) (lf 1130500272620437512) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3440987) (lf 90170020102166) (lf 3440987) (lf 3440987))) (node (node (lf 10773096719422698307588) (lf 125354795368476) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8855446076609906933904) (lf 1035947767908483130) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 1130496975964553252) (lf 958515) (lf 958515)) (node (lf 819740903148535836) (lf 130857453862944) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 352267) (lf 136348770959418) (lf 1900614) (lf 352267)) (node (lf 62126769446957) (lf 1117009263874179112) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869853) (lf 8412697192288196706376) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 82472499068936) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 981902375571374166) (lf 12013756563) (lf 12013756563)) (node (lf 12819284126) (lf 131952938975276) (lf 12819284126) (lf 12819284126)) (node (lf 128108474425541) (lf 8855473099850629562452) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326257) (lf 855777397084340236) (lf 3326257) (lf 3326257))) (node (node (lf 121506572181645) (lf 774704904928591900) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012041) (lf 8412697182392592056374) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 792710508083281932) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 93468823470106) (lf 3424615) (lf 3424615))) (node (node (lf 88859811084653856798556166) (lf 8412697168098940895260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569923) (lf 109964048269376) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1130517866820010022) (lf 1859763) (lf 1859763)) (node (lf 85769020735499) (lf 936838887815823396) (lf 85769020735499) (lf 85769020735499)))))) (node (node (node (node (node (lf 286725) (lf 3892641803) (lf 1044928583178731558) (lf 286725)) (node (lf 100066766635142) (lf 1008892085552283676) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544308438262509879364) (lf 8412616123096857378880) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958549) (lf 138001461362730) (lf 958549) (lf 958549))) (node (node (lf 1663115) (lf 12886007872) (lf 122059750096976) (lf 1663115)) (node (lf 91882494582086001678942224) (lf 1080981565829988392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832853205) (lf 1008916274808094792) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 738665108095631368) (lf 3178761) (lf 3178761))) (node (node (lf 1243008891726479364) (lf 1035945571368353878) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1441187618913386528) (lf 8855401020266358947884) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 130307497435301) (lf 8412697199984778100822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 9395814412) (lf 3359035) (lf 3359035))) (node (node (lf 120956816359564) (lf 7379517370382741323804) (lf 120956816359564) (lf 120956816359564)) (node (lf 12175328519692063694858) (lf 8855464076158700388406) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076833871) (lf 1130514566540247052) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 8781415875692177211418) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 936839987327451174) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 981879282806915112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672326) (lf 8486457142587358347328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 138004279984176) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 999906875724578884) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 123710025195735) (lf 125358553464916) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 1044926382142177288) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044239291965446) (lf 1117012563684425818) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235375299) (lf 900819985864540214) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 9150593986731289870426) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 738671707447132180) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293663) (lf 85769020981276) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449731147) (lf 963880277192015930) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 1130514567211335702) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375481) (lf 765703198936973344) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 864791188308672523) (lf 11811733552) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 126450682773544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1745097) (lf 8486511185782886891584) (lf 1745097) (lf 1745097)) (node (lf 2105595) (lf 16846225598) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 14630871130) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 94565114003500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401323032608) (lf 136354072559706) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490077) (lf 127556100620296) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 1080990363466727526) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026930679425286276) (lf 109963377180726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 9150666049822886068324) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342675) (lf 127553281507348) (lf 3342675) (lf 3342675))) (node (node (lf 11476967587) (lf 7896107269240841109532) (lf 11476967587) (lf 11476967587)) (node (lf 12396716465226540187664) (lf 1008922871206674490) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314353) (lf 137999849668640) (lf 141303419314353) (lf 141303419314353)) (node (lf 3359103) (lf 13959299104) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 105557411708939) (lf 14899724382) (lf 1237127)) (node (lf 3288719399) (lf 14630469672) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 8265096218100487585864) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157561459784024256) (lf 630578716770140168) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3422724115) (lf 963886877550231636) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 8412616112101741101100) (lf 4362575931) (lf 4362575931)) (node (lf 15369789635) (lf 9150548947436481200212) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 855768600991186956) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521691) (lf 1080949679992406044) (lf 51129505521691) (lf 51129505521691)) (node (lf 44535120437257) (lf 7896161326730020814902) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 1130517864806744072) (lf 7315742821) (lf 7315742821)) (node (lf 3408225) (lf 12751912982) (lf 3408225) (lf 3408225))) (node (node (lf 11611185285) (lf 7896161312436369653788) (lf 11611185285) (lf 11611185285)) (node (lf 5704933443) (lf 1035951066443415610) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 1130514568150859812) (lf 811059) (lf 811059)) (node (lf 900805696441352220) (lf 96768029491236) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548883) (lf 116557292929064) (lf 12752044070) (lf 548883)) (node (lf 26940786663461) (lf 8855464061865049227292) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308438262509764628) (lf 117660629778496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147479) (lf 1130517867088445482) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 963875879145439243) (lf 130856782774366) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 119853881704488) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 1026930673317609544) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 74771488571400) (lf 3293449) (lf 3293449))) (node (node (lf 14295408787) (lf 1117010364392734806) (lf 14295408787) (lf 14295408787)) (node (lf 17181450430) (lf 9150566939844758159404) (lf 17181450430) (lf 17181450430)) (node (lf 1062975421309026468) (lf 9150593984532266614870) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506491) (lf 15570403340) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 8264961085922410414108) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 9150666024534118629430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927759) (lf 1130500273425743892) (lf 7449927759) (lf 7449927759)) (node (lf 3342703) (lf 114359544709146) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 900814492802809900) (lf 792726997603581994) (lf 1597603)) (node (lf 94569476931722) (lf 100059450884136) (lf 94569476931722) (lf 94569476931722)) (node (lf 1108007568553951382) (lf 8043744292016778559552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161204) (lf 16845979722) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 981894678989979720) (lf 1044949475913236548) (lf 1695889)) (node (lf 12282388627) (lf 819749697295401004) (lf 12282388627) (lf 12282388627)) (node (lf 8265145767599913156766) (lf 136353669906516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277077) (lf 8781415865796572561416) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 1035951068926492768) (lf 14429905047) (lf 14429905047)) (node (lf 55531042054213) (lf 981884780365168694) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365787996326) (lf 1080983764853407834) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3293511) (lf 7674593213570546450452) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808796176) (lf 105563585773596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027448523) (lf 109958276907066) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107241) (lf 1130534358420930582) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473785) (lf 909818389160312864) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 130853695766576) (lf 10000375941)) (node (lf 97318390292621) (lf 954868679756480552) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040009) (lf 1116998268758081600) (lf 2040009) (lf 2040009)) (node (lf 2105565) (lf 138002668585030) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821471) (lf 131956428636256) (lf 17248821471) (lf 17248821471)) (node (lf 3244321) (lf 909801896486158344) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1117024657037197323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 47834058006599) (lf 900819988146356278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465800) (lf 1117024657037197418) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473749) (lf 1071984264596013076) (lf 3473749) (lf 3473749))) (node (node (lf 12013854883) (lf 900805694495195164) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353743) (lf 981902372551442490) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014896) (lf 16845881376) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3473791) (lf 111063425695776) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9740205138888510980100) (lf 117656804573242) (lf 114362363281476) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 16107044904) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675162) (lf 9150539933640156676168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 7674476113383164837896) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 1035944471588290644) (lf 5570256915) (lf 5570256915)) (node (lf 4362575901) (lf 116559775957036) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 8855419056655101018196) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 104463000141836) (lf 3391789) (lf 3391789))) (node (node (lf 33537319477269) (lf 7084324429206577840156) (lf 33537319477269) (lf 33537319477269)) (node (lf 114912455598217) (lf 954863183674900534) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 1130484879725854732) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 747682203089240090) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 954848890023739420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430150867) (lf 1080989262411497530) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1130496976098770982) (lf 2023651) (lf 2023651)) (node (lf 963856091224653852) (lf 111061680865316) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1138821) (lf 123151745089547) (lf 114360350015526) (lf 1138821)) (node (lf 1333091880732508196) (lf 1080949679992946716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295802005) (lf 126456722931776) (lf 14295802005) (lf 14295802005)) (node (lf 974903) (lf 11812118576) (lf 974903) (lf 974903))) (node (node (lf 702640716170477700) (lf 1026926274868150279) (lf 114361960628294) (lf 702640716170477700)) (node (lf 105564995944592) (lf 1117015860944044072) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510338139) (lf 8855473093253559795784) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 6272640657369000624136) (lf 3244301) (lf 3244301))) (node (node (lf 1745045) (lf 1008926172627337306) (lf 1745045) (lf 1745045)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 1035945569153761366) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 909804095509413900) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 864776894657544220) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 963875879145439290) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957436235982) (lf 1130493676490096662) (lf 131957436235982) (lf 131957436235982)) (node (lf 3482023) (lf 882790194058133530) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 963864887317676076) (lf 122057199960106) (lf 1409359877)) (node (lf 33538393350187) (lf 1080963973643681832) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101255881) (lf 8855401031261475225664) (lf 15101255881) (lf 15101255881)) (node (lf 16712130793) (lf 16846274670) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 1071967769371164742) (lf 1695879)) (node (lf 11946721428) (lf 900814488306401324) (lf 11946721428) (lf 11946721428)) (node (lf 1004422578034032798) (lf 14362165334) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 107761266884616) (lf 3277079) (lf 3277079))) (node (node (lf 1237141) (lf 1117015861950873696) (lf 1237141) (lf 1237141)) (node (lf 97926681115941660810297348) (lf 7379562420672666271798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608659657) (lf 8855464099248444571744) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162443) (lf 9932685332) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 14362001466) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 1130496975293464602) (lf 132507192074417) (lf 132507192074417)) (node (lf 3219847) (lf 93463186325536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 981884780365135883) (lf 882802288686039088) (lf 13221666949)) (node (lf 130304007577765) (lf 1116998268757737512) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909905947) (lf 119860189937736) (lf 52232909905947) (lf 52232909905947)) (node (lf 25636552814) (lf 1130534361910591562) (lf 25636552814) (lf 25636552814))) (node (node (lf 14026940557) (lf 1138794) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161174) (lf 8265006130714777223212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564942032) (lf 136354743648356) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 1071931485487415304) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 864776894657396764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 137997836353544) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 10066591766) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 1080987069898670280) (lf 1117010363385823290) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818463007429755056) (lf 16846225440) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 85764591550475) (lf 111055641034784) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 1138699) (lf 7114014731) (lf 13556596806) (lf 1138699)) (node (lf 62126769446959) (lf 1035944469373550632) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8855401035659521736776) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 5682272789415183171592) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 12886466742) (lf 125355869110316) (lf 12886466742) (lf 12886466742)) (node (lf 13134604253569890156580) (lf 8855464092651374805076) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178801) (lf 7231871351402665394188) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663780156267462668) (lf 8043555121041219354652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638077641) (lf 963870382929657910) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 84667093221402) (lf 3506533) (lf 3506533))) (node (node (lf 56628540153895) (lf 8412679153700431380508) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 131948912394298) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 138001461329958) (lf 2056403) (lf 2056403)) (node (lf 1008892087498440732) (lf 130852890460196) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1204359) (lf 131950455947304) (lf 127556100866086) (lf 1204359)) (node (lf 32438747504683) (lf 864785690750451752) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232641470487) (lf 7896161332227578953792) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 138000521019440) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 1116998268757737483) (lf 127557309022288) (lf 139275)) (node (lf 1466419) (lf 131948912394280) (lf 1466419) (lf 1466419)) (node (lf 6376087639) (lf 9150666034429723279432) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 747672309632122888) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 119853881704459) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 8412724223781565628506) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 855768601528057876) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 963856087936090140) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 105560230330426) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235982) (lf 16845553686) (lf 131957436235982) (lf 131957436235982)) (node (lf 3424627) (lf 1071984264998666266) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 1071950177185087530) (lf 2483134469)) (node (lf 26941055082509) (lf 116553870164008) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040023) (lf 8486484164185122619456) (lf 2040023) (lf 2040023)) (node (lf 893021) (lf 138002266832970) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1071978764487606342) (lf 1140957193)) (node (lf 30239992635415) (lf 981879282807029804) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332689952801) (lf 125358956118106) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 122054918258696) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 125351439925259) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803301) (lf 1080987063388291168) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211601) (lf 7674728321559367811092) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 8855301932278463594524) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192783) (lf 15435874362) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 137999044624410) (lf 132507057856721) (lf 132507057856721)) (node (lf 3441021) (lf 936845484885409824) (lf 3441021) (lf 3441021)))) (node (node (node (lf 188423) (lf 100064887128118) (lf 13154893892) (lf 188423)) (node (lf 1062946280693907596) (lf 1008916274136809512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287955624935450) (lf 13422641224) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018049) (lf 138004280361054) (lf 17249018049) (lf 17249018049))) (node (node (lf 936845489248239752) (lf 16107266160) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1414163272303001626) (lf 9150449846254446313516) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6778806339) (lf 16643981418) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 855765302456254476) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 981870486713860124) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 126456051843126) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 16845438984) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3490139) (lf 91269531746326) (lf 3490139) (lf 3490139))) (node (node (lf 10773348921001831055364) (lf 126454307012636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1080987069898621072) (lf 119853881704506) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 792723702222815268) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 91270471270436) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 614411) (lf 900825483422728199) (lf 15972810822) (lf 614411)) (node (lf 35737416572945) (lf 1008923970718318632) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321749) (lf 981894677043822664) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 675614715594063880) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 1080980466318524500) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359031) (lf 765688907164893196) (lf 3359031) (lf 3359031))) (node (node (lf 86321998758028) (lf 8855211860285916020764) (lf 86321998758028) (lf 86321998758028)) (node (lf 1044949476249731208) (lf 981884781439172662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856897071) (lf 1130500272888872972) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457383) (lf 855777398023864346) (lf 3457383) (lf 3457383))) (node (node (lf 88859811120682653817520134) (lf 981870487788011548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569875) (lf 7822320312737077985344) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1130525563401519142) (lf 1728691) (lf 1728691)) (node (lf 1080949679992307723) (lf 999889283538534436) (lf 1080949679992307723) (lf 1080949679992307723)))))) (node (node (node (node (node (lf 548869) (lf 109960223064104) (lf 96768163708966) (lf 548869)) (node (lf 126455045701766) (lf 8855446047466539712540) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544308438262509879316) (lf 8855337980866691924032) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 1130511270018580522) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 12885426187) (lf 15570960464) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 1117010363385823272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853149) (lf 8855446071655795523656) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 747672307484590088) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 117656804737110) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197744817) (lf 9150548925446248644652) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062977070778040516) (lf 981902373625217110) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 111060070252556) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 9150620988537844842550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 1130534357749841932) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506539) (lf 12751945754) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 999890383050162214) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1008900880973791272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104422856248672278) (lf 954868681233039424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1130534360165761072) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 954873081494143048) (lf 127556502732868) (lf 1187979)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 123710025162959) (lf 126458065109076) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 8781397851398063046664) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 1026943869403299936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1017928978064244931) (lf 12214288438) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996386) (lf 1026940568922259546) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211591) (lf 7674584206371291693076) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732817) (lf 1080949679992553500) (lf 35736342732817) (lf 35736342732817)) (node (lf 6375989319) (lf 981894675969933370) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171728) (lf 1130517865746268182) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3408249) (lf 792724797103849504) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 900819985864507399) (lf 114361021104176) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 7114014760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 2040021) (lf 1008911876761583680) (lf 2040021) (lf 2040021)) (node (lf 2056429) (lf 138004682752110) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 1080958476085575724) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321437) (lf 125359358771296) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 882780298453483528) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 1080990363735162982) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664621465828) (lf 1080990361923174502) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375445) (lf 8191291198819703324692) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 12396716473473078771728) (lf 1026937269984591930) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506789224625) (lf 138000118136864) (lf 132506789224625) (lf 132506789224625)) (node (lf 3383707) (lf 14898937888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 109960223064122) (lf 1900734) (lf 1368199)) (node (lf 7449485359) (lf 15033172008) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 8412670170690432434248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 6124949611188743929864) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 1008922873824018516) (lf 5570207763) (lf 5570207763)) (node (lf 4094124077) (lf 8486403088396713525292) (lf 4094124077) (lf 4094124077)) (node (lf 15369789603) (lf 8412697198885266473044) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 7453178237092054122508) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1116978477548240924) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142154308) (lf 8043735279319965663286) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315742765) (lf 1130525561388253192) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 107762206408726) (lf 3440993) (lf 3440993))) (node (node (lf 15369347237) (lf 8043735265026314502172) (lf 15369347237) (lf 15369347237)) (node (lf 6107619411) (lf 123152416636986) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987)) (node (lf 10470121500) (lf 792723699068698660) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 548899) (lf 116553870016523) (lf 107763280150566) (lf 548899)) (node (lf 22542605918217) (lf 9150611967044938924060) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916741) (lf 119859653066816) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 981890277923356683) (lf 15973810286) (lf 95118293082253)) (node (lf 132504104607917) (lf 1080983764853276712) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008927827197329564) (lf 8855464086054305038408) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 936823494652723208) (lf 3326217) (lf 3326217))) (node (node (lf 1286293) (lf 1117010363385823243) (lf 1286293) (lf 1286293)) (node (lf 140750441922736) (lf 8486511174787770613804) (lf 140750441922736) (lf 140750441922736)) (node (lf 1062977070777794724) (lf 1026938369899003990) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522875) (lf 909831587729326092) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 113263322349706) (lf 900825483422728250) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449927727) (lf 138001461182484) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 122056126218266) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 12752076842) (lf 7158066364012550996100)) (node (lf 11476942986) (lf 954863182198259752) (lf 11476942986) (lf 11476942986)) (node (lf 15101255893) (lf 8265105220901695832128) (lf 15101255893) (lf 15101255893)) (node (lf 206716307161204) (lf 16846028880) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302667) (lf 1008916276754251848) (lf 1044957172494745668) (lf 1302667)) (node (lf 12013838485) (lf 8855256905078282829868) (lf 12013838485) (lf 12013838485)) (node (lf 1008928926708973726) (lf 119861129461846) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 96766150443016) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 123152416636939) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021381) (lf 100062672142390) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 1117012562409242714) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 855780696156143636) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884652048) (lf 7822284264148849655836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14966989007) (lf 1080973869248479290) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107185) (lf 137999044313114) (lf 132507192107185) (lf 132507192107185)) (node (lf 3506553) (lf 936839987327189024) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 12214951990) (lf 909831590145245232) (lf 11074117765)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 1117015867253227720) (lf 9150666030031676768320) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1941725) (lf 138003608223814) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7822284272944942678060) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490641) (lf 136354475212896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 936823494653034504) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 774704900767809564) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630687899719) (lf 8855337975369133785142) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621449416) (lf 1130480481410842632) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490133) (lf 6125012669280108625942) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 8855337961075482624028) (lf 15235080355) (lf 15235080355)) (node (lf 132506252353737) (lf 1008923970718318650) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 138002265882656) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3506559) (lf 107756837699616) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605864921497911300) (lf 119852807700491) (lf 122058944790596) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 16643981352) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 8043744296414825070664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 81372987424776) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 116555346771979) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 59930162520133) (lf 9150566961834990714964) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 76970511826956) (lf 3457325) (lf 3457325))) (node (node (lf 33537319477261) (lf 7379472334386467536924) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638012101) (lf 8855392018564662329398) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 1130485979237498892) (lf 16175177957) (lf 16175177957)) (node (lf 3391845) (lf 765696601867157530) (lf 3391845) (lf 3391845))) (node (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 126450951569466) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 1130500274633703462) (lf 2023635) (lf 2023635)) (node (lf 963856087935844363) (lf 114360215797796) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 1204357) (lf 125351036780555) (lf 122056931524646) (lf 1204357)) (node (lf 1333088032240467976) (lf 1116978477548781596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510330671253) (lf 12885770304) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 16845766704) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 1026926274868150283) (lf 999910180702109770) (lf 774698310208405636)) (node (lf 131954281685164) (lf 125351439925288) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510338135) (lf 9150620998433449492552) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 91268592222216) (lf 3260685) (lf 3260685))) (node (node (lf 10537312389) (lf 1026940568519524363) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 1026915280154820652) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1080981565830152278) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 936825693676290060) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 900805692213379100) (lf 12819095707) (lf 12819095707)) (node (lf 1695823) (lf 981890277923356730) (lf 1695823) (lf 1695823)) (node (lf 16108085478) (lf 1130494776001740822) (lf 16108085478) (lf 16108085478)) (node (lf 3506545) (lf 1044942876024799258) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483101701) (lf 963864884028997643) (lf 15570649130) (lf 2483101701)) (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950551) (lf 9150548936441364922432) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 138001864179780) (lf 17249018089) (lf 17249018089))) (node (node (lf 1695903) (lf 109960223342664) (lf 999913472794427462) (lf 1695903)) (node (lf 11946721428) (lf 11543199788) (lf 11946721428) (lf 11946721428)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 9127378952) (lf 3293463) (lf 3293463))) (node (node (lf 1237129) (lf 1117015860944044043) (lf 1237129) (lf 1237129)) (node (lf 125907571876035) (lf 105565330604086) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803303) (lf 1035951066711900256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195211) (lf 114359142055956) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 14630469690) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363537) (lf 1130500273828397082) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375485) (lf 11811553312) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 936845484885590064) (lf 13221798021)) (node (lf 130304007577741) (lf 13422362664) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909840411) (lf 123158724870216) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552798) (lf 1130525566220091472) (lf 25636552798) (lf 25636552798))) (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (node (lf 1107986125593821334) (lf 8486367059599694495788) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859683) (lf 15435907174) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 8191291192222633558024) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 10469310492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821732469624815622) (lf 119858981978166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535475786) (lf 1130494775062216712) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359067) (lf 104463671230486) (lf 3359067) (lf 3359067))) (node (node (lf 55528088969251) (lf 119857237147676) (lf 55528088969251) (lf 55528088969251)) (node (lf 1008921229322158224) (lf 1008926169741606970) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 138004682096672) (lf 974965) (lf 974965)) (node (lf 774704900767711243) (lf 114354578571296) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 106507) (lf 131948912001035) (lf 13959299142) (lf 106507)) (node (lf 35737416605737) (lf 116555346772008) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321755) (lf 9150548940839411433544) (lf 6510321755) (lf 6510321755)) (node (lf 3326211) (lf 675614713043927048) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 12886466718) (lf 126455380754476) (lf 12886466718) (lf 12886466718)) (node (lf 107598678076771388835266596) (lf 9150611997831264501844) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 747674508655378444) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027399305) (lf 9150548930943806783542) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929895) (lf 1130494775330652172) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539301) (lf 90170288537626) (lf 3539301) (lf 3539301))) (node (node (lf 56628540203047) (lf 8855401011470265925660) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134467) (lf 136347495776314) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 137999849930790) (lf 2056371) (lf 2056371)) (node (lf 1026906483658555403) (lf 882795691616272420) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1335431) (lf 131950724382760) (lf 882796791127900198) (lf 1335431)) (node (lf 58827831877675) (lf 900814488306286632) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834326425623) (lf 8043735284817523802176) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1130514568956166192) (lf 16712130775) (lf 16712130775))) (node (node (lf 253969) (lf 1116998270033264704) (lf 127558248546398) (lf 253969)) (node (lf 3959873587) (lf 136347495776296) (lf 3959873587) (lf 3959873587)) (node (lf 6376087631) (lf 117661971955796) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7453232278088559411208) (lf 3244303) (lf 3244303))) (node (node (lf 47832446984211) (lf 119856096428122) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 8486511200076538052698) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 9932374036) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 981870486714007580) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 1116998268757737530) (lf 7449747535) (lf 7449747535)) (node (lf 16040902862) (lf 138001461198870) (lf 16040902862) (lf 16040902862)) (node (lf 3506547) (lf 747687700647411744) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 1044957170749915178) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 119852807700520) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101239497) (lf 8855419045659984740416) (lf 15101239497) (lf 15101239497)) (node (lf 892989) (lf 138002669486160) (lf 892989) (lf 892989))) (node (node (lf 2214731789) (lf 14228217940) (lf 8191291228506517274698) (lf 2214731789)) (node (lf 1396180759362289702) (lf 1008900880973905964) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1585320401457348688) (lf 126458467762266) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244315) (lf 15570370568) (lf 3244315) (lf 3244315))) (node (node (lf 50029859676187) (lf 1080989262411497483) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 8486367065097252634678) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789388489) (lf 1117015860944126048) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244369) (lf 8191237155624174780436) (lf 3244369) (lf 3244369))) (node (node (lf 3422871587) (lf 9150449837458353291292) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192777) (lf 868410) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 1130514567479771162) (lf 132507057856689) (lf 132507057856689)) (node (lf 3473789) (lf 1556512) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 1080963975187660854) (lf 1556550) (lf 319495)) (node (lf 1062944631225090188) (lf 109958276907048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765561280206010400794) (lf 131954818023496) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952545) (lf 1130534363252768862) (lf 17248952545) (lf 17248952545))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 1414163272302936090) (lf 109962706092076) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 7181492323) (lf 136355548954736) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 82472767504396) (lf 3408169) (lf 3408169))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 12214681654) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 138001461084168) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539291) (lf 93468555034646) (lf 3539291) (lf 3539291))) (node (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 1080983764853276730) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1130500274499485732) (lf 974931) (lf 974931)) (node (lf 85765799510027) (lf 855775199671664676) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1155211) (lf 900825487650652224) (lf 114362765934666) (lf 1155211)) (node (lf 62126769446953) (lf 1026938369496236072) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321693) (lf 8855419050058031251528) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 693629111553441800) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 35738221944865) (lf 954857686116761644) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307766132933) (lf 1117009263874359380) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183))) (node (node (lf 120956816408724) (lf 9150359765465805717532) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 8855419040162426601526) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 16845471756) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 7674611231267590848538) (lf 3359083) (lf 3359083))) (node (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043744303020015894674) (lf 7896107289032050409536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126035161941164210) (lf 1130534359494672422) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1116978477548142599) (lf 1071946878650204196) (lf 1116978477548142599) (lf 1116978477548142599)))))))
set_option maxRecDepth 524288 in
private def p30933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d663dd8758a3db17dc8f68e28a3f709fc18051f9a32a1b928fbc7c70f4a18ba3d4c7ab0f5147d635180a4a3e736ec8a78d9ea3e31d543b587ce8e931eec3a451ef821e0aca8f6c2b31b1236e28f5c3951c791c161178e048d070c043418704a3d316842cb51e78c26125c32b51e5a39a38f28f1c0810455460e0cb82faa29f06548a7513b853e0b7289cc3b10b66166a354c6a90f6a1a1a511c0ab227509f6137864504fa44e2257c4af1aa509f68ad826f0c7617ac32285f5030e065c0cd819f230e0c4417a842d0576460c7158e3104fa289424e8a2284fb0e9c138827d1b3a36e4210919b81d2474a8c1c63b15a62b4424e8e30a28f0ec405c4daf84c609946f64d8b80ba383c704919b0326460a6c4c0ef22c935c605580af228d35b66c58d891ada05846b84d8982d6058c6c44d8b9b1636bc0b38d72a3c3165c2cf85a1072e0a1a8e3d1c71b2206246c951df80be1a8436d80a50b1a0802337c225014a45c4371466980be099c052869f0cde1b6434d86690dea469c8a882bb05ea0bf42bd8288a3bb06f428b8200a3b746348a851d98f461b628ebc6cd23ab1e8c34451c580be08448e251d380ba02948c78126a3a31f1c38251cf816e0bea8e6c63b239702141c851c98196031c6aa51c78316063c6d751c5806a01aa8e1cdf90a2e392a8e0c7b50d25452e8a58284a1bf17a432190df0f3146fe32b91bd8c86437c3e251bba19a1db28aec4f30bd245743b651b9809e024a8c6d18d0db146de02f91a6a36b1a6c3d98690a36715e45f751a5875a46928c4c3a50752392a396c72f0cf3029433c86a48ceb1b5c36e86690cea1a143969188a3631a7c0524d659aca099c31d91871b6a38247068d59075216946958bf1028e029434d869f0cd219bc34287292313462403751af814a0d5434f91ad8f461ca28d5c24f045546a603d82670c7646a41cf85a51a8e34ac5f8821f050a1bd4334869b0dae02948d381471b6546a631d8dfb1c9a469c1d486dd0cea1cb41aa83590636106c72983b30969469e0de81faa34b01fc8d1c63b07214686014822ea33f017c0fc9151036608bc700519d875238728c9c5550636115c1c3514f8102453a8c0d19322ee456c8c08e02a337037c07491651b69460671a864500f6385c18882f505ee0aec1658187033e065c8c0467381d219ca8ccc06b000604821bcc04906f10a1e14380a4a32f02141d680b8a32738d432286f9030e067c0cd819706220bd415d91928ce719cc05251958f461aca8c9c07f22fa461c8c08e16a32310846ce518184ce36746e58db900ba03a406581212302463e359918d8f461a7a339c6730d411be63229138850f1a8c14386750df1462e0c781911b5146260038354a30f01e403d8db49acb033c0638d64a30b1ecc357516780ba459a8a4c06b014a452434251838842049a8c0cd9d1c6201741d580a4a2ff1e2c360517d839608ba339c6730d6a04828bdc2fd05760bd2880c18f02410a0e141910103f145e63da86bca2ef191c12e826122eb020c0e2822ea2e71ecc39251718f6a1a728b7c6c9035d19b6074805d0cd944ee322913aa2db45243644159810205628b5c5f70bd6019403382d7228545a60558294a2cf03a4052866d8d361a7434f86690cda19bc36486bd0d6606bc0a68493024545960cb9134a2c7048403586af0f661a128b0c1ad020a457e36587b50d5145763e38798a2b7020c11551598f921e063dd8780a2af1b7405286750d45453e31d914ea2ab1a5433786ab0209454e040914ea2a306f40fc514f81ea05728a6c2832297029437a91498f661a6a8a3c04d012545161d38e50a28702cc17d514181560bea89fc0670386081289ec0670386081a3c9c7cd0b5219f633e8792a277035c89cc31105ed44de30490cf8caa433c316436d80960db289ac63b226702040ae50d18c124342898c59f0e0702dc17b46818d021c0a0e6c1cd039e17fa33fc67f0f5d44be09682d6a25b182432b5115a22a1c1233dc7a90cf61c5c180512b8c2e0d3c2125129854a0aca893d0f7005d1a0e3418712a24b071402781eca247185432b512186060b0488fc7130dfb1f1c37e511d822205fa88dc11505651e763ce85e88e971eac3a551198566014c0f651178eba1dac38647578f8e1d5a88ac7c70f49444e33d8701058144463a387518f8e1d42887c293017116b62d68650a21b194c2d387c50f8e1e3a885c62d221312fc1eec7a90f561d9a1eac3d5015a0f72883c615057d441630283e10809440e00b802b068508a604181c50451440636b87b30de943fe39590fd8f161ad287dc0b1016a00ba87cc6430ee21eac3de50f7838e07242ff50f5876e02e2879c0f307fd43c618f8321055e17fa1bcc06306f201ca877c06301ae01ca876c06306e601ca875c3c321d31c94873c7b30e75133e26784c90ca112be6b184571acd0e36042831d071912ae25780b709550db603180d906da01ca1c6c3ad071943961fb83f90bfa438415850e38c860c043dc87bb0e2943860f581e3005d437e3e387b6a1bb180431784f321b71e9c3b7c7bb0edd43662fe85ef032a065c16a50d788ee116a86ac0f301fa05fa869c6010c1214bc2ba90d18c5e1954867c7a5219b1f1c3e250cb81fa055a318c6010c1e18c2864c3f107e600ba863c29f05ca0b6a22cc47709260f9c22c462d8c0218b2862c3bf199d) (ReplayFast.packedGroup 6 0xeac71e84570aaa0e126b7c6e7033603146e646e79bd2002c91c8187015e016c6c88d971b5201e437392351cbe366411781c51b2a083c6c98dad04da46748ab80c7017a35bc6cd519d8a2e368a6c9c00b247236446f48da9015e02dc31d8e5f1b3208bc01683951b4a115c6cb81c51b2a083c91a86e700f2061c02d86490c8a167c2cd85112346455c1328d9b0b76364c6d384d5097a2a228abd15703f5397e0058de91b5248d46cb86e72472364403c8187016e016c1348e5f1b5a167c2cd8511233a07ec36e87610d4602948d1c0c70192366c2dd8da6a33b08446cd879b1b55397e0058d9704d237a46d492352472364403c818700b6397c6d284570aaa364c06280a50d3a1ed439b83849cbf48e46c88079030e02dc057805b0c760e546d18313063a145c6d0836106aa1ca43d1869f014a03146c94de98016067c6edc19d1b3d1e6e05b922c8dcf02bc0d981bd045e3662005c00b1b951b6e0cf8dcc8d5f046420c466d8f761e6c2f441fd8b8e0a6a018c6b3243d002e0fe80311be6191400582bb05ea0c440cf80c52472061c02d8db91c6203a43368de11afe1a143d986af02461084715466da47236e403c80c5030e02dc057805b04964894701866d04d202941d191a31c59002e91c8db9030e002c062805b00f203a490f920d0d5e1ad40af81630f661e2c34286a10db635fc373919c9aff016c107803700d51b9e6bf91b91bc100c60fe80c52472061c02d80311bea002c6dd8e1b01d2487c90686af02be058c3d98e5f1b021a1403691b9006e378a018c1fd006237d21a6c0e900f2376c0a54031a47203140c3805b0c9219146dd807901d200c40af817f030237a40d6804d061e1b34367922f0f461e2c70286890d661a841348123014a1b9c036834d1c711b9e05580af006e378c129809683fb0bf40fe82bb05ea1b9c6f480319cbe48e46dd80e9023a0684062818700b618ec018806d0d0a1ecc3578123083612ac25b91de806302ac0578031006602546c051dfa47236ec062818700b601b434487a30d9a48fc0d74705815e06cc0de87049cbf0d748ef8e3f247236ec074811d034203140c380b70156016c72f81230d5e1ecc364923f035e12dc1eb523f815602bc0b081631b1e360402680949cbf18ec20d84cb095537a691c82bb05ea36ec074811d034203140c3805b0c76057c72f81af0d9a1e8c34486b31bd2048c20d84ab23be48262658e3ea3bf0d8c71c4e5fa4720aec17a8dbb01d204740d08187016e02ac02d863b096e12ac20d81230d5e1ecc3428de906ba38e41b183d71c7d37a6324923903020aec17a811d03421244062805b00da01c401b8211247e386a6edc63b0d7e1af43d187b50d661b2c0918db7835e36c620d84b709551b9e17e81fd05760bd46fa41fd85fa07f46f945858066376a0fed1ed030e002c6d880c500b601e490f86af0d6a1ecc3c586850d421b6c0fe8d7d233a00cc107806a801703141088265001507f602d8187243e1ad43c586db0d5e1ecc34286911b62031405b85851b6e002c035826d000a00dc37381fd0a22167a6dbc0c50156016c1078295053608c472f8db704da1b9c2da8e11049637a272fc079015e06cc002822f1af2376e0b180889b6f01e40c386db016e0804288859f23be1b9e709824b1bd5161602d8187243e1ad43c586e70db61a8403c80c5016e02ac0de8269014a080428882950b3e08c41128e5f0b0a067c7234db1818a061c055805b1b6201e490f86af0d6a1ecc3c586850d421b6c3738db70422083c8ce922f052a0a6c90482311bb637a40de82690b6a089405282010b0a37aa8cec187016e377c0de8269014a08048ce85110b3e389a91fd2091bce067c6f14db7818a061c05b805b001601ac132826904da001401b8ddf03fa48bc288859f1c2536c60629239030e36c4005826504d236dc9178db49b6348e4108820f1b6236da47fc6490bd619142fa807b00ee01f46e38d791c1638248d28421085a135470684bd11fd48f61318e1aa3330e8c1d383911c9546362888206a2c707e46d546b7897a0f22346c2fd053507e605b85250b3d002e02d868d0ec21b740fc800b000a458a346c05b0d1a1adc8cc5145875645120ffd18d03fd37566ea85b51bad370e6e3824b1b8548ee2e38298a47304f48f65237897a45b6052916d036135be9178d6ea46b0e9c6d14e5f84d206f403d86a10db6029410085110b0a167c8a28e5ea467465435f5171802202948b8866a8dd31d843744ddf9bbe45d4700424b838a092a391c7a30e4548c6388872ea45f01fc126822aa45b16d42cd51b5a36a0292915c69d0149439e05283c921ce1a6a354c03500b603140b0806d0d520412914c08322f90c169038304a44f034c14a522582be058c8dc8d7e8497020c125822ca447475c0d65221a3aa1a5290fc0e90241487623b83e70926116a90dc19705ed48668fb82150dc21eb28fbc60123ed485e2c985f30bd6149a90ac2eb04ee0c12909c2e506014846323822f04bd483e3e487078f761c1a906c05b018a062c0d68121232a1b32905c78b0dcd1a663a187110d3136c66d8920981a6094c14a51b980fe034c12991b8a40f1ea438b46798cf21d0a902c1d5056d18be31792038c861e9c3dd87b88dc31e5437052018b76166a33fc67f0e9d47fe1ee84c0a3ef182431747c5a25a47dc3e251fd8f92)) (q (ReplayFast.packedGroup 6 0x31405e80c9069a38748c04d7d9c8e1b6c6d586691c6a09ac0429145032201e402d863b014a1a7c3d187291afa460471c8e5f1bee38fa6bec6db228a01e40c88e471b5638d4135805b014a1a7c3d18729001636448bd8e2e8cd336ac0058669018a031c0648d7d1c3b36446e846699c8e1b6c71a826b1b5645140c8807900b6029434f87a322c619a436c8729010a18ec72f90e71bef0eb41c846699c6a38e46fb86691c39458e36d914500f206447238e3504d6016c052869f0f461b643948dab001636448b1917b9cbe38aa8b1d0e71c99446615d82fa9b23021431d8d90a1cf09ac005805b1bf638fc0de851705f60aec1004d91875a036c6c883949cbf016c1b180850c7612741a983130725391e7018dab0c7602147234a118af215ec8d981451421397627681ec9afb35f48d28e209c9700cc0464e47845e00b41c94669842219a26e9c1891ba5381e1cc805b0636381a712c05b1c0f0d8c1aa4de9a2a21b5c33a8d9f8f66144437a8d9f0b2d36ee052869b0f6636ea6bec0c7017a35f235ec6bd014936ee39d83c49b6f08448ab4dab88ae38b26d0d16b221d3606041822f003e191c041822b045e02e40e28d809b3f16841444d91804202e236dc6db1c61363e8e58e3c8db7115c31d86db1c59360606a826097b7020c117802d0c760ed41ca4705876217cc2f5808322fa166c2cf85b30a551b6e04283b507211af634f91d500dd1ad62cd8e1d0b7639321a6ce431c7e360422b8d908017002c0fcc0c51b9506de9148e0280631a94052400b9c5647b40fc800b245218ec38281b717ba00c40cf8e051c8e39742aa8e3c806318ec38281b717ba397c6d581f9006248e40059229230e061c02d85f30bd636ec71a80a50b0615e435e8bdb17be3894293853901d2171c5d383631b4d06de3828e5f030e016c0db86b5033e1b6c1a68d9e8d6b397c6d581f92472002c9149187030e016c71a8d8f014a09ac35a80e91b31363e6d081b79cbe36ac0fc8143036e067c35a8d8e8e0b392c72f8dab03f248e40059229230e061c02d87050d7a02946db8dbb8c7617ac2fa842d1bd238d235ece5f2472002c9149187030e1a743da86bd029a03a46ce47059c96397c6d581f92472002c9149187030e016c0a48705014a1ad46dbc19f1b5338141358e468d6b002c9148187016e02bc02d863b1c6a09ac6cc8e0f0842115c6f38e0b0d6a0e543c58313063a1cac1a983611c0d1c160c3863b0d361a7c3d987a30d921acc6d08491033e1b6c3828db71bcd368634f87a30d661a6c3d986c91cbe48e40c3805b0342372c6d081ad22f6487a6d0ce5f1b56002c05b80b3015e18ec6d484571b4a0e546dd831d1b41397e6d581f92472002c9149187030e016c08e819b0e0a3814723826b014a1a743da87371cba464c71e4e5da472002c91491871b56061c02d81f91c8e381413580a5016e02cc057863b1c6f0e546dd831d1c6d392e0a281411c4b06dc0cf81f9036e38d40cd800b245218ec2f585f5085a363c6f4c26b1b32383c210858b1a0d363e0db819b001636ac91c9229230e061c02d80a50d3e1e8c3598d9d1bce108471841b782be36ac0fc80312472002c9149187030e016c7028e471b9a09ac0b08163014a363c6c0869d237235c43da8de3046219ac37181b69bcf016c0914ddb884236926e1c555070d36ee34f87a30e520c4c016805b06c246341aa4dab83f20ea471a41f9806202dc057863b0b3616ec0fc83a107360e447294d6f897a439a0fcd2391b7200c405b859b0b76167c288800b03f2061c7228e590336067c1b18dab1cba03a46b74dada3aa1cfa6b7c05b1add00c600580311c3646040fc8e249adf108409190ff06b10e168e68e4a850b10848e941b7801648a47029239230e02dc057805b0c7600dc0db8011044a0c4c2aa91ea8063002c05b80310b361e6a018d239001648a48c381870166016c3228647070a35bc8c085d10b9a1b9c142825b04ba070c8d282050576365c052869f0f4636ec01887049b2f462472883a11ca91c166ed8e42850b16840059229050a1c126cad2291c090a1602d8037042601ac34487a30dee0a141198e048e0b002c382819d1bc6002c05985f70bd6070c16a82048e0b02cc3828de69b271a6c0524d91a34a38f26b7c00b03f238ca1c2c0b7015e18ec8cc800b070a1e6e8c08e288e0b17dc0e182070a6244621c2c3851c511b9e91e8e04870b002c0cd92290c8a0c4417a82bb070a098c7014385a472002c9149187030e016c052869f0f461acc8b1921f1b71002e373819b1bea35bc05b83850b3e1444373819b1bd2002c0c3805b23e637343828e4300f203146c8915704221e6a6c8c3a71c7135be1c286e7033635bc132879b9c361e6c7224d6f8dce066c6fa43858dce066c1c285859c8e09b46fa43858dce066c72386e7033637a47218d6f0dce066c2c283851b2237d46ca8d930422083c6ef4d9583361c126c9c3ab030e016c03c80a50d361ecc37a819b22ae02bc7028e1b045608c42bd82849b231b9c0cd92391b750e16373819b24720e146dd4585a3da0eac6b7818700b601e4052869b0f661a141c285851b8a35fc6e14585875635bc0c3805b00f202941c2869b0f661a44373819b00f202bc702822b245e08c42c28d80870b0eac6b7818700b601e4052869d0f6a1cdc373819b016e02bc31d839100f2) (ReplayFast.packedGroup 6 0xd5c8c09208800f01b4003835286af18ec1a6800b09621914323859b0b3e149426585d4828f089c09f8143069a01e402d85f30bd60d5c71a852f07521b4c6b287290f461a7c0528189028e37246e28517042229121abc227027e18ec1a6800b028612c437d86db07420d5c8e68e5a86af050c09f8227069a18ec00584b508361bec005805b0be617ac2cd859f0b42144429585b31c7e37ec710838b05ee08441ab82fd0d491bee2f985eb0b36167c29585b31bf6099471046db844e04fc1a6863b0016050c25a841b0962016c2f985eb24120bdc2cd859f05fa1684288852b0b660e2c6fd8e2106b60844352c72f05121c4437d438b86260c6c8748e52844f04fc31d834d0016050c25884b7096a106c03c805b07360d8c11392290cd238d48c08e051c3609ac2d283c90e7e1d0c3d187110e521a941ac80a5028e1b6a113c363073604fc31d834d0016050c25884b7096a106c03c805b1bd638d46b28d77028e0294113838a9aef17ac2f9852f1b0635da6f5c36300b619a209fc63b069a002c0a184b1096a01e402d813f239a37ac72c8e351b2e387413590eb014a392472350eb827a06248e38dcd21cf0b2c17d4e498636019c20d800b00b61a7c3d1872906a60d6c1ae83610a22081c00c8025005a375c06d8e49085e0d0a70ed2290c7612c42658e0c9bd704fc005863b069a050c25891cd245212dc25a841b00f2016c1cd83630cd238d46f58e3d1c160bec1358dcf05760b2c0c4919b1b4937ae02d8143069a18ec00584b5083612c425b836307360c6c87583529aeb1cec1e146698736166c2cf85a1029314446ba413f82860d3403c800b00b636c471a83a9029237ac36987290f461a7c0528189027e38746e7413f828636c471a83a900f2002c0a48deb00b60d3436987290f461a7c052813f028e062439287b30d220dfc33490e70066022a369c3a90c76002c25a841b0962016c3698313063643a48e18e5b06b143a631d8395810a0e526f5c26b04da16146f68dfb0106036c3e2d16b01711b4e1d4863b001612d420d84b100b60d6c28b86d28293050c6d88e35075218ec1a6800b096a106c03c805b06c605241c587c50a2e37ac13580a5031237123e2c05b02860d3431d800b096a106c25884b71b6238d41b1814907160ea42f585f30a5e01e43e28d769bd718ec8e18517010a0e546f6802d045d35de1d491b31aeb0d6487483c887170ea431d869f0f461ca41a9835906260e2c8e1414986c6050c6d88e35075217ac2f9852f0c760d3400584b1096e12d420d807900b60c6c1a987250e521ecc3d1873b0d3e0f240a487c5828e02941368df2829316842bd8d76828738ac1a683af1c5e0d341db8e3507660ebc1cb807900b619143238363028609ac0a485d12232460471e8e1b0aaa16945fa81471b751b8e6bb857b17e91456005805b1c3e37e48e182112351089e34f87a30e521a6c3d9873b06c6016c31d831b1c0e0d4c28b841b1bde12ac2d28dea82930d341d98e2d02920d341db8e35028609ac1b183af015a124403c86450c8e15545d6822717de14542bd8bf50b9614fc2a18beb17ee180c3e2422786c62eb42f985eb0a22149c70385390e4e0a643da82310dc6089a0a4d119069a0ecc0058145029235d471e82fb05ee0aec16582fd1b9e48346d24d75872e01e41a683b71c6a050c135805b028e029434f87a30e521a6c3d9873b06c618ec18d8d74a2330d340a183b3223238b41a683b70bd617cc2978e350aaa2fbc28b8df2a2330d341db8e35028609ac1d9839700f2002c02d8147014a1a7c3d187290db237cc0de85171c0e080488c8e3c82870d341db8143228a48a48c08e04a28b0d341db83af0c8a191c0a185d106c638d41d98397016204f42f985eb0a5e1a4c115823103b6051c6bb8d838a2e1b6c6f74d77a3662fc20edcd6500f2016c0ed8e1f1bf208442d2914a9acb099c1368dee8d27016c0348e011bda084428b8d64828706dc1a683b71c6a17cc2f5852f02862efc2c18bbc82870d341cb8079028e05146c18693028648bc7014143869a0edc71a83b3072e35e40a18d769b070d341db8e3507660e5c7058df9028709b40a1469380660c6c04586950d261e8c3da87290e7a360a6ebc067017119a62f985eb1b6214bc6e78dd71b8a155433450e79b8e48bc6b94db18be617ac6d84de59bca166a72fc365078539662cd85bb0b6a396272dc3631c8f132c7294deb896e0f226f2c59f0a4a17526dbc7c90ca536c62cd859f0b6a14aa6c1c05b0c760d8c1a98db107850e4604283b3072135d67038353083612ac25b857b0791076e03c805b014a35d40ed8dee8da7132c6fd41db81061a6c3d986d3045608bc11881b3038a376401b821303b535d618d808300b6029434f87a30e52002c31d85171c0e0d6c20d84b5075e08bc71081b31b6d050e041807900b60294125922f045608bc11881b302861a6c3d9869100f2392c6c1414380f2016c052869d0f6a19ac34d87b30d2235d401b8dab1bf235dc18d81429b57016c28b820f22ad35d634e87b50cd61a6c3d9869100f2016c6f28d75063600cc0a1c1430111361e1d784b49afb002c31d8d7d06c6396c1d784cb096135f6041805b00de00cc01b8d87235637aa36dc6450c8e0eec2d285d10b062fd2334c51717dd0d361a68e308287050c008434d8db6002c6d586691afa))) (q (q (ReplayFast.packedGroup 6 0xe5c10086db0d6a38d41d2838501b602e42c4891e8db708041cb83a1070a36449008d96870b47347294201872e0e6c1cc8384836f051c00590eb036e051c914806704de04fc03c813d0016016c324863b04021f1417b82fb05fa0aec16586db0d6a38d4492826b014a1a7c3d186b31076036c6c880b900fe247c0c085550fe6373c0b18d84924b002c7068dc71b32036c07480b9241a01fc0b18d788db701e402d8e090db609ac052869f0f461acc492483b80b6487c6d347c5840238e236dce5106af0ec47264201836e051c09f8079001618ec10082fb05760b2c1ab8e591c6a20ec07486db1c6212d470e841b04d6474a1abc201028e002c17d82cb057606dc914813f00f2016c1ab8e3510761b6c71883af07663834729826b0f891b6e2f585f5092210b436d483b8402051c00582fb059606dc914813f00f2016c6d38d991b2209ac6d287c5814a245437d869c8db701e431d80e90842341c2c591d286af01e4324863b0bd619142fa83b7076219a426a842d1c1a369c48d80e90842341c11091d2840306dc0a39229027e01e4005805b040239641ab4669876e0ec472b4201836e051c914813f00f2002c02d820106af36a4052869d0f6a1cdc7028e3f1c6a364448a8e3c84030ec471f41b7828e002c8758e2b00160d5c09f807900b618ec1b181b7040219a471a8e3104d612d425880a5096e1a6c21a87b30f8a31f2334c6691c61080610081b7028e002c17d82cb05760bdc1ab83bb245204fc324863b0bd619142fa84910db613542168e351236166c6d0828f123e087c41d42019c720d5c0a39229027e01e402d8201148a36a4052869d0f6a1cdc7028e35122a4792522ce430cd30d8c005805b0c7612d4258841b096e19a2100c357028e48a4033813f00f2016c31d82011b52029434e87b50e6e381471a89151c7a021471b420186c60d5c0a39229027e01e402d859b0b42373424882011add0d5e1ab8e2a924b487c6d146db80f2016c701826b014a1a7c3d186b3243e36721abce29028e002c17d82cb05760bdc17e90eb245204fc03c805b0c760d8c36d8e3506ae38c41d981b704d6029434d869d0d3e1ecc3da87a30d921cdc39486b3024e106c25584b7122a06c46e749158636370a093c353001a0c6c0938da4836f06dc0a3435786c604fc03c805b0bd617d42488915085a09ac052869f0f461ca48c8863b06ad1b6e1db8e310bea38a40a3800b05f60b2c2f583b7085a0eec322864909aa43ac914813f00f2016c31d89150db6029448d82211a42125c683491b8c762f5c24b8bcc8db70ed4714814700160bec16590eb00b61a7c3d186b30db63694074842102451b6e34e87b50e6e04fc03c86da92330a3c04b49158bea17ac21683bb0c8a192426a863b1b8e366425e84211a051b6e18d838086af341c2c18358869b064472142018776192432284bd09aa18ec5eb8d21044238120ffc69f0f461ca47038e3c828f002c1ab81ff072e051c6d88e35075239346c88d96828f0e5c1cd81470db507fe1ab800b22d604fc31d81ff04020d346fd80db1b22480405c8df91c6a020c48f85551bd90d361a68e2a8e5f1554701434d840207fc1ab800b22d604fc31d85f30bd636c471a852f0a2e38bc48d80db017108060ff835700160bdc09f86490c7619141dd814709aa08046e28dfd097a348448a8da10b36348c2bc8e3484030d3400582f7027e18ec2f58645040238d42cd85b51b4218e489b892483ff07fc71542019b96002c17b82fd1c6201e402d826d246d07fe0ff81891b9507fe1008e3503fe37ca1c5cdc50776192431d864509aa37f425e8d210b06347a0ffc00b06ae0bec15d82f705fa01e402d826d0a2e02940ff869b041e1ecc6e58de10d9248940d642018762080471741ff83fe0292100c3b7069a0804715434d8322374a100cdf3076e38c41ab83b50162002c17b8079040209a41c58e2d06360d34703438b8a22165c2da828f045638421a6c13f00f20d32100c36300160bec15d805b014a1a6c34f87b30f461cec39486d9071638940078200871715d428885971baa168435b435786ae38fc06d813f00160e2c9008e391c6a37d431d85f30bd6145c2978919123602e21c5c3571c7e37d409f863b0be617ac1d88e390a5e38d428b8d290af234ac2e38e4486af0d5c1cb839b073e36c472843579bea0d5c09f800b0c761cbc25a84b11b62106c25b8e351c7218ec2f985eb06c60e2c28b852f0e4a34a43d987c58af21cec1e4472f827e01e41db83b31c7238d471e851706360d3470346fb8f6a1cda37cc08301710e2e02d836307151b6e1ce8e4e8da7016c052869b0f661a14037800522ad1a9614880b886af38e409f807900b618ec2f985eb07360d8c1ab8db10b0a14bc7218df51c6a064428b80a51a521a6c34f85790f661e8c39d87290792125c1c5c35306b20c4c18d90e9238639521abc363073604fc03c805b0c7617cc2f58e431bea06441ab8e350b0a14bc28b80a51a521a6c34f85790f661e8c39d87290792125c1ac4357873604fc03c83b51c7a0c6c1a68e070a22165c2da8e44869b1c9c3da87370701001e02d8006827f002c1a6813f0176031405e80c91b9a35cc03f8dd1075e1f12113c00b0df104fe09f8e2a828f18ec25a85f70bd60bec21582d6828702948c78122827f0d3431d800b028612c409f8227028e) (ReplayFast.packedGroup 6 0x38a409982fb016e0bd40db915b051e166c28a8e3506ae38a409982fb033e0e120dbc1330b2a0d340db8e2905f618ec5be8283008a067c8a1914100e62a343348e350a2a34a40fa838b06ee37ea28ac5f30bd614ba0dbd1ed1c5204cc0db434d8b2a47b4714813305f6067c324863b03020d3428a858513f90d3600584af0699165609982830b2a191c334c0451c520bec05b80af05ea450448c859a8c8f1cbc71a45959b7204cc3248e290302145417d8283016e0bd431d8e030aaa38d42cd828f0b0a267c10f89748b0b04e46b645159c5206de17d819f036d0e160db8db882670a0c2f585f702660b5a145c63b05161b8c0a28a11142904ce2fb813305650a2e145857b1a510d5e2bc828a869b002c6aa91ed0c9218ec0c08d4f02c627f2165c7b30d750a2603b80c1047a00f4044428581c20482141c00b1ab9089e0e181ec8443002c6b4420180c6012403940a58d4202920ffc421195d07e68da808c83b7002c6af41b788ae38c20aec78b0d59052616b91828017002c8f64147a2e61a1209fc08123420572093c05b00fa1cb4703400b83f2051c113800a8147087c546400b9c72002c1cb863b0742363a005c147027e06dc0ed800b1c6a46040a4863b0be617ac54685830a5e2a2a005c1db036e028c0a3800b05f607fc1318201024e44e47194127857601e46fd82cb024e369c1ab866901d2063c1424201836e07fc131800b03b60bec15d82f705fa028c03c805b0422454436e86d70ec21ecc35186f5014a0a240c885a10cd2166a0ffc00b03b606dc051814703fe0ec489c8d811c2107fe00582fb05760bdc17e805b1c1a020c8be915b045e37ec11881b30422099414141db9c72088410080a303fe01e402d814703b648a437380a50d3a1ed439b813f0c7638fc71a89151c7a08ae0428df6844336540ed42018146076c71f83b10b3e149472241db9c7207fc03c805b03b61614052869f0f461b640db82011bea38d41088517234d08062f581db0be614bc2c281ff036e04fc03c805b0c7637d47028e350422020c28b8d2922ae06cc2bc822d0462452a0edc1db03ff06246e641db83fe076c0a3923d036e01e402d80a51bea1a7c3d186d90762016c10891a70a2216542d98e4483ff076c3828e0483b7028c71f41b7828e385a051c201014505261088df2814738ac1dd8147027e18ec2f985eb0c8a191c0ed85d10146460471a852f03fe0a2c6f785170af234a2051c3bb028e191432381db0ba2028c1b1813f0016016c31d8e1b036e0d3471a84b5096216940ff841b096e05220dbc1db044248a46d48147036e386a110c3bb028e191432381db0ba204fc2f985eb0a5e38d470d81ff8b4a0a2a0edc0a306c60eec0a3813f0c76191432385750b36167c2ea85390a6214dc63d8c810c064342093c6450c8e3792051c3bb028e04fc31d86450c8e028c91481272302174470d81db069a38d470283b30b4a38f42aa8d2c83b7051c0519229024e460470d8da9036f0d8c03c805b014a1a6c3d9873b1c6a16941e241278146002c1db8127069a439c8c54127876a0edc051922906c6051c09f800b00b618ec2f585f5036e0bdc17d82fd05760b2c21681db024e098c0ff8d0704422f32093c363028e01e402d80a50d3e1e8c39486b3024e07fc71883851bb507fe71184211b35076e7078e0b1b320c6c6c584210d7248c41a941b7876a0edc1b1814700f2016c0db923d014a1a6c0ff87b30a221cec2cb85a10792390c34f87a30e520d8c02d8e3d0636125c1a941b79b2a028e1b183bb028e04fc09e863b0be617ac32286470146174429781db036e064471a828b0b4a386c6f78e230456145c1d98d290aaa1452145c63b1a5a160c695422b80b637bc6ef86b50a2e083c33a41b7828e028c0ed80790016016c05281b70d3e1e8c36c822b05f638d415d91dd1be508ae0a380a303b60d8c70d8df500f2084436985171c69076e6b28e34836f051c058813d07760d8c051828b045608bc118802d00f2016c052869b0f661a140db86890772076c6ff82111af91a2631d8392851717ac2f9852f0c8a191c2e886931c2506de6f78ddf1c4e06d46d540a386c6051c005805b076e06dc0518191069a37f471182f705f6084417e82bb051637a4707428b816208bc11581b304620a0a0dbc3b7028e01e4005805b036e0bec15d828b1bfa388c1088265014a476c35e428b828e0a2c10d86891b5e09a46f746898516002c0db82f705fa0ed40a38e171c5a0e1603c805b014a1a7c3d187290d3a1ed439b869b0f661cec1b1813f0636381c1c383530a22106c2cb91e10b42087c1e484b712350a2e00581b705ee0bf41da80b106c6051c03c805b070a08bc11581b3038a08c435e86db04ca37e46ec8037042601bc34286890f661e8c39286f71c0e0a2c28891e88db7051c03c805b1bde387c6ef831b006e083c03786850f661c943338353002210840718d9b026a363235ec0b106c6002c17b82fd070a08ac11883b500b6029434f87a30e521b6435a91e1229a14441088e071bf11ad600582fb057602c46f78ddf041e467a1c2c05b1c0237b41328211014a1b4c6cf869a836f02c41b1814700f2016c0db8e05045e07146fa8e1b1bc6099410880370d7906de1da8363028e01e402d923d014a1a6c0ff87b30a221cec2cb85a10789051e09f800b0c7609bc0a38067036e)) (q (ReplayFast.packedGroup 6 0x1b8c3754e35846e358a718c7290dad38b624381829c5703ec8994e278cd61a1a0a1c05d0285389602b802e9c4713a4710c6250bfd387e056859a9c3b065407a81309c37034c04b4d9b9b3618c2709d0cd0ca538463c986549c1b07d48064e0993360bb45c94e058dea380e26c84f29c030f842034dff8eda37f686691e69bf719046fac3e11be937e626c915c9bef1ca43e74df5a3ce101c3a587ca9bdf19743284489891219426f6c6210a7a37ae32c86389bd30fd42364de781de05526f2c5790ca9378e17282de9bc31964328434b8ade17521a0c34100360d2a6efc6bd0cfa16aa6edc051063a0d0a6ecc5fb0a19375638886d69ba71e9c8fb4d7d8aca35f26e8c7490ede13c42f184049b9f12742304dab8ac636aa6e6c3ef0831372e0f382b69b9314fc283412d825a189c2164dc7892e13022aec6bd0e0a15726e2c5f90a12141c02b831f0685370e15282b49b73189c09682d49b5f12442364dab8af2156a6d4c65f0ca1369e331830c9b4b1d2424b8d818eca12fa22ec49508b91d9e6c087669b471c446d0c7af0c59367e3a584069b3b18243168d9b8f4a433432b4d978cc219426cac7650ece1d243d484070bbe18b26c9c27f0b55364627384e5005d360e23f8d829b1f0fbc2354d6d88f235b26c6d2070605362e08c82b69b0b09ec1224d7d80fa01ec6be47838f521e0a6c1c07900ee0bb40d581728eb748743ad8d818f5218b26bec4db0ab935de33186509ae70a7c1714d6d87c6117a6b5c07d074a1cb23dfc1ad0f7e02226b4c0510129359e1aa814700dd35960b580889ac7030401f81f89ac3122c0c24d5f80720d841aa8d5d828e01b26adc19501ea05526acc0890f7e06ba6abc0fb02a9355606b804b21d9354e281836f068935460f682a70565353e061803f011934a6024837b00e5348e0cf84b29a3f347c1ce83a72161347e85f839b2165341e03f81829a0712343284bd786420d0a12bc257012d2f3605582f296fb034c3f94a8d854a0ac2545c299148b198418641fd81b607f250ac39d0e592846032819b01711ede01983650f6d249634786db0791247e88f83009237013404b49198b6a0a6248ac04501291ede3db806c8b9317242e0865091ff09ac8d847f3809e1fca41dc04d01291fce12980968f8f067c87a47c5862a0d4a3e1c19b00ca451a3e0c1af01161efe8e086ca8f7b0c841a343578066058c1ab47bb876e16723dccdad07851a9e35381048f6f1a1c8e0808a8f6b00cc03547b3824643f433845c38b8616f432847ab81560bda3d1c2590ca11e8606a817b01291e7e8e886c08f3b43dc0f646a7a30a1a9a3ccc72d22dd1e56091923302991e3615d91d28f1747540374785879e17523bfc5690da51df628183468ef71c8435a47798d4e04123b9c0e903121a5434b91950d9e04840d682bb05fa0bca3b8d155011117a615f86810bd11dae06a80968ed3190c38e830286430c8418f85fe85b3064439642d185a217c416c47638322459a0fcc07703f11d8602f9156824f0e84093467580c219d23aec0c91cbd1ade1ce86b68eab124447f46a981c61aa2142c18b05091d4e0c58de68e9f0e6c712474580ee392a257c00b095d01be02d806e80d7016c035406d80b601b2038c05b00e113d630184f489ef180c27b408d80ee0232112c07b0449053603c814c86ab01841aa408980ee02221c1c07d07050d4e030835286b701841ad435980c20d620fdc05f03f5048e02e8122824b0174092412180ba04821c0c07d0701022e03b808a88131814204440d8c0a1032205c6050815101e3028406870f01f41c344058c0a101227cc60309f113c630184f089e7180c27947438f561e7239bc7ab0ef51cd63d587528e671eac39947018f561c02397c7ab0ee11b4e3dd86d28ddb1eec37646ab8f461aaa396c7b31b25199e3d986668e3f1ecc39a471d8e3e1c72387c71f0e1d1bce38f86f28d8f1c7c36347298ed61da2392c76b0eb91c863b587548e231dac3a746c58ed61b12382c7950f091bde3ca877c8deb1e543b946778f8e19da377c7c70efd1b9e3e3877887d71c441f546e38e221e3236ec7110ec51b6e38887428d9f1e2c367466b8f6a19aa36cc7b50e411b563da86d48c871f0c32146d78f82190a369c7b90c851b063db86428d7b1efc32146bb8f7a190a2f4c7a10bd11ad63cf85e88cef1e642f443eb8e8a0faa008c677002119c633880108cd719ac00846678cce00421abc0c500b60d5a359c0e90d5b017488046a3891a44720a5c1890295026e03f809a812f01fc04b420580ce08121c7c085071d0e4e04283928413019c104420780ce081a105c067041508b6041822c88db18ec236446f8c7611ba238c63b08e111ae31d846a82630194098409580fe0252049c07f0125026603f809880e7018c03946a18102432a0abc08102ad0556040815482b702040ad44738c7611ca099c37f026508be041822e8d3f0124877437981b20de234ec00b1ad51a6e0058d668d27002c6b1468980163582334c00b1ab5191e0058d588b2b002c6ab45858016354228ac00b1a9d0e2e0058d52870b1b340d64357a44601aa0a5c07901c605840a5434d8f2a1bba145c0c7238906de90586c08293193418541339c5217dc2f58133229e0522099ce290c9204cc17d82f5016e06dc917915b03020a3c2cd8e350a2a0d3414591ec869b) (ReplayFast.packedGroup 6 0x20d622688b4901b15bc283474ba43e03fc226874b115e229421e892d11511d2e3a5853d0a66487c07f906f087a203441a88e7077e23c241ad06f12160efc72f480da0de0d9479d474b8e96203429b88d8906715b48be480d887a487c07f844d0e96444440688b31276240491088e8901b487c21e80ff0cba11343a59111101a229445d88a9116a11f491183e1080e201c415874d0ada0764702480da43e10f407f906f0cba11343a591110042004c1a38063003e20d447688e511e20d3c911880d03da20cc0ec8ff706ca3a4a41ac65d121611f4196840d0e9a1d1c37a87512446233426c84f10ada20d41f0912aa4470a3c1885111915e239c4938931087a0cb429b8e5f91fa24ac1f0912b222210223a5c021002641bc90f844d068e03fc031874b115e239c493843d065a15a447e83e108121d343a386f50ea213c472f83631d691d2e22680ff077e2294459843d0c0a11f42b488a91c021d2c6fd86ba921724c44a2890b244311f41f0912b2222380290fc06300ca04ea79dd06f00c60d7c75b4e719ce20d8c1b28f3a9ce3018c739835f1ce1487623b91bea41b0cbc335520b86c60d9483552098c42462a903c5730ca148062a0853d100e0efc40e51f58c42470a6afc3151abd3f867f082132015187e05a80b30c3e12ca8f9c0631d7547ae05a80a907ad41be226843d016a02cc03384b3202e450c83780b3016a12cc842867520f2145c846506fa28602d4059844d088e10f425980b501520084009908507b614dc29e88b511da24ec1a3832d20dd450e8f580b3016a10f4259914305f241928a1d1eb228647b632e830ca3d702cc033806505a218848c582f6a3d3448c8f2c30123c31c743e851df891a0d0a8eec4870ca1476e0f38294a3a73a441068eaea39b08441078fe4a38f15cc0f391c59bb20ac28e1c06700ca0a9416b51bd80ce46d6271852aa367018c75b820f1fd546ae0318eb7042241128b7c6170ef644aa33ac0b5015245ba003c68b0e560d8c00341fb8cea07ea890c18f224146a624381848f170f0c3c5873ea34f02b42cf446788ce44ca8d2c1cd0409174e19285fe8b9f173c32585d2a34705dc6f34795831e03a40b08794a3430344039519f9b1a47da8cec3b5064a0e3a8cdc13d05b946661f691938c4e17fa8c8c32d2303136c27850738916135280ec56908fa37d61968dd0925b11f46fa491b8c9e060448d817e920b138c8c048638552043415b484f866e0cf4017481b8ada0bac0ec82770491206678d80b1015e218c40d881905f6167c2bd90689037206c42748dda0e63b041b0907c9037237440d80b1015e10f4482844b05f612cc4968947892e419246ecf1b1dba23724a1ce97201e0d8480848dd83ea3c6c40d88dd1036009410280af05f618d480e48dd9e42462c226854890c73c8446e485d8b06146a40dcf1b1e42206c76e8546903f400c80985552035206e01282051e363c8440d8863103e463c4a3481b9e363c8442e88190162206c2cc8577211d217678d8f2101620214041885d206e420c2cc89430aaa423a42ecf1b1e4202c42cc8025040a463c847857710b9463e0fa9018a31b18748c5c65d0c71462613581428c5f180423f862e9e373c6c43551818a6a141a78fc47d0c0a3c7a8b1c5090bf60ac278dcf1b22c6238a8bec1d909f145ee07f840686af06241ab51638cba458a8b7c5b307b545ae2fe82b2a2cf18343174f1b9e3623243319163815e0bec186515d8d6a44e63888404a1eb15bc3284f1b9e3643d43f34f1f853e1f7278dc83108fe0b9c3008f1b2272374e3698dd29e370b9c30086310f4e45443694edb9e3e3c6c0b18edaa2af455c3214edd80fe020c2b98edc9e4301fc041828f1e41446603f8081091a04640c1446f816202bc0428081223212cc237515589b613ca8a8c56711a945361f18406a1db0214040848507de11c2868c64f03010bce1798023015e4344098451f8a3e17fa868c43d11c53c862b8825c9e3b1c143854edd83ce097a72dd1bd0ca91f761738e5a85e70bcc3ee80af0fc70bec3ecc64d06190bce42787dd08ea193c30090f510d6047403f8083053e183c17987e305ca0b0437f87010e0e1b4c38b90c7060209bc11c825d0fb10bce05782f300fe434242bcedd1e391f7609a90f5023a43b442b8eed0fb9215e435813522a2008c0578131223221ac08e915510ad3bb6307914c9dbb3b7479081671dd9444e88987ca9e3b3c747b951578e1e44ea8aac60f053e45328a8c14500fe02047b88ee302d63c6a8a6c2c10c5a1a0634087b0a28f1a7c18851458e221ebc318479f828a1e7c16e51398ace217288fc49508b54466042808107ea11c23a2c03300da48843a2510180fe02042458180a1eb01fc04090ef821e05f233fc67f080d43b614e82b28e871d0c3e550eb814e0a6235ec67d0d79367e6cf86ba9bab375420250e78c0218ba78ecf1d02d63b9276ec16102c63b72868d0d11e02058c7df50d181023e1a0e5c1cb040d432e02880969cbf17742f184249cb7159c10f86c123a20b6a72cc1d103a617fa72bc07b04c647d272ac0e90285394e03e83a30e593946069824d012d393e0cb81549c9b184432a4e4b8ad2380a724c4f91c8f436c31644f789b613da722c0570f79390e300863105d6480a71fc5a91c7b19f43d64d5d9aba0d4a71cd1fd08b538de019808a8dc7)))) (q (q (q (ReplayFast.packedGroup 6 0x25a33ac4250e423682018c74b0061187e1368269207917d61078fe6836b05ac0da45bd80f606f433541b5817e022a02cc16b0f8100c605a85f501520d7430f83db0b7a23f40da806700ca018c02c8013050639bc75b8e971cf63ad41d38ebf0326108418a86750b8e2374757851706b648c40188e690f42170a30fc5bd11fa018c75b8eb506be3aea018c07704ca030401845f58bea16f40318e8a8beb1fd42de88fd036a0d74031818d05063adc75a83a71d7e0d7c18a8ebb09a220d430f85f51cd1187e05a80a900c6016403b80bf0062187c1ec483580c63adc0328e7b08420e9c05a923106b6144428b88911d8117d626980b5015220d41ec44af892202d4059806500c6008400e85f50bd618ec2c290e9226a10b421084af11f522462d9859c8feb16f447e835d00ce018c74e8e9b06be3a8475284d109a6018c03385950fea19422dec5bd126a359c26984d11121359e05a893501520d741eb49359ce20d9449a90768b7b39c41b288fd06ba02d40548d670b7a389a046c23d011939c649a88fd20d5384e2718506926b384c49a836306c223f40da835d016a02a403380651ace3d9c80783d91022171c8214e1386c623f41ae80b5015210e41eb8d66926b23f4713492b8cfa1c742d4863f060119e633c83c6924f087c863490b8af63932090c0c5024123f61ae802100260d0c20a921e91db1834316412181d20482408c421042220423b0c1bd0ec1239e13491b69123002c328483580261dac409c5710ca1070603188e70cd106d60da80630382204c2658ebc902706d40e0881306ba018c41a835f0886224475a48e7816a019c031802121d204ce0998692906b07048f94813838223b23bec479229907060da877d03811fd605a80a90b7b16f41ec477d86c20d941948d67099641e20e0c1b506ba070426584431122482c83643c19f8a0d8c7e141dd9f9e0d8c7e841c1a0f20d741b1908509a2110c00580b50152224485785c307b106d60e081b5001e24d40ee83c112560d3c30588fd0c5a1e9c3a4877d06c210cc473840d0902043c3fa477d836a003c49a83c11256182c31687a5219a077403380631d2e145c32943c183ba06d4007893503820d74033802100261df41e08415089e0d1c31184fb21a5104e2ba9136878306d40e081dd0efa0f0441a835d016a02a40318eb506be3aec1ed8531124e0cb420988e68efb0f040318ebe8783003c1ae80b50152008400983630782389c843841507b6113c485834687830d8c1ae80b50152019c01080130efa10541a383c10a620f6c4099015041e3fba3bec36106c60d7405a80a90efa0f6c6b3477d80ce204c6b3900f0b8e1df236ac62d1c261e920eec6d506ba018c75b920b03b923b60318eb68dab06d436a835d00ce404483d83c12366204a36ac115038306d41ae806700c6008400981c11e5639cc36a8f411ce23d1447683450a063c8c79248ed83821b547a08e7106ba3cd236ac1c11e86132c0da81c11e8a018c73980671e560d7405a80a907b6171c7938f3083830d7405a80a903820d8c36a8f491e96132c1eb46d583820d8c0da835d0daa47ac4768f469e4f084440948ed86ba0d841b18f3d016a02cc7968f2711da0f02796c0671e5a3c8e10788128dab0d740e0836106c6019c01080131e76132c7968f3d1e46031422183c1068e3c9c27686d49e773cfc79ac0210026110c1a1412182c604820e0c0631cdd06fe0e081bf0ced397e31686770f49002639591ad21fa46c40048122836b12dc0da493189b6159427948e989c61422209c4130b8506d649888e900c606d475d452d8a9e1534271850c8a5314b42f685289cab062c7b64e0580664522498c1b506ba02d4054893107ae3cda498c93106ba003c22784151c09389e838836120f538161ae81b523d6359e83b893b86c241b2498c1b506ba019c0108013086607741b088e9202a3f148369087018a0d1c1e084ed1fde1b5601b86d491d30d748f5477d8422410a1e0c02100261df20eed1eb20ed06d61ae806700c6008400983c111d23adc808920b20f61d2c79a8415068e13b428191b31fd600dc6bf81b503b91d2e03180650e95048603b803301161a5434891d5232a1cb403581f302411b560da820f1afe077634386d503b9242e298862323792406304865291e311a425848ed886612ca474c363016a02cc03188e909663af2474c35d11d20d7c1b180631d6923a621988908d5f123435748d986360e02466c18f1ca922460108013068521fe2428650906b02d405980630c7612c434d461f84da099476085b51d5d003e837861f2286003c41a844706ba02a403380630042004c43f8eb72022482c1a3853d24020a6c8d5487f86ba02a403380630042004c1b1835f1d2e3ad41a3853d2402140c14d91d2906b0d7403180210026111c21e88fd10fe14dc29e883490ff204c44880a900c624c414d827f1d5e0d8c822483592560d1c1a786b5a4163ada007d1f5119a450c226843d1152186c22388a507c2181445788d90fa641bc033806500c601640108013100e003c29b853d106a22cc1a381f509b2404474b8f5d201e0d44064811f0d6a00e41508e2700d9003e30f91f5089a201c43f80b301520a6c45d827f05f24102002c00f000a359a46cc47d00ca018c3888e010e9703fc09d461f888e19743a586390c3e422a466c44d1091) (ReplayFast.packedGroup 6 0x289296ec84f0a0d4b6e2bc91ea98e3184463852d984ee47a296bc64b062136de3698db6a5ab0ecc1c752d38c1a368c882523789c648da6e4c56f1b914b462b7923ca59715bc287526fa4de4b2a967cca90ace2bb2966c019005a0d0a965cca308ee3282710c4e31c414b26660856715e1447e1f1911ea58f332c2b38af2a58b09e471f52c384ee0c02960c47d08194afe1d98d80a57b034c14c52bb815a12b295cc0a9005d341e0408d06a56f02b414c515f88ee2d5a083c10722be06ba6c0c31d071d11662498d8108b142ae85585670ac62bea339c05d0ce54ad695a8d2d0ace2c2a95ac5630ad62c22955d2ab0ace158c59052b399ba159c57e52b18ace158c55751e5a3ca195271fce3f23ed4abe24b86d4a55b184c32a52ab9a9a15ac58f50aba156336a954c47f13bd4a9e18e8392a15715ac57c4ed7a15642dc1b08ed6a54b11dc66052a388fe11dc4fe52a18aea173294fca0b0ada25ea94eccc508ee333a94dc62509d617fa94cc49d092a34324aec47712b94a5e4d9847713694a562b784e30a62141a949c6230bfd4a462b2856712ed4a3e4f1847f199d4a3618191e1224545f63188d8d0f4a12ec8be528b998e11fc4ed5289982211fc4d65287890a0fbc02b805308314a1613b90e2a2b3160c2ab91591c99497e2b7925ea507159465250afa15e08b2798c5711e6119ee33d862ca50315d413785d0a21344248fb527f8aca391c8c0527d8ada1b4a93dc3e122730cb46b291390ee949e61f08d08a4ef08142975275865a3172857c4e7215d49ce2c186110ca549c60ec90dca4df11e423e8cbaa4db0ed42e5526b892e194a934c4d90c16437228cc4df0b061462930c57524c1463e8f291ea8e431ca439087110c260f8424b918ea4cf189416b4dd58c0a3752932c5370c71498e027809aa4c309bc2e745d38646174a58ec5571639497e32c853d0b954976298923d0a523d0c89f52558aca49522abc4df0b06155a92dc0db052949661e785caa4af33442b68af8a4ab159c57a52538a1a142429f8342a4a300c4424524fa49e274c23f8ca2a49f11f424089d8a49b013c04a524b83561da2924c26f04b5491e2b28c12a48b159466352438aca3352920c0d5012948fe2b289daa47b138c2988508a4770eb41da85d0a4730eb41c752378c46149a457c031115d48d687c84f2a46705144e5522f8c2612748df522d9bee12fa3b3c767098122f601888bca39302dc8e44d818eb23602912c5691ba548869078656a4030fdc0174305860a18b28f5c6150ca9397e26f860b1cbd445e88b8d6ca3a71c443ba41d3864a0c7428341c583a6071428451c9845e00b41ca51bd91fa1f2a8dbc57b226d384e2998e12a3671e442d351ab8c2215ec32951a19c9616a4106851aa323036c14d4fb7a08e3edc25e9048992b15e42c18c949a7315e42c18d38a31f1014212835f097d0fe61fc85fea30f12546ce517da19a448a8a6c9611412463c4c751438aca310a895c65f09a9444600f822e87bb13141ee91f68a330d3c28c455f89be160c2af50af838a1432853c32d22093d167a28c98a0df06ac6c6cd8d0c613cc61478f309c6306ac7184dcf89b6373a796c60921cd373e30490dc8fcb00c43f247838f0636aa452c03111491576301855c8bcb18440fa85e49b83158c2b28a0c97cb160c5f24dbf8ac6159469a4dbd8af244da6dad20f0ca915762b284db0ab936ce6a685691a851e2e064878a9b3718546cd4d5380ae354a6acc0bf1ab11f061da838e80b302fc02c40078192001a093c0c9024d10a63068428811b0eec3e0403d807a02322dec05f0b7935962b2919097b7036c91d48f1807635923dbc3e71b9d117623b845c8f0b197c3c2478d81861eda35bc0cd0d6d1d5608e87548d370e647964693833223c20dac03b03691616330922289ef159427b44af88fa380212bc0d504ad0a1602e8284871701e403e8dbf1b7a01ec6da92291b662f6c6e085f30bd641ba0acc63b02b2065c71441c1803e08bc00e80b3226a461c03280630b0a0e2c0748689004218ec05a83950d260e840e080670b2a0994257869b096a106c0c78e2923921e3417d44678332119a792c5211e4942160879128a10301148d0425184a2420404b80190459001628b8004a10302b4116802d071d41be28b852f119d410e3768244a06b07642b68e029fef070c1044fe78ad213c27f0c5ab1c7a47da2ccc5fd05ad026606a809883f70ed42cc4005800a07ea7e8c3b7033e12c2704ce0905ca0ba44d74f6785ca0ba44d84f4788f23d1a7a5d083211e155481b4f499e923d2c2b48cd09e97336c7a4c5630aca334a214c3e108513d1e24089d68f830d8c3e04f458af615e46494f438c4a138c2934f41865a295a233c0fd08cd245606889149e7f07140f64f3d87de11b20fcc0c3073e07e279dc5ff06423cd6275802e8dab182436a4f318cc21742796c317070117d67f082110be923c61d988f09e57122c793c65f102517962bd86550f961c0439b82bf0bca146a792c5ed0be617e4791c1cd040d3a9603c80e9031e45c2739c35f1dad39c623c83e30809016601d80589c6338c42624e6f88d2055a713c4cb096536860c580cb02851efe05f87be9acf0ffc2ff49358922367247ec7a923ed20d684690810aaa40d2269c4d309a219423fac1930842048a3e0d0a706ca42e23d0c0a90026)) (q (ReplayFast.packedGroup 6 0x15bc0a7929516792cee8fb87a70e0e4cfc0878d9d02fe2cec09e913722760b9c8f44b69a3ee367489b87a70f621c1c38e82490c820c0c25d8be522762da2124c6011c720bac1248dd32586159c11c82df148d38e630092fb05ca44ec16f8dd30aa22ab259ec01b00561dac04b80ab01a6469c89985d10c9a4c8259dcb3b092a2cf26dac4bd21223b0c1b0909487830f047454cef99de17ec0f392f0989b121c6264cef8ade053c9944c4d87fa054c62692d508e13136243933108da0e3c0a990fa98834c3c93c8cee97e7145c6af4b41a476472a52eca59125a29720a8c5d5168217320a7c56f029e48f429881510cbe079c9a58bf2986f17c41528b0da34a14aa0a8cb0d04624d2c0a784e30a6215bc91e805100fe31342468339082a103c86580a9015602b406985cf0baa15d43228d8102fe04f40a8802f26a2054c2ff8e210c0e188c867929d1b6a30dc71c8c409b6b4ccc17386551b6a1f2410f87071ec519ee87093510cf52c360a784e30a6215bc91e805100fe31342468339082a103c7dc934b219602a405580ad01a6173c2ea85750c8a36040bf813d02a200bc9a881530bfe388430390cf15ba2b2458a92b3161a4a7455882e50bb1054601481c722663cec0a88fec9f733ee40a7504f8c4a0aac2ff4fb98ade079c91e4c4d829e113c31184e30a6215bc91e81e3210a08142954bf3a44e175233dc10b0565053e0a7823100a2386c0a7823100a24d2c8e68c4c84930bac33d83010e2a1c4c3768707219a092499e856717e63d8e89d8b8a8cf70bac33d4c4da6b6173a615cc4d18553cbe01a806c828740ac8278f631e5e3ee4828905300f609ac1cc80e10316050a8e6c503268131365a18c49173e3c7c6264d099a123a448e68fdc9fdb0fbc99840a385be4b0c051414f80a2053c70d8feca6bb189c1fc4fed9fda053c9a585cf00a24d6e8d38096a6b314242fd84e509ce0adc9a6c10b005d3fb60a7805100fe140c7f68ddb219602a49a94fed8a06053c028807f0ade3fb49a9934ca6a30a9c154802ea69b4d2c02890cb0156469c2e8864d269a0d0c881831f266244cc990534d89220ab66ce8afc85570aac156534b80a21daa97dcac30b062b128f4d2fb15b1397e3008e5ea2630fd49984eaf962a12545864d09a6963aba0a8c4ab07de05425a0c3b107ad0ab6156802e915f0ebc1eb414f83ce053a456d1311c510546255848708e2054425983b7075e173a0a7c05100fe053c6ed831d1b0202d49a845b9892e34220d0c4912661053e02885b9011e01fc2b7934d04b606842468339022210cc5a086510b92171428485f909ce36a48f4849107724cc40a78031115a1254457414f805e02e40a7817ea3d347a46ce88bca3d300bc84584ab02a611c25a0ce29243605fa0d0c56f269a096c13780510b7242041a1802d09ca081c28485c70b8a04cc6d4865102f201441a1831f0042023c03f8b4109220ee40d080b8968342145a08d9d16c62f0c17291e8a6af311c2c18c44a6ab0b9432b920f05bd4d36888805100fe4d349a9c33926a304449a74db59b6a4cca9a7c863056e0a9c017534d80a20d0c5fbc02d045d2d066ce8c1a967f2d042c18b3e97372e742c18b9a97cb2f945f34bf397ee160c5f9534b8426083474b534985ca36329a3c1190571477e0a8817e8b7315bc9a3825b0b6a16e428485f309ca477c32853478ade167c11780b7005a071417b8e29068616c4681504b9d7e412c9a2c211203136a62458da8a687079c130512f8c4e44ba0d0c44f0256068499f82f4a683043c15c533f825a113a6dac2e51b6a0b7a99ed1eb0caa18445c34eafa00e47347575333a6662f8299dc7010f9503c607880f30bfd4c6e304931aa67314cc30e852aa66f12340c25335a26605f2999ce3917a94cc6243846aa20f0a7c0fa9106a65f09fc8f44d3b952a07d469d532d84fe201a995c3fd08d94ca60f3850ca64f0cb487c4fed806220aa7f1cfe31fea15547f6532588f23302991c3e307c230b2990c10f02fd4b8e97186c0a63f184c8f88652a63b1d248bd531b8c2618545bb5319a3c2195271cc613093a0f9c71c8652a62f02b425a5315998a11e4656512b892244aa989c32d18c14c461968c54a61f0f8c1f38ce4a50b0bac942455989be15625bcc60122cd176624a861522461f248df87590bb2435a5b4cb6908f22de2986c661221e0c42985c6230bfe3cd62748f34a5374a6c01753098c1e49c2983c02d03d947c68f884269e77188c79d527189b6159493851bda37a479a96cc2eb25b1436e2b290da8ef3199c3bc53058dda1c528fec3f71c45447e23e8495223e47f489146998d320f0a8aac67f23ed436e31690db22a948163b7874922aa48142035303865a315a8c7c579231d4c0630983e7093a38e432b52658cb21884932520581fe481297fc053044d4bf60ea82b0a5f7160c56b52f989b6156287cd0f9230146ce12386f30eed186680e91b28aef137c30c857703ea146a97bc3b30959495e01683fe858b017c1628846a4ab495492b52f5a3a613e2979c0ad09654bc608782b68eb718343ad52ef816e0f5a976c3f721c13f8613f8fe08f2f1e5c25f52eb84fe2b2a962c56b0af64b12528c27b04f22942974c2790b514b9e1fb85fea5cb15e471f52e38eae116a970c11703d60ada6d2cda522094b7e24b91aa8f2f1ca43cb4a2584fe) (ReplayFast.packedGroup 6 0x16aa9adc03726b54d8601b806ca6bf03a40914e599cb208b29aec62b0a9d4d6e109806aa6af0c6c1d08354a6a700cc036533d802e4cf2770c07b00f23b8299ec02b06894ce64e48495138d4afe113892b854a014c159490b8af6242c13f87cd12561f42792cf25227a1432238c32508e211b495f850a8587017402f82c2a66b192c12d53338ae2096a995c39907894ca69a8802f02120aca8aac3e122a935ee1528d7b04914c8630585830ca50c962fc846d08e20c9496a47438e86195a98bc63b090e3782987c2ed06054bee2ba8f309c97242c8dd8e4aa5f311ec977c2e90da50c3e1478661061d4bb602b8a2ca5cf073410452c9806a038c0b080c5029a390403652c387420c6c1a952b981c606240a6529d86ee036494cc4cb115d49f606a83ad012a006c1ca4f3d890a3cf230cc3bf0ad21862398c7490e61444e309911323cd49e68f08a3ca3370a7c8cd43e981c20fa42135253a0d2145c82f523d806222a291dc0eb01c2101a913c3e10849475e06281ad23ae01b2908c361215923ee4638497092a23ea8f4c49711511d9e23e87669c7b38f431651cda02246862109016a327019c03285fb0bda0b5a8c0c29d0ced19fe24083e10cfe18b28b5c4210005459614f82bea26715c4330828f0b9944863a49104a23b18948e1511189c6019c99c50fb8af6242c39bc4d90ad21f243e587cd0ede1cdc33e91a09c7f09e42b58e3ea1df39641174b6989222da286ac56525f1433e2b29180807b030401e48f1817e23c2252c4830949028e24380a29a4b15cc692412180ba0482857c18922411d8e03c8762801301740044d5d83162cf2003c365007201b2001c00706c643f43a9800d0006357284ac60324f9424625f8df70cad414e30186d2a0a304f488e4fed80aa0d0a7f4c1ab08fe13027dcc59f0b953d8e66e856319bd3cee24a91229e0302dc2cd4da588fa3692761c2ab26b9145628a8c0e9d5f143c28484e5068539068bc86869bbb067c17b41c598a211f462b4181875a0f5a0a1c6250a5500860a1856f0042079c12f8edd1bba06040e2911109f70cfc9a94181891a15bc01081e7028606046ee84fb170e36d2692c4e703c214222dcd2990b7234920e2c56f04be377472081c51b6939062b7825f0106098427d85c5170e48443284e3989ce2e1a711c3f7064d37762b7825f0a1a139c1174dd38c4e4b9a6dac22f04bd19ee0f5867a9af7070c8974d3f854a388a334c21f048112962528de88a2b11e4605427d8cd209f428a423384660c0222cc47708b133be19c83f1083130de2b38bbe8bc3178432b4c2b8ace305a1fcc62307f106060c084e50a112e66656847d199d2e1e2b78b86945b02145cc40218042050c466c10f0309192623e8c0a8bb7029c14a41818a12143c2fd92e10685028e0a9932a804306042468021256629bc57e80a308ea4a1460d40a38c0a32b2010c5db03d6122c24686490ade028c94a853109c6440c1a18dc5004e008461b8f3b089d028e2b78d3f0302050c89b848b090e11d432685750ba20eec615908509163674246848708ea028c09e90ee814747dc3d8871d0f4e1c1c71c88cd05d628b424a80a2985747dc3d787290c0247a49ab84bf092a4b246158b968bb734fc0c081430ade123423a8cef18364acc5378afd04ee0bac18090e30e2a18142ed8ddd1af61c1c5e5823b05b533be245864d226e15d42e88cef1b5302ac9774151a34e054211ed0411e0208f47f44d8980ae141a69fc4870302050c8b491ef021e0aa499a4cef821e121c0be8e2b056d2f968d382948c8f02b414a427da2b609f411b8646830319840a1856f17ca19443308181030a36241864c2b85ce374a5f2c4870cc2050c8f7810f055205f41868b9b832e44ca5ccc31d005d2e2e1c984e5063a14325c3c019005a494a59ec0e102451e8614782608287050c59e81e7009e01fc3d08097015602b49864b3d82862cf40bd82b896d30e8c68f4b3d8ade198484082830ca12cee01491651c51053e19183948287053c0a18a41891a04648b584188c5318a459f48cda3ee1ec438e82eb2586299a314d35d25d9173e17592c2828742042b78143050636a2258c0ab262d1156383866d08aa0b721ffc3ff01e60aca124c207225d050e1248cef029e15bc0a18a41009e078c03f8c4d2572025a156c4211199050e59e804f03aa0924677814f252a01fc2b783930ed6025c05480ab015a02ec06987ab234e42bc25885d11c52173c32684fd21c24d4408590d502fe17fc09e80f50286306c6ce8b3b173212545cb4143810e181c25890850c522da420d8143055a3abc13b8a6e855b4acc9378e41237e0ab41738bc2967b053c2b78a418a1a17ec9784a3d85ca0c0a516c2eb23ee1ec438e92c3145a290451f911f14790926677814f252a15bc272850d0a0e2cf431d84870b8609225c0c2e522752cfe15291928493006c04b87ab07f609248428c2b090e47dc6ce87a709221c1c236813d226e47a459f8b9b163b0b9c89d424987f6121c0ea9081010e4c8409e908504924acc5c0933106fe2e1c5e1861505ca44ec385870f0e0e0d3438287d10e2a195c1818b8b1d862c725c5cc9b1b6a34fa5c3cb8b22b22e1a5c0c3fb08d20c9a124c60923ee36743d387b10e0e1c7489b82490c820c0c25d8be522760b7c5c0821f15553b0e10f8246985730ac56e4b3d99de))) (q (q (ReplayFast.packedGroup 6 0x14328a1c7072335311e8a18c46a7fb17c42fb85fd21dd4fee07b8eda81f703ec0ad46758c1a0f9c2498674a75f0efc65d4fa783123e9a42ec61110b94b260c492c89c4f067c713537183160492935c61324d519a62b38668a57b01ec9b84c4d8052313246cc3a111b121fe330887ea2ef0e6c9d7424d849a4af2892c24f224909f68bb827c9f7b031c7de5353817a4d4a999c28f26654ae60b092b88f4315c43d04d8f890a363a770c0771dc1454e0ca9152a72703546b445d988ee17628b3c60522cd4576302915c858b15c46da405d80ba0b12752c05d1d4904860c58120989b005c626533782224cda9afc2e505b9477e24391dea4bb15bc92e4caf995e125c65d4c6f98de125c63c52f788d24bda893c053224d3e9e05f939283ef063c9af40098842017c0048fa703ea07dc8a44009a462002434781f300d54fe6028831d068916662f785988d6b15bc2c9925c87bb1ad483b42ff85fe0f72848c4972121340e2b88d02a7d3125c9f453f78c360d3c26c81f50a394fd6103913d09ce14229bfc661052615bc29f937ea7e7125c8df51ffa3fe23b2213c61d236a44fc474438587c2183423e862d0ece1e9c3d287af0e921d443948e01220a109c1f484bf0082062c08280cd0d560e129f8c53b2319444e14f91128e4311f439053e983564fa26cfc6051b3d4786309921323c2195a971c47b028a4b8a9f7c32912091e7e14f879ea7db0bb435d53eb86524a529f4d12323c24c3a6a6c5332411352e2b192e49a9335246a585831a9935262bc857b1a91381603b805b017a38129f3d3cb2651217626f885ca7cb180c3028c668cdf01ec3374f239e460b5a9f1c56f0a114f868a082988c530a9431453df85ea41029eec29f0cd94f6e6bd8a8ca5ff4bfc54653d99e5a47dc6ce87b109761c7451e45598b0615629ebc37106814f561ba83d49fa33f4446640038736000a993c18b035d3f46243848b1fa14a6e2b2932692d74a6c4b682e512d54a6e17582e713292b5617782ed15a9490617782e915913d067a08a68a403045c0858f349e833d045314fa7874e10841ad4395875a0e520c1c053009e060a7d0c05b042209948a440f381e648027cfc2a51a7e4a6a43fc57110fd3a266c881e71b5d055e07781569d0f0134920441783ce193c20b8dd99bb20ada742ce851d0e3a241078fa69d0f084c1068e869d0b3e8474282111f3d246e2b8891aa7a700a400b81eca7a30ba487353cf8cc215c414785d4a79b4d4415b53cb92562a3215ac2a502260ad26dcc2a51b714f262ef84811b3d44be152912ea78f0a94271862925a14f1617682e5133d271e24089c6a5ef066497b534f8bde17f416a4e2580ce38923b0c2690ec1105e19c833f082e4d3a9e1c2a90216372a6d7c5730a1906de9b3913b044a06dc0a642db843e0a7c17382da963b2c7409e8daf1b394f061738bb8a77f0bac84a53bd821605fa9ddc1e502360ada9d9c0cb276507fe22b81fea77319340c253b7832e05f23b5c76b003648e250ac0cd142945ae062916a9c4b070c71253b5a27a44fc29892be80df0d8c03753b384ce46c2448c3b11121394e0c68e52855b0e9c1564d6f831a35ba9d8c57b0d6d4ebe1af87c48d070b94341535b818e4d6a1acc6b924620d627b8c19f05f53b6e0cd813087070e6418b83829adf0e746b74e278762389a712c3211c491b8e056859c80df0324037459184d60894371859088cb0ecc232476180f61d825c3c2532695147e291851e811f023c0c243499ee23b6a0e7c02d039e2e1c1a44745817a1d129d6d32b0aaa1cf437d83829c630bb471853ab801a0d4a7f9cff32032083c75f53a9a02a3ea480b8f5d20223a5c1ce916aa74f0bb41728996a74b05c440d4c718c2631c29d1c6210c714e8617582ed12dd4e7e1b1835f1d954a4e0258072a22b12046534e2d87da4a4a3f3c4750fce043c68348c980fe020471648bf8c62445486344898cbe12223f3c7e7090222fa462c8c908ee23129cec63b09061942956d0cd25594e6e26985d490f7087c43d5399815e0bda9cbc6211bd538c623f8e30a72b3a542aa8ea6a727058c0d743f587ea11ca71fc5791c7d4e462f882b0a71f15c46f0538d8cca188417c4c21984211fc4d7538b88fe11f44f55297a52e11fc23d8c38a54b4a94665425f84be4e260698094a5474a8c502847b1a414e1e2b190e6a6334c6451e538585de11fc36953838ad2439a1f5cf211e35051e0a392c280230fac0085381a38206d2003c0c9000d43e62b290f8a6ff0f442ea537d8c2a0ba472d51bb9bca46ec49841d383a60e3a924c2e5218e0c0410d9248a6f70b94871537983b224c2232c32308ca0e52334c2e70cd107362ff852f039a0b1c102409b809a026a9bbc29726eb15cc0f388e8a6e715cc2844ec39d8600ba340c60f26e61a048fb414f87ea053a9b9c1f522c939f602d805d00c239f2800c18f031239da7fdd0011ffe0e7c7fd500187360ea48004fbd819203147de537180b6031c13180a490ff18ec43f4901892a24029b7c60d0926442a8f8c3e10c26479c24b91f0820f03840c58106a6db120c2458156a6d7013c3b54e479c8e35929b3c29f05b54d8e1db859a9ee34d9c7b89362a6d3123420c536782d64d8a7c1c07b00f23e0a002c3a900091a0e34190c6a6cb181424086d2a6c73bac0b08ee29ee3059c7b84e3d9c7a) (ReplayFast.packedGroup 6 0x102496083e1118e10e44544005a3ea02cc428854305f2217c00285370062019c45a8e0d100d0016002885f0a86221401888bb116615a440e91eb0f9a19f499685a8903b15e445b400581660be44288885016a02a429e9111053620742ce80310009217e9288543910a214429d854301660be440e80b50b3a02a414d835d00092076033885f128a383440e400580ce018c820906920be3acc806827f04ea0a0400248518166206617c90668ceb197c1e785d08b73159490244118c1a183c428430b85ce0ba44bf414990ce206488d82a90bfa416408a82b90292106402b802f19de35420a4c14910ce10cc08a911b088619d422385fb2252193c23a848d090a10442838b0d0956495498d830b21ce16e4845430b85ce0ba44b4897f129e1a044bc408d811a3b6490890b88293219c88d85fd022a0ae4185814908310c2e02b85031aa1052608a82b9088a0524894911b08664fec6a4864d062105262198115223617f422186750552416415c814925da10649b4848502b61214255848520ca3e1c657849d092a05144f94149a0b2045489482b9223617f42f88447088a05241028819055217ec185854f0a9616d4297430b8a060c9c870414982920c2c20c86610a06153a6a4c69f0275219e08a82b91da6094c99b81e72236111c222881910ce397489982a920b207947a4869f22522c347fb8433088619d40ea82fd02763b6c0988d5b061a061c32691af06523c846a48f4d1e323e747a78fda9e4318048fb87a70ede13e494592ef22993b4e08a8433088a446c89483110612192c9fd813b21024ff412e4e5d9032397405580ad261a166a72ec11522520ae488d8447088a079c4338433040239749fd813a9cbb2c341878596961b17ec2f885f70bfa2c32433c5850a9d2066222911b0be2111c2fd85f70bfa04548948f1b234a206476e8f210a57153c295475b80ae354233ac443223617f408a88670832121423a84331772111c33a83bb17862ed49b78bb68ceb446c2fe8867088a2ee42238bc31742045420c848508ea10cc9b480c113322ed45db84930cea1d6c8ff835f02c23cca046c08d273e3b4a435cba1077e2f02433c4471786045415c912910ce079c1948b270c1e2eec93f8bbe90cf045415c805710d6446c15490591cba4284017803110cd428619c8bba90cf00bc22288669cbb045415c905900ae397284ccaa305de260282cc2a7223540ee85090990aaa40ea555c68115553f26845907b074e41ec7e490871ed645ac75f503d808e01ca15ac2b500e51bce3798668a05b4cec891439f873e0eac1d290be98df31bc24a8c569f8f3f1c82c826b20593f1e131826720790d66074842106b13b9e03b807d1dcd19ce03c86729f1f020486c8d3f02ad0d661ac81228ce312f433847bf9f2241c47e48f0d031e1efa785cfc71e16058c7c75301828a4c02a09c13928251efe01f81630f7d506e35886d90665505613b827f164133de301860519ed3bfe03d807700fa3bfa8d7d0c908313b0e18a91ae9ba7374c76142ad80f20ab2a09c1c305660a9410251af80c20ea48d752298c4a458615282d4983f0f9c60f5047810a0c8c9f35001a452097269fc63b0bfe0ff61fe8d3e9f1b122c0bf4d3f87f600ba191c3231a7d3dce4e989e313aa3d1c8b34f5785da1da27a8c39b073e0e6485a412587520d640924aa1954228ac13d8a549e9f058407180bf0076458279bc3b7096939d61cf85a5079139561e985d09a2334d424b8d10844b06f413482249c834ae4720806a9c5f06240c78f589a5334a40c4818f1ea534a672a8f4e9517400473f818b1ce91fce3f9818f03163dca3f9cf5103123d5a3b8c9e108fe333216cc07905b119c61cc80cd1ca635d22dec1971aad0bce05580b707b50a2e656848113c5071e0248d50820b0bbc55c40c19e6e1fcc6948d5b1f1a019489482b905660bcc0e382a90182411c8dc824b227e3c2481990150076059c0de805f020a0c4c017805720da0c5483b415d8156066c5459168820b038c03c877881830acc15c8d2922520bcc3f98d5b1f1a019479b80c103ca44fc9a890150626057408280cb1f8905763f98f3700763c24a0a924c820b017c11880e300f21dc4784824f206606f42de86710d0e0574145810528263aea3b8c0e302ce1dc2060c2b31a5217c42fe82b91e6e1fcc6ad8f8d01c638bca0d8e591e1240cc01d8167018208dc3b8541b8fe6013ca0a80929a533cdc7b48fc50572505c7848d290275505e070803b02d602fc355c1050d561a5404551a9a35205f23f9d06305660aa415c94190fe6505aa0cc17d030a121c5cd5417a2520bd23f9d4150fe644a4188864d2307460c0bf5415815644a417d90629a5303446949086a827057c48a406b806a031403551a9a352454aa08c07b04c646c2a06c0db07b53bf603d80771df93bbe06280bd1ddd44d62b9853f281a349442750f983320ecc89a802b21d11cc666a856d15f90d9e882873106cd435e196915c923f247c88347598c0643e216ec7070eb20b742f390d6a817502c3d348e98a6a23a2a07c3bf1c6117863af87250e1e1f3c2f0540d8a0e36440f4850ea5bb349496e47b5817a1ed2a05c7490ef9492e23f924a8bc317849af540983564c3aa03c1ab147939368668e4c98433084240847d1369501665485631955500e2a88224a80306ac98c53ff864a)) (q (ReplayFast.packedGroup 6 0x153c1a0931320e103ee07d816918d636f4634416998be18fc8fb87a70c8237446de927481f7323c6de8c8c80bb017407d8bb113a20ba43cf40fb81f601741ac93e5037e183c0b4829f21ce47dc3d38707227631ec2b48c6b08aa31fa0b4cbab27062eba07dc05d01f60ba44e040fb80ba1d2c307862d0f4e1d245d18997174e1df407f8169056603ec2a78f908e972c94174898489df4c743e4405d98c20174277445588aa3672277c1bf0c1e1d2c31644558c5a1e9c3a48e7108f211542778f2c837f4f945a78b4b168e489202ec6410c7e01746368c91193a2d4464083e3037e1f243b78749262613e420581d501fe0ae20dfc6151bca326a02ed1f70f4a433469f87a70c8218fc5a28ba100ba318c9888dd080bb183c8fb87a5219a01746358de518d101769f291f70f4e1e9430786fd053e0afc776805d0e92190431f815f1ba248ec1f1877d065e0cac0df88a10ef134fe64786091bca323263dd23318f50d661ac8d3f13851e7e9f28c6d192232745a88bb1190227441ac85690f3d2d2613d8300968f2d1c23c8b488e971e9c9f287bf0da61d2c6284d9597460b945fe4d91990248bc63b4d8b96a2467c59a4d3f890211ec6314caf98b607d452b46ef8eda1bbc86a4c5588f63152641c1151b85243608a912888331bcc60289cb190606ac48643f3938211fc62b43f18832018c1f983f103ca077c01746f3a74e1bcc5c74a2d93562e3c97c8c008f7f1efc62c49c79cd23aa411d8e90928b3b7c7ad823b1ebd24d65d582e5180905560aa8b8f05d62ad2486cc91180a36345a54005800a46ba483c0051f1d240e0028d3e87fb00141fe48fb800a374a47ac005208d0526002814891cb001489348df800a44d2463c00525b9230600293e6882f001420b48bd800a4f1a45dc005279922de0028e8881e7001407948b5800a3cd2459c005261522a60029200914b00147cf4885800a465a436c00525d9219e002904e90a300146c8484f800a4ca2424c00526b120ae0028a2c8cf7001433d4629800a18a2404c00526a113ee00284fa855700141554807800a213a37cc0050df11a9600286a48f8f00143e34801800a443a3f9c00521c11f8e00290e48173001405c402f800a00ba3edc00521911efe2b2856919311dde9d089ab05de2b2a3a5c47918a91bce17282e91355151e24089c0898b120423e89c888a718341f090e70c5a1e9c3a493dd09de44121bac56d0aca2ba21acc479138d0c1e1838930866345ec89443078de61dda0e0c02924ad055617382e5159504b617390e6816b001408b934c8167197c92c400f86c24082002c0050896003c4638497000a10f44604067862a0cc2032c3e11b3d00c60f3857322c5001600288088027198c1884005800a22f40188013000a20ac452403180260014018841b089d00c6002923d002600140338065006202cc4248599126a04b2059c8c70c621e9437e87a70e92229423e874b080e0f7c2f389350c1e00c4032842d0c4622d40fa82be8027001400984332479004e221841b000a231c01891e91b39001622488c7088a10ec0029129223a03fc05a91bd120644dc2c18906800b02cc00287e3002502d647a892d121902a61f093dc80c7114c15b401f8232362c2fe9368803b198487a40139002112421d84c510a2004c0598449016a12cc463806700c6219c108801d20960dd47db401d8166112405a800509661984463835d0152019c032801d23720c1c14c82d10462079c0aa87f3003e0dd42a3851106b207047aa84bd1ed10d66059801d02aa3c2c3ed41c1a0be3e1c1d38358803f001417e806500c63f247b5836b0f7d004e00281c10152004c00f88070ca1219e0338fa9018a019403193a910bf0dd480c4851816a02cc033801d09660ac40aa85fd08da23ec80b820f1fe1201e1888255100e0a62400c43b0892231c05a80b300c612cc7458ebd097a47cc03183751d7d1f6e4008d9b0fb5204614f81f3057d201e87a81ec8fdb0d847eb47e9865a136485391d31fcd1f962428dcc8fa704f45c0476787360d4a229c5fd08310046229801084670bac11990c68823183c87344098c621ec438e9408860b4514960400989024412002c409110a001420888c70ece0024472860d11da1ebc39484c50fd206ac1828fe8898b019403184c4801310ec0044767888a0022002c4090012001422288f48813001446f8409118e1046224800888132214004806500c611f420481ab087604ec3e980ff22a910262048009087642148e186070ece0c167e180651eaa10841824409910a002420487e50876104431687b10e3a28f44364305910a019c03280630fda3d547e18fa91d160bb440883048fcb10244428009035610ec3e9c06500c61fb4262c10f027510261f0847d11da1e9c3a4874b080d002600288850812487c08a921f01fe22f401887d300ce019403188a510a2231c23e8d95021e1f940d58fe91eaa3f0c7d48e8b100e13141d38193062a00e442480c90011214645288bd1057487c07f8031021e10e43f288a9103b12048aa48078062467c31f82eb1056447454681e7116a075493488b2881322140028409117a487c40388a50886105408888c71f8206ac3f24807a32601940338599006207040878b3f0fca22a42a1c48125a5102690f8409022a2292204d21f01fe001445e80311092183c31687a70e92) (q (ReplayFast.packedGroup 6 0x370c6524b738c162dca561c56719ad28762fd82a70552268e4038dc888a7114c6634979934625e41748ac293470bbc17389a2929f28744aa82eb129d2b5e56b897905d626e256bc2ed05de2b5a744c5bd032e39766f382b29caf31343f94e0d96b211f45a94de982ba0c340cf842c822f0ac415c8117101102d605a880905652c8e59182eb05ca2a8a591cb2305ce2a926e9c98708fe2d626e8cc0b090226b26e6c64122f9370e24089da984f309c5674da58c621ec438e913724c20c02613cb9305b6309a6cacb9105b6305a6c8d291253d363e5a98481130d3636531848112ad362e31191b496e718343078b7296bb335c5ae8af7182a301c5de4d3f9502096a625cc4b0ace2b5a666c1e30fb5332656f856718b90176315805c991f0dd45728567191931fe06a924c98f711ec65e4b31980e2f02557caaf05ce2cc263ccf0105f5318e24089e0943b0bbc1768a1c98ab0ba4173894e980f087c45f4c03809e014c0c24baf87da138c59f4ba787fa11aa49ac93519912e96655847d19992d3e01588c08f3f15cc9a1450b8f3e142a5a5c3b11e852d1e334834d0e992cd628785091d5e17ec02a8dca82530bc409482d09567504c8da462f999218f431789dc9503493412e4a2d8292113a4b5cda5150124d623e8ca691fb159466b46e992d61ba4473c2e905de2aca450c02d003607b2440c02d045921f614985d4909711f4533484781564bca3dfc2ed133909f6099827c8f3f504c1be43cb87960f4405c4761a2421f223a5c32922091bae97f82b28dd30bb44b546e58cbe193c26885ca8d63067c05c4385892e0e122c8c0ff2251151e13b9212898b11ec98044a5890211e44fd42038406050a229c47d194910768de8c3087ef0ff4452435985da4d920e3c3f71165069e62a89c0831f151c62841418652075400f412385d23cec24a814505ba1f2208ecc6100bb04740a48b450c1e047407d805d0b4247dc3d387a50e0e1bf44e08ba1053e366c17491371dda0afc89d93670282063c0d38123098a11fc6324123837a0eac0c9860f0c024f441718565044a164437284d9232a4f7420e8122834f1c1c174936718ce4d942a88c8c831f47dc3d3870705d24d9c89d8145027a0a7c3d286fd0c1e0afc0f78d9b226e0eac77681930922180425b818f034e120c23683df0bde17e49ee90d309b2136c64941a785d2183c300835918c64f4417184530aca089425186dd0dd5063e1748c6718f64d9431d84830ac235da08ec0fb023a2d1422186f323ee36740e387a70f4a1ec4383879f0e3a44ec99c81451802501c63c4169a3b2239a08ec0fb0de62d1430781a70c5a1e9c3d287b10e0e1d2437e871d1b3a44dc1d581c7053e44ec9b38eed05860afc03c818f01d206f4134811d094a36340b48301280e05840b28da11c023192252c60f0c5a1e9c30089ab18422ff49e8909508a6500c22ad1f903ed071e3798b8f132e41bc5d441a7968a183c37991f71b3a44dc3d387a50f620eac38386fd0e3a2e8414f913b26ce3bb416182bf031e06f4134811d038e36340b48301034e059472b93d1212a1ba4a0141c7827a18044d58bfd028a12046008453094a2ffa08ed1f70f621c746ce913707561e9c63389cb180a4d946c683010aa208e40d3866e81f7017407d8b4517420a7c776811d021e0ae42c281c702750b8e173909481f72d14171845501f61ac414f848d0c621e9c383905126bd1ac660191bd08662ffa22ac2e308862ea48de843317490b8e5a2860f02be2e8407d845505c61ac46018d9b0c5a46f424884950f4e2ffc6008707090e466c6f446b182be05a2171c29f0c1e18fc3208d9505ca220443e8c031b3618b477691bd0922125424d87a70f4a2ffc60087070e921bf42438de924760afc09e82e3037a048c3588dd10656483222ac93502d2301207dcba100ba0bd45a280fb0916197c0aa8e29102503ee245810f0ec1017602e80fb192232745a88bb10c0615a422a89d105d20a04640879f0d8211fc3a5479fa19a474489184910f3e44ea3bcc4952439115607d805d02322ec422a848d192232742b4860316a218543bc83ef26d206140bf93f9027a363c89d849124411e7e09e8f3c8ef332042198d9108ee1d2e2218c8888ab0b940a48c088833058489d40fb80ba052407d4281828a11ec8ab40fb968a183c1408ba101f6017431687a70f621c1c38e913b027a10646ce84911e7a11544e7814518fd11563008569236e28b48fd84548833110c20c42818502017407d8ba10232183c246874b0c590a0602e80fb17421de45a78569029247dc3d8871d226e16042bf8d9d166a212c423815f1b164f64909818d05021e623bcc119091a2d2c3b0d1f70e971e9c8a1817e81f7017407d81490de503ee02e80fb17420b943a58149180d1d2e08c848d23ee36746de87a5092243343a58c7d07de363c9b493f903091d2e79d849d190a10bc63940fb80ba2c94172814916690176630805d01f647dc3d3874b18a2317c2b485471e591d2e63389cb0f7e4d9222ac29f0c1244dc3188d8d0f4e1e943d88d9b031a1c1c37e871d07564d9c15f921301961d820dfc8fd0e1101765d0805d01f647dc3d290cd0f4e1c1c2438b452276448c09e849108da17f48f74169a3ee44dc6ce829f1b1a1e9c3d883ab1dda1c1c38e913b26ce0c0413580cb0ec503ee07d8c9118da) (ReplayFast.packedGroup 6 0x4a5462547219f3a26d439087768cef1454307862d0aee218c61087ad0dee19dc3df88b7270e30d245bc1e725a230cc42e8a4e8e970ca445b46778aee14543078863184219dc3a590b921cd1d2e0f38c210c5a1e9c3a489af1b9617ec704874b1b5d26be610862d0f4e1d2407f8e011c1119de2bb857303ce1454307816d0c5a1e9c4318c210f4a1d443d686f70e924b4433b888b0a86380419480ff0a1a23a62fd8dca91172ff461290d51499218e08a928910c6105c8734863867e432220bc6e9067f105c76e81e710c6372c677833f101115de307816d0aee18b43d3876f11162ffc6188d651839222e28a85771842183c0b6862d0f4a1d443d387491726439c2b28c47180a308c8828497244e0d7c88545778c1e145408a888b1ed215da445d2970fca0ca493f8f5a8aef491c873416d82da145430786010c5a1e9c3d686f7088a26bc2bb8c35185e079c2b98a4f11d243922bbcc210c1e18b43d686f70f4e1d242bb90bf0e92308437485779dba079c2bb8dcb0bf60aa4445457781fe044c0848e010aed26be610860f10fa432420e487d9dba21f220ec6e921cd05b628a860f0c0218b43d38445184205b43698565083a311a0b6cc0d0c1e111461089af0c5a1e9c3a489b118863cf40b6849723fd26c6610860f0c5a1e9c3d286010b7238224d7c62d0f4a1e9c30089b1136e16e44d74677935626c44d78429137114b616d8b948a2b183c6fe88df0886043c24584490c5a1e9c38381850c56008488091152172145433b84cd8c76122c010857303ce372c32880911176422c29685fd099a0c7499845158a2a439a46fc60f11be444431687a70ede304c6b28bfaa22b37f4245860f0c8218b43d38749222a446c08781851e66122c9e18dcb012222dc2fe85f7054e0ca44159207080a13349989322a237110c3158449004236f461451159bfa110c8888b939726304a888c4491bf9237e6fe84431815231e76e81e72786372c2fd888b854e201c6d745778ae6222c42888df118e30a452685350aee30926fecdfd18212e4e6058b9317f537f6307862d0f4a37f4606510f9c0230320a0d0db028249fa872c57718653c9e31d84831e4d2bfe2e78afe945328a41198a4686b30ce41ac50e19c7e25b2716c4e31c5929064998d830ff90ce65209119067219ea42ec1f510b9435626f81f50a3b0d3c28e4bc78a7e008256ad283178e0b942084ab9842241021acd34702321d6c52043199b1a07644b8835915d9010e2b8829127fa096a008c60f24fe18c43d3860109b619b418c87a50aca004420190a10821004631887a70f0235f4307927f21b6010c26d856515aa1044008884b03b22ae256dc5670ac62b6a869c56327d943262b38acca17f439c9c3856715b542e62b18c18a1430b941758ab69e672b34723c2e7172118be7238bfa8447183c799862e802318c43d286fd0f4e1c1c3078601053e2e0445f822327ba0b0c0768010a12b0d8475f442987c2183c2144cb78c621e9c3a4860f270e441465b508b9dba15cc28485fb10913f062b38aa89c87390c79682e5157525ce17682eb12e53d3e7e08f4e8853137c72f834f0a3a0af42144849a5c2212282ccedd2786237a4c0c2ed05ca26024b4c2ed05d625a2617cad1136230bc828c56727093b7e61b8ac49ceb3b7c4eb486390c622dc6d785fb2775395632f8e54819f033c73a41cf8386073a27dc28f2769000e0628002803f13ec88c801ea09f14d491b4dc38a7e370a6c5c5351b1531360158c4c9dcf01e47734cf78c0233da164c2c927f5411e30186baa043016c8a44ff187324eb217fc64105fd3e860638fa08baf175c9e44fe788fa439a50ac18d1429073e00c81ce9fb7067c9c64249854a092220bcedd082d22de76e88b68cf719ec08b41059fb60ba40824fdb93360b9c4b94f679ece0bbc17389a49f6f0ba44b44f67958a0ba44bd47bf9ece1efc7db4b938c82391c2ef913895ab2a9456782e717252a9617582e51571260e4c182ef154926d656a89b49f832b4417789b08b73136c2dc4fb79ece2e5227dd11909f516e61f091810b712e767cf8ad905ce2e727cfc2eb05ca2b127cecacf05de26ba7c7c2eb05da25c24ddcf8f15b20bbc4dd4f8f85d60bb44bd4f699ed22e4417489ac9ee72f241728c289beb18b43d386410c7e49fc6fa8b6f05ca302a7b4c2ed05ca26627a6c6230bf614ba6d2d26f1e59318e7a68c629b2b369433b4b6f865a2eca33bcd951599100e30084db24fe100c33b4b0198522dbc67e8b01180e2f224f6ccf108fe27b25a4cdbd16913d7e23b847f13f53d6e4db847f18853d563e48de49e9f30749b289b09e9b36f47574c1f983e30725a4cc1716922be262ac9df08f63302560d2a91995286e62a895305de286a4bbc97713420bbc560497785ce0ba44bb4f3d986238046114f3b958e269c173897c958f0ba41778ac69e6b304c17689da9097212c5314ccd840a362a00fc119003e4da40f58ccc9e67160c89b4f21929235f449f4e1b84a6386a78cc3e7093a4b8a63dcc7b13b53a467a38e911e1711ec6504ed99db2255a76fc47713b13b6623d8a649da744544ee4eaf93be12046544e918c823dca631cc6319550a061748280940f281c4f7847f19e5281e23e8481140d3a2e1d8859a9b870cec9654a818ae22a04999487d91be079c50e8109056d0f461e8887c994b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x504004843301f605b431887b10e3a1e9437e87a70e0e106c3078389198e232c5348bbb1fce0a7c5c093491b36204417f830109323bb40768da08713159493f8fe708764c0a0b6d2831946373420840fb8012050430780fb05ca2eea0a0c141219200243078433071205b460543899e6605060a081e707124a24307841d21ce292c85c92d1182a1a045c8441d9ed20e2600481410c1e18ac21981e7021e0adc2fd862d1b5e1e9c19483190e92302c7388c0e8633079c08782b70bee231c2b984870ca20084332416d9fce30420a0cc13001210cc307843b0c5e302a07dc4330c5637d421d80fa8153045419f400980120e240b6841d01520504240860f0c5a1ec438e83191b7a173c4b243199b7a25f20a0c16d015205046de8b008153107418c83890152050432f84750c7a18ac748863b21e910760b6838900121074855851c883b0c640b683890152050400484490c1e18b43d287510f5a1bdc3d38749083a14742b38cc915de44142148329252a2bda28ec60f1f1e439a20ed2cf12e6439a18cc3890282107431e816d0c1e002431687a7194a0c6486d441d82da0e243079255083905b61c48141001205b428e8c630c1e18b43d387070ae61ec438e81e724921d243d485b90c02088c5e990d3133916e6307940510c51476004816d03ce02a40a0887d0b724b44307862d0f4e1c1c2b987b10e3a079c92487490a3a088c5da416d815205b42dc83890282318a2dcc4750cbe204c2a9c2f51c5105b61c480a90282183c004862d0f4e1e940b68f4921ce0bb42a985b91b7a28322dcc6010b7227522a9c60f1e92439c1c481411c1105b6307862d0f4e1c1c793816d1e6a104491f8553197a05160a28b8087130024054810f091605fc6b091010c560e242248021099a36f433b44cd8042079c9e18dcb0122133484588510be20a9c715854d1e0249da1c4c0090c1e18b43d387070152043c245817f027a2e040a0862b07122eea2a9c56517750e2693f8b6f08920472111c1e704450bfe307860105fd05b6307862d0f4a1e9c3008565082238242dc87be81530504004860f015205b492785530dd20e248734553a49e183c31687b10e3a1e943a887ad0dee1e9c3a4870703ce15cc9248553270e2ed45d98bc110fa4b445d084291779154e0f38e090f7e088e474910482db02a40a0860f001218b43d8871d02da088c1c48417882236944258c4d082e183c31687a70e0e18ac3f380210a7e28749708d9510a20dac6e443898c1e18b43d386010ace4b3c5778ab707c20bfe45f855327b9088e0b680090c7e190472182eb05ca183c31687a5219a479c55f416d821e02a40a0860f001218b43d8871d0f4e1c1c31581e7118e15cc6e592490bf61434194802102da088c31e884b174a3f844358bb88447183c8738cb7280905b631687a70e9218fc320816d10d60bfc5e991051ee505b65e29105179d02a60a080090c1e02a492a8011249e1072008d25502da043c307862d0f4e180426d90db03aa0adc14e80110cda0f84552841110964c2457640a98282002430780a9249e088c79a841117764914445923e844715947b490e68153050430780090c5a1e9c3838601021e0e241118bbb170222fc09e817f08ea104456a8553015232ca111c10f0c1e18b43d8871d0aca49fc86d90e71b4a075442591df11920adc1118417a3f62e92111c32904450e2600482e5177600240a0860f05ca190431687a50f4e18045d985b91769088e15385fb0be217f42b882c501222024111825b0d4a0e2419342238c7643ba0a0c4430012183c0a08339082e045419f822321ce159c963897111162ada111c60f0c5a050419c8417022a0cfc3d8871d04462d243b848c5a1da2312111c223226e15d492e4417822a105a445c1ab26911dde68e847b140105060a081151ed2183c31687a5219a018c94590e7248a479c65940638c1e159493f90db08220ca40ea847500c505063078009028205b4004860f028232cc307862d0f4e1c1c3bb8b81027a1a8a3bbc48d22320454307862d0f4a43341f8832924fe479c5f145439d723b042aa8ea88a3b183c31687ad0dee329c6288c9f0a86137c28e467796622bea2a1cca703ea298a28ad0811aaa098217fc2ff1c7905b65dd8c0715e90026307851502da237c00484430c5a1e9c2a18adb0cee1ddc47393648eef30a45678e3f149919de4de90e112a911e623c89b28a871124307862d03ce15cc4d6867709c614341948c0b0902150c61a87bf270d19de3d686f7136230d48728a4e8a5b079c76e91c705620cdc19e88088013183c33b816d11be112431687a70e0e14543bb929525a214c419481e303ce08148da85ef184e00242968ad080131d247388707220a002423a896d132a2c744d947778c1e18b43d686f70f4e26bc4da877715a2159c7a747778c1e18b43d287510f5a1bdc44584811372439c3bb842915ad26e62b38c4b08522b2a4dac60f0c5a1e9c3a48f270e4226c460e8c330902101c72f80ff053a372a4d8c1e70f5a1bdc3d387490c1e222c240800911d3380419480ff11d236ba4d7c95510ba26e245dc4db0ede19b449888b7853a4bf2431ce0921cd1c869918c1e8cef110c0b6457783be22ea0b6c16d0a2a183c300862d0f4e1eb43d287af0dee1d442bb8863184219dc617872121ce159c56d896d159e2b2c2a184290652) (ReplayFast.packedGroup 6 0xd9e69e8d17125a33f219fc33f087a3d2418c433f99e20cfc6994319877e16ac3c8878f219a479c671901d1a1d0b1631a853306320b1464c8b4d1926179452f4319951a44a415281e3026a081c16b42c593be112c16293d501820c6466d42c58a66112c21e813906ce13fc1ea83dd08122a0c1628d1688130d3c66b43678a66082c21e83671712345c6a38a9d03ea0d3c80843678cba0c4409c81130a66112c112843d08162a4c53b8a9b15060efc1a7840906ce0ca48e2440b88960c6432e83110a66082c09c8113089610241ea8fef1d76083c80a4409850618d4157850309fa078c0f391b90bfe0a645ed8f09014e02ac8368ebb1f8a058c48186a106c23e6a19fc32d07aa0d048368319877e332a182c31127c20c32162cb750bca345200fc4810ac6007a15bd02f20c2419c2aa852520d108e678589d2846725c423d8af084472edc23d89988343303c23d89ac830b1294673847b13d505b65d58bd10a322fa20b4c47b13b105164af847b1511050631e855724e60dfc0d04043892e338200fc5d721cd002600f800916bd007e00f8439008605140048d8f0281010e0a084750086007c224810f030a05fc3159101099a05b40048b37155205a45b0416d82820514021801f001218ac22480211b1d05060048043028a05b40a082331f822d4c8b38b548283088c0a0823916aa1834205423996ca10445bc422383ce4b445b98b530c5a1e9c3a4822316a905b6021801f001218ac245810f02fe06148808449004213349588b231e5905a613d8d4a828b110c00f41418ac62d82021c009003e05142218d8f00122d6c087801f001205142218b3708ea05fc09e84db0c7a182431690dd0f4e1e940ea8707056e0a74201935f1651007e0048305008611d47068dd304722314088801e80870024182833f02d218ac79691f70ac2158c7e087a716c22d4c0f3874902da0adc71c81410bf6010c1628b571b5e0c646b44169a3ee0024204816888232ce4176898888131e9c3a4833f060a00243158b230ae6079c20482e51652050418c8b2c8813002459b433f867e0c1400480a91f823cb219fc30500120cfc0548232867f0024088833f16450c1600481451c1a374c219811116aa183411c87e5065249fc5ad4239a2be2d62119c969130505a64c08b36828b05a400481451e5905a60048b3705ca2c9a0a2c56516b500260b481450012183c60b862d0f4e1c1c11984431d5d08ce23a810f177e05963e9817e828b00240b28ac1028908964f6847d090228120a2c145001205944dd860f044a18b43d387b10e0e1c742088edf258e431c1818301035608e44bd422582ca00240a28ad9185608ca0b2c00902ca043c0b484751a0e1074952801f803e33bc72b4169828a00245ce81690c1e18b43d8871d0f4e1c1c2088edf218e0c0411c8af882d305140048b9d0c1e2b6461590e682cb0514004816902ca0c1492a8409088611542408224881300240a28169046726ec208416982ca183c182862d0f4e1c1c004848b021e05fc09e8b8117d60c14307862d0f4e1c1c0878165091605fc09e8b811ac2021c3768145001210a20b2c60f060a18b43d8871d028a002420b816514162c5c69981ab242a2a5a0b2c9bb0c1e18b43d8871d0f4a1bf43d3870708f21024951845109e20a7c5c090c722ca0c0c16090af02ca03a44bd814d0466173c35f926902d113c64d2847f17cd11e62b68d9120de2c42204c9bb0c1e102220bc60f060a18b43d8871d0f4e1c1c0a28009021e3e7c20b8beb162e2e048638301027a08e4873847502fd105e0a28009082e0c1222ac60f0c5a1ec438e8aff14ed10a6562881b148d105e7cf860f24aa105c873841d995211f46654417a4aa3e7c087860f0c5a1ec438e87a70e0e1bb420892a50fca4cdc19486a3010e392409e8a291702206c56244098c5a1ea482342258c1e002431687b10e3a1e9437e90cd0f4e1c1c4d2829f1702431c51e91372246484c160826301960eac3b141458012183c182862d0f4e1ec4383871d028a15cc0f39249177d05160048225060a183c31687a70e0e277c20b8f490812332c79381451981105e1828009044a105c4ef82ed1d5e3cb220bc9df0886183c31687b10e3a50246654145828a2efa205cda304450e263b7874909e2178c205422580120c14307862d0f4e043c38382251f1a04f45c08bbe844b0e2420d8009060a183c31687a70f4a1bf43838231177e0a7c5c090c722ca3bb422a82248713183c31687a5219a002466591e719690c160048c1685ff420474b416d81fe044c084874b081905063be8e7101fe0ca46ec40fb890211e2076cd571cb9018e89b855126cd004629a8ccc8013002421c80090c1e050431887b10e3a018c00886e90866493c8738567258e50244b8401180c6050431887b10e3a002421980112142105c0a08063001210cc00886310f4a1bf420d8567258e4b3c8558ab714420a7c88380ed16ba4fac18240ed8c621e9c3838567259e2adc5c0934905fe3bb41f1879480c7050431887b10e3a1e9c38380ed00c615cc0f39249133210245dc406381da050431887b10e3a183c07d8063249e439c9229409247d018e31887b10e3a045403189db2812331a07dcf6901db00240a086310f621c743d387490e0e18ac219810f01da15cc0f383191b9649242fd8daf06522ecc7388bb681db)) (q (ReplayFast.packedGroup 6 0x10c54682b105720a9c07f81cd0be2462c58682091fe62a7c4b18a7714662a0c307867e839b010c15882b902262a342f885f704aa113c2a686630399010e00f8c5d0086088412a844f00260a6406d8388858b4c1c1a340438086079c1a04255803e0b12110c043003e0bf4281935d0821010e00f8043063218ac22780131b4e158c07f82210532036c04689cd18e620746344221863218ac227801300860884300801f03ce09547a48d7709a6120c0468bad139a31cc63e836785d23c6218cc01f06320d9c50b8d1919fe113c9558b1f07c2369c17784a50ac50d9e021801f0896462c2f882b301fe0f5404684088633075400f81e70632285c64d8d1919fe350c6d98481082d0c660f38043003e1974225918d231617c415980ff062209bc20483671e920c62021c01f00864d748e38eaf21563d9c796466da2520a9495f813505ad0a3676d8d48839b042418682fb18f20732021c01f05fa104200fc043003e18bc315869f0d45007e146866d057203fc15882a7151a010c1028ff30dce00c400f46e7808619b414682b902260ac41538a8d0c560bf435182051fe6113c1a093891e82369c7e98f131d9616f41ab8f968d47004c22746778a8611547f183c1019a3d441b180372042187c808428d8cda2a34021935d0cee004c331828d0609007e50d8d8d0d4628d4517801f12a119de315844e8cdb19b40f380430c56113c33b86a18cc60c1233bc66d03ce010c315844f1b4e158c08480130532029c35087f301b608a433b85970dce0c747a546e78b2e023464a908e8d4319b4021862b089e369c0f38013053202ac35082fa8d47183c8558a1b21cd1a8633681e7008618ac22780131b4e0a6406d90ab0a9a07ac2b18109014e214409a82af0cc6078c0ea862505ae240c0f784b109aa11d43508a1b1e591a86009826f243119b6021935d0c56113c0098da72372158c02986a303da0a64113802d01b619b41a3808d0d411a8e315844f00264d74110823104aa0d042698ebf1e1a02343a246a1992a44da33bc0310532387c7a1466d8532387c294462f951a011e15c80470c3701cc05580d705f60c2230cc86d063a078c1a345d78cba16e68a384ee8b4f169c75045ab914e22c449688aa8b4f3a6c1af8e9c8ac70acc2aac2c90275003e007836506c6407a007c00f20490ab67338ea101860ab22a4ca5d14b50ab673c8e811d3a0ab47514519a72a3a7a27bc0c5036113be09c82b8899b430c81f855521810f761ee866d12763aea22ad08920fe155481943899d7e421c1b1907a867f1b9c3a340438086112c6d3801308aa0e2463b89d118da15e430983e1067e120427786548713010c22a85630896369c009826f071213dc26689f889ef112c6d38013067e03fc1458cad051a32e41f085632482367a1c4c26f19ee13dc1c489f9141e0f842bc86130caa22ec3e44389867e120407f83892272101c68987470af24ab21c4c5630bbe0f84689832d07123d5227bc56319ca13362bc86131c2111562258da70026327450c8d1b1a020cfc1f0848101fe101c3a687470dea0d348e8861308aa3514009826f051a2c842668a8d03aa19a45fc44cd96422e3416d8bf8851b471c2b981e7051a35a433b4455865a115445b84f68087010c227445589b6435a021c65d0a322a3489493cb054a18849d181d501fe04e409a831105060b5c13781ef038644f429085251a9a17fc3de822707be09546f78475008636fc266854918ca2ea422a89c88a9315e446e44cd990e33cc89c8d34808711d431082a5099a010c1df88a31206123a021c5630c3616ac3c8876f0e9224c41988042899b1a8426682150dbe1dbc3a48931066233d228cc5190a9246342998dc10b72169c4c689e913e6280430a860507c222ec7aa45a78bae0efc2bc85a70f1e433493589e50c3227d22ebc985138a270c4cb93e5139618541f084db27ba3d522dcc5b9139d152628c85970a92272450189f31a720d3c83e45498b2e14642eb85490af241a22ebc5970a32197431791cf0a92175c2bc908d21120efc24b89c48baf5034188454993ee125c2eb4519a3da15248e7859b0c3a1464084811302720a0c17d81cd815e22d429781cd227e17f415846a198ea24b463545498c5e19742a485f10c6a0acc09c8135061a0c448e7940d1f91152632e86390a92197418883050a32471c2b981e7051a20ec33bd2cd1b6919b6905835f1d6918be7b891ec8c371e5c2d545d79322273c4fb8a13134e27bc14f83e109be18148b745b9941a27dc4f78a0724f514769b181cc8a3319748f6833f062113c6301929a899b29e454c927b150910462668410894b03fc25244cd889a3372252c14919fe12046cf44798c364fca22ac48105d2367a214cb6d14ee07d467c4411982e0b1466e433f85723a248dc8348858b111c21e865d058a462c22585f1056603fc09c813506220d9c204833f00620a6406d88471f9110266398c69125a321219fc65d062209bc225833e858b10f42258225058a102464289cd18e632649f28c8d0ad2184c5d682e927e5102e1f08dfb1b3d0c6611283191a1633c469b87e91a651026162844b087a197420584092251102e162844b044a10f420582b305720aa40ea84110182336c1df8d0b19e234cc2b48417865a4bd4853441185e60de4098813a8817112c21e865d081303fc188826f067e) (ReplayFast.packedGroup 6 0x8961ea83888243153415885fd0be24b9c825812125ae458a090c3d5068204747a0812121590826007800b0212044c10482af044a020c0538f1b25ae34fa112c623116a22cc0e387e3038614aa104c2b10bf617f40058309029f04d410440bd82420302007c00b087a198400582c5051e0a4c0078a8d22524f2c1528627017a2f5c0a78627151a4f6c45e866c829f00940f69295049102f631382a507da466408690f7017a07b4058856f09fa38b41eb8fb8801f198418691cf001d03b631188b50a5d003e162828f1e360a4c05c815d001e352415c400f858a0a4c1478f1b017205240768661001629140cf8197001e0fd424790f51b2e04741a085bf0119003e0058661051e3c6c14980b9029e37a42f882b100a6188c303837f249e042430c829907ba3324112800f04762ec45a88c891e3e31b211dd15904750a6650d83dd1992439c53040ed858a0a4c0058da905320f5c45783ad0292123c07683f4858b198418842ad9b96079c2fd9372853317241ea428d8952129c400425593b6277c4b889e32612261a11dc9791e5908966498b4d19361a045d641c787f2071c01742218a960f5404942098c461474216412194ce0efc536400b8242175c090800b145a004c34f93408243002c104865d024108260058a2d0cc60486087812080170524005415982b23a5a0ffd08f039332547a2418f8bde0c9a0acd01106c64052099cec91ce63b42049c08d0239007e9c8918a801f2a9c5758ae70d022ad2005c01f001618bc33091468017002c00f8133001e044c54682b1054e17ec9f1866105fa1614188830d052608142de80931fe60d047a08fd31f2e3c4c1ab8eca801f007c00781338cc204862b1830c801f007c3308311061a16140058135001e04840ac818f0b5e04cc1da859e8267007c0ff800b026607220c7c01f0cc20c44007800b0b0a0c3409081ff089608a402986e50b9613542b0856f058a07b4046802d031e4b547a58f671e5a326a0ffc5c109a618ec115813282b3007c00585850cc20c44186800f024204d40ac85290b2616bc6d881c99aee06062638fc882b316ec294412185260abc029913f227a089c16682f1252a2f5c7f69217004e375a007c135003e1984186831105261614114805301fe002c227800f0b56102409081590f8e3f220acd25f03da00b47a592d51f9104862dd81811e95010e548896b14e9003e00f866100164634904830d0b0a014c17d91cf0b3e36a4046925f0589002e00f86610b72007c330831100160ae415882a9151a17dc00f85bf1b2e089423a811305260a3c049915b054e08142e385b501fe003c33082fd089e0c3426384b70906056417d91cf030e472c021811d053214c409081c9041e39ec75e8eb71d0607fc75c41c99fc63fac7fa85171925010e77084751cfa048410481c907823b0473480430441082633b8a771506455454f41c9841e3fac1b18fee824339f47708fa920363bcc801839f04d60482005c01f0cc20c4400f8661001644a415982a9051a0c32005c01f0cc2002c744830c801704d400540bd80a643dc2ff88e509ca07b2005c01f051e0724029816d01fe08a427d91b90b8e16d42df826f03aa003c17e844f031e095411d82ad001602f431d84831b2d02f625b8ee123960e4c1cb802d041207b40fa853118b5002e25b85a10016365c24191cb072e0c1c05e80c51dd50c1e183906d21122fcc83b430787921cfc8ea9353000e3c0a156ca5f143e296c52c8a39168e380211dc4b705fa16546cb84c70906472c1cb823b1d2a3a9c13582ac847734a4770823b1f563db47a98fb11f663ba47d280e9084202f48c44255803e003c22784b70cc20c342e385b50b7e0bf40998d97098e120c1dc88a310020bc408e853104aa32bc5a2429994b629648aa8a6084ab34a412a823b0a32317212acfab1eda3d4c7d881ff1f5908ee06284f70d9a47549a9806d00723bd20acc661061a056422742259db61f62110c39f0241082602f8a8b008608240908e771cfe3a3c061867284132a2c7328e631cc239b406686728393007c147805302da171c1ee416d8a060b120acc159032e4db46cb4121817e45b2021c26904da3ab2007c01f0cc2112c29b853d001e2a3415882b90bfa17dc2f882a9054e0fac07f8113061a04d4973802f0b0a0c449fe85bd052616d42e38093008610241a083dc808703fc0218adf0a9205b44a289c7041e3e8c7bb8ffb02423bc20b6cfdd1de608ec80140439cfa0f7418e881f1fc60f0422a80cd0a8635fc1b1868520fa3e2483a861f1c5e35aa007c01f0cc20c4400f853d051e4f4c0079129051a47b2007c01f051e112c02182250a7a03fc02982c5001e31cc6348c85191e102a007c53d051e014c0f6802d004a4f4c29b913d0b8e16fc330800f0c6a0c34336842902da07248e790e88393365c472846321e505b6302828f00a607b4016802501fe4f4c112813311ca49541ef84070e223d9c36b4043803e1984188801f0a7a010c0b686350cda4f4c1468a4482db007c33086350a7a14dc021866d227e075422580ff00a60abc18681ed058a0c4401681c90b8e09bc8e7924f071e04cc2ff83df07ba05b46338ba3060e2b820b6c40718e21d3437a834d0dee24c40b6866915c9010e2c2801f803e010c009869f01ae073681e82b88087007c2eb844e801f003c2d3401f803e))) (q (q (ReplayFast.packedGroup 6 0x2de495785a3221119ce8b486470969073e2b793f51e4a073c103466d8ad61af49744663892e12fc6fb91aa8c7f15ec886462f8876002a311c8a903be240a30dc62124ca04d40884619889a002a088c2a50221183e24b8613237d182e2b4940e8beb174c1c945c18c0615a42e045ef8ec249aa2e0c6170af6125c6db43ed87da2bca102c20519bd163e65c834f19b105a63018df8816b39d40b480b487ef18ec1fb44cd89561332088d13d05ad023e2468111011d163605b859e8a5f0bdc9a7451b9c9624d2261c66106210a1e331831084a709541438215021e0c449dc864d04a6460c184428789da085412a810f062235443268c02842f2fbc1738b18828b051423f895c842b00242df81d5042a18fc2f786030c1247dc86e87a709b614ba10ac5bf03aa17bc10a860b0125085617e85c1046213b42df81d50bde18f42b2856914d63d2430488d311a2332c5af89df0bea18b447e87ad0f5e07d426c86e10dee1ca428d8215042e15d42c6858f018e3cc414383bb0936068c26145c18bde16fc0ea84ed24aa182c2e080928c1716fc0ea8dcf158117d6147857103be002c29c93cf18fe08bc12e45ef855200222e0c5bf03aa18242e090dd05de136c57c45dd9c0639343b64107820e0b02185c5610c7e1e943d890cd0e3a195418583008baf06ac8cf45c9a81647da2e0c60913be255c93889708b7f2a3412a80088b732bb424089708aef00642bb416988ee05a22d7c1e7211516ae2fe89068b4f0b949ec4595819a35ba18bc3171fe1164e1478a808ac70dcc55944138c26424212ad3410a1e104c7a491f70f4e0954300814905720ac415382a9044a4b5c137856325ca14ba2b1d24f0c02158a112c2251b69158e4f092ef1781104e12a8413051e19842b885d126821e8474382b88127024c8734255951a0952252c4a514d1095678d862b0572043c12a45498c7643b41f788668a8720ac5d3412f825e3c8a297cac113be4bbc5df4225809a0892295cc2b159908362fa820d1d2514760d58bfa8a33002c0044225845e0892287c50f0a3214b40054519951a0022287d341151a143a28bc65f2739143e27d862b04a913ee78d8008894b15b45104473986e2ada154c449001509562398009094a0aa43048254894b002c224924e85530ac415482a70bf600240058807143a1434182c64b060911ce0a4800888c71a045544255a4aa439c12a8a1a88ab09dc81543df87be2a82216c2d7085304d4894441790a2240a208c56f0a7e1e12204c0ab257508362fa8e9d041a3ac21fcc2ed24950f7ea0a8c4f282a0f7a120c2eb04824c142e741138212044c017424384f2090a1fac6ef12610fb623e8aec862347bc08782b905520c441868b7d28310fae84c82e71f6d0f7e13c8adc878314d4586425584aa0bbc1748ab687730a3c2b8800b03ce4dfc29f879f1ad2143a1cfc1e306ad0d1e1a38a6c86af21444d143499ebe1dda1a3c56b14410c9e19389bf05d22e7a193c2ed05ca26a211cc2390c163b4a11cd0e71e8e08e2037c03700dd0c661908d6681271774049430b84de4a82183d1a71ca908ee9218cdc825704ac11d8adc85f7326c2c18c96847704ac11d41dd83ba0d943f642c5890e38aa14cc17710750a4e14982e705d62e7a149cac905ca2b720c7c4e9031e149a11ac63b23b9045e08b82351a89097e8508f3284b7006c01680851206472a11dc2ed12fd08d62b48cde844b097c12d4221a2a220c2104c87b108108168628c6083ff11b4239864f247249b41c7412b85de0bac4df41178ad2335205ac47f1975024e3019234809f08d48024047808e15ac2b48af4808f334c2b68afa801f15bc286400b801e002c0238a8d282644ba023c00f008e012430d4047808e003e0279085001d013e0058439001e013c2c2809303ce4d02049c00b087a0524104408d822e077c0f280b4809f003c0278309062219340879182809f3c6c007804f0cf6006c08793410276386c8d4404f809e003c005810f02760c2409582fa809f003c8f781ff011a228478d800f0cc20abc404804f0126473c18640938cc220049db830c811b003c8f781ff011a0abc3ad82a703da013c2f882a9001e024c2a7941923d9024e8c5809283ff4d04007416d865a328a007c00f0872002a007c283001d053e185924113510486281854a811b4adca06400f811a2a34005800f1af503762cb81fe801f0234152800b23fa4f2c546800f225244bc0e18109005e189c0a48bd707aa0f74451408d801610f404640bd826a10b2046c0bd011a003c0a480dd0a9a04840f392b70b3a05b40ff41218682088206ec54d07aa037411d408d817a003c04682b3161a0ae4159800b237244fc1ea854f0a06079c7a689190156355c1ee83491381023605e800f00160234271812100a60abc0f181e721d6071a090c2b1161a02f4005800f0c46023415885fd234a044c9c482a709c614bc09084ff1b6a4adc2cd4121856217f427191c50c96053c186408d8292003c2a7811d0682003c1ea808c81bb0ac47f982a7040902f600783d502420ae406e854d1fee412c05e8a5682db153411240dd82420acc2f885fd234a002c09082b30bf60ae40078149041207ac0f38f1b10122c340b68e2324c60f547a683b506120374508813a84130f542a78341012504860078149041204842a68ff720960f5411dc38914ad) (ReplayFast.packedGroup 6 0x168480c901b233a1f040fd852304b50e3e7d480d11d2e028c80a81e1017607a40699007015a098c8018bf7071d0d160519015073a078405d87b906890d4e0b18f78868b07849a9428983c2028c80a80bb078507a602d873f0e76475450a800100d9071679481c52025078605180d502b1060e915818b01db04dc7ae40dba7fa119428f91a681b306d409c8f2881ab03447798fa9027204dc79494171eb9028e05d80db01aa03648038ef31d2e00cc051901b01da4d6c03687b51fba0d749a285b31286140c3d0854e81db03647d480d51de6036c8038687238203b40c18f2906ba250c20a9019201a1e547ee828902be058c8818e4f1ef107160af81631ef203bc73740ed9f520354779818301da3ca20c1d3810d0d03b68088685230a028c80d80ed0742115480984cb0306106c2158f5d03ee1a4c7bc41839c4e4032076c68522e64034076841b1c4e405c0a0c6e1026a3d72076c35325860c4c3e090128147036474b80d51de600cc05d80a3128601b480883a901b6401c13380d91d2e016c06a8ef300ee3ea405d868501da1cb40c48f7881db1a1c8e0868501b6401c13380d91d2e016c06a8ef3006601dc7d480bb01da1cb4806818b1eba03d4045815f1c9d03b61d49010814740441d480db200e099c06c8e9700b60354779803300ee3ea405d836b014603b491591c10282408402b93450a060d14450823111e23ca40b6c4150f29050603b8e970066342481040ed9f52063480b84cb108d028e7d480a3031a062c80b842b1eb9028e80883a901b6401c133857501b23a5c06a8ef3006601dc05d902106d6036474b80db200e029c9a28d090a06015c1a2802b01da10f42a5401d8e3a47ea00dc01b003a071442582770c8205040ea8a8d1c1a0c0438a87070145050600d801d038a212c13b841d0c4619a41a687192425028e00e81c5003610744938622803b00745d281410036212c13c8d4b083900760a0862b24de18ec00d8475003a114c05187a70ede212c9bc841c82832e64927865d062102469f8800a8037006c1f6816d1c1a11d4937863b249e024432e920708a64e3c5d2841d08de18542bc884b001602347aa93f107f61e0449a8737028105b623a926f0c76024432e920708a64e3c28d8ba481232e64048926f249e11d431e846f05f62a349e5912908a607540ef810b24d20fdc49a409184a60bec229401b8122006a051d1f71731006e00d80091731006e00d83ec81234214927401ba4de1f944258ba502da114c2b981831c1a006c70985e51269006e0c18e0d02da114c192863b08ea493c903846f10962e940f080a3100e024400d83210a8618cc7ed90668147493c32084b9014507860b684530c7611d40f09206812302441a141e18bf6079c0f0418382da114c23a924f08de0a940c141e18ae618dc2844091812207a415541838c420c940c1815303c214ec20b432589ce34942a092cc83c307840f48416830718841fe81e103060c9448143fd8c4215cc31d864927fe2f5c2a08d2507fa11c2324c0190a770244155416d974a05b428dc47508de493c546853b03aa146a311cbb908fa2eca29dc621151a44a415280530c4505b64258ba50c8238340b684b989224cbc0e2c649182105b67068ba510960bd43f3893509da12e484f853b038a0f541a0909b21260efc0b644b99c1a2e9442586150c7a1fa43e6867d097210742bc85a904fe30423f4cba51bca107225cc63d08fa12e46c98c0a8fcf185487d47e587da493c23a938f0bee47ba3f1c1e726e51f662a0800a87e3123408c83f08fa7079c59a47bf9c5219421dcc00b20b20ee23bcc6150ef11ef68ba8a8c8f430f5422083408f2f03143cc47958a060d023c9c6010a7e47dc66492028a4b149489e478fa3aa4d4a3c2c497245a49aa358c3af0d611dde03d88fe8ee31144255475b80160bd236ac073228238a2337c027161a071a2eec49d18a5165e30e866e8acb185481682be86eb49e48f342fb83ce143a0e4c1c90aea0bec89b8c9685f707242ba82fb226e324217dc1c90b2e15d4629861309b21d4417d86d5255e437424e83750aca31f47938c8485f7177464d41c98a96423c629861305f618b43d3876f0392322c3ad8c928393314c30982fb0c5a1e9c3b781c90b06297c646903515d246f46ce8c85093a3c9c63e45dd8b0615942ee476d83aa09523b0c61d0a6f14dc6f5475b92621d460ea8a8c8e9709fc2bc879325b51cd65858277151d17be24b91e08a1b031403843798a7e15bc1bc850d06da35542e8437986f21a7c2e845b180f609ac76145ad80c201f41d091b0895f42141a844258b6216b21a8c253001105a61f0816884bb15c4147825d266631fc798428587c2184423e849724d617bc98f87c90f961f3c3a487350e5212bc21284c100820a141a8941a8e8b076451b46efa6d6096426746e787321d72370d18522e610841d393ab0fe91b5e01c806d000e03147d746bd81560a6a120c27704811a8e0558d568cff372c0f385fb1b5d19ee02d80611d6d16761d8859c88ab40441d390168413176c0418823113e210422a8209129504be894805303c604bc314466f8a6618e2285ce8b0a1517e60f38a8c84d344a430d8a8c837b06f4134866e855715cc6da413382663b5a097c5f90be6139431382ab025e00ba099c13306c60d9485244e78ae6139c0f0850c8cef)) (q (ReplayFast.packedGroup 6 0x475436d901100c20e6c3cc81391d2e05642869361079209cc7ee8b7d200d00360af81391d2e3ea4006901502b2033a006c00d201e000c6f9841506d6134c1a084ff203102f680d8267200d003600680bf1f51003600181351eba04e4194815f096e3a5c7d49327017a1b32001c00310be0032067c0cd26a61a1c8e08e3680e30634066873f0e8207a48ea86cf26a601c49b084f71de609c47ee91b9200d028e003868f0db61d72001d011001a000c04dc36f2031022e01993b320361f1c80640659d2e47549a980711de6412c01ecb7d1fe5000e09a8f5d1f52405409c8e9707360334006835d006637c48078039000e0c546af86850d0e1a3c8c291c10db60194779800305323de2001c003083e108c02d807901d21acc33582a109c217a2006cfa90272026c4a1800d0016315c28e89c0801b04e474b800d0136403c0af808b202a00f43c68ef2807b00f40af80331be605dc0bd8f79019e01e40c48c5f027203340198e9700b600e400391d70d0a1a2c17e86cf035e0ef439682750536401a045c00d006637cc09c8e97018a028c045817b07aa033e48d8de08117026c80781391d2e00e40af8ef301161a5405ed1d512864d4a051c09b201e04e474b803902be05dc779808b0d2a475405e9352801b026c8078115089e04e47d48e97001a168405181390179028e01c80c5083600cc03686850d1e45cc36d80a3202a22bc80884550f89028e06786b7202d003604d900f022a04e474b80391f52031409a8f5d089e106c00d80ff017a01b43428687230a1b649b88753001a03ac05184ed066a101c1ea8711202a1ebc3188204817b026c4a140a38a9e406204dc1391d2e045404d8fa9018a04d47ae844f2022018402a8329003603fc6f98fed06820c4c18e901300fa0e84051901502b2000c2108423083e314420687470eae40643ca86351fba2f5c01b9361053a1a14343915d22e61c7c0dd874f0cd6137c074845b070d028e1ea853d2031026e80881150066106c09c8e971fda0c7c09a8fa91eba000c80a88af017a17c480c87950561019e4579014807b0d9409c8e968067019c77980d11d2e016c06990070066405c7d4818d0146405425e809b073a00f40f080bb0156036480180d7049e342428686850d161a3c36786db1c5606c435b8f7904ea0b6206cc05b031a12f41ce807b04c64af4a0885950d9e47540d8827f0a19035e06b803c80cf00cc80b8fa9031a028c80a84bd073a078405d83c30e821b3c0d780d91e523ea404d80ab02be058c03340d98146405401990171f5212f41ce81e1017600ec0b586990115035e0e8822c8137114406b80d91ef2026c77981631f51026e019803d0bfa114406c846d0c9e3de406b815f1f520584794809b055e0a9c11240d9807a035c0af86a281af028c80a8033202e0e7401e80bb1f5212f406b900d031a0b2420d84a30dba1b440d740d78146405401990171f5212f40f080bb1eba4c9c36480d58dc24042019c03d01aa3ea403780a3202a02ec0198e9701ae03448038ef300ee4044030839b01ee036409c8f2902fa00ec0b680890d221cb480682671fa2406a06ccfa900663a5c0688ef301ee035401e80bb0156403416485bd1eba3de43b980d881ef00f4055815f02c6355c7bc406f831640341648f5c806700f40348fa9202200cc069900700b603dc7ae818b014640541cd80bb00de4754a0893fd200501be034803d03c2028c80a80bb00da01bc01a815681ef00f406a80ab01ee0a94098416d846208dc8f1900281ab028c80a80d51d2e033c7d44157855e3ca2093cd5b1eb9033e12d901080cf055c7bc403d81aa033c808803d1f5200ce7798e970066028c80a839b03c202ec093825b0d2a1ce439f83c3096e102422880bb015606d404588d9038901969a986870db21a148b9803307361e346a79177036a0f14033816f02e215ac03240cfa02200f40f080a3202a02ec06880d31d2e033c80781fb00de01b401a90191e520dbc0b641fb8146405401e901101a23a5c7d4825b0736078405d80ad0d0a1a3c36d81fb079212dc691900c84b7106c21580031eb907ee8b9803d01a2033c80780d3200e3a5c0519015202237cc2d085a5203640641b787bb0a22147c703840f1bb6404a067c0d3200e034474b80a3202a40441cd81e1017600e480c8d5f00da1444342868f23aa1b6c06785a10b4a036e3dd901a819f028c80a917322ee106c7d480d3200e0e6c03081e1017637cc99583c9202612dc97b8f7900f206249d994112036036c801403d807a405c0519015097a3ea201ed0172022033c7798fa900ee01840519015073a078405d803d142a35d201ec0a3202a0e741a28e9701ae401c131900305121cf48e0803d22ea3f72093c1e10f1d033e8088061202e0784051901501a6401c7d480cf202601f4093901b04ce16942ca4127a0260c6c7d480d3200e034474b80610146405480b81e10aea07ec093900e83f70e7401c86e70f161cfc39e867104261c8c37d826306660fd41c14127a02601f47d4818d01a6401c0688e9700c2028c80a81e104b6400c131812703f6165212dc0512026034c0688e970146405412d806f049e3cfc281901880df3a5c684806f1fb9096e0519015073a078405d86850d1e45cc36d8e07079207ee28885a10dc5033e0699007014640541ce81e1017602b41c783c9019e) (ReplayFast.packedGroup 6 0x11448a9403d86da3a5c80c80351ef2016c0308045202601341d1818d00fa404402c803d092e1e5a02cc36d203200d47bc803d008a404c18d805906da3a5c80c80c500b60d74030804d0746063403e87970b5a48ac25b91ad0df60d6c1c3858301ee0f5201ec0f5032a0204001803301720ec480d826704d6401c80690030b8e393c12691a8806b3a5c06280031e5200d402d8061008a404c02683a3031a01f422b8e41257245fc1658697014a1b240d682fd04e2401c0fe925b007a08c40448ef280b301840458f79010201640ca8071008a404c02683a3031a000c794803300b600d4062806d0d0a1a2c8b9871f1ca61b3c0d780b90762406c808831b25864d5c2498587070d016602680031e523d7402c8e97006a031403680d50d0901661b580591de64e4c06c8c53086610e421e93d700420f52045c04d008a404c0018f2901c6115c96492b91d2e1afc8ca81371eba01be3fa901080c3000c794815f02d64e4c779405182be35a2026d017011a0134030803b00a20562030d017011a00cc94c4051a1023bca026d017011a00cc94c80031e52405c05f8e97006a031403691d5009a404401d8ef300a201847ae818b0282022a030d017009a00ec779805100fe023404d8c532022011480983a10636000c79480bf1d2e00d4062806d0d0a45cc1aa861723aa018403e80331be237cc0ce808b031201bc7bc900d01ea38743e382cf20360c84289802f0366199c07280e70ef60fa2045c07f008a404c1d0806100fa00cc04580b9200e0edc80d87771ca2400a05fc04d011a00cc949403b80063ca40b5803a80cf02fc06282ff1de50136019804d075e023406b83d6809b0114809901107420c6c046809b201e035c026873d0d0e019c1aa806100fa405436b80cd26563a5c0c185a10a2215f406d40d7a01e011480990110742000c79484b709964054066800d07863a5c39e874123821b3c0da8ef3122a057c09b93271eb9019e04d808d008a404c80883a10e4e46b439f804d096e132c80a80cd0785013602290130066019c37d804c8137404402290130006035c794408da022011480980031e520d7404d8449011a035e20d842b2586052c7ae408d90be403c0229013202a40641bd8e97000e1a1438f804d8ee21a6a022c04d1de63ea40018f2902d6011401d4071826e3a5a026cfa9011a403c06b9015019a01341cb83b3076a404480b814720360d7c0c684bd035e057c48a8e971abe01c49d8404d81ae40547d4808d201e000c79480eb009a106c21590111eba0e6c1af87c5029743fc6ae404d81d6000c0268e97122a052c263817f08d20e420a5c04d1d2e2454075800325ee05fc24384ad0283067c806404d81ae40540a080eb1f52000c794804d096e4bdc3548f78809b035c80a808d201e001c34586cf01d63ea406680850066013405c40eb9f52035c80a80cd011a403c0018f29202e063425e8147035e057c0b089151ef23a5c1b280070d0a03ac8084147a022023480786cd23aa001c74b91ad202e03448bb4141811a403c1af9010824f1fd421086b924621f12046c0031e52023477980d7007605ac7d440f78b66406a043c14700d900ee0018f29007603847ae80e31ef2021c8d48d5a807740540018f29018600ec355408d806635a4042831d011a432a06bc0451f5101667ae80d30316000c7948059096e0ddc06b40d99eba404494e91a081af00cc45791cc81a7000c79480e102d600ec3538d5c80d735747ae4045a0220eb40198df301a601ac74b8377253a0f641eb901701ae3bcc02280971e562452035c0d32022000c7948069018a01ac342868b0d9e03640af816b1de649f49c984691286405c075c6e1024d03661d6803301b2217c1eb40d9896e132c0d7818d202d01ae06280031e5200d403483ad006601ac036835d12860f6418e90191aa6171c68440d3a022000c7948f7901c605840c480d31d2e00d406280eb0d9a1b2c8ea917900da053406c894281d740440698e97018a000c79480351ef206240b083ad07760dfc01981af096e0f5c1ae836b00da4b24807868508b245cc8c280eb03ee1f147ae819d08a9034e7bc83ad000600cc1bb929d07ae405c26880d31de601140bf809481d700cc44240d988a20e3206bc4b71f52000c7948033031a02fc0b581af0d9a22148ca81951eba108459e40d380063ca401d8077074e018425b80e30322059c7d480bf1f4e35643cc86cb046245e40a6814b08a208741ca88812005034621080ec81470d2c34f93e2809b000c794819d03323d747d48f7902c24c9a006c0071b5a1b9a001c1391d2e4044051901502b20e6c026900f0192003400184b7006635a477987b926a5028e05190110006003426884cb1f52405c068900f00aa4e4c20a8ef3026a10e42258f5d08423fb488192cd2032009c2a187950b7e056c1a989f881a3000c7d484cb202e04e474b80c520220d8401c806d02821a12051c4490005013600184b701450036026900f001a3bcc7d481771ef20624001815f096e04e474b8039018a06bc36691d5019f250c036404d801a3bcc7d481771ef20624026815f0006033c068836d1d2d034625b8df3018a06bc36686cf23aa03447ee935b200e095c26940d1a69637cc5c3824f0dde401c80184552579033e0068ef31f5205dc7bc818900f2057c00184b7202a03340d786cd0da2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6418b8fd680d3014403380310b6a01a401f850f16fa3bbc1258eff00b6140c2d084b70e5a1cec03581dd07923f5a035c03f00b612dc033850f16fa092c77f8051006216d403487971dde1cb436484f705da197c8398503009211240f3808880d33d445b490b680cf143c224856f0cbe2d048e580ad0016476a01fc0310a1e140c2988049089201442b7865f1d1a3b44763818d00ce08ac5a091cb1d9e16d41258b7d227a02b476a8eab1cd63a74005829504d600fc02f823103f1019e0248e8d00a23b440c680310a1e14c42d084b71d9a019c03e80690b8e16d41258b7d227a3b3c76a8eab1cd63a74061826b010101a6028804900ce3b34018850f1da23a342b7865f0b4212dc75880cb00ae3b3c2e88525078e3a7439d805f04ca394a02bc0490d1215bc269404b9e0a41d433d8fc320f240c4822906b0746063471a4041809215bc0204031806211240258057088615bc2f585f11b8a388432f8069234e0aa414a939a80d3112402585eb0ade110c21c865f0b961b941e683d300d1015e221844b087211242b7804b0bda141c1548009262a310419480210fa604ac9598056809715bc0358443089214246e284390092012c71485ff055e04ec2b785072206197c3e982a527360574098404b8ade01ac28384430892012c1a185091b8a10e402482830bfe43c42aa406b889217cc00584430ade138c32f87d3273619445f286e4809736242844049889215bc03580490a124b2c2f985fb0bda012c2218bd6809301ac224856f0cbe1a7c02485d507a601ca035c4490ade14c427782010d3e0c1a02bcdd51959014632f805700a2067c71484c7240d014626380511e6e015c6c38f310cbe0bdc714920680af015c028856f0cbe19cc035853100da163426585d080db3cdc6c385d080d7014425880570ce601b42b7865f0b9a17543e384c90f7d015e050805100da12c43e3865f061901460368051051a01aa028c09900da029432f8057086e129c2b780511f722f1c5f2809b19b204ac137806e8133197c02b856f0ba2014425388ad1f72131c21240578722129c2b7865f079e0f4c02b85b30b8e026426740578ade015c2f984ce80af0f4c1e7856f0a12080414184ce80a34a5496885310ade197c0288435085e015c27183431b8a4b3459f866e814b129c254856f0cbe1a9405283d3060e14c42ea40a5894e12a405c406d9dba02cc21b8435001600540538073014a15bc32f85db017a01b434e85cd0ba213242e140bd804e005494a805111c60d0c5d78008816702c405784b4814b029432f84c721e90286050800a814b15d40508e29033e028e00582f681370284287809b0d3e0a0a050c56f0a7e02ca04dc50f03ce143c0058647001245a404d84fd0c5212d204dc65f0ade132c2e540998ade173429e85d10be61e6c714802106f2067c13e80990df234fa046c21f0481022e2b38f2c81130f7466481a71e59021e2958f2c8103017c33c40718bda18e2037ccdd1836160c30891e480db02c42cf406b8822002a033ced107463b32032cab91d65018632f8609226e18b43d8830b05f61c7429880610ace151c535406195f2160c57b40338c26125c019405983ea000a028c531252a4b4427185eb0506158c1b680a2809b295498c8a48808b4e6410440418506122201ec56920a600ee38a91fa803f1f6400f40298036438a011c02b004600a4427403582260aca019c605237d000e7d4803500763bcc020800300b60bfa001c04d006a405425e80cd008a404c1d1818d00fa000c3cc815f006a00ec7798051201e00cc6b4400380b23d7401e80352022000c09b815880070114809831b23aa46b401a9015019a000c794876700c23cbc74b403d806a00ec7798051201e013480a84bd019a0634019803c80b300d40269015097a03340c6803300ca401c02c85a100ce4654366868d0361019e0018f2901c201bc026405980063ca40708035009a405425e80cd008a404c1d1805880cb000c79480e1009a00d480a84bd019a011480983a300ca01661e380590e7d01960018f2901c2013401a9015097a03340c6827503621b3402cd011232a1fd2028c041006a00ec779804d202a12f40229013001a0bfa020d01106ba0144020900e80a30114809831b009a00d480a84bd019a0e8c00683c31d2e1cfc03091ad0ecd01061ae803500763bcc0269015097a03340c6803306e20dbc032803d8d9a01440d74035809a0634022901300063ca401a900f008200f402c835d06ee3a5c80880c500da47542d64059807a00d4026818d008a404c0018f292022019c2d6806b232a0162035c03d00063ca401a900f008201340c680452026019c2d691ad23aa01b496180611d2d01a6269865107b619642274059928604dc068806a807b016401e8e9720220186068804c807b217c0348035128600d4807804d2022000c7948041014201b4342804520260e8c6af86e10a223d740309007007a16ec2ce403da03615f480c803d18bd016605080031e5200d48078041008a404c02c8e972022250c043405980b203b2030c03304c6099c80690032036020c3e14059806a403c0018f29009a357402c8e9701a63bcc84080031e520384022901307460d74093901080b343f434580a100063ca401a900f008201a4067403d8b8e16cc05e4035800600d41b6813a806b0db401a8f79007a) (ReplayFast.packedGroup 6 0x4e3c0934111824e15c498b811107161964681801b026604c43a388c300f201f422e84950e4a1f3c0a0888922460f8c1988844828301e403e845d0ebe1c3c09fc07b023504ce03c807d00f6224c4898bb91946445c6f1413180f201ec8e88131111e378c43741318eae01e403e845c8223044432c8126825f21d46f18898824f01e403e807b110e236c4698dab0f121c3c08dcde310d104460bb817901ee1e8c15c410da39204fa07bc38b167608bc1c5914f00fa01ec6cc8e0b0eaa43e470740f5904a18549aa40ed90ca210c96c880481d70ba416f40e78c322382072c4290221038617b913d05a5024e1a8890d01c2094c546912903aa03fc00d80930ada18248fb8f2d21ba1e9c17385e30e92101c842899a81c303841758e4681c715b479640e18c12006c2b690e68127057c10a856d01260bbc0ea80e31e59024e0af82ef0ada08c4276809301ca006c0a480e081cb0854177856d0126038e641801a81c30bbc2b68215012649a445091f708fe006c2b687a70f621dbc38e84f309ae038c05e929701c2311205ec0bd2429038e00d814515220386943854881bb278c60d81ab199d036e2a7909c80e70a0c511807281b3151406e40d78b6e0f5206aca5512ce06ac54a40d394aa259c1fc8a9481a3140c72240cf98b215a44d58b8f06ce3002066d0850011031e2ee8c8081873854871409194ae317c13c92ea80d30244299937680830b943b4403180d2030c23f815f018e00c45fd83bf0082305a018c0910061031e22680c385d2033406780d10186336406382e908fe125c30980d30eca1f2425f86530b4600ca069c74926ca44142b093ee81a30ba4066847f0b4212dc1028412819f0ba4066847f092e168425b8cd5022e02e43b28033195a111410284be819b11fc24b867681870ba423f835d0af64b7c2e087c90f961f3c38387490f521ca447680c3089a031e2228cac81870ba423f849707c20a142038419098100c630980310186316c2bd940100162fea061c03108fe0efc209403193ba00c44e040bfa2320fc205ec2eb0ada1bb49d290528173180c3bf40b783be0982046c567011902ce01c85ae80630efc3098497006102b609784e30c51029617685d681030bac04040a189d6080a04fcedd09f5026e01285768133065c7154089918a006a043c3730a2902062b58d8480df07ac1cf406da6ce195410d857504b901ae299856f084d01a60d5837480cf34ec5c140619c02328a02fc3371209016e6278d411c62286202cc5cf05d6410c38a405784160162028c2250559012e29993748093001c1ec40418af21e1201fc10d02360e7c6e140318cc618f431f400d84fe4dea003c56f0a2e1124006850f007e001c62a80310552079c0438f2d00c211ca018c00b03ce26ea003c03f0062003428780410a62112400581e70dd2001c31e8238800f10e400684490016143c0f38031007e1ba43c980070c120124873834f0ace2bba024c00d006214c48738bbd00c2305201fc031007314f45e340378c0a396a006c0310a7a14c4003844918c210e42c740078062014400383972396012c2d98d1f16d20e6485b4007806214f4298800d0082012422480070b6a16cc6308a6f07ba140c96682070419001e0068041006214c429e80510ade197c2d084b700ae13542e881cf007200fc02d8037013e01ac85990b7254e001c852405ba04a408c0648007254e407a01bc05f00b6140c9538ff91faa083c01b80c51042408202dc4b700b63f5c7e780c9000d017e136861f216a092c5c5405b818a016c25b805f000e42c45c583932396092c5be802b016e3c5c77e936d0f32058c7cd405f896e428c5c583932396092c5be802b016e3c4477e936d0f32058c7ca403f8072010401885310cbe15bc02b85d1039e012402885a1096e3a347688ed51d9a3b3c74e806b1716033402f826d04962df477e867880730104018853100ae073c02880490b4212dc03e80391d1a3b4476a8ecf1d3a01ac066805f04da19e201cc0310a7a0034537844918c201042988057039e012402880390266409c281820f1ff900e60188057008214c40e784490a7a00346308a6f007e10e401c8cd8807f40a485d820f06ca3ffc28190a8807314f465c849d0b0634ba006c03100a200fc033800d0b66171c0258039018e03147dd404b80960e8c1d590b4809742cc1d290bc8073143c018853100a200e4025913d204d00e632f80490d12143c033800d00da00fc02880310a06171c835803900d201ac83c406d80ee01f403c8f151f3231fc9b581790f4501ae0c6819103263dd47e58f5901ea2e6a034cfa12089012e25b80510a1e00c4281803f00ce00342d985c720d60124298853d00d2072c7e38bc718fe012a034c03900b6408c7d5900b205201f40c682671ad61e5c81086c902be13dc63f82771ac63bda006c067007e016c018850f0a0601442b7865f0b4212dc839806d00d22da42e88fbd0a4a00348519055203e3f3c03e821104ca0634702914b1e2208c4931400d9f7a2da401c800d000e415c8588fd70422099403e818d2041001e003836512490036811800d204901a6033803f0062143c2818531096e16d4125913d00d2187c8119025001a407a034c5a10062143c281803f00ce16d41258b7d1dde01ac25b805100da0634034406da14a42cc00690b680d707747ea8fcf1f6a)) (q (ReplayFast.packedGroup 6 0x3ae0cd82f6806b17ec2748034813b027414b40e7815647bc16288cc813b111c0f3857326820ae41928224813332e4656892d199d02069fb833f214d01f6301860516d5005e00b802280f743bc0e0822e80f31cd461f407794a228945694075a252450202cc201056900ee23f81a309361302017c5670ab1000601787a7000100be03c8707027e00bc000d1f7000100be44380010f4e00bc01d88db00b2094c2c2808080b3002c3c0870700fa01ec439805910b624f43de855f206e14e4467403b80021e9c01d800b27960bec546912903c6236c03a83570a7e03bc1148f828077000417d870710d200ec02c8824807701e403d82e705c20a7c426402f910e00bc3d3800104a61c1c01d885b10e6016603c807b1ae500ee00082fb105e1e9c376856b0076075402c880a80770954000402f8f4e1dbc01d8569010203dc03a807900fa01dc9e582a5151a44a40ef81d51c0613cc46784d70c4a17fc0178f8b1e0e05dc2d5402f8c4a03c4191802e810313b403c807700f64f2c54691291e7e3be47bd91a302ee35c201dc7a70dda000401d82fb151a0754417807700f615ac02c824705ce201201dc03b1279016603b807b048500ee000807d00f61e0c8fb4001813a016404c803b00f201ec000844b107a360c36191d11bc6209a000c059000202040d580eb10290206000805905da00ec03c80770102360c0b988150902110440740818d8a1c6c987805880030164176807900ee01ec13b80010102091431e81730d8a1c6c90a400184ee000402c803b00f606ac07380eb0d062ee2075c44b0075039e225885881030d3438c921480030164176807700f6000413d80e7010100063a8805905da00ec000807700f603ac5368277047e1bc4362844b148103ae01d805905da01dc03d8ded24ca233c075856d09b246cc27940eb80ee01ec40b8277047e039e1a687190601016607380010fc202643eb807700f61f5413b80eb0c7a0162075c00101ce1f8404c87d7020e1fac30287d504ee0bac87185670ff5026607a809901d603b46518107888e00ea076c0e7080204ca04cc0ed01d601e403e807b020e1e1c39281110132042c23d8d6d0f6e0434176855d1195043601d80e7111210c4446410b81d6230a04cc00701d6041c3c3872502221e2438780e701320432083c03b01d601e403e807b020e04446d5810b000e24842208d6d11e5044603c807d123a35b43db88ef085e2422085c07900fa35f448b8d6d088223aa083c03b00fa01ec08388d31b56157c7908761119d041e3af870f01ce01e403d812f007601f403d855f020d03b6076803b01d600043f8807900fa35b43db87eb08621fba07ac0eb000201e403e80f50fe21174076c75f0e1e03b207ac0e701ea0ba41768864820f012c46740f588fe03ac073807900fa01dc07a888f08ba1d7c363817501fe44a4422812310c903d607380eb1b0604c436140eb81ce01e403d80f5020e03ac43a88991292378c38686c51b063c9c49740eb81ea041c073807900f6042c08880eb10c9044603c813e821b01e403d88771bc6226a085c0f5020e01f403d870b0e1a1c143628d7d0abe233c01d80e70096225c49f8d831e4e24a2083c03b000201f403d87fb0ffa03b438587051afa157c3fb88cf0a7a4dd207ac09911a503b600080e700f201ec3ef8de30fc1026604c809d81ce221a04cc07d00f636ac3c4870f00f2046a01dc09d129a039c44e800110060bb443c80990e0e00ec410409d8002200c073889d013a24dc6c186c323a203b204ec0e7113a02744918007128201ec7938821107e07642b68240813b02743af870f01db026443c409d8002200c23d807900fa35b422f88f707ce10bc487409981ce227403c807b1bc5000647080e708960004076807900fa01dc78381111f150006434809901da03d417a855300f201f403b807b1bc61c3c7c990391e1e38ec3e8817902ee3ce47e68001212e195c23386071cb1000603c807b1bc61c3c3e8870d0e4a01f4248800110b211748f388552262214a000c49100f201ec6f1870f0fa21c34392870b069a1c24380815f00fa1854000883d08ba479c41c9131106d000614f82e5013a000403b807b0102042c00d84bb0802041a085c6430fba15846f0894881eb01e403e882910ca224c42282e722761c3438787250fa2117489191e7111e1244898888c81db026403c810d0922042c076882910ca2114173913b241e448a076c10b05ea049c08686930922026403c807d00ee01ec07a80ed1bc64d54385870d0bbe1854772834d0e4a1184128808110aa4c5c43040f580f201ec07a88268217049c08686930c420e2c03a807900ee44a408582a5151a3b8c2e987f32249049e086869300f201ec7bd411182ee44a2086c10d024e05dc088912905ea01ec8174127828a044604c915a821b02648ad807900f63e04086807b00f23e14088892f0af2160c7be8933119e499417a411180f201ec77080990ed604447bf410d80f201ec7c080990aea3b8403c807b0ed63dfc0868111897a3dba086c07900fa01ec4498bb9107a24bc6f185671e3a156a04cc111013201dc03e8ee724363c3a04cc10d02223b8403b807b1af2049c0a082f5013218842fa414182220502086c127028e0bdc086811100f201dc7724147824e47220a2c07700f63be20a0c07700f63bea093c63b090e) (ReplayFast.packedGroup 6 0x463c642407d8ec2007202ec087003a0214034807d0122017452b800d1771017602e801a80fb180c3028c590672328a034ca57010e00743b08c5f04fe01a417e93df010e00743b082e505fa464435e82f910d6418a034c091010e00742238a5700361d8462f827f0186438c03493e48053025462f8091010e02840518a5704fe0074025844700fa00a2051c2e51649028604a8c5f154e09ec175809105fa007414b84470036030a04ac01d0ec2021a048ccc9010e024400e861d18b215a429b8c5e8123012c00e408798b6005452b851100ae00545a240858ec2317a041c1d901190176223801d803a002c0aa801518c20bec08e403d80160054004401d803a318400a805c803b002c5fd8c6114ae0bec00e8c5f000e00848fb87b10e3a173c01e401d94ae47dc00e87b080d7003c0354071981603ec390840480d734940f382ad0a12139408940558c3209a403580550a7a45a440c406b8a7a19642b785cd274601ac003844d02a1015632c800f00e2003c3f1404d815e02c4259400f83ce003a000c1930001003e29f8015015238e400785c5045e4cd2007c53d0a7e00840548e39001e01341488d69055501362b9800f077214f404385310a1e3364308853f0042001c105879f1ad24e4c5e685d10aea013474280831fbe0154804408399b2019c0fa8b430356264a026c0d50099003e00784e509ce3b74089867e803334fc1178019012a02da03fc65b0b2d01ee147801280930d7402440738f5638a202ac2131d31000600087b280a700048b84035800236ea012ca8d0a6a138c0a1907b004a0d7428894131d7e014c1d880551b02420c9ab92310d1e00d403f93531e1900d629a907b06ba14440128053076201546c0908326ae1cac87e833d066e138c0508e33100e00d4433405589c6203402a405389c614d40a1941320f60094029837c80b30094271850f0a6a050c83d8053101a142a029c53506d61414843805321060ed40e94053873614d421d835d0a224d5c18d87270e561bec87e8053058e419a029c33b0a6a38cc27186251c4200d418c8451070100d615d80df01f203f47b586ad1f21009629a8f42802b0a94158892b004a070c1038049006a00940e1807328260a0c02982a50c4a14842ff89030fb60ffc005807b004a377431282a528260a0c2e98049006a14940e180730a4217fc3ed890303aa014c00a822f00b20acc2fc80ff18b2020c06388351935020e629860d21b631a42e48c7c80b307540f78a57044e01642988091243101ee31282a5004a504c1418049006a070c03985210bfe1f6c4818625054a0b5401a802528260a0c06885110a4a014c024828322a601ec7598fbf205e3e1c834905f20ba062406285b080e7002c04180852732081c15b88b880a7009400a8035054a002c02985f9151a152c0ef81e52826148414188fb273236e2029d129004a012415280a31b722a3402981c3227a01cc07640a394ae002c9cc8883105a176c13b9040804b44bc1528035002a009407892670c4a0b4c0cd80a2804b0094894403d95c625bca038ab4804b005408a844e802b0a94310801505a6002c07582d6802b00d431b8015151a504c14180490bf2316430181df054a0acc0298621006a295c0058025015e44f43b0852118be23ec48185ff18a64364053825921a21bcc067803d08960fca053c049002a2a34a098283004a02bc15282b300a6077c01a913d0a4223ec62986211206002c3b086bd18be17e462c860314ae4004328847502f61bcc06c40258c420a94005842905ee0b5200ac621054a002c00a829724ca0ac40059169054a038200ac049001602b402480a718b2295c07281d9001600943108035054a0aec7f2801505ae3d8489e85250a220bdc6ee904d208a061c8248421024900560538049001600943d58703002a2842072c04915bd02b61348090804b029c31082a50dd60b4a00ac00b004a005403f9399105a176c0f6823c814f01240058ded052e024405393992081029e024800b1bda024414b8e17015a002c6f682970092024415282b1006a188402482a503d6078c27e8903089612ac6379048806b0a9401a82b080b3302464d8aeb011a2ec201ac0e5272e002c02c80ef28260a0c0e180a7054a0acc4868053021204d416a9399006a389447d9295089e089c32f85710ca2134c0c040e580b20394077c2a508590396a098283014e070c02c82a500160acc47a8109026a0b549cc81131c4a063c00587030b35036601e80ce814f039402cc059054a0acc31286210c4e012452b800b02720454825844f014e0a5c0f380d8814f189431086270092001c0e44059859a419a02ac6250b36149a024c04900aa03bc1ee8a8d225204d408a8053001601649cc87ab0d620bdc179861b267e113c2cc81c301e50166168922922790126894805501de0f7426882830092170c02c404988962a34029810900aa03bc09a80a705060f7426980f501ee14045a5804881ef153c02c40a781de0a0c02a83dd0016029c05583d301ea14bc45240f581de01542a6805881e3152c003854c81df0a9409c82b280b341c484a907a80ab10a4152800b00aa188431280ef0f561c0c02c82b1121a04841c48341009301241eb40ef80aa189431082a5056204848334055a2c20a9400587ab00b204ec141811500aa2f5a076c1c709c607b2056c0ad1519))) (q (q (ReplayFast.packedGroup 6 0x1e72025c02f0096304a01fd08509860022011c02900ae28ec011895705f600fc1738a20807f143c17d803d007e12dc00d80591e5a08840378c4d230e000202cc2fb007e12dc00d83471e59008e017815f0046286c17482fb1485008e51d815f007e12dc00d802f00b229b4011860923ee3cb43d387a50f621c1c866871d280e294c252806900da28c2011c05914da00fc25b801b1e5a00f428782fb00e2008a02cc03f0b4212dc00d8f2d005e29a417d8346807f00fc004803f007a005c02b850f05f607ac0f1809f06ae29b402c8a270ad6052400d93c11e59016600b83570d4100fe0179085007e052489480ff00b22584539862f0902455453f4059807e44a407f8a8d029247dc3d38749007a078c02c8249055229f400d8060807f00fc02bc02f14d100fe842803d05f6253c533843f000e0d1c6c68f2c800b006c01f833b0009012e32f82e500ae1584025407183d6143a023c445003500be014835100e213b47a491f70f4e1dbc017804709e607542df404789b62efa017c07700e247dc3d290cd0f5213b43008f49005e182402380790d760b9403f4079a3ee1e9c3b790cf06560cbc49886090f4a433420181b9054601e403fcde5183101e68fb87b10e3a1e94866912d147a484c89b8dbd0756032c0c6826711ae014a023d1f70f621c7466d8c1705ca47ec535402f80e201dc0178a8d225203fc02381df27960a942768f4923ee1e9c3b781d509e6135c3a48cdb11aa46dc66b862512061df4000407780e232ac6de8ca880e301c403b8c0b008e00f42b880791946197c1e78057176501e60388077181642144e991f70f621c74a038bb280ef421401e91f70f4a433403b8079014a10ec8f389d480f301dc23e8071007a47dc3d3874900f101de0388a8d23ee1e9c842803d0e9201dc6e88079a25210ec07f910e80ef47dc3d3876f03aa24c44ef91f70f4e1dbc0ea8047007a24c42b880770cbe0f3c02b8bbe80ef120401e91f70f4e1d24894843b01fe380465840718cc2488c0234057a3ee1ec438e9213250244da023c05715f200bc023405d88d6000202bc09300ab112401e4047895e011c25b8093156e12bc02384b7012625c42578047096e47dc3d8871d280e024c566404780ae0154023807112da374402e4071808e25c48fb87b10e3a173c8fb87a712a636341714047a3ee1ec438e87a700e2011c05e8d8d277d011e2dc8071007a47dc3d3825f09da18043698ab70ac247dc3d8871d226e484c2ba826f0cea011a038cc0b09022b3402ec25f01c5015e0498af280ab10fc01e404b9e5a367423a912a80630aec02b8cd8805b00b404d4029888a00f200fc2a527962a3411392668003000400f800a80030004607401f889a00a2000c031197a00a400082fd003e0bd49a08055013a079c02e9040806300048428b57009600c4661404b8ad229943a58cc08063299415d80310a22015a018ccbf0ec200a66628029003e0022017d1f70f4e1dbc3b68930805300a4662801f04a500a665e804b00e233148fb87a70f021c1c0188029161634b410f82db001600bc5bf80591a5501c666291f70f5200c430085a1256a36f458482e70d7605249928cea809732f40188cc500962f7451f8e3f1579012e65e800117be21c40108a1d23dd00c617d8cc48053130c000401fa10a000604a844d00523314223800b002a0074025800119ce302c4f3801f0c061d842258ced0c16328a00fca7116ce015c674400194ca275c00e80770016007c240807100f2000421e8c2d010230f43b08b97089630fc0188c3880031854240832d251a4c3c38a87170ede1d2438090a7081a101408081030bc6179c1f284f505820b0c0eb800080f300545ab4071803a01dc19684470016007c03c843d00e21d1c866800b185a112c8f38c3880f3120400e81ab09e2112c6904077888e002c025801f13f630ec0c280770356112c68e4077801630ec00a8b7b0c0a3d5c98787150e261c1c86691eb17b2022c9b3405d80ee01e2025c05d1dba15cc01480a1009601ac698404b80fe0054050805d00aa012c5368d2b00ae2dfa050c07f002a002c02e8029003e33145328b57181e012c13f8bb7123e32fa04ac029198901fe296805d80523314226805d0052330c03f8cc481230bd470c407f8016303c005807700ba0a5c532807f121632fa03fc01d0a6601fc1ea93af20b501760148055198900a6014860900ba08cc76c8f47044618b43d8871d0a8e32840a481a080bb017400f8f2c80bb00a495a803d005201742df81eb004708840f1802306ad00a60488015089200a2048c2fb003e08545bd8bd9226e06fc9b3808b18f63cb2045c5511a4d00a617d808b042a2dec68e8029001646f421d8d048117022c00f8cbb0bae275a045c01f121a006c7968069181d021e2268014803f4f1404882e9172e007c30c8be0803f0244174801f17b2022c10a8a8d010e2f72048d3c5003e26cc4fd861913fe08548fb8a8d0f4e07543b7893113f9007e9e2809105f6079c04a82e91366007c4ff4095972e007c5f04091811625d41748abc81170b9c177899e810f47dc3d3876f03aa24c45ec82fb15790216173808a80d32a340f3806880fb005418782f1226e0f2c97d40698b0a3d2202eccbd0ada2bc2014c2bb0011007600e844b002a002c5fd806900ba27241768029010e295c03e8c5f04fe) (ReplayFast.packedGroup 6 0x32401f80830da6190c38a870f011a173c044408d8136018416d802480a7014c01f860519ee0294034804f181601c42b78039054a212401281d50119014e0648053010700fc00d80070112020402c80e501060092029c0b3210a014a059c00f0da61c54084803f0a8e044a007c00f0169014607593bc801f158405b80df001e34940f380b300a101ae022806a821b421403d41078bb2328a078c4db0049030e27980c30111010623b849505ca03c416e85df00810006086848b0002123423a8059022a041c049803f0112181494241159816025430287790227421403b4107891a11d40838111812601fc01f86050019041e000848b091a043403e80b319ee1de4083410d80b2042e1728080821342140264107a10a022a082c07f010209fc01f40f98af201fa02ec0f900b9040e23b807c803b0da400e410186c2007207ec363003903ee1a7801c8003121c00040f9890a000207bc483000103d631d8000808b3b7402240f388fa102a019c47d006503c62f0845a8187076401f40b18186110c05840ef80160372076cca318160fe4013402f805e11e401d40eb82a60002020c7c90cad00c614f861505ca1b4c36091bf26f6010437f91d10942127c06582bf037a431a002c005006103960028cd48133001404c40d3800a034a06ec00501b9019e002806680b7001402d4045800a0112071c00519b10386002874481bf001411d40d9800a0c9a06ac005025503460028204819f001495540cd800a045a064c0050525031e002814e818b00141ef40c3800a0a2a05ec0050e6102de0028f62816b001495940b1800a4a3a057c0050ffd02b60028938814f001448840a5800a23e2051c00519c902860028b76813f00145ea409d800a343204dc005173d02560028c4881270014656408b800a2d8a044c00515f902160028cb88103001460d407f800a337a03ec005199d01ee00289e280f300144bf4077800a2d0a038c00516e101b60028a9480d300145814063800a2c52030c00515b901660028bc280ab00145644053800a2cca027c005179501360028ab0809700144df4049800a26a2023c005149100fe0028a6e807b0014583403b800a2a1a01ac005145500be0028a36805700144fc4029800a29ea013c00513e100960028cdc80470fbc000401983c62304008c02b00de2282004c0c900a50016002814900320bec00880190012027c0028023004a00f428781e31ece009c482864b0621009e00b880680230064004802300aa0094304803d0a1e004431687a70e92006c796856108e642ac96789050652009c8828b74802300440e18d8a804b36f40048055003600948fb8f2d0f4e1c1c23980631f8100960118009000a0bf402a8019004a2ee40148ac7179200f428781e3070a00445e94029803201545dc91f70f4e008c004801b000a18042b785190cc24b4429892950d6a08a419481d3005208d408292d303c600444ce9051157500a68fb87a5219a000424a89010aea413c26640258032008c00482e7004a2aa4013c53123ee1e9437e8609226e0a7c2ba82bf03de14a2012c2e723ee1e9486680230012015400c8b13007a143c0f191e700222c12011c00900aa006c00280190046143c0ea8ff7004a14641dc853f0452009c8fb87a70f5a1e943c086f7219a00a401780350ace3cb417385830aae4c8442e8901255e0dfc2488b2b07d644c40004035803600d461b8b2f1e5a07d40279218806b1a045af402f805e2ab43408ac4805f47dc3d686f708c62174551402995ee006c5618f2d05ce2ef2013c60917724b1c0138d37010a2c3a013c12d1555009600d860123ee1e9c01286d305f6009c5dc82e7162236f45894027a3ee1eb437b8027005236f49628af880532abc014868117e900a642e8aae804f085c0138bf119f62abc78f8b1a804f38fc57b402585f642aa004d08500320bec02a800923ee1e9c00d8601004a42ac36940259ece36f479d4009800a015400c856f0cc200f428782a5225214fc012843b1c6644f4328812923de005c6f3813500de16642478027009a07fa002c055000a1584014803d008e3cb2002c01905f600f4002864d08ea00bc29f803500123cb201ad1f70a561824185402f803211d417d90ab1e5a00a600c800985f6097a002c0cd0032143c0f1807105f600f402a8029000a1ba401e850f03c60bec0048f2d04422d3c037400581120012014c62b0cca42ac328863b0dd202d479640198052006401f802f12ee4954796802f1949006600c802f19a1006600c8dbd005e334a00cc01900f60064017803d079e012c5dd4019805e331c02c803f003200242df830f228245d42c94019803201642d0803b0b0a00d201dc43b007900d68fb87b10e3a1ebc394802f006a2f44a038c0c806b00ec23f802f092e4abc6e38fe9097e162c2c481a9112a012401a401980b215c48fb87ad0dee00fc011802f00c21464004898f0cc20a3c42e8a090a720f4400c4061807e48fc017803f0ff201644d080611e5a01f479a4061805e4e2c1a485a710fe26da02cc059007e36f401791f7141a1e9c23f86011e924bbc5f64059a3ee1e948668609005e379469a403f819a00fc143803d00b2421401791f70f4a43345c291230876344202cc0cd050e00f40178dbd1a6647dc3d290cd005e479c21d8d0e80af0c448f793410c8a19342fe85f11806)) (q (ReplayFast.packedGroup 6 0x1d6c92980051d66144482f906701fa2244831400d81fa417a004c44d0001001e2258000800b42040029341021e0804073817c800b001410081cc800b000421e8001001601cc05d80ab000a18d409c844b108e0acc000844b0272005409b84472102002c17a85fd1aae469442b800720ca417c1d3800912b625644af842123e100260018f871f7e3d940f98762800f005400582f51316251c4c64005802a002c17a90668003000400480a900120034003807d000210cc002849701090016004800d000e00640008433121a4c6c22286570fa21f3c38e872901de002400680070032001406a80b10606130404a400d801e033c00280c50019003e0008005052e03144868090801b006400280d50162438c0404009801e0044000801f0012040c00b80e5001a02fc02c802506520b943ac40098012004600c801280130024006c015003e005c0008433010a01ec03e93e9011500260008023003e005c00680e508661abc194801526360164008863d007e006c32b849100124fe499b401b8f921f2c3e8876f0e661c7427c801d0426484a008c01705ca057c118800101ca10cc3ac808500fa00fc045849723ce0dd42f79113053e047c3e481a504e2159438381f1036d00360068019000211140068001017e006c002801505ea007c99e8021004e004405f808f252612342e1802901fa3aca014c1190181009e00080111a0602fc08c802d011e4a4c00a8b0d1d8a4bc4012822f01fa21b484e80d7207500861ea80d101b5007e22180008037038c000801b088a03ea00dc0010866021200cc3590001003e2228000801b01640068013000a00042198081010a01ec262803300fa03741ba400d802e0164000800501b20334072860301622434221800f088a0034068805a802f001404040138026001404080bd016203943019285000a000422180d2802702f400280e50c060004030807907f2110c0314011802a17dc0ed93bb0da9003e0008433005e01b2004c02300b900160a48001800200143179129055203fc04c40058116005c01f809300b2185400280130022006406380e501721bfc14f82bf03e2003c67b9157058203a416187c9224606448f5857f0b021aec39780c309ba022405c86df04f2076441982191bbe0cbc00440178036038c0008011000a16840058f1b0782005c15887f3060a017a00dc0050af6016400280130022184400d85e5009a01c417386050cd9006e02c80130022003c01a802905ce00da00cc0010022015c9a0810f062207ac9dc809716fa01d4184401381620004143801a80230094002809300222a340f380e5225203fc0ea89310eea1c44009801b2376177c2034013800a15e40008011151a079c072800f03aa24c43b787910b5209bc00940118116001400881e701ca075430a91bb004900460458005003e006400082870022003c058807b26fa016200cc0110042006c007805926fa0062010c005003f168407c802480334d0403d40118c0a024a002c07f001e00840138011057203fc002802900da03cc01d40058002002c2c28a8d1e360ac450e80e5053a009c98d8019001e038c0028071014201340708168803314e4586401180fe0084000800b0b0a006478d8011003e078c0f5884e803f01fc0108027003600042c2800f19ee007c01a806d0076183c1738046803f01fc0108001003244fc0018cf701ca009c98d8585003e01a401e804d00c647c41f08497057a03c43a1401f803244fc00180e5004e007c0718067000a40d46ff80a0803f009c000800b0a7233dc2c2801b001e015c11480c7004a40dc10f8bb90c1e027a00cc027000244a407f801b0b0a00ac651806300da027400c83e101ca007c203402b804e006c0008585001e00ac03480a3003233dc30782e7009d007e3a686f5206a038c09a801e805744a407f8027001e03cc04240198002002c2c28027225203fc00c800f014a02b407980a6804f18bc0004021855200060408059000202c40104001a10a0164040808b0042006c1728001021e3e3409e8b810e0e1c5408283008043000400781108003016400090850002005401c8021008a33dc00780b101b2009c917843b0055009e010804519ee00e400080d9001e02c41b3802701da10e4051402787c616446cf40018042011401c800101b233dc00780e5046200c40388281004d00c61f1808b01620a7c1408615009602bc86f84db006100060108039008a33dc00780490002025403b810b0ef10006007800100fa043c0bf813d0081012617a8e291e5500e6010804519ee03940078033003600e460582e501da1b0400091d1210a043c0b28070808b15c403540398c0a0084019801b001e00e4197832b02161b4c0228715010201f4a03810c808b020436091d10da61f2437f803321c61da4065807d007e022c1388615053e45948918b81058207c424c8ea48073009401080330036042c3ac403381ea197c07b881280430204007802101aa02c40198cf7007e022436987150a8e0162019c093004200fc0078039000e02c406a86050c861c3c0468077002a0254019843b181900e600380b101aa1814369871500720154031940700f100e605886d30e2a151c90a804903562ee2010c00f0002032402980830ade001c02280210072006c50e884900de4ef4028813d020e181488f91571771020e67b800f00a6) (q (ReplayFast.packedGroup 1 0xf540028eb3001a418a001c75b20be000410580030eb60014759800b0012001c08080fd20c6419c0fe8065087a000422380428013144410580030012) (ReplayFast.packedGroup 0 0x2021c000844d00061d6c0008761000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30933 : (runProg 6 (evenMask 217) (s30933,get4 s30933 0) p30933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h92 h93 h94 h99 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,Z7560,(R u1 Z4 1)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨Z2136,Z5590,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6452,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4423,(R (R Z7756 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1202,(R Z5160 u84 84),Z1202,Z1202⟩,⟨(R u62 Z2367 62),Z5685,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z6766,Z3339,Z3339⟩⟩,⟨⟨Z447,Z4598,Z447,Z447⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5274,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2599,Z5786,Z2599,Z2599⟩,⟨Z3575,(R (R (R Z6992 u28 28) u31 31) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4952 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1893 u38 38),(R Z5490 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2834 63),(R Z6068 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3803,Z7340,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4183 u84 84),Z7607,(R u65 Z27 65)⟩,⟨Z1038,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1038,Z1038⟩,⟨Z2207,Z5610,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z6516,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4471 u38 38) u102 102),(R (R Z7796 u31 31) u52 52),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),(R Z5190 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u63 Z2417 63),(R (R Z5709 u38 38) u102 102),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3386,Z6813,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),Z4639,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1695 65),Z5310,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z5819 u117 117),Z2643,Z2643⟩,⟨Z3633,(R (R Z7073 u31 31) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z754 u80 80),(R Z4973 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1990 7),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6204,Z2878,Z2878⟩,⟨Z3841,(R Z7400 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R (R (R Z7688 u28 28) u31 31) u92 92),(R u1 Z44 1)⟩,⟨Z1098,(R (R Z5108 u84 84) u93 93),Z1098,Z1098⟩,⟨(R u108 Z2280 108),Z5630,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3193 62),(R Z6589 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4518 u38 38) u102 102),(R Z7840 u52 52),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5229 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R (R Z5728 u38 38) u102 102) u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3446,(R (R Z6847 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z605,Z4687,Z605,Z605⟩,⟨(R Z1759 u102 102),(R Z5439 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2706,Z5850,Z2706,Z2706⟩,⟨Z3692,(R Z7153 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4991 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2048,(R (R (R Z5539 u38 38) u93 93) u102 102),Z2048,Z2048⟩,⟨Z2920,Z6292,Z2920,Z2920⟩,⟨Z3878,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4359,(R (R (R Z7735 u28 28) u31 31) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5136 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2321 u61 61),(R (R Z5661 u38 38) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3305 126),Z6714,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4547 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),Z5248,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2522 57),Z5755,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,Z6920,Z3512,Z3512⟩⟩,⟨⟨Z653,(R Z4915 u84 84),Z653,Z653⟩,⟨Z1822,(R (R Z5461 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2772,(R Z6004 u99 99),Z2772,Z2772⟩,⟨Z3756,(R (R Z7238 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z5009 u38 38) u102 102),Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z5564 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),(R (R Z6364 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4071,(R Z7494 u99 99),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7579 u31 31),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2160 u44 44),Z5596,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6468 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z268,Z4431,(R (R Z7762 u28 28) u92 92),Z268⟩,⟨Z1207,(R Z5165 u84 84),Z1207,Z1207⟩,⟨(R u126 Z2386 126),Z5691,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z6782 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4607 u117 117),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5288 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2608 u122 122),Z5794,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3593,(R (R Z6996 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),Z4956,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1908,(R Z5503 u117 117),Z1908,Z1908⟩,⟨(R u63 Z2839 63),Z6108,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3809,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R Z7617 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5069 u84 84) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2213 u44 44),Z5614,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3069 u127 127),(R (R (R Z6536 u28 28) u31 31) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4478,(R Z7802 u99 99),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5211 u38 38) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2434,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2434,Z2434⟩,⟨Z3413,(R (R Z6819 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z525 76),Z4651,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1712,(R Z5421 u93 93),Z1712,Z1712⟩,⟨(R Z2662 u99 99),(R Z5828 u117 117),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3645,(R (R Z7097 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z773,(R Z4977 u93 93),Z773,Z773⟩,⟨(R u7 Z1996 7),(R Z5525 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6224,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3860,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R (R Z7694 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z5113 u84 84) u93 93),Z1102,Z1102⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5636,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u126 Z3198 126),Z6612,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4528 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z5233 u93 93),Z1379,Z1379⟩,⟨Z2482,(R (R Z5733 u38 38) u102 102),Z2482,Z2482⟩,⟨Z3469,Z6860,Z3469,Z3469⟩⟩,⟨⟨Z618,(R Z4711 u117 117),Z618,Z618⟩,⟨(R Z1763 u102 102),Z5446,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2715 u84 84),(R Z5864 u117 117),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3708,(R Z7165 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2055,(R Z5548 u93 93),Z2055,Z2055⟩,⟨Z2924,(R Z6308 u80 80),Z2924,Z2924⟩,⟨Z3882,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z7740 u28 28) u31 31) u92 92),Z141⟩,⟨(R u7 Z1141 7),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,(R Z5668 u117 117),Z2336,Z2336⟩,⟨Z3318,(R (R Z6721 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),(R Z5254 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2547 121),Z5763,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z6933 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z658,Z4922,Z658,Z658⟩,⟨(R (R Z1842 u44 44) u52 52),Z5466,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u62 Z2783 62),(R Z6024 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3762,(R (R Z7252 u28 28) u92 92),Z3762,Z3762⟩⟩,⟨⟨Z909,Z5014,Z909,Z909⟩,⟨(R u57 Z2099 57),(R Z5572 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6396 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4082,(R (R (R Z7522 u28 28) u31 31) u92 92),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4154 u84 84),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u1 Z18 1)⟩,⟨Z976,(R Z5047 u117 117),Z976,Z976⟩,⟨(R u108 Z2173 108),(R (R Z5601 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6488 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z290,Z4442,(R Z7771 u31 31),Z290⟩,⟨Z1224,(R Z5173 u84 84),Z1224,Z1224⟩,⟨Z2401,Z5696,Z2401,Z2401⟩,⟨Z3372,(R (R Z6796 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z479 76),Z4616,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R Z5294 u117 117),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2613,Z5804,Z2613,Z2613⟩,⟨Z3613,(R Z7009 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),Z4963,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2848,Z6172,Z2848,Z2848⟩,⟨Z3827,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4212 u38 38) u102 102),(R (R (R Z7645 u28 28) u92 92) u99 99),Z35⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨(R u108 Z2271 108),Z5619,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6560 u28 28) u92 92),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4488,(R Z7818 u99 99),(R u71 Z326 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5220,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2451 u127 127),(R (R Z5718 u38 38) u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R Z6832 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z545,Z4662,Z545,Z545⟩,⟨(R Z1734 u38 38),(R Z5428 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2693,Z5835,Z2693,Z2693⟩,⟨Z3653,(R Z7121 u99 99),Z3653,Z3653⟩⟩,⟨⟨(R Z783 u12 12),Z4982,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2013 71),(R Z5530 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2909,Z6240,Z2909,Z2909⟩,⟨Z3864,(R Z7420 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R Z7700 u31 31),(R u65 Z68 65)⟩,⟨Z1112,(R Z5119 u84 84),Z1112,Z1112⟩,⟨Z2295,(R (R Z5653 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6652 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4537 u38 38) u102 102) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1388 u92 92),Z5238,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2491 108),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3475,(R Z6866 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z629,(R Z4906 u84 84),Z629,Z629⟩,⟨Z1779,Z5452,Z1779,Z1779⟩,⟨Z2723,Z5964,Z2723,Z2723⟩,⟨Z3716,(R Z7179 u31 31),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2075,(R Z5553 u93 93),Z2075,Z2075⟩,⟨Z2928,(R Z6332 u80 80),Z2928,Z2928⟩,⟨Z3886,(R Z7463 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4392 u93 93),(R (R (R Z7746 u28 28) u52 52) u92 92),(R Z166 u12 12)⟩,⟨Z1187,(R Z5149 u84 84),Z1187,Z1187⟩,⟨Z2346,Z5675,Z2346,Z2346⟩,⟨Z3323,Z6740,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4578,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R (R Z5260 u38 38) u102 102),Z1585,Z1585⟩,⟨(R Z2581 u52 52),(R Z5770 u117 117),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3533,(R (R Z6949 u28 28) u92 92),Z3533,Z3533⟩⟩,⟨⟨Z667,(R (R Z4926 u38 38) u102 102),Z667,Z667⟩,⟨(R u108 Z1859 108),Z5471,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2813 126),Z6040,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3778,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3778,Z3778⟩⟩,⟨⟨Z919,Z5019,Z919,Z919⟩,⟨(R u121 Z2117 121),(R Z5578 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R (R Z6409 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4091,(R (R Z7528 u28 28) u92 92),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5054,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2187 u122 122),(R (R Z5605 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6497 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4455 u117 117),(R (R Z7785 u31 31) u52 52),(R Z297 u102 102)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5180 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u63 Z2409 63),(R Z5702 u117 117),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3380,(R Z6809 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z485 90),Z4630,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1668 1),(R Z5303 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),(R Z5812 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3617,(R Z7036 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1981 7),(R Z5514 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6188,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3833,(R Z7377 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4223,(R Z7654 u31 31),(R u1 Z39 1)⟩,⟨Z1080,(R (R Z5103 u84 84) u93 93),Z1080,Z1080⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5625,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z6576 u31 31) u99 99),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4500 u117 117),(R (R Z7825 u52 52) u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5225 u93 93),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨Z2456,(R (R Z5723 u38 38) u102 102),Z2456,Z2456⟩,⟨Z3430,(R (R Z6842 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4668,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1746,Z5433,Z1746,Z1746⟩,⟨Z2698,Z5844,Z2698,Z2698⟩,⟨Z3665,(R Z7139 u31 31),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z819 1),Z4986,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z2024 u99 99),(R (R (R Z5535 u38 38) u93 93) u102 102),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2913,(R (R Z6256 u28 28) u92 92),Z2913,Z2913⟩,⟨Z3874,(R (R Z7435 u31 31) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,Z4343,(R Z7717 u99 99),Z88⟩,⟨Z1121,(R Z5128 u84 84),Z1121,Z1121⟩,⟨(R Z2316 u61 61),(R (R Z5657 u38 38) u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3301 126),(R Z6684 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4542 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1392 u92 92),(R Z5243 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2509 57),(R (R Z5745 u38 38) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z6876 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u93 93),(R Z4911 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1790,(R (R Z5457 u38 38) u102 102),Z1790,Z1790⟩,⟨(R Z2741 u61 61),Z5984,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3735,(R (R Z7195 u80 80) u99 99),Z3735,Z3735⟩⟩,⟨⟨Z877,(R (R Z5005 u38 38) u102 102),Z877,Z877⟩,⟨(R Z2079 u102 102),(R Z5560 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2936 57),Z6352,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4056,(R (R Z7473 u80 80) u99 99),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4415 u93 93),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R Z5154 u84 84),Z1195,Z1195⟩,⟨(R u62 Z2354 62),Z5680,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z6751,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5264 u38 38) u102 102) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2586 u52 52),(R Z5779 u117 117),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R (R Z6972 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z687,Z4932,Z687,Z687⟩,⟨Z1863,Z5481,Z1863,Z1863⟩,⟨(R u63 Z2827 63),Z6056,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3784,(R (R Z7322 u28 28) u92 92),Z3784,Z3784⟩⟩,⟨⟨Z938,Z5027,Z938,Z938⟩,⟨(R u121 Z2125 121),(R Z5584 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6428,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4100,(R Z7546 u99 99),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R (R Z7568 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨Z2141,Z5591,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6456 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4424,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R (R Z5161 u84 84) u117 117),Z1203,Z1203⟩,⟨(R u126 Z2377 126),Z5687,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R Z6769 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z458,Z4602,Z458,Z458⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5275,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2602,Z5789,Z2602,Z2602⟩,⟨Z3579,(R (R Z6993 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z703 u94 94),Z4953,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1894 u38 38),Z5492,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2836 63),(R Z6076 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3805,(R Z7341 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4184 u84 84),(R Z7612 u99 99),(R u65 Z28 65)⟩,⟨Z1041,(R Z5064 u84 84),Z1041,Z1041⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨(R u121 Z3058 121),Z6524,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4472 u38 38) u102 102),(R Z7797 u99 99),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),(R Z5208 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2423,(R (R Z5710 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3388,Z6815,Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),Z4643,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5418 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z5820,Z2644,Z2644⟩,⟨Z3635,(R Z7077 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z762,(R Z4974 u93 93),Z762,Z762⟩,⟨(R u7 Z1992 7),(R Z5522 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2881,(R Z6208 u99 99),Z2881,Z2881⟩,⟨Z3854,(R (R (R Z7401 u28 28) u80 80) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4315 u93 93),(R (R Z7689 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z1099,(R (R Z5109 u84 84) u93 93),Z1099,Z1099⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5632,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6592 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4523 u38 38) u102 102),(R Z7852 u52 52),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R Z5230 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2478 u64 64),(R (R Z5729 u38 38) u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3451,(R Z6851 u31 31),Z3451,Z3451⟩⟩,⟨⟨Z606,(R Z4696 u117 117),Z606,Z606⟩,⟨(R Z1760 u102 102),Z5441,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2709,(R Z5858 u117 117),Z2709,Z2709⟩,⟨Z3696,(R Z7155 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2052 u38 38),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2921,(R Z6296 u80 80),Z2921,Z2921⟩,⟨Z3879,(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4360,(R (R (R Z7736 u28 28) u31 31) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2326,Z5664,Z2326,Z2326⟩,⟨(R u126 Z3306 126),Z6715,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4548 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5251,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 Z2535 121),(R Z5757 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R (R Z6922 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z654,(R (R Z4917 u84 84) u117 117),Z654,Z654⟩,⟨Z1825,(R (R Z5462 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u62 Z2774 62),Z6008,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3757,(R Z7239 u31 31),Z3757,Z3757⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5010 u38 38) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z2089 57),(R Z5566 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6368 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4072,(R (R Z7502 u28 28) u92 92),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7581 u99 99),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5043 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2161,(R (R Z5598 u38 38) u102 102),Z2161,Z2161⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4432,(R (R (R Z7766 u28 28) u52 52) u92 92),(R Z269 u38 38)⟩,⟨Z1208,(R Z5167 u84 84),Z1208,Z1208⟩,⟨(R u126 Z2390 126),Z5693,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R (R (R Z6783 u28 28) u80 80) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z472 90),Z4610,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1654 u92 92) u94 94),Z5289,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2610 u122 122),(R Z5798 u117 117),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,(R (R Z6998 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),Z4957,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5504 u117 117),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u63 Z2840 63),(R Z6112 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3823,(R (R Z7356 u28 28) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R Z7634 u31 31),(R u65 Z32 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5071 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2222 108),Z5615,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3071,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),Z4480,Z7809,(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2448 u127 127),(R (R Z5714 u38 38) u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3415,(R Z6822 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z526 76),Z4654,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1720,(R Z5422 u93 93),Z1720,Z1720⟩,⟨(R Z2663 u99 99),Z5829,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3647,(R Z7100 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z774,Z4979,Z774,Z774⟩,⟨(R u7 Z1997 7),(R Z5526 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6228 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z3861,(R (R Z7416 u80 80) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4323,(R (R (R Z7695 u28 28) u52 52) u92 92),(R u65 Z65 65)⟩,⟨Z1103,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1103,Z1103⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5643 u117 117),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 Z3201 126),(R Z6632 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4531 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5235,Z1384,Z1384⟩,⟨(R u108 Z2485 108),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3470,(R Z6861 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z4716 u117 117),Z620,Z620⟩,⟨(R Z1764 u102 102),Z5448,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2716 u84 84),Z5866,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3710,(R Z7170 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),Z4996,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2062,(R Z5549 u93 93),Z2062,Z2062⟩,⟨Z2925,(R (R (R Z6312 u28 28) u80 80) u92 92),Z2925,Z2925⟩,⟨Z3883,(R (R (R Z7454 u31 31) u80 80) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R (R Z7741 u28 28) u92 92) u99 99),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2342,Z5669,Z2342,Z2342⟩,⟨Z3319,(R Z6724 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),Z4567,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1515 62),Z5256,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2548 121),(R Z5764 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R (R (R Z6936 u28 28) u80 80) u92 92),Z3525,Z3525⟩⟩,⟨⟨Z663,(R Z4923 u93 93),Z663,Z663⟩,⟨(R u108 Z1855 108),Z5467,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2787 62),Z6028,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3763,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u90 Z910 90),Z5015,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2105,(R (R Z5573 u93 93) u117 117),Z2105,Z2105⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4083,(R (R (R Z7524 u28 28) u92 92) u99 99),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u84 84),(R (R Z7591 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z982,Z5048,Z982,Z982⟩,⟨(R u108 Z2175 108),(R (R Z5602 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6492,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z294,Z4443,(R Z7773 u31 31),Z294⟩,⟨Z1228,(R (R Z5174 u84 84) u117 117),Z1228,Z1228⟩,⟨Z2402,(R Z5698 u117 117),Z2402,Z2402⟩,⟨Z3373,(R Z6799 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4623,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨Z2625,Z5805,Z2625,Z2625⟩,⟨Z3614,(R Z7014 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5511 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2857,(R Z6176 u80 80),Z2857,Z2857⟩,⟨Z3829,(R Z7364 u31 31),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4214,(R (R Z7647 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5098 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5620,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3102,(R (R (R Z6564 u28 28) u52 52) u92 92),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z327 71),Z4490,(R Z7820 u99 99),(R u71 Z327 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5222 u93 93),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2452 u127 127),(R (R Z5719 u38 38) u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R (R (R Z6839 u28 28) u31 31) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),Z4663,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1735 u38 38),(R Z5429 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2694,(R Z5839 u117 117),Z2694,Z2694⟩,⟨Z3654,(R (R Z7129 u28 28) u92 92),Z3654,Z3654⟩⟩,⟨⟨Z811,Z4983,Z811,Z811⟩,⟨(R u71 Z2018 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2910,Z6244,Z2910,Z2910⟩,⟨Z3866,(R Z7422 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4335,(R Z7704 u31 31),(R u65 Z69 65)⟩,⟨Z1114,(R Z5121 u84 84),Z1114,Z1114⟩,⟨Z2302,(R (R Z5654 u38 38) u102 102),Z2302,Z2302⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u92 92),Z5239,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2497 108),(R (R Z5740 u38 38) u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3488,(R (R Z6867 u52 52) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z632,(R (R Z4907 u84 84) u93 93),Z632,Z632⟩,⟨Z1787,(R (R Z5454 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2726,Z5968,Z2726,Z2726⟩,⟨Z3719,(R Z7189 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5002 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,(R Z5556 u93 93),Z2076,Z2076⟩,⟨Z2929,(R Z6340 u80 80),Z2929,Z2929⟩,⟨Z3927,(R (R Z7466 u52 52) u80 80),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4399 u93 93),(R (R Z7747 u28 28) u92 92),(R Z190 u84 84)⟩,⟨Z1189,(R Z5151 u84 84),Z1189,Z1189⟩,⟨Z2347,(R Z5676 u117 117),Z2347,Z2347⟩,⟨Z3324,(R Z6741 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),Z4579,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5261 u38 38) u102 102),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2582 u52 52),Z5771,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,(R (R Z6961 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨Z676,Z4927,Z676,Z676⟩,⟨Z1860,Z5476,Z1860,Z1860⟩,⟨(R u126 Z2816 126),(R Z6044 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,(R (R Z7298 u31 31) u80 80),Z3780,Z3780⟩⟩,⟨⟨Z922,Z5022,Z922,Z922⟩,⟨(R u121 Z2119 121),(R Z5579 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4092,(R (R (R Z7529 u28 28) u52 52) u92 92),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u84 84) u117 117),(R (R Z7596 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5059 u84 84) u93 93),Z1023,Z1023⟩,⟨Z2189,(R (R Z5606 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R Z6500 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4459,(R Z7788 u31 31),(R Z298 u102 102)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5183 u84 84) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u63 Z2411 63),(R Z5703 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3382,Z6810,Z3382,Z3382⟩⟩,⟨⟨(R u90 Z486 90),Z4632,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1672 1),Z5304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z5814,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3618,(R (R Z7058 u28 28) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R Z4969 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1984 7),(R Z5516 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6192,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3835,(R Z7378 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,(R (R Z7658 u31 31) u52 52),(R u1 Z40 1)⟩,⟨Z1082,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1082,Z1082⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5626,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6577 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,Z4502,(R Z7826 u99 99),Z334⟩,⟨Z1341,(R Z5226 u93 93),Z1341,Z1341⟩,⟨Z2458,(R (R Z5725 u38 38) u102 102),Z2458,Z2458⟩,⟨Z3441,(R (R Z6843 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4674,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1752,Z5435,Z1752,Z1752⟩,⟨Z2700,Z5845,Z2700,Z2700⟩,⟨Z3689,(R Z7145 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z821 1),(R Z4987 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2030,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2030,Z2030⟩,⟨Z2914,(R Z6260 u31 31),Z2914,Z2914⟩,⟨Z3875,(R (R Z7437 u80 80) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4347,(R Z7725 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5129 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2318 u61 61),(R (R Z5658 u38 38) u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),Z6688,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4543 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5244,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 Z2512 57),(R (R (R Z5747 u38 38) u102 102) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R (R Z6891 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),(R Z4912 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1791,(R (R Z5458 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2743 u61 61),Z5988,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3737,(R (R Z7205 u28 28) u92 92),Z3737,Z3737⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5006 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2081,(R Z5561 u93 93),Z2081,Z2081⟩,⟨(R u57 Z2937 57),Z6356,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4062,(R (R Z7488 u52 52) u80 80),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4416 u93 93),(R (R (R (R Z7752 u28 28) u52 52) u92 92) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5155 u84 84),Z1197,Z1197⟩,⟨(R u62 Z2358 62),Z5681,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,(R (R Z6754 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),Z4590,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5265 u38 38) u102 102),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2589,Z5780,Z2589,Z2589⟩,⟨Z3551,(R Z6973 u31 31),Z3551,Z3551⟩⟩,⟨⟨Z696,(R Z4933 u117 117),Z696,Z696⟩,⟨(R u108 Z1864 108),Z5482,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2830 63),Z6057,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3787,(R (R Z7333 u28 28) u92 92),Z3787,Z3787⟩⟩,⟨⟨Z940,Z5030,Z940,Z940⟩,⟨(R u121 Z2126 121),(R (R Z5587 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6432,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4107 u117 117),(R Z7547 u99 99),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4135 u84 84) u93 93),(R Z7576 u52 52),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5038 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2157 u44 44),Z5592,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6460 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4426 u38 38) u102 102),(R (R Z7760 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1205,(R Z5162 u84 84),Z1205,Z1205⟩,⟨(R u126 Z2380 126),(R Z5689 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z6779 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4604,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5282,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2605,Z5790,Z2605,Z2605⟩,⟨Z3589,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4954,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1895 u38 38),Z5496,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2837,Z6080,Z2837,Z2837⟩,⟨Z3806,Z7342,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R Z7613 u99 99),(R u65 Z29 65)⟩,⟨Z1046,(R Z5065 u84 84),Z1046,Z1046⟩,⟨(R Z2210 u44 44),Z5612,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3059 121),(R Z6528 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R Z7800 u99 99),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2428,(R (R Z5711 u38 38) u102 102),Z2428,Z2428⟩,⟨Z3390,(R Z6816 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z518 u12 12),Z4644,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5419 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z5821,Z2646,Z2646⟩,⟨Z3642,(R Z7088 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z768,(R (R Z4975 u93 93) u117 117),Z768,Z768⟩,⟨(R u7 Z1993 7),(R Z5523 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z6212,Z2888,Z2888⟩,⟨Z3858,(R Z7411 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R (R (R Z7690 u28 28) u92 92) u99 99),(R u65 Z62 65)⟩,⟨Z1100,(R (R Z5110 u84 84) u93 93),Z1100,Z1100⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5633,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3195 126),(R (R Z6596 u31 31) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4524 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1367 u31 31),(R (R Z5231 u93 93) u117 117),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5730 u38 38) u102 102),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3456,(R (R Z6854 u31 31) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z609,Z4698,Z609,Z609⟩,⟨(R Z1761 u102 102),(R (R Z5443 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2713,Z5860,Z2713,Z2713⟩,⟨Z3706,(R (R Z7156 u52 52) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R u65 Z843 65),Z4993,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2053 u38 38),(R Z5544 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2922,(R Z6300 u80 80),Z2922,Z2922⟩,⟨Z3880,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4371 u93 93),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,Z5665,Z2332,Z2332⟩,⟨(R Z3315 u127 127),(R Z6716 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4554,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u62 Z1504 62),Z5252,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2541 121),Z5759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6923 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z656,(R Z4918 u84 84),Z656,Z656⟩,⟨Z1831,Z5464,Z1831,Z1831⟩,⟨(R u62 Z2777 62),Z6012,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3759,(R (R (R Z7248 u28 28) u31 31) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z907 90),Z5012,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2091 57),(R Z5567 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2946 57),Z6380,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4074,(R (R Z7512 u28 28) u92 92),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u84 84),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u1 Z16 1)⟩,⟨Z971,Z5044,Z971,Z971⟩,⟨(R Z2162 u44 44),(R (R Z5599 u38 38) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3021 57),Z6476,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4435,(R (R Z7767 u28 28) u92 92),(R Z270 u38 38)⟩,⟨Z1222,(R (R Z5168 u84 84) u117 117),Z1222,Z1222⟩,⟨(R u126 Z2393 126),(R Z5694 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,(R (R Z6786 u80 80) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z476 90),Z4614,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z5290,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R Z2611 u122 122),Z5800,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3595,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),Z4959,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1919 u102 102),Z5506,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2842 63),Z6128,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3825,(R (R Z7357 u28 28) u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4208,(R Z7636 u99 99),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5088 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2241 u99 99),Z5617,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6548 u28 28) u92 92),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4482,(R Z7810 u52 52),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5218 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2449,(R (R Z5715 u38 38) u102 102),Z2449,Z2449⟩,⟨Z3417,Z6828,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z529 76),Z4656,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1726,(R Z5423 u93 93),Z1726,Z1726⟩,⟨(R Z2664 u99 99),(R Z5832 u117 117),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3649,Z7102,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4980 u38 38) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2007 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2905,Z6232,Z2905,Z2905⟩,⟨Z3862,(R Z7417 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4327 u38 38) u102 102),(R (R Z7696 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z1105,(R Z5117 u84 84),Z1105,Z1105⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5648 u117 117),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u126 Z3202 126),(R Z6636 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4534 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,(R (R Z5236 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u108 Z2486 108),(R (R Z5735 u38 38) u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3471,(R Z6863 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z621,Z4723,Z621,Z621⟩,⟨Z1770,(R Z5450 u117 117),Z1770,Z1770⟩,⟨(R Z2717 u84 84),(R Z5869 u117 117),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3712,(R Z7172 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z851 65),(R Z4998 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2064,(R Z5551 u93 93),Z2064,Z2064⟩,⟨Z2926,(R (R Z6316 u31 31) u80 80),Z2926,Z2926⟩,⟨Z3884,(R (R Z7455 u31 31) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4386 u93 93),(R (R Z7743 u28 28) u92 92),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2344,Z5670,Z2344,Z2344⟩,⟨Z3320,Z6726,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),Z4570,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1516 62),(R (R Z5258 u38 38) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2560,Z5765,Z2560,Z2560⟩,⟨Z3528,(R (R Z6937 u31 31) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z664,Z4924,Z664,Z664⟩,⟨Z1857,(R Z5469 u117 117),Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z6032,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,(R Z7294 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R Z913 u84 84),(R Z5017 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5574 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z6404,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4086,(R (R Z7525 u28 28) u92 92),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4163 u84 84),(R (R Z7592 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5051 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z2177 108),(R (R Z5603 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6493 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4445,(R (R Z7777 u31 31) u99 99),(R Z295 u102 102)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5176 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u63 Z2404 63),Z5699,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,Z6806,Z3375,Z3375⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4624,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,(R Z5807 u117 117),Z2630,Z2630⟩,⟨Z3615,(R Z7016 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4966 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u117 117),(R Z5512 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6180,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3830,(R Z7370 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4218,(R (R Z7649 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z1078,(R Z5099 u84 84),Z1078,Z1078⟩,⟨(R u108 Z2273 108),Z5622,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3105 108),(R (R Z6568 u28 28) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z329 71),Z4494,(R Z7822 u99 99),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5223 u93 93),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R Z2453 u127 127),(R (R (R Z5721 u38 38) u102 102) u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R (R Z6840 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4666,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1736,Z5431,Z1736,Z1736⟩,⟨Z2695,Z5840,Z2695,Z2695⟩,⟨Z3661,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,Z6248,Z2911,Z2911⟩,⟨Z3868,(R (R Z7427 u80 80) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4339,(R Z7705 u99 99),(R u65 Z70 65)⟩,⟨Z1115,(R Z5125 u84 84),Z1115,Z1115⟩,⟨Z2308,(R (R Z5655 u38 38) u102 102),Z2308,Z2308⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6672,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u92 92),Z5240,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2504 u80 80),(R (R Z5741 u38 38) u102 102),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3489,(R Z6868 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R Z4908 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1788,(R (R Z5455 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2735,(R Z5972 u80 80),Z2735,Z2735⟩,⟨Z3722,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3722,Z3722⟩⟩,⟨⟨Z864,(R (R Z5003 u38 38) u102 102),Z864,Z864⟩,⟨(R Z2077 u102 102),(R Z5557 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2930,(R (R Z6344 u52 52) u80 80),Z2930,Z2930⟩,⟨(R Z4051 u84 84),(R (R Z7468 u80 80) u99 99),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4407 u93 93) u117 117),(R (R (R Z7748 u28 28) u92 92) u99 99),Z194⟩,⟨Z1191,(R Z5152 u84 84),Z1191,Z1191⟩,⟨Z2348,Z5677,Z2348,Z2348⟩,⟨Z3326,Z6748,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5262 u38 38) u102 102),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2584 u52 52),Z5776,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3545,Z6963,Z3545,Z3545⟩⟩,⟨⟨Z677,Z4929,Z677,Z677⟩,⟨(R u108 Z1861 108),(R Z5477 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2825,Z6048,Z2825,Z2825⟩,⟨Z3782,(R (R Z7300 u80 80) u99 99),Z3782,Z3782⟩⟩,⟨⟨Z926,Z5023,Z926,Z926⟩,⟨(R u121 Z2121 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),(R Z6416 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4094,(R (R Z7530 u28 28) u92 92),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4178 u84 84),(R (R Z7603 u31 31) u52 52),(R u65 Z25 65)⟩,⟨Z1025,(R Z5060 u84 84),Z1025,Z1025⟩,⟨Z2202,Z5608,Z2202,Z2202⟩,⟨(R u121 Z3046 121),(R Z6508 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4463,(R (R Z7789 u31 31) u52 52),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5187 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u63 Z2413 63),Z5705,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3384,(R Z6811 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4635 u117 117),Z493,Z493⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z5817,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,(R Z7059 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R Z4970 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6196 u28 28) u92 92),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3837,(R Z7397 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R Z7672 u99 99),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5105 u84 84) u93 93),Z1088,Z1088⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5627,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u62 Z3191 62),(R Z6580 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R Z7831 u99 99),(R u7 Z335 7)⟩,⟨Z1355,(R Z5227 u93 93),Z1355,Z1355⟩,⟨Z2463,(R (R Z5726 u38 38) u102 102),Z2463,Z2463⟩,⟨Z3443,(R (R Z6845 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z599,Z599⟩,⟨Z1754,Z5436,Z1754,Z1754⟩,⟨Z2703,(R Z5847 u117 117),Z2703,Z2703⟩,⟨Z3690,Z7147,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),Z4988,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2038,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2038,Z2038⟩,⟨Z2916,(R Z6268 u99 99),Z2916,Z2916⟩,⟨Z3876,(R Z7439 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4356 u117 117),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5131 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2319 u61 61),(R (R (R Z5659 u38 38) u102 102) u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3303 126),(R Z6704 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4544 u38 38) u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5245,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u57 Z2515 57),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,(R Z6892 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R Z4913 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R (R Z5459 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2744 u61 61),(R (R Z5992 u28 28) u92 92),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3739,(R (R Z7217 u28 28) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5007 u38 38) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2082 u102 102),(R (R Z5562 u93 93) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2939 57),Z6357,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,(R (R Z7491 u28 28) u92 92),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4421,(R (R (R Z7753 u28 28) u92 92) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,(R Z5158 u84 84),Z1199,Z1199⟩,⟨(R u62 Z2360 62),(R Z5683 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,(R Z6757 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R (R Z5266 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2590,(R Z5783 u117 117),Z2590,Z2590⟩,⟨Z3572,(R Z6975 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4934,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1867 u99 99),(R Z5484 u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2832,Z6060,Z2832,Z2832⟩,⟨Z3789,(R Z7334 u31 31),Z3789,Z3789⟩⟩,⟨⟨Z941,(R Z5032 u117 117),Z941,Z941⟩,⟨(R u121 Z2128 121),Z5588,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6440,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4111,(R Z7549 u99 99),Z4111,Z4111⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4142 u84 84),(R (R Z7578 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5039,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2159 u44 44),Z5595,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨Z247,(R (R Z4427 u38 38) u102 102),(R (R (R Z7761 u28 28) u52 52) u92 92),Z247⟩,⟨Z1206,(R Z5163 u84 84),Z1206,Z1206⟩,⟨(R u126 Z2384 126),Z5690,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z6780 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z462 u12 12),(R Z4606 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1641,Z5283,Z1641,Z1641⟩,⟨(R Z2607 u122 122),(R Z5792 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,(R (R Z6995 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z4955 u38 38) u102 102),Z705,Z705⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨Z2838,Z6100,Z2838,Z2838⟩,⟨Z3808,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),(R Z7615 u99 99),(R u65 Z30 65)⟩,⟨Z1047,(R Z5066 u84 84),Z1047,Z1047⟩,⟨(R Z2212 u44 44),(R Z5613 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3060 121),Z6532,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4476,(R (R Z7801 u52 52) u99 99),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2432,(R (R Z5712 u38 38) u102 102),Z2432,Z2432⟩,⟨Z3412,Z6817,Z3412,Z3412⟩⟩,⟨⟨Z519,Z4650,Z519,Z519⟩,⟨(R Z1706 u99 99),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2660 u99 99),(R Z5824 u117 117),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3644,Z7090,Z3644,Z3644⟩⟩,⟨⟨Z772,(R Z4976 u93 93),Z772,Z772⟩,⟨(R u7 Z1995 7),(R Z5524 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6216,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3859,(R Z7412 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4321,(R (R Z7692 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z1101,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1101,Z1101⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5634 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z3197 126),(R Z6600 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4526 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z5232 u93 93),Z1378,Z1378⟩,⟨(R u108 Z2481 108),(R (R Z5732 u38 38) u102 102),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3458,(R Z6856 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z615,Z4700,Z615,Z615⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R Z2714 u84 84),(R Z5863 u117 117),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3707,Z7164,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2054 u38 38),(R Z5545 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2923,(R Z6304 u80 80),Z2923,Z2923⟩,⟨Z3881,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4374 u93 93),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,Z5666,Z2334,Z2334⟩,⟨Z3317,Z6718,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),Z4562,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u62 Z1509 62),Z5253,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2542 121),Z5762,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6926,Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z4919 u84 84),Z657,Z657⟩,⟨(R (R Z1839 u44 44) u52 52),Z5465,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 Z2781 62),Z6020,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R (R Z7249 u28 28) u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u90 Z908 90),Z5013,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2095 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4080 u38 38) u102 102),(R Z7515 u99 99),(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4151 u84 84),(R (R Z7589 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z973,Z5045,Z973,Z973⟩,⟨(R u108 Z2164 108),(R (R Z5600 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,Z4439,(R (R (R Z7768 u28 28) u52 52) u92 92),Z287⟩,⟨Z1223,(R Z5169 u84 84),Z1223,Z1223⟩,⟨(R Z2396 u102 102),Z5695,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,(R Z6788 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4615,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5293,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2612 u122 122),(R Z5803 u117 117),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3596,(R Z7003 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5509 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u63 Z2843 63),(R Z6136 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3826,(R (R Z7359 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4211 u38 38) u102 102),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u65 Z34 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5092 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2269 108),Z5618,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6552 u28 28) u92 92),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4486,(R Z7815 u52 52),(R u71 Z324 71)⟩,⟨(R u90 Z1322 90),Z5219,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2450 u127 127),(R (R Z5717 u38 38) u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R (R Z6829 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z535,(R Z4659 u117 117),Z535,Z535⟩,⟨Z1732,(R (R Z5427 u93 93) u117 117),Z1732,Z1732⟩,⟨(R Z2665 u99 99),(R Z5833 u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3651,(R Z7119 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R Z780 u12 12),Z4981,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2012 71),(R Z5529 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2908,(R Z6236 u80 80),Z2908,Z2908⟩,⟨Z3863,(R Z7418 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4328 u38 38) u102 102),(R Z7699 u31 31),(R u65 Z67 65)⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨(R u108 Z2289 108),Z5650,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u126 Z3207 126),(R Z6644 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4535 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5237,Z1386,Z1386⟩,⟨Z2488,(R (R Z5736 u38 38) u102 102),Z2488,Z2488⟩,⟨Z3472,(R Z6864 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z626,(R Z4904 u84 84),Z626,Z626⟩,⟨Z1773,Z5451,Z1773,Z1773⟩,⟨(R Z2718 u84 84),Z5956,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3713,Z7175,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),Z4999,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2073,(R Z5552 u93 93),Z2073,Z2073⟩,⟨Z2927,(R Z6328 u80 80),Z2927,Z2927⟩,⟨Z3885,(R (R Z7461 u80 80) u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z164,(R Z4391 u93 93),(R (R Z7745 u28 28) u92 92),Z164⟩,⟨Z1182,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨Z2345,Z5672,Z2345,Z2345⟩,⟨Z3322,(R (R Z6738 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R (R Z5259 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2566,Z5766,Z2566,Z2566⟩,⟨Z3531,(R (R Z6939 u80 80) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z666,Z4925,Z666,Z666⟩,⟨(R u108 Z1858 108),Z5470,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2809 126),Z6036,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3776,(R Z7295 u80 80),Z3776,Z3776⟩⟩,⟨⟨Z917,Z5018,Z917,Z917⟩,⟨(R u121 Z2115 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z6408,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4087,(R (R Z7526 u28 28) u92 92),Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u84 84),(R (R Z7594 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5052 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2180,(R (R (R Z5604 u38 38) u102 102) u117 117),Z2180,Z2180⟩,⟨(R u57 Z3032 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4447,(R Z7784 u31 31),(R Z296 u102 102)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5179 u84 84) u117 117),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u63 Z2407 63),Z5700,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3376,(R (R Z6808 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z483 90),Z4627,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1666 1),(R Z5299 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z5811 u117 117),Z2632,Z2632⟩,⟨Z3616,(R Z7017 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),(R Z4967 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1977,(R Z5513 u93 93),Z1977,Z1977⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6184,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3831,(R Z7375 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R (R (R Z7650 u28 28) u52 52) u92 92),(R u1 Z38 1)⟩,⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R u108 Z2274 108),Z5623,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),(R Z6572 u31 31),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4498 u117 117),(R Z7824 u99 99),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5224 u38 38) u93 93) u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2454,(R (R Z5722 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3428,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4667,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1741,(R (R Z5432 u38 38) u102 102),Z1741,Z1741⟩,⟨Z2697,(R Z5843 u117 117),Z2697,Z2697⟩,⟨Z3663,(R (R Z7132 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2912,Z6252,Z2912,Z2912⟩,⟨Z3873,(R (R (R Z7434 u28 28) u80 80) u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R Z7713 u99 99),(R u65 Z71 65)⟩,⟨Z1118,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1118,Z1118⟩,⟨Z2310,(R (R Z5656 u38 38) u102 102),Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6680,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4541 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u92 92),Z5242,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2507,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2507,Z2507⟩,⟨Z3498,Z6875,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R (R Z4910 u38 38) u84 84) u102 102),Z647,Z647⟩,⟨Z1789,(R (R Z5456 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2740 u61 61),Z5980,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3733,(R (R Z7193 u31 31) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z868,(R (R Z5004 u38 38) u102 102),Z868,Z868⟩,⟨(R Z2078 u102 102),(R Z5559 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2933 57),(R Z6348 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4055,(R (R Z7469 u80 80) u99 99),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4411 u93 93),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5153 u84 84) u117 117),Z1193,Z1193⟩,⟨(R u62 Z2351 62),Z5678,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3327,(R Z6749 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5263 u38 38) u102 102),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2585,Z5777,Z2585,Z2585⟩,⟨Z3547,(R Z6964 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R u108 Z1862 108),Z5479,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2826,Z6052,Z2826,Z2826⟩,⟨Z3783,(R (R Z7310 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨Z935,Z5026,Z935,Z935⟩,⟨(R u121 Z2123 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),(R Z6424 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4099,(R Z7539 u99 99),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4180 u84 84),(R Z7605 u99 99),(R u65 Z26 65)⟩,⟨Z1032,(R Z5061 u84 84),Z1032,Z1032⟩,⟨Z2204,Z5609,Z2204,Z2204⟩,⟨(R u121 Z3047 121),Z6512,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4464,(R (R Z7794 u31 31) u52 52),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2415 63),(R (R Z5708 u38 38) u102 102),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩,⟨⟨Z509,(R Z4636 u117 117),Z509,Z509⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z5818,Z2640,Z2640⟩,⟨Z3620,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R Z4971 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),(R Z5519 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6200 u31 31),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3840,(R Z7398 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R Z7685 u52 52),(R u1 Z42 1)⟩,⟨Z1097,(R (R Z5107 u84 84) u93 93),Z1097,Z1097⟩,⟨(R u108 Z2279 108),Z5629,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 Z3192 62),(R Z6584 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4516 u38 38) u102 102),Z7834,(R u7 Z336 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5228 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5727 u38 38) u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3445,(R (R (R Z6846 u28 28) u52 52) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z603,Z4683,Z603,Z603⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨Z2704,(R Z5848 u117 117),Z2704,Z2704⟩,⟨Z3691,Z7149,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z825 1),Z4989,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2047,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z2047,Z2047⟩,⟨Z2917,Z6272,Z2917,Z2917⟩,⟨Z3877,(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4358,(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5134 u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2320 u61 61),(R (R Z5660 u38 38) u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3304 126),Z6708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z387,(R (R Z4546 u38 38) u102 102),Z387,Z387⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5247 u38 38) u102 102),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z5750 u38 38) u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,(R (R Z6907 u28 28) u92 92),Z3509,Z3509⟩⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨Z1819,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1819,Z1819⟩,⟨(R Z2745 u61 61),(R Z5996 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3741,(R (R Z7228 u28 28) u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2083,(R Z5563 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6360,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4067 u93 93),(R Z7492 u31 31),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4422,(R (R Z7754 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R Z5159 u84 84),Z1200,Z1200⟩,⟨(R u62 Z2364 62),Z5684,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R Z6764 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨Z1620,(R Z5273 u117 117),Z1620,Z1620⟩,⟨Z2598,(R Z5784 u117 117),Z2598,Z2598⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4935,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1871,Z5485,Z1871,Z1871⟩,⟨(R u63 Z2833 63),(R (R Z6064 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3801,Z7338,Z3801,Z3801⟩⟩,⟨⟨Z942,Z5034,Z942,Z942⟩,⟨Z2131,Z5589,Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u122 122),Z6448,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4113,(R Z7551 u99 99),Z4113,Z4113⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30933 ok30933)
