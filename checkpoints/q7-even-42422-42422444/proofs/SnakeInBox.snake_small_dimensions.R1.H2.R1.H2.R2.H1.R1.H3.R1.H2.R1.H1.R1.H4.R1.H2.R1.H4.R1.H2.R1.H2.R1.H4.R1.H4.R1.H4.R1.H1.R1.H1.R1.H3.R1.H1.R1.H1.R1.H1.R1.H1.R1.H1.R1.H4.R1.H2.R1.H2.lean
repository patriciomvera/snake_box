import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39457 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 954862086109429812) (lf 882787997316579350) (lf 548869)) (node (lf 11611185285) (lf 954857684640120876) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 1008916274136809536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958517) (lf 6272640657369000624136) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 125353386082368) (lf 7969759139746015428640) (lf 80999653353768227677749252)) (node (lf 11879686285) (lf 12080037940) (lf 11879686285) (lf 11879686285)) (node (lf 14295916739) (lf 8412724213885960978504) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 7231790286609372577804) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283283) (lf 1144039658134208523) (lf 7453376409769309945894) (lf 117110136283283)) (node (lf 34638307581975) (lf 8855446060660679245876) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 128657893703776) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 8191210129628363997196) (lf 3195211) (lf 3195211))) (node (node (lf 10805813389) (lf 7527172387765978988572) (lf 891817186803892286) (lf 10805813389)) (node (lf 15235375299) (lf 1080983764853276726) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 6051162634893771505672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 7969849205141493235732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 1144013270727770164) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 1008900880973955116) (lf 12416589991) (lf 12416589991)) (node (lf 182524098199620) (lf 1144030862041055296) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905775325369) (lf 7010555456314998652936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 1026930675263766600) (lf 7453367399271520305184) (lf 1695889)) (node (lf 16040468655) (lf 918833285130879028) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8634031101774372962380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863))) (node (node (lf 2214780949) (lf 94568469331996) (lf 792726999885283370) (lf 2214780949)) (node (lf 12819325099) (lf 1008908577555300406) (lf 12819325099) (lf 12819325099)) (node (lf 1585320401457315872) (lf 9371954915616207143002) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 6272568606372032331796) (lf 3473755) (lf 3473755))) (node (node (lf 14966595743) (lf 8412670146501176623132) (lf 8781560015069509140550) (lf 14966595743)) (node (lf 125907840344261) (lf 900822184887844922) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 810733704162213916) (lf 5903651740395191353366) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 11074117765) (lf 131950455947318) (lf 8781415875692177211418) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 8043735273822407524396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 1144037459110920256) (lf 1695943) (lf 1695943)) (node (lf 140204243271902) (lf 7969849198544423469064) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288473609) (lf 1080980466318344203) (lf 7305676355290286866468) (lf 3288473609)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 3391797) (lf 7453205258689818394636) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 8633886960198017777692) (lf 891813893100847152) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 13422362678) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 9150639028225121796196) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 7453178241490100633620) (lf 3457381) (lf 3457381))) (node (node (lf 88521290514576) (lf 9150566931048665137180) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027628456416746422278) (lf 112162668904506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1144046262788374702) (lf 7453160220494521352200) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 1116978478823964700) (lf 6494001593950499291158) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9731907717) (lf 1008908580441292858) (lf 7305649331493499338784) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 8412724198492798189612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079629) (lf 8412670170690432434248) (lf 16175079629) (lf 16175079629)) (node (lf 3227913) (lf 8191264170624869285896) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 7010555472807673069606) (lf 10403094675)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 8855464092651374805076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1144000075715231772) (lf 999907981276201030) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 1008922871206674486) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7449944135) (lf 855771897982861344) (lf 7449944135) (lf 7449944135)) (node (lf 3457393) (lf 6272631656766815633428) (lf 3457393) (lf 3457393))) (node (node (lf 15235080355) (lf 810742495222071340) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 8855419042361449857082) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 6493974564656153624584) (lf 974931) (lf 974931)) (node (lf 1053936880133685292) (lf 855785094336987158) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 8781541974282720559126) (lf 1204357)) (node (lf 15369281669) (lf 1026915279751790636) (lf 15369281669) (lf 15369281669)) (node (lf 129206375243971) (lf 1144024264971190336) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 128652189450304) (lf 855785095008075808) (lf 112710479126669)) (node (lf 3288719403) (lf 1053941275965177908) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 8634103157169387765832) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3375389) (lf 8191020978444014092300) (lf 3375389) (lf 3375389))) (node (node (lf 810733704834072708) (lf 1144042957541720170) (lf 909818391173873702) (lf 810733704834072708)) (node (lf 11437512780695877238806) (lf 8855464075059188760628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 128658162139236) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457357) (lf 7453367388276404027404) (lf 3457357) (lf 3457357))) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 8781623061066245931070) (lf 2214846491)) (node (lf 55530505183301) (lf 1080987063388209206) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098570) (lf 7231754255613330292744) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441021) (lf 7453367392674450538516) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483101701) (lf 4295409675) (lf 720660609754202138) (lf 2483101701)) (node (lf 11879620745) (lf 7822320301741961707564) (lf 11879620745) (lf 11879620745)) (node (lf 13758980293) (lf 15704342592) (lf 13758980293) (lf 13758980293)) (node (lf 16711876792) (lf 792708308187611144) (lf 16711876792) (lf 16711876792))) (node (node (lf 1302663) (lf 13691347020) (lf 7453376406470775062560) (lf 1302663)) (node (lf 12819226791) (lf 1026919677798383668) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 123158993305676) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715))) (node (node (lf 5972959255) (lf 8855211860285916020764) (lf 101166479114282) (lf 5972959255)) (node (lf 12550758555) (lf 1116994970222805046) (lf 12550758555) (lf 12550758555)) (node (lf 15101321433) (lf 9150666044325327929434) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 7305586274501646270484) (lf 3277151) (lf 3277151))) (node (node (lf 12819095703) (lf 9371900838335818137628) (lf 8781650087062056714310) (lf 12819095703)) (node (lf 125908377247941) (lf 1026922976333267002) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523735147) (lf 8191020976244990836744) (lf 8523735147) (lf 8523735147)) (node (lf 900805696709787676) (lf 828750302432985110) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13221798021) (lf 139646432886795) (lf 7305766421785276301338) (lf 13221798021)) (node (lf 96218878664867) (lf 8855392013067104190508) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 1144039658134208576) (lf 14966972619) (lf 14966972619)) (node (lf 1148553160883421374) (lf 7305793433487435923464) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879456909) (lf 15033491552) (lf 7010555471708161441828) (lf 11879456909)) (node (lf 16174686353) (lf 112162266251316) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 125358553464916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522869) (lf 7010501415318493364236) (lf 3522869) (lf 3522869))) (node (node (lf 120409073885339) (lf 837755296490635292) (lf 8191246178216592326704) (lf 120409073885339)) (node (lf 69823350956079) (lf 1053952271081603126) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731139018789) (lf 9372063007504822370404) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178857) (lf 6125039689778361270292) (lf 3178857) (lf 3178857))) (node (node (lf 123156108132496) (lf 9150593952646429409308) (lf 123156108132496) (lf 123156108132496)) (node (lf 113263121064070) (lf 8265096210403906191418) (lf 113263121064070) (lf 113263121064070)) (node (lf 1144045712696787118) (lf 8781325793804024987656) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 810742500255236140) (lf 7305658333195195957270) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1138699) (lf 1116994971498381370) (lf 828753601639006240) (lf 1138699)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 119860189937736) (lf 15101141137) (lf 15101141137)) (node (lf 3293453) (lf 8781623031379431981064) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 909828290939273254) (lf 12013723795)) (node (lf 1387172460461703188) (lf 125356405981236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 9150639019429028773972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473729) (lf 828759097855049740) (lf 3473729) (lf 3473729))) (node (node (lf 1279039888305635348) (lf 8412553052910864777244) (lf 999917876880851032) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 1117009263874179126) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449665575) (lf 855777395541000234) (lf 7449665575) (lf 7449665575)) (node (lf 3424627) (lf 6494019607249497178132) (lf 3424627) (lf 3424627))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 9371954898024021098554) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987)) (node (lf 1116987274916986924) (lf 972878684648833046) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1335431) (lf 1026919680415924276) (lf 972859989864153110) (lf 1335431)) (node (lf 1368103) (lf 1144008871808253996) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 1117004865827602496) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114800375) (lf 8191102041038283653128) (lf 17114800375) (lf 17114800375))) (node (node (lf 7527046280383705464964) (lf 139646432968715) (lf 972878685319921696) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 837768491032854580) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 8855491107652069310536) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 5903633720499123699724) (lf 3490077) (lf 3490077))) (node (node (lf 7822230220957683957892) (lf 1144046256076603504) (lf 8781623047872106397734) (lf 7822230220957683957892)) (node (lf 1531963) (lf 9371999930721760002100) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 131957099724906) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424597) (lf 891789699013197836) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 7453376426261984362564) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1080989262411497526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 630578721601978376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359103) (lf 8191246162823429537812) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 116557561364534) (lf 7010510430214329516058) (lf 4630618117)) (node (lf 101166882275492) (lf 8412616112101741101100) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 1008926169741606976) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 909828288926007304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695903) (lf 1080976070084001868) (lf 7969903254934091546656) (lf 1695903)) (node (lf 35737416605713) (lf 1144013269854847028) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 9150566957436944203852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 8781343810401557757964) (lf 3457325) (lf 3457325))) (node (node (lf 5972860937) (lf 810733699129049116) (lf 8781505956480817807402) (lf 5972860937)) (node (lf 1532085) (lf 119852807749686) (lf 1532085) (lf 1532085)) (node (lf 123709958062240) (lf 8855464099248444571744) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408225) (lf 5903651739295679725588) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 128653330300956) (lf 999917871512141912) (lf 1318945)) (node (lf 8412670172896167502018) (lf 7822320309438543102010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735787) (lf 5903633718300100444168) (lf 140203907735787) (lf 140203907735787)) (node (lf 10470088732) (lf 7453205264187376533526) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 319495) (lf 900822189115768890) (lf 855768598575562778) (lf 319495)) (node (lf 102816082649251) (lf 123156845821996) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1144050653250650176) (lf 16040845519) (lf 16040845519)) (node (lf 3326211) (lf 882780300735184904) (lf 3326211) (lf 3326211))) (node (node (lf 1187977) (lf 16107266160) (lf 855785095276511268) (lf 1187977)) (node (lf 3959857203) (lf 9150503893848021368884) (lf 3959857203) (lf 3959857203)) (node (lf 123159866671304) (lf 139652204838996) (lf 123159866671304) (lf 123159866671304)) (node (lf 3522871) (lf 828753600296828940) (lf 3522871) (lf 3522871))) (node (node (lf 120409073868947) (lf 954848888547098652) (lf 891817192172601406) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 954875276826345526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604255219358924836) (lf 720650715021967368) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3391851) (lf 7010483405318030360596) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 9371900854828492554298) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662138928) (lf 6493947543058389352456) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 94562295316491) (lf 8781397859094644441110) (lf 94562295316491) (lf 94562295316491)))) (node (node (node (lf 614411) (lf 109960491499584) (lf 7453232291282698944544) (lf 614411)) (node (lf 1351104630041640972) (lf 9371999926323713490988) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008919579920498832) (lf 131954818023496) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 1144037459110920203) (lf 1071957877524906022) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 139650057355316) (lf 12148170917) (lf 12148170917)) (node (lf 122060489179290) (lf 9372062998708729348180) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195205) (lf 792710507210866700) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397525) (lf 954848888547180572) (lf 130854232637544) (lf 88521223397525)) (node (lf 13356277955) (lf 15301640246) (lf 13356277955) (lf 13356277955)) (node (lf 8121032805) (lf 909831586185822270) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 792714905257377812) (lf 3375481) (lf 3375481))) (node (node (lf 10773132750418740527108) (lf 8633886968994110799916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270217) (lf 9150639005135377612858) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 720650714149552136) (lf 2023603) (lf 2023603)) (node (lf 98959670804491) (lf 7305766419586253045782) (lf 98959670804491) (lf 98959670804491))))) (node (node (node (node (lf 1597579) (lf 1080962875944468532) (lf 6125039693076896153626) (lf 1597579)) (node (lf 95668720124038) (lf 9371783753541599313964) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058123378647646346) (lf 1008922871206674496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872496543863466164312) (lf 7010528434717234380808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187979) (lf 13422911560) (lf 7231979448788838760480) (lf 1187979)) (node (lf 7449600047) (lf 8855274923874838855732) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 9372026963314640552008) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309861) (lf 7969669056758351577100) (lf 3309861) (lf 3309861))) (node (node (lf 86871553228934) (lf 774704902110019612) (lf 7010555475006696325162) (lf 86871553228934)) (node (lf 1414164371814629402) (lf 900822184887795766) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144036915530023070) (lf 139654620758136) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277145) (lf 5682272796012252938260) (lf 3277145) (lf 3277145))) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 972885278631592004) (lf 6375858207)) (node (lf 117111747289283) (lf 1117021358502264886) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857656139946) (lf 6124985639985762959368) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506559) (lf 8191327227616722354196) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000343173) (lf 123154362794038) (lf 7010528444612839030810) (lf 10000343173)) (node (lf 101166882259080) (lf 8633995055385167888428) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 1026943867054456896) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388959) (lf 1071957875511640072) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1140957193) (lf 14227767307) (lf 999887085186564128) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8043681235024925491252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973385289) (lf 8634103159368411021388) (lf 5973385289) (lf 5973385289)) (node (lf 3244337) (lf 828750301761896460) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 98966515908636) (lf 891806191687614506) (lf 1269787)) (node (lf 1482909) (lf 136347495432246) (lf 1482909) (lf 1482909)) (node (lf 876643) (lf 9371999954911015813216) (lf 876643) (lf 876643)) (node (lf 3539297) (lf 828747003763834900) (lf 3539297) (lf 3539297))) (node (node (lf 6510092321) (lf 8265123215508996046876) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 8412616119798322495546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735727) (lf 828744803935240200) (lf 140203907735727) (lf 140203907735727)) (node (lf 1008892087766876188) (lf 6272631657866327261206) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1368199) (lf 12483354682) (lf 891797395594592282) (lf 1368199)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 8633995070778330677320) (lf 16174932169) (lf 16174932169)) (node (lf 3514795) (lf 8191246156226359771144) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 16644137080) (lf 6494019617145101828134) (lf 1204243)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 8412724220483030745172) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473723) (lf 8191102043237306908684) (lf 3473723) (lf 3473723))) (node (node (lf 8043618171440365453450) (lf 1026906483658768412) (lf 1071961177267748926) (lf 8043618171440365453450)) (node (lf 139650796044462) (lf 1080976068271767606) (lf 139650796044462) (lf 139650796044462)) (node (lf 125909249589412) (lf 792710508083281932) (lf 125909249589412) (lf 125909249589412)) (node (lf 3285391) (lf 7969714097152671875092) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 9150666010240467468316) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 131953878499386) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186096) (lf 7969687068957837836296) (lf 16175186096) (lf 16175186096)) (node (lf 954857688062918700) (lf 7231916392896497319958) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 1663115) (lf 1105984) (lf 6494019613846566944800) (lf 1663115)) (node (lf 11611234469) (lf 98960341909556) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069563076752) (lf 8412697192288196706376) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153))) (node (node (lf 5704491029) (lf 1080989262411497483) (lf 8191210143922015158310) (lf 5704491029)) (node (lf 12416622741) (lf 9150566944242804670516) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701915) (lf 131956025983066) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 1071957875780075532) (lf 3227975) (lf 3227975))) (node (node (lf 10537361557) (lf 1053928081825726492) (lf 882809987549134910) (lf 10537361557)) (node (lf 13624729795) (lf 17046683702) (lf 13624729795) (lf 13624729795)) (node (lf 8121032777) (lf 5460866824533992112136) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 972878684514615316) (lf 3473785) (lf 3473785))) (node (node (lf 15369281699) (lf 837764092583657516) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 9372062984415078187066) (lf 50032947060803) (lf 50032947060803)) (node (lf 135255098540210) (lf 6493992579054663139336) (lf 135255098540210) (lf 135255098540210)) (node (lf 98965375156276) (lf 8781505945485701529622) (lf 98965375156276) (lf 98965375156276)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954862086377865268) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 11543167020) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 1026930672914726976) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 125351036977163) (lf 7010555469509138186272) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 981883680853508148) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 8634085142770878251080) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 7305577262904345001996) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 1144039659006836836) (lf 7969885243834116915238) (lf 117108525670533)) (node (lf 11437260579116744491030) (lf 9150593965840568942644) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862875) (lf 131956428636256) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260747) (lf 855760901994168332) (lf 3260747) (lf 3260747))) (node (node (lf 10537312397) (lf 7822320292945868685340) (lf 8781541996272953114686) (lf 10537312397)) (node (lf 8338874188302428700867) (lf 1117012562409111606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196226605860028488) (lf 6124949611188743929864) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375485) (lf 855765300040679444) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1089541) (lf 102258474139659) (lf 7305631313796454940698) (lf 1089541)) (node (lf 11879637129) (lf 1053936877918748716) (lf 11879637129) (lf 11879637129)) (node (lf 182524098199564) (lf 14630469696) (lf 182524098199564) (lf 182524098199564)) (node (lf 16712122584) (lf 7305703361494888349704) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302667) (lf 1053952273028038728) (lf 7969876233336327274528) (lf 1302667)) (node (lf 11745452199) (lf 12080119860) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 8855392030659290234956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 828747003226963980) (lf 3162411) (lf 3162411))) (node (node (lf 1543675913) (lf 8264916049926136627228) (lf 855785095679164458) (lf 1543675913)) (node (lf 12819325083) (lf 1026922976333217846) (lf 12819325083) (lf 12819325083)) (node (lf 193520556818464) (lf 8855464095949909688410) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490139) (lf 6493929535256949604372) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 8191327255104513048646) (lf 10671579287)) (node (lf 125908377215173) (lf 954865381221597242) (lf 125908377215173) (lf 125908377215173)) (node (lf 7584211051) (lf 7305577260705321746440) (lf 7584211051) (lf 7584211051)) (node (lf 85771235541020) (lf 7010456384819777716246) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 13221601413) (lf 131948911968267) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1053967664244621376) (lf 1827023) (lf 1827023)) (node (lf 140204243271870) (lf 8191210127429340741640) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 7969759141945038684196) (lf 3288604689)) (node (lf 11879686289) (lf 9150485879449511854132) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 3424565) (lf 7969714092754625363980) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 1071957878195994672) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 981894675969933366) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 9371999957110039068772) (lf 15772442787) (lf 15772442787)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533))) (node (node (lf 1008894837821505680) (lf 8412724189696705167388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 9150503897146556252218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080995317913600174) (lf 7969669054559328321544) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 1144000076588236828) (lf 828753600967917590) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 13490004101) (lf 1026922978950807610) (lf 7969732118148251156512) (lf 13490004101)) (node (lf 1417261) (lf 8634085127377715462188) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 8855392028460266979400) (lf 15101173905) (lf 15101173905)) (node (lf 3326217) (lf 909801898499457032) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 1053962168901124186) (lf 855785095410728998) (lf 12013707411)) (node (lf 837768498751226002) (lf 9371900851529957670964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224209946) (lf 9150611997831264501844) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375425) (lf 7969759128750899150860) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 837755296893321244) (lf 108864000032838) (lf 15944730714125)) (node (lf 35738356162593) (lf 1026937269984591926) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449944103) (lf 972865488294707232) (lf 7449944103) (lf 7449944103)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 7379508371979579588652) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 9150566947541339553850) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 828750301493461000) (lf 974899) (lf 974899)) (node (lf 1080958476085461003) (lf 882806692101259286) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 1335429) (lf 981883684142137396) (lf 7969903249436533407766) (lf 1335429)) (node (lf 125905692565637) (lf 1053936877918666796) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 954875276826345536) (lf 129207314784459) (lf 129207314784459)) (node (lf 1040503) (lf 7305658325498614562824) (lf 1040503) (lf 1040503))) (node (node (lf 112711552835717) (lf 136347495432199) (lf 882806692772347936) (lf 112711552835717)) (node (lf 3288719399) (lf 1080962874132054068) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8855464086054305038408) (lf 1744981) (lf 1744981)) (node (lf 3391773) (lf 666609717644263436) (lf 3391773) (lf 3391773))) (node (node (lf 954848892909928580) (lf 1117024658043895920) (lf 8781559997477323096102) (lf 954848892909928580)) (node (lf 11437512784544503480342) (lf 9150611980239078457396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612367) (lf 131956697071716) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490125) (lf 7453376395475658784780) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 8412616103305648078876) (lf 999903577860980798) (lf 4228128799)) (node (lf 55531042054213) (lf 1117015860944044086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098538) (lf 7305541231908302716936) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473789) (lf 882786897804951572) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 9328656438) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 12416491657) (lf 109962706092076) (lf 12416491657) (lf 12416491657)) (node (lf 13758980237) (lf 16107044928) (lf 13758980237) (lf 13758980237)) (node (lf 3113076) (lf 855785093397463048) (lf 3113076) (lf 3113076))) (node (node (lf 1433735) (lf 981896878281670732) (lf 7969885240535582031904) (lf 1433735)) (node (lf 16040452263) (lf 1053941275965259828) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 136353133035596) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 1071957877793341482) (lf 5972877321)) (node (lf 105015911276699) (lf 109955995140150) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 9372026973210245202010) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 119857237147676) (lf 972888577166475338) (lf 14966579351)) (node (lf 117111747289221) (lf 1080966172667019322) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960495) (lf 666607518621007880) (lf 7449960495) (lf 7449960495)) (node (lf 918820095219302428) (lf 7010483406417541988374) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1105927) (lf 139647305891894) (lf 7453340374375221149722) (lf 1105927)) (node (lf 129204361732267) (lf 9150539918246993887276) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1117021358502264896) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139))) (node (node (lf 1187981) (lf 15301927012) (lf 7305703376888051138596) (lf 1187981)) (node (lf 1080961229026328720) (lf 8412634130898297126964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762026697) (lf 128657088397396) (lf 136903762026697) (lf 136903762026697)) (node (lf 3359031) (lf 7305649320498383061004) (lf 3359031) (lf 3359031))) (node (node (lf 102815008776339) (lf 85766202376220) (lf 891809490222497840) (lf 102815008776339)) (node (lf 69823350956063) (lf 1080973869248479286) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604255219359170628) (lf 9150666053121420951658) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3228009) (lf 6272613642368306118676) (lf 3228009) (lf 3228009))) (node (node (lf 123156108116112) (lf 9371954881531346681884) (lf 123156108116112) (lf 123156108116112)) (node (lf 113263053914246) (lf 8412670162993851039802) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385)) (node (lf 94561624227851) (lf 7969741119849947774998) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 106507) (lf 1144016568389681163) (lf 7010510433512864399392) (lf 106507)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 123158724870216) (lf 16174882961) (lf 16174882961)) (node (lf 3162383) (lf 999873891047030792) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 1080987065200279648) (lf 972878685722574886) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 128654940913716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 9371999948313946046548) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506497) (lf 7010555458514021908492) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305635340) (lf 9150422815860589019164) (lf 118759604682840) (lf 1279039888305635340)) (node (lf 4765294659) (lf 1144030862041055286) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012188328006) (lf 972874284387729456) (lf 13208400242012188328006) (lf 13208400242012188328006)) (node (lf 3506547) (lf 7453250299084138692628) (lf 3506547) (lf 3506547))) (node (node (lf 29140078338083) (lf 8043591158634331406380) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 8855464078357723643962) (lf 14564270277) (lf 14564270277)) (node (lf 13651122103079349665842) (lf 7453205256490795139080) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1144008871808172043) (lf 999900282413105174) (lf 1144008871808172043) (lf 1144008871808172043))))) (node (node (node (node (lf 1597575) (lf 1053941277911760948) (lf 999881587628425238) (lf 1597575)) (node (lf 3691372583) (lf 837764092986343468) (lf 3691372583) (lf 3691372583)) (node (lf 8043708269824413548682) (lf 1144026463994478656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17047683319) (lf 747672311913824264) (lf 17047683319) (lf 17047683319))) (node (node (lf 7527046286980976582794) (lf 139647305891904) (lf 999900283084193824) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 7379535397975390371892) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 9150639012831959007304) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 6051207673089068548108) (lf 3522845) (lf 3522845))) (node (node (lf 954862087519248516) (lf 1144050654123114616) (lf 999890383721447462) (lf 954862087519248516)) (node (lf 34638576050203) (lf 9150666023434607001652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 136355146301546) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473749) (lf 909804097522712588) (lf 3473749) (lf 3473749))) (node (node (lf 6375596059) (lf 112160655638556) (lf 7969885260326791331908) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 1117018059967332406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407411962027) (lf 5534689829625983565832) (lf 131407411962027) (lf 131407411962027)) (node (lf 3383707) (lf 891794097059708948) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 1105974) (lf 7305658335394219212826) (lf 2483200005)) (node (lf 96768164659336) (lf 8855337969871575646252) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1026940568519524416) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640382) (lf 972878683709308936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695919) (lf 1117004865827602439) (lf 909815092638990368) (lf 1695919)) (node (lf 62126769446957) (lf 7527172400960118521908) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 8412724216084984234060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 6051252709085342334988) (lf 3522861) (lf 3522861))) (node (node (lf 5972959241) (lf 7379508363183486566428) (lf 7305793452179133595690) (lf 5972959241)) (node (lf 1532077) (lf 123151745286198) (lf 1532077) (lf 1532077)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 6051225691885624573972) (lf 3440993) (lf 3440993))) (node (node (lf 4362346525) (lf 131951865233436) (lf 1071975465952804952) (lf 4362346525)) (node (lf 7822338331541218279556) (lf 109963645616186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192090831) (lf 6124994647185017716744) (lf 132507192090831) (lf 132507192090831)) (node (lf 10469212171) (lf 7969714098252183502870) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 581639) (lf 900822189384204346) (lf 882790196339834906) (lf 581639)) (node (lf 129204361715875) (lf 125355869110316) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101190349) (lf 7822338331533634011208) (lf 15101190349) (lf 15101190349)) (node (lf 3416479) (lf 8781532959386884407304) (lf 3416479) (lf 3416479))) (node (node (lf 11879587985) (lf 16643981319) (lf 8191210142822503530532) (lf 11879587985)) (node (lf 3557187619) (lf 9371864822732938641460) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007636) (lf 8855419056655101018196) (lf 136354476007636) (lf 136354476007636)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035))) (node (node (lf 6862900449933387776138) (lf 10469425180) (lf 972881985465417790) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 13690830902) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909316706469) (lf 747672312786239496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441003) (lf 7231844334202947633172) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 9371972895929856196636) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 123157785346106) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713584) (lf 828747002958528520) (lf 202317723713584) (lf 202317723713584)) (node (lf 94567328645164) (lf 6494019608349008805910) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 1155211) (lf 112159514787904) (lf 7969741125347505913888) (lf 1155211)) (node (lf 1351106279510409228) (lf 9150666019036560490540) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080977173958426768) (lf 136352864600136) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3293455) (lf 5903624713299868942348) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1053967666190827620) (lf 7231979452087373643814) (lf 1220629)) (node (lf 12148170901) (lf 8412697181293080428596) (lf 12148170901) (lf 12148170901)) (node (lf 120410617757850) (lf 123159932829786) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342661) (lf 855785093665898508) (lf 3342661) (lf 3342661))) (node (node (lf 88521223397517) (lf 10469507100) (lf 7305793463174249873470) (lf 88521223397517)) (node (lf 13624713411) (lf 15704342582) (lf 13624713411) (lf 13624713411)) (node (lf 7047258185) (lf 999903578733396030) (lf 7047258185) (lf 7047258185)) (node (lf 3408249) (lf 855785094202769428) (lf 3408249) (lf 3408249))) (node (node (lf 10773348923200854310916) (lf 8855247897879028072492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972888033719779464) (lf 9371999934020294885434) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 8781370829800298774536) (lf 1859795) (lf 1859795)) (node (lf 98965375074356) (lf 7969849206241004863510) (lf 98965375074356) (lf 98965375074356))))) (node (node (node (node (lf 1335443) (lf 1116991672695062580) (lf 6272613645666841002010) (lf 1335443)) (node (lf 11879637157) (lf 900814488306450476) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478159274122) (lf 1026937269984591936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419988264583272) (lf 7305676339897124077576) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187975) (lf 981894679258415176) (lf 7969849211738563002400) (lf 1187975)) (node (lf 11879702699) (lf 9150422829054728552500) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486509076) (lf 9372062992111659581512) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162407) (lf 5903651734897633214476) (lf 3162407) (lf 3162407))) (node (node (lf 86871553228934) (lf 7379472334386467536924) (lf 7305703380186586021930) (lf 86871553228934)) (node (lf 1414164371814563866) (lf 954865381221548086) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 5903633724897170210836) (lf 3359067) (lf 3359067))) (node (node (lf 10805829787) (lf 9371864809538799108124) (lf 999906876395864132) (lf 10805829787)) (node (lf 125907840311491) (lf 1117024657037197366) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857655943338) (lf 6493920521460625080328) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539327) (lf 972858890352525332) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 123151745204235) (lf 7305676349792728727578) (lf 11074084997)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1053965465221333056) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388927) (lf 7231979435594699227144) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 1071944679627227168) (lf 2214731789)) (node (lf 11216124835161333661712) (lf 8265042163909842763828) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8120901717) (lf 9150611993433217990732) (lf 8120901717) (lf 8120901717)) (node (lf 3260721) (lf 7010483400919983849484) (lf 3260721) (lf 3260721))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 8781541985277836836906) (lf 50031738724379)) (node (lf 1417373) (lf 139646432968758) (lf 1417373) (lf 1417373)) (node (lf 15772459235) (lf 9150666047623862812768) (lf 15772459235) (lf 15772459235)) (node (lf 3375461) (lf 7010456383720266088468) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919820304) (lf 8412697168098940895260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 8855337977568157040698) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140203773485263) (lf 7010438362724686807048) (lf 140203773485263) (lf 140203773485263)) (node (lf 1026906486276390940) (lf 6493992586751244533782) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1630343) (lf 12482723851) (lf 909811794104107034) (lf 1630343)) (node (lf 8633859947400709554314) (lf 8265123224305089069100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079631) (lf 9150503904843137646664) (lf 16175079631) (lf 16175079631)) (node (lf 3547567) (lf 891787499989942280) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 17046757502) (lf 7305676356389798494246) (lf 1812111379)) (node (lf 12148170915) (lf 8412670159695316156468) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 828755799320117260) (lf 3506491) (lf 3506491))) (node (node (lf 8043618172539877081226) (lf 1053928081825644572) (lf 972885284000301124) (lf 8043618172539877081226)) (node (lf 139650796044446) (lf 1117004865827602486) (lf 139650796044446) (lf 139650796044446)) (node (lf 125909249589412) (lf 891789699885613068) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375473) (lf 8191075026037589147668) (lf 3375473) (lf 3375473))) (node (node (lf 15235063971) (lf 9372026939125384740892) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 136351925076026) (lf 57730333745221) (lf 57730333745221)) (node (lf 974965) (lf 693629116385280008) (lf 974965) (lf 974965)) (node (lf 11543830572) (lf 7305703369191469744150) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1155085) (lf 524299) (lf 7010528447911373914144) (lf 1155085)) (node (lf 11611234445) (lf 900818886352879668) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 8634058121173113978952) (lf 1728595) (lf 1728595)) (node (lf 3424537) (lf 6493920523659648335884) (lf 3424537) (lf 3424537))) (node (node (lf 5704687637) (lf 1080989264223535204) (lf 855775195645329446) (lf 5704687637)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913153249393756454942) (lf 136354072559706) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260743) (lf 7305766414088694906892) (lf 3260743) (lf 3260743))) (node (node (lf 10537361549) (lf 1080949679992602652) (lf 8781532989073698357310) (lf 10537361549)) (node (lf 14161600707) (lf 1008926169741606966) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 5534653800828964536328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 999900282278887444) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565667) (lf 94562295398444) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 954873077803057216) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 7305649318299359805448) (lf 991349) (lf 991349)) (node (lf 900818890580885556) (lf 7305793441184017317910) (lf 900818890580885556) (lf 900818890580885556)))))) (node (node (node (node (node (lf 1106053) (lf 12080701492) (lf 8191246163922941165590) (lf 1106053)) (node (lf 12148056197) (lf 981879282806997036) (lf 12148056197) (lf 12148056197)) (node (lf 129206509478091) (lf 1080973869248479296) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 125353654517824) (lf 7969786161343779700768) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1008905279020384308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 9150593976835685220424) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 117110136348821) (lf 1080992562758418538) (lf 8191246172719034187814) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 9371954894725486215220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 136354475212896) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375437) (lf 8781505939988143390732) (lf 3375437) (lf 3375437))) (node (node (lf 720662262378037388) (lf 109961632350236) (lf 909831585313407038) (lf 720662262378037388)) (node (lf 1613893) (lf 1026943867054456886) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 8781505944386189901844) (lf 3391869) (lf 3391869)))) (node (node (node (lf 872488965) (lf 102263909990454) (lf 7453205266386399789082) (lf 872488965)) (node (lf 12416508041) (lf 1116987273641459756) (lf 12416508041) (lf 12416508041)) (node (lf 1495237412451287052) (lf 15033172032) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712122552) (lf 7453277314084833198088) (lf 16712122552) (lf 16712122552))) (node (node (lf 1433739) (lf 1117002667811340360) (lf 8191237162221244547104) (lf 1433739)) (node (lf 12819226795) (lf 981883680853590068) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 9150539935839179931724) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179))) (node (node (lf 5972877333) (lf 8412490002516081475612) (lf 891813892698193962) (lf 5972877333)) (node (lf 12550824107) (lf 1053944574500094006) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401457315872) (lf 9150612001129799385178) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211615) (lf 828744804740546580) (lf 3211615) (lf 3211615))) (node (node (lf 12819095707) (lf 8855392004271011168284) (lf 972886378143219782) (lf 12819095707)) (node (lf 117111478853765) (lf 12482773050) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826572574827) (lf 7453151213295266594824) (lf 69826572574827) (lf 69826572574827)) (node (lf 837755301926486044) (lf 8191048005539336503318) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074183301) (lf 131950724382774) (lf 972878684917268506) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958095) (lf 1080989262411497536) (lf 1958095) (lf 1958095)) (node (lf 140204243140798) (lf 855758702970912776) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 9731940489) (lf 1117009265149542484) (lf 765702103586127908) (lf 9731940489)) (node (lf 16174686381) (lf 9371846808334429126708) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987481672) (lf 119860995244116) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3473717) (lf 720652913172807692) (lf 3473717) (lf 3473717))) (node (node (lf 120407194837147) (lf 9150395794262824747036) (lf 7305793455477668479024) (lf 120407194837147)) (node (lf 69823350956091) (lf 1008916274136809526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1053967672365564066) (lf 9150666049822886068324) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3539301) (lf 8781343814799604269076) (lf 3539301) (lf 3539301))) (node (node (lf 123156108132508) (lf 8634085118581622439964) (lf 123156108132508) (lf 123156108132508)) (node (lf 927851487757353094) (lf 116560715481146) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9372026984762365821102) (lf 8191029983444245594120) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 810742499986800684) (lf 7010510428015306260502) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 13490069641) (lf 1053944576715079738) (lf 6272640670563140157472) (lf 13490069641)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915729) (lf 9150539933640156676168) (lf 16174915729) (lf 16174915729)) (node (lf 3178765) (lf 8191327221019652587528) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 1080983766665396314) (lf 882806693175001126) (lf 14161191059)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 9371972926716181774420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 8191120057635816423436) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 7379535384781250838556) (lf 1071965575314260038) (lf 18143888187405)) (node (lf 175926223028272) (lf 1053958868151468086) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047012391) (lf 999887086058979360) (lf 7047012391) (lf 7047012391)) (node (lf 3539313) (lf 7969732111551181389844) (lf 3539313) (lf 3539313))) (node (node (lf 15235113123) (lf 7527082324569524437036) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 8412724206189379584058) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 7010483398720960593928) (lf 811091) (lf 811091)) (node (lf 1080958477897957420) (lf 891813891356016662) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 1597573) (lf 1008905281906409524) (lf 909809595080851478) (lf 1597573)) (node (lf 125906229436549) (lf 1080958476085542956) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 13690830912) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523800631) (lf 7453232278088559411208) (lf 8523800631) (lf 8523800631))) (node (node (lf 6346382602072256233604) (lf 136348502523968) (lf 891813892027105312) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1116991671687888948) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 9150611991234194735176) (lf 48933972369429) (lf 48933972369429)) (node (lf 3440925) (lf 8781316788803793485836) (lf 3440925) (lf 3440925))) (node (node (lf 954862087519248530) (lf 1117024658312331376) (lf 8191327237512327004198) (lf 954862087519248530)) (node (lf 16711622837) (lf 9371972909123995729972) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 136354743648356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375445) (lf 7969885229540465754124) (lf 3375445) (lf 3375445))) (node (node (lf 6375612447) (lf 8633977032190565351452) (lf 8781650082664010203198) (lf 6375612447)) (node (lf 55531042086981) (lf 1144037459110920246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545428901930) (lf 7453115184498247565320) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506557) (lf 7453376399873705295892) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 109960223064118) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 12416589961) (lf 8043681230626878980140) (lf 12416589961) (lf 12416589961)) (node (lf 13758931085) (lf 16643981376) (lf 13758931085) (lf 13758931085)) (node (lf 2089087) (lf 882806691161735176) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 1026932874555457612) (lf 8191246169420499304480) (lf 1695879)) (node (lf 16040583343) (lf 1080962874132135988) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 139651667968076) (lf 118761551593620) (lf 118761551593620)) (node (lf 3391789) (lf 7969687071156861091852) (lf 3391789) (lf 3391789))) (node (node (lf 2214764553) (lf 9371720694350722990108) (lf 7305766430581369323562) (lf 2214764553)) (node (lf 105015911211163) (lf 116553870213174) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 9372063002007264231514) (lf 15101321377) (lf 15101321377)) (node (lf 3342687) (lf 8191029990041315360788) (lf 3342687) (lf 3342687))) (node (node (lf 14966841503) (lf 123155772080156) (lf 8781650089261079969866) (lf 14966841503)) (node (lf 125907840311429) (lf 1116994970222854202) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735119) (lf 8781316786604770230280) (lf 8523735119) (lf 8523735119)) (node (lf 954848891969896476) (lf 7231844335302459260950) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 73735) (lf 102258876825611) (lf 7969849208440028119066) (lf 73735)) (node (lf 129204227498147) (lf 9371900847131911159852) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 1144042956669141056) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 15301959780) (lf 7969786163542802956324) (lf 10805715081)) (node (lf 1466419) (lf 8633995059783214399540) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 131955623329876) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))) (node (node (lf 120407194820755) (lf 900805692213346332) (lf 972874283515314224) (lf 120407194820755)) (node (lf 34638576148527) (lf 1117002666804314166) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604255219359170596) (lf 9372063010803357253738) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342697) (lf 6493974571253223391252) (lf 3342697) (lf 3342697))) (node (node (lf 1335331) (lf 8634103132980131954716) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8855392020763685584954) (lf 1646665) (lf 1646665)) (node (lf 62129856913457) (lf 6125012661583527231496) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567328563244) (lf 8191102048734865047574) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 221195) (lf 1144016569262653498) (lf 7231871362397781671968) (lf 221195)) (node (lf 1351106279510458404) (lf 9371972904725949218860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079569) (lf 125357748158536) (lf 16175079569) (lf 16175079569)) (node (lf 3211535) (lf 1071931485487693832) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 999900283486847014) (lf 12013756563)) (node (lf 1387172460461588500) (lf 131953475846196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244874) (lf 9150666041026793046100) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522881) (lf 7305703363693911605260) (lf 3522881) (lf 3522881))) (node (node (lf 1279038238836817932) (lf 9371783744745506291740) (lf 1071975470918910040) (lf 1279038238836817932)) (node (lf 5033730115) (lf 14630469686) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188327974) (lf 96764875833392) (lf 13208400242012188327974) (lf 13208400242012188327974)) (node (lf 3539315) (lf 765693307493105684) (lf 3539315) (lf 3539315))) (node (node (lf 29140078338053) (lf 8264952087519248678956) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490495625) (lf 9150611983537613340730) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651)) (node (lf 1144008872681259052) (lf 101165136936982) (lf 1144008872681259052) (lf 1144008872681259052))))) (node (node (node (node (lf 1204363) (lf 1053941278180196404) (lf 1071939182069088278) (lf 1204363)) (node (lf 10846928735012479320070) (lf 7379535393577343860780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 14227767360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2039929) (lf 8781397851398063046664) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 954873081225707592) (lf 101165808025632) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 9371999941716876279880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277089) (lf 6272568601973985820684) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 8781650069469870669862) (lf 1237015)) (node (lf 32439015923739) (lf 9372026952319524274228) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161129118) (lf 136355548954736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490133) (lf 972854492306014220) (lf 3490133) (lf 3490133))) (node (node (lf 4228112407) (lf 8412634117704157593628) (lf 891820485338775620) (lf 4228112407)) (node (lf 117111478853827) (lf 1144039658134208566) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411765419) (lf 5682263782215928414216) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408255) (lf 7969903248337021779988) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 442379) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 101166211170440) (lf 9150485875051465343020) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 1080983764853276736) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 999900281473581064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7600842271574581133446) (lf 1117004867103031372) (lf 8191327234213792120864) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 7822320306140008218676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 8634085144969901506636) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 6125039685380314759180) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323024916) (lf 7527082315773431414812) (lf 882798992432857130) (lf 1261056276323024916)) (node (lf 1532061) (lf 125351036977206) (lf 1532061) (lf 1532061)) (node (lf 827491) (lf 9371972933313251541088) (lf 827491) (lf 827491)) (node (lf 3490145) (lf 6125012668180596998164) (lf 3490145) (lf 3490145))) (node (node (lf 6509830173) (lf 136349911810076) (lf 1071978764487688286) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 8043681238323460374586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192090799) (lf 6272568599774962565128) (lf 132507192090799) (lf 132507192090799)) (node (lf 10470121500) (lf 8191075027137100775446) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1122439) (lf 918836587893719098) (lf 7453376403172240179226) (lf 1122439)) (node (lf 129205167055019) (lf 128654404042796) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932173) (lf 112163608428616) (lf 16174932173) (lf 16174932173)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 16644104312) (lf 7969885242734605287460) (lf 1319057)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (node (lf 136354006204616) (lf 9150566961834990714964) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803))) (node (node (lf 8043492070650799079562) (lf 981870486713974812) (lf 999903583229689918) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 1008918473160097846) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369781444) (lf 891787500862357512) (lf 15369781444) (lf 15369781444)) (node (lf 3457387) (lf 7305631310497920057364) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 9150638988642703196188) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 125356808634426) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317723664432) (lf 7231817306008113594376) (lf 202317723664432) (lf 202317723664432)) (node (lf 900814492534374444) (lf 7231889371298733047830) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1269899) (lf 116557292929088) (lf 8191102054232423186464) (lf 1269899)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069697327248) (lf 139651399532616) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 1053967666459263076) (lf 7305766428382346068006) (lf 29139004465171)) (node (lf 99517816152213) (lf 8634058110177997701172) (lf 99517816152213) (lf 99517816152213)) (node (lf 999919527894007962) (lf 125358956118106) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162439) (lf 891813890684928012) (lf 3162439) (lf 3162439))) (node (node (lf 10805813403) (lf 981870486714056732) (lf 7969876249829001691198) (lf 10805813403)) (node (lf 14161584323) (lf 16107044918) (lf 14161584323) (lf 14161584323)) (node (lf 8121098345) (lf 1071961172771455038) (lf 8121098345) (lf 8121098345)) (node (lf 3424633) (lf 882806691967041556) (lf 3424633) (lf 3424633))) (node (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763)) (node (lf 837768496066019380) (lf 8191210135125922136086) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 828750302701420570) (lf 1597587)) (node (lf 12416508069) (lf 954857684640202796) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 1080980466318344256) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583256) (lf 7453250292487068925960) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 1008916276754251848) (lf 855771897110446112) (lf 1302673)) (node (lf 11879702695) (lf 9371783757939645825076) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 116561923440716) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211559) (lf 6051225687487578062860) (lf 3211559) (lf 3211559))) (node (node (lf 10134634630) (lf 7527046286976412385308) (lf 7453277332776530870314) (lf 10134634630)) (node (lf 1414162721943142426) (lf 12482723894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 8855446081551400173658) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391835) (lf 6051207677487115059220) (lf 3391835) (lf 3391835))) (node (node (lf 10805829783) (lf 116558702215196) (lf 7969903275824812474438) (lf 10805829783)) (node (lf 125908377182403) (lf 1144046255204073526) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207784521898) (lf 828743704423596040) (lf 129207784521898) (lf 129207784521898)) (node (lf 774704907143184412) (lf 999880488116797460) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221568645) (lf 125353386082358) (lf 7453250302382673575962) (lf 13221568645)) (node (lf 58827831877675) (lf 9371864818334892130348) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1080987063388209216) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 7305766411889671651336) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288473613) (lf 1026937272601968724) (lf 828755800930730020) (lf 3288473613)) (node (lf 11879702701) (lf 8412616116499787612212) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 9371972922318135263308) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 7231844329804901122060) (lf 3309873) (lf 3309873))) (node (node (lf 50031738740763) (lf 8264952078723155656732) (lf 972870984980430890) (lf 50031738740763)) (node (lf 102266662387868) (lf 918844280247222326) (lf 102266662387868) (lf 102266662387868)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7231817312605183361044) (lf 3391845) (lf 3391845))) (node (node (lf 123705863954589) (lf 8634058096983858167836) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 7231799291609604079624) (lf 140203773485231) (lf 140203773485231)) (node (lf 1053928084040663068) (lf 7969732112650693017622) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1122313) (lf 12483387450) (lf 972862188887408666) (lf 1122313)) (node (lf 8633913991695816810634) (lf 8412697176895033917484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15101173961) (lf 116561655005256) (lf 15101173961) (lf 15101173961)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 17046683659) (lf 8781415882289246978086) (lf 1812127763)) (node (lf 12148170899) (lf 8634031088580233429044) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 9371954912317672259668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 1080949679992520732) (lf 107764488405060) (lf 1286173)) (node (lf 1144019321196232862) (lf 14227767350) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369535652) (lf 765696606900404250) (lf 15369535652) (lf 15369535652)) (node (lf 3408241) (lf 720657311219318804) (lf 3408241) (lf 3408241))) (node (node (lf 11476983971) (lf 9372062967922403770396) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 139650460008506) (lf 48933166948361) (lf 48933166948361)) (node (lf 958547) (lf 6125039683181291503624) (lf 958547) (lf 958547)) (node (lf 11543863340) (lf 7969786155846221561878) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 42333143932933) (lf 1138752) (lf 7231889376796291186720) (lf 42333143932933)) (node (lf 11879686309) (lf 918833285130797108) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 8855419050058031251528) (lf 6107603027) (lf 6107603027)) (node (lf 3490073) (lf 828743704692031500) (lf 3490073) (lf 3490073))) (node (node (lf 46732801187861) (lf 1117018060974129252) (lf 8781505954281794551846) (lf 46732801187861)) (node (lf 12148056213) (lf 8412724202890844700724) (lf 12148056213) (lf 12148056213)) (node (lf 12913288357932668928030) (lf 139652607492186) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342663) (lf 7453340366678639755276) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 1116978477548437532) (lf 7969885257028256448574) (lf 88521223348365)) (node (lf 15235342531) (lf 1026940568519524406) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 5682227753418909384712) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 101165002719252) (lf 3539321) (lf 3539321))) (node (node (lf 125906229436579) (lf 900814488306368556) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 13422362688) (lf 58829979639883) (lf 58829979639883)) (node (lf 958565) (lf 7969732104954111623176) (lf 958565) (lf 958565)) (node (lf 900818886352863243) (lf 7453367393773962166294) (lf 900818886352863243) (lf 900818886352863243)))))) (node (node (node (node (node (lf 1138821) (lf 12080021515) (lf 891795196571336726) (lf 1138821)) (node (lf 15369412773) (lf 1008900880973873196) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 1117002666804314176) (lf 120410282221763) (lf 120410282221763)) (node (lf 991351) (lf 7010510420318724866056) (lf 991351) (lf 991351))) (node (node (lf 81000834017453136398098442) (lf 128649974513675) (lf 792721502327144480) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 1026919677798301748) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 7969660049559096819724) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283269) (lf 1117021359777448042) (lf 891803992664358950) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 8634103146174271488052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 139653010145376) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391821) (lf 7305793435686459179020) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 972881980096708670) (lf 1302559)) (node (lf 46734412161093) (lf 1053965465221333046) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 7305793440084505690132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 9060220982) (lf 7969714100451206758426) (lf 1409359877)) (node (lf 12416589989) (lf 1144008871808335916) (lf 12416589989) (lf 12416589989)) (node (lf 182524098150412) (lf 15301640256) (lf 182524098150412) (lf 182524098150412)) (node (lf 136905708208312) (lf 7969786148149640167432) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695883) (lf 1144024265575612488) (lf 882793494874718240) (lf 1695883)) (node (lf 16040452267) (lf 1008905279020466228) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 9371900864724097204300) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244331) (lf 7231817308207136849932) (lf 3244331) (lf 3244331))) (node (node (lf 2214780937) (lf 8633850931400998748188) (lf 972878685991010346) (lf 2214780937)) (node (lf 12550824091) (lf 1080966172666970166) (lf 12550824091) (lf 12550824091)) (node (lf 193520556769312) (lf 9150639022727563657306) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244383) (lf 7010438369321756573716) (lf 3244383) (lf 3244383))) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 999907975907491910) (lf 14966579355)) (node (lf 125907571875973) (lf 1008908577555349562) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523751535) (lf 7969660047360073564168) (lf 8523751535) (lf 8523751535)) (node (lf 85771235622940) (lf 6493974572352735019030) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 13221666949) (lf 136348770959414) (lf 101165405372442) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1117018059967332416) (lf 13893198023) (lf 13893198023)) (node (lf 140203706269886) (lf 8781505937789120135176) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805715085) (lf 14630838362) (lf 828759099465662500) (lf 10805715085)) (node (lf 132503030833297) (lf 7822338320538517733428) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493385) (lf 123159530176596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3506485) (lf 828752500785184780) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 9371756723147742019612) (lf 7969885249331675054128) (lf 120407060603027)) (node (lf 69823350956087) (lf 1026930672914726966) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 9372026978707803340900) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 6051252713483388846100) (lf 3457383) (lf 3457383))) (node (node (lf 1008894837821505680) (lf 8855446047466539712540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 109964519030918) (lf 8043735281518988918842) (lf 109964519030918) (lf 109964519030918)) (node (lf 1144046262788145326) (lf 675614717875765256) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 810742494416699403) (lf 7231871356900223533078) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 900799099506311300) (lf 1080966174479351866) (lf 6494001599448057430048) (lf 900799099506311300)) (node (lf 26941055131661) (lf 9371954890327439704108) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079625) (lf 9371900862525073948744) (lf 16175079625) (lf 16175079625)) (node (lf 3244301) (lf 972852293282758664) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 891813892429758502) (lf 10403111059)) (node (lf 1387172460461703204) (lf 123157382692916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 8855491114249139077204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 765688909446594572) (lf 3440961) (lf 3440961))) (node (node (lf 10477894764999764770828) (lf 102265050841116) (lf 111063023288394) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 1080980466318344246) (lf 175926223028256) (lf 175926223028256)) (node (lf 6644359207) (lf 87968782811168) (lf 6644359207) (lf 6644359207)) (node (lf 3359091) (lf 828753600833699860) (lf 3359091) (lf 3359091))) (node (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 9150593969139103825978) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059)) (node (lf 1116987274648551468) (lf 909828289865531414) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1204359) (lf 1026919677798285323) (lf 8191327228716233981974) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1116987273641377836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 1053954470104891456) (lf 129207314800843) (lf 129207314800843)) (node (lf 974903) (lf 7969741112153366380552) (lf 974903) (lf 974903))) (node (node (lf 7526974222789667537028) (lf 136348770959424) (lf 909828290536620064) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1144013269854765108) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 9371972920119112007752) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473693) (lf 5682272791614206427148) (lf 3473693) (lf 3473693))) (node (node (lf 954862087049461892) (lf 1144046255808168048) (lf 972868785957175334) (lf 954862087049461892)) (node (lf 16644513972) (lf 9150639001836842729524) (lf 16644513972) (lf 16644513972)) (node (lf 1144037465621479630) (lf 139653278580836) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391829) (lf 8191246158425383026700) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 8855337961075482624028) (lf 1071961172301643838) (lf 2080595991)) (node (lf 55530505150469) (lf 1053967664244621366) (lf 55530505150469) (lf 55530505150469)) (node (lf 1630361895557480490) (lf 7969624018563054534664) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539325) (lf 7969885233938512265236) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 116557292929078) (lf 828753601236353050) (lf 2483134469)) (node (lf 828759099600830600) (lf 8265042159511796252716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713499443340) (lf 17046683712) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 1053954472319729740) (lf 891800694129475616) (lf 1433759)) (node (lf 1450033) (lf 1116991671687970868) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 8265123241897275113548) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 693631315408535564) (lf 3440941) (lf 3440941))) (node (node (lf 5972959253) (lf 810733698457960476) (lf 855777394668585002) (lf 5972959253)) (node (lf 855786745484361882) (lf 524342) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272225) (lf 8634103170363527299168) (lf 15101272225) (lf 15101272225)) (node (lf 3375457) (lf 675621314945531924) (lf 3375457) (lf 3375457))) (node (node (lf 8191210140627843104918) (lf 125354795368476) (lf 1071967769371410506) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 7527172404258653405242) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523735087) (lf 5682272789415183171592) (lf 8523735087) (lf 8523735087)) (node (lf 954848892238331932) (lf 7305631311597431685142) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 188423) (lf 102263910039610) (lf 8191210137324945391642) (lf 188423)) (node (lf 129205167038635) (lf 119858310889516) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 1117024657037197376) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8191237149027105013768) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 16107233392) (lf 792723701350400036) (lf 11879456905)) (node (lf 3691421747) (lf 8855355988668131672116) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554312) (lf 136353669906516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424567) (lf 738667311682322444) (lf 3424567) (lf 3424567))) (node (node (lf 120409073901723) (lf 918820090991263772) (lf 882809992917844030) (lf 120409073901723)) (node (lf 69823216705591) (lf 1144024264971190326) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604253569890156580) (lf 9372063014101892137072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359083) (lf 828750302298767380) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 8855464061865049227292) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 9150539925943575281722) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713640) (lf 6272586614173472079880) (lf 202317723713640) (lf 202317723713640)) (node (lf 837764098019508268) (lf 747680008495218710) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 352267) (lf 109960223064128) (lf 7305658338692754096160) (lf 352267)) (node (lf 1351106279510458380) (lf 9150638997438796218412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069697327304) (lf 128656283091016) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 101166210678822) (lf 14161240211)) (node (lf 12416622771) (lf 136351522422836) (lf 12416622771) (lf 12416622771)) (node (lf 122060489244826) (lf 9372026969911710318676) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 7969786150348663422988) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 900805692213428252) (lf 122058139566174) (lf 1279039888305586188)) (node (lf 5033746499) (lf 15033172022) (lf 5033746499) (lf 5033746499)) (node (lf 7584161893) (lf 118759604789336) (lf 7584161893) (lf 7584161893)) (node (lf 3252619) (lf 7010555462912068419604) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 8412526040109193527340) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 9371972912422530613306) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 8191075019440519381000) (lf 2023635) (lf 2023635)) (node (lf 98965106638900) (lf 1071957876451164182) (lf 98965106638900) (lf 98965106638900))))) (node (node (node (node (lf 1335435) (lf 1080962875676033076) (lf 6051252716781923729434) (lf 1335435)) (node (lf 11745419427) (lf 9150422824656682041388) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478226456714) (lf 981901273039798336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528440295513) (lf 6494019600652427411464) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 1071957877122252832) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8412553066105004310580) (lf 7449468967) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 9150666034429723279432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941))) (node (node (lf 10256632915856606773254) (lf 774704901438930972) (lf 828759099868315690) (lf 10256632915856606773254)) (node (lf 1414164371814629418) (lf 9372062981116543303732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621381278) (lf 139654083887216) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3539285) (lf 8781650055176219508748) (lf 3539285) (lf 3539285))) (node (node (lf 6375596055) (lf 8633995046589074866204) (lf 909834883848290372) (lf 6375596055)) (node (lf 125907571876035) (lf 1080992560946430006) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857656139978) (lf 5903624711100845686792) (lf 130857656139978) (lf 130857656139978)) (node (lf 3441023) (lf 909808495569223700) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9463472261) (lf 1138742) (lf 6494019610548032061466) (lf 9463472261)) (node (lf 101166882275464) (lf 112161729380396) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 1117012562409111616) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884026638398) (lf 101164197412872) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1187857) (lf 14228185172) (lf 972865487422292000) (lf 1187857)) (node (lf 11216124826914795126800) (lf 109963242962996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865737) (lf 9150593979034708475980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 6272613637970259607564) (lf 3211569) (lf 3211569))) (node (node (lf 1261056276323008520) (lf 7822230220953321111580) (lf 8191246174918057443370) (lf 1261056276323008520)) (node (lf 1482925) (lf 128649974513718) (lf 1482925) (lf 1482925)) (node (lf 7181475939) (lf 9150639026026098540640) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 139648446742556) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 8265042167208377647162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735759) (lf 6493929528659879837704) (lf 140203907735759) (lf 140203907735759)) (node (lf 981870490002604060) (lf 720658410730946582) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1237127) (lf 954865384912748602) (lf 7969885237237047148570) (lf 1237127)) (node (lf 129205167022243) (lf 136350985551916) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101190345) (lf 8043699260418551283784) (lf 15101190345) (lf 15101190345)) (node (lf 3482023) (lf 7969885227341442498568) (lf 3482023) (lf 3482023))) (node (node (lf 1450129) (lf 16643981323) (lf 972867686445547556) (lf 1450129)) (node (lf 3959873587) (lf 8043735278220454035508) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007624) (lf 9371927890719907987540) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440955) (lf 7969741114352389636108) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539944263818) (lf 1008892084880850972) (lf 104465953521726) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 1053954470104891446) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369781412) (lf 720652914045222924) (lf 15369781412) (lf 15369781412)) (node (lf 3539307) (lf 7453205263087864905748) (lf 3539307) (lf 3539307))) (node (node (lf 11476967587) (lf 9371999917527620468764) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 128655343566906) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194289) (lf 7305604282303086018568) (lf 16175194289) (lf 16175194289)) (node (lf 900814488306286603) (lf 7453250300183650320406) (lf 900814488306286603) (lf 900814488306286603)))) (node (node (node (lf 1400971) (lf 524295) (lf 747685506053357600) (lf 1400971)) (node (lf 11879686315) (lf 837768490630168628) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069697294480) (lf 8265123239698251857992) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3227927) (lf 6124985642184786214924) (lf 3227927) (lf 3227927))) (node (node (lf 3557007381) (lf 1080989263955099748) (lf 7969849215037097885734) (lf 3557007381)) (node (lf 12416622757) (lf 8855419039062914973748) (lf 12416622757) (lf 12416622757)) (node (lf 1826911) (lf 128657491050586) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 101164465848332) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 1026906483658850332) (lf 8191237178713918963774) (lf 86322065875085)) (node (lf 15235326147) (lf 16643981366) (lf 15235326147) (lf 15235326147)) (node (lf 7584161865) (lf 130849736343656) (lf 7584161865) (lf 7584161865)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))) (node (node (lf 12148056227) (lf 9371756731943835041836) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 9372026955618059157562) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691)) (node (lf 98960341893131) (lf 855766399552307222) (lf 98960341893131) (lf 98960341893131))))) (node (node (node (node (lf 1597603) (lf 1144013269854748683) (lf 7010483408616565243930) (lf 1597603)) (node (lf 11208532105) (lf 11543248940) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 1117009263874179136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988130267224) (lf 765686710423339016) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433745) (lf 1008916277022687304) (lf 7305793446681575456800) (lf 1433745)) (node (lf 12819243183) (lf 900818886352961588) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 10604437638) (lf 7822194192156302082076) (lf 7969786166841337839658) (lf 10604437638)) (node (lf 12819325107) (lf 981886979388424246) (lf 12819325107) (lf 12819325107)) (node (lf 193520556818520) (lf 9150593986731289870426) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440987) (lf 6124994653782087483412) (lf 3440987) (lf 3440987))) (node (node (lf 12819112095) (lf 8043735265026314502172) (lf 909835983359918150) (lf 12819112095)) (node (lf 117111747322053) (lf 1144050653250650166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071985919098699946) (lf 7010429355525432049672) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 810733703893778460) (lf 1071938082557460500) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 10000375941) (lf 125351036895243) (lf 765696606027989018) (lf 10000375941)) (node (lf 58827831894059) (lf 116559775957036) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 1117015860944044096) (lf 1695947) (lf 1695947)) (node (lf 140203773386943) (lf 7453340364479616499720) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214731785) (lf 1053958870366240852) (lf 7010528450110397169700) (lf 2214731785)) (node (lf 132503030849709) (lf 8633977045384704884788) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288969) (lf 9150639015030982262860) (lf 6510288969) (lf 6510288969)) (node (lf 3375413) (lf 7305631306099873546252) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 855785096081817648) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 954873077803057206) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8855491123045232099428) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 7305604288900155785236) (lf 3424613) (lf 3424613))) (node (node (lf 123705863938193) (lf 8855419025868775440412) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302198343) (lf 9371846811632964010042) (lf 5302198343) (lf 5302198343)) (node (lf 1144046262788374734) (lf 7305586267904576503816) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 1080949681804935196) (lf 6272640665065582018582) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 9740205138888510980100) (lf 981886982677020730) (lf 7231862355198526914592) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 9150566939844758159404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174915785) (lf 8043735289215570313288) (lf 16174915785) (lf 16174915785)) (node (lf 3178761) (lf 7969903241739952013320) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 17046790270) (lf 828759099599880230) (lf 10134659219)) (node (lf 12550824099) (lf 8855392017465150701620) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 8634103163766457532500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 7305676342096147333132) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 1116978477548355612) (lf 972886383511928902) (lf 18143888236565)) (node (lf 139650795946142) (lf 981901273039798326) (lf 139650795946142) (lf 139650795946142)) (node (lf 7986864233) (lf 101165808132128) (lf 7986864233) (lf 7986864233)) (node (lf 3441009) (lf 8781370836397368541204) (lf 3441009) (lf 3441009))) (node (node (lf 12013854883) (lf 810742494550982700) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 8412697184591615311930) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 6272613635771236352008) (lf 974947) (lf 974947)) (node (lf 981879286095626284) (lf 792716004769005590) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 42334217805837) (lf 119856096297024) (lf 7453250305681208459296) (lf 42334217805837)) (node (lf 97318390243469) (lf 954862082686631988) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 9150566955237920948296) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7010429357724455305228) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670547) (lf 1144039658738401380) (lf 882796793409601574) (lf 117108525670547)) (node (lf 828761849185206420) (lf 8634085131775761973300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12913288357382577569822) (lf 125359358771296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162443) (lf 7969849200743446724620) (lf 3162443) (lf 3162443))) (node (node (lf 10805813397) (lf 1144000075715313692) (lf 8191246185913173721150) (lf 10805813397)) (node (lf 14161633475) (lf 1053962166686400566) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 5903588682303826657288) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 7305766418486741418004) (lf 3187075) (lf 3187075))) (node (node (lf 12148121765) (lf 918828887084285996) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 981894675969933376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 738665112659066888) (lf 958549) (lf 958549)) (node (lf 918833289358835764) (lf 8191237156723686408214) (lf 918833289358835764) (lf 918833289358835764)))))))
set_option maxRecDepth 524288 in
private def p39457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b40c8831301ba014414a81d3060219dc12352018a5a480298bc52f03894c560d0852b03854c4e2f6859ca62314b40e246778cee1a9a987c1a10a3119de3b78677022d4c3629592818342145a36fc5b10c8d1a7e06a847286a30a540c8831325020d4434f876f0dbd4c2e2f786448cff1dfc33f521fa50208f490f5309847a2942983c01d07714c1603a81a725fd4c0e00e800907da0eda980c0e1004104660ce8118a3b301dc8ec51e7807a479a338c2a70b91025e3388096a5ff035c97ec44301694a8e951808492c725241a38962a5f70b0405a52f980de1af23b2c7650dde1bb41b4466d812e19bc33652f781ae02d2380c28f25011be606b866a8cdf1e04380466b80ee0a6c05a441780f2105a163c2c70169000604b866b0cde1dfc3b7865f0df200041e0441b80f2106a97ac059053a02d2978c19100da4bc2000c00100bd4bce2218518a5e3037418086bca5df119405a46758cea025a976c0970cd61dfc32f805ea5d70c548ed4a138cd6025a4fdca13144e0d3c4fd52e9808a4822973c6610d714a3e1b182b88c97000c04b928f0c951aae39586aaa5cb02cc23b52e380ae06ac08d46fd8dc21bf2951d2a3012d4b863368096a5bf4b541b452dd8cc2199a96dc1a5053e0d72120c06f048149862fd9260a5b30d141b252d78f2a1b563c386d4a5ab1dd437352d3a5a22b7407c8940a5a303dc07d89a2a59f186c3c2c62b0ee61e1c3c252b98c024ae2930c6050c351c763c3871c8da7498436947758eee1dd2339c673012d1c3e3c3870ea59b180409082e8a43b0b4417446a38d46487415a526786ca499c36952cb85a20b9e30082e6a59306941b051bda37a18aa963c57123a54b1616b834f063149f6063927ca587111405a52c1855e08da950c0c525414afe02b81a902314ae616892b8a57b1dbc34f46618ede198235ec04f012e1af408b52bb8d6a0ae295cc2e724aa0c6295bc7930da54ad606a852f03914ace35286b7056d4ac601c9216a4ff49fc15b51db8bd618ac8ed8766a55f1e4431a52ada38a1cea955d2130a991a7634e92a98f021a92953c3890aa14a960c48161012e020c951c66b0efe1992950c073006e023294fc66f012d4a763b786f8a53706a494cc057023d4a5e0be81c0a52b02d400a811a8d6f1e0435b529380f24a4621f80b4a5171dbc33b46bd8cee1dbc337464f8c9e1af293ec07302fa49f2342c7590d09487e90f82b48d374a2c34d46818f021a0237ac77f0de94a3e3c0866c8e071a143ac870282af01d40ab528d81be0462945c77f0cbd4a0e03b9282a41b01e490646a18c9e1a82944c537250f162432ec65d0e9d4a163ca87518f0e1d42941c2a504b94a060e98214a4ff025c35a877f0cd549f601f808ca4f7128c08747618ba2195e32b8760a4f3182c8e3c7910c65056e03a815a86b718148e3435986b602bc1ac46d1873e129232dc65b0da1495692a86d2a4ef077c0f085f8a4eb49ac28f5009a0123f242b19006a4e7132c3115271827605a28f1c6050c69194e329878523c549be3b986c18f0e1b0232ac7750caa1b9c1b2526d855e0d9292dc0d5038d148e315852324b61e123c8c7910cbb19743c1c7830c5549ae9258730a4d3076c01052678cba1b8a32cc7350cb21bac1b352658c1a18d2931c1b906cd498632e86e306cd497e37186cb8f261b2a388c7110caa1e263c4862aa4bb147c387925b8f0e1cc292cc1b706cd1b0e36183670caa1b9a92bc79124ab1e4c35f525385d2484631592110d8549460db924f86ce4936372924b8ca61e14315461d8bf618723b4c7690bd5492634692478eee1c4238dc71b0f261a22922c6110c8519f632c867ca4871e4c38d524189c217ac38f87770ed148fe91c85f8a47b1a3491dc7770d8548e600d801d0a8948de0f282a704b548d61528258a4670a8c12d52318bda48be2648622a45b173c915c7910f261d6a23cc7750eee1cca237c46f014211e2914c60d068e0c12913c009003a0eca912c1d704f20962911c2f501c604228f7c37923dd488606f8108a43f1a6c90ec77f0d69486e04e80a10a21486605080b103850f0e02d83c2a42f01540668066a42b029c05680208aa317f42a892138c561cfc908c7770f11076e0ec81db0bf1483e02d844707854836224841aa4171844287520985f604221e5c05b0795481e539833317e9481622880b4a40703942445201888647fe0d08510a3fb13e429151fb819a06740e151f9819a01541f780668397026c05481c6838b072c04e81c4a3ef133431451f58c22189a8f9c44308ed47c606982caa3df01e42238412a3db081c2ae51e580f20dcc8f2451388820f1602d83e306e20f12287c5130162143a8f5c1a10a5a110c28a51e980aa11041f483c4a3cf015406883ed00cd4796214843f0825083631583650f0a1e1c37241fd841a07f401051bd8f12195436187850ca61dcc8de51e38bf618aa8f0c3fb23bf137c8eec62b0e36476e3c98782a3b30a9c12e51d783ba09628eac3fb0b19474e2fd861b0a9a47463b9873d8f0e1cf28e7c26d239b18ac35887630f15472e1fd84e4a393115c23480b4a38f186c3198771238b1e4c3c851c39a0612cc66651c18bf6182430e51bf8902120c01051bd8c3a178c17351bb856617528c6c2d706820c5a87cd18d22fe15a487c51b983ba0a8c10c51b7856609b230cc5fb0c31) (q (ReplayFast.packedGroup 6 0x12401046a583a209a412042b585120ad4352824081cf068c073811aa8630694196942f854a0d5aa16c7230f321c843a685a50b12177c318542b81920242a14d23b0dcd509e11e85a5226150968e28630a84714d42a654218e6a1e62089c0e102a5043608980090219507e1d08554a83b18043c1541b8be61552a0cc3450c561b7418d541788fe1b42a0ac47f0949504e1539224a82313249fa540f819611d2a06c69302d9502e2ff876aa81317fca03c71109295016388849a877718043b543b1876200341dd540381960242a00c37307654ffe31193fd8bda155a9fdc2cf27f31b2417353f78e12108a9fac47f094d1dbe3b78424a7e7194c3b993d4a7e311fc25553ef80d601bc13753ed874612b29f5c60527794fa61678347060d4f9e3b5874d0b1d4f962f985570aaa01241ba83b2a7c70ea42ad53e18dae4f7e91d921ca7bb14ec2cb53db881613b2382c72d0e094f660a484eea7af14fc010471f8e3e491c24a53d58c0a18729e9c775092a178430e53d18372149a9e7c5df0a954f269e482e8a79b040c25553cb8a7e14f401053c98bc618729e3c76f08454f1623f84ec858f17bc27642bf857e0b1a9e1c5b901694f0696a8366a77f06fc0de80b4a77b12bc30e426f856609ba9ddc0fd02d94ee626393b7874612929dac33f06cd1a2695b8688a7671a4c31553b18a76155a9d7c6010f060b4495b831ca75b1e1430c53ab85a20c729d4c1d704b54e9e3ba8752a74b180c9d1c7850c394e860db816aa73f110c23680b4a73b14dc2c7504f80e210dc37f4ff580e6031c05a4fa58086023a0c8c191031e3fd20c8c1911f46065c8274191832a06440cc8fa49feb064c0c88ff4a737068406a92fca7333f7c1ec8fdaa72f00ac06083df00bd1d8e05e841f00621d8a9cac037011d4e4e15085d7272311142e1538f8346039c0a9538d8bf2076c010853d041d4e2e070819b02e2054a9c4c15302ae03bc276538784ca07449515385816611ca9c1c33501194e060cf81c8a63f150c98f537f89b614429bec4430a2d4dee2a285f8a6f30a7c165469986fa0dec2fc464d8d32193293ec28124f94dde1bb83b2a6eb002408d537387ce0f229b8c33506ad4dbe2db8640a6db17b4312536ba4220baa9b4c19f06ad4d9e29681c8a6cb16ec32053638a7615529b0c5b10b354d7e05781c0a6bb175c165535b8a6a153a9acc0b308e14d5e0d68356a6ab0c4c0c8813ea6a7067c0e05351853e06b497f5205835a48129a7c5b301694c960d4805726494d361bb83b6a6671144999534b889a0f2a902c2ad24094d2622683c8a68f14ec2ce53338c7e4cca9a2c2d1062d4cde2209336a6874b2c92a8316a683027c04e8356a67f0b9c360933d8dca0d9299dc44108e14ce695b8782a66f0dc41e15335803e0ed22f5c6dd0bd54cce15685c6a6630574084532f83060232996c1ad0a214c9e99383568f27484417342478f26091a995c1db041d1a6e02f869b0e014ca632886bea64f0ab432052f188820f2a959c0b306ad4a9622780b4a5470a249598242a51f010406382830302023290fc63f055a0d7a509d2130a9d1e4e18883568f1f032c21680908f1b00fc3c5c0cb01191e1e92586cc8d4701bc13281d10d451e06376836686ef0ddc1ba85f88d4f1b2c35f41f183e21a5c353477f81aa11c23bbc4210edf1c2c3b6476980a2487a351c2890d451d8e03592a28eb302ec952435180a20d423aac28d251d1d3e14a92f080bf013402f454f8bfa153a09fc06d027d08560288214810b01ac042424380de090a0a0c06d0281050e0368142810301ac040440180e210021e0c0530781045e027811687ff01c41ff408380d6020a043c06b010d0bae30082ea85d3180417442ed8c020bb224bc5ff092d126e2ff849a893317fc24c44958bfe1252123c06f048d186e2fd861a8c3f17ec30f44938bfe124a122c06f0489152e2fe854a8a9b17f42a6474b8eee1da2367c7770d9d19ee3bb867a8e7f1ddc39f47078f0e1c1a356c7870d591a2e3c3868a8e6f1dbc3a546978ede1a5a37fc77f14251bbe3bf86fe8ddb1bbc37646dd8dde1b72364c6ef0d911ace37786b28d271bbc34947358e6e1cd2391c7370e451c5639b87148e171cdc38546918e6e1a423a6c7630ea91d1e3b187468e131d8c38447418ec61d02328c7930ca11cb63c9874e8dc31b843a6472b8dc21cb2379c6e10de51a6639586988e531d6439447198eb21c6234ac7590d291bc63c086f08c571e3c315476d8f1a18aa3b5c78b0c5517ae3b685ea8ecf1dac2f546518ece17aa001c6510005193632680028e030144380521d8c02487291bc077246d48ce03b9232a46b01dc91a5223808a488a912c0772449104e03c8412812b01cc04a409180e6024220ac0790829106603c84188433016410c426180ee098212cc07704b1096e03b825a84bb01dc12e51d780ee475a12fc07704bd019e02a8066811f01cc047408d80e60232049c0730125046e02b811a82ab01d40aa415380ea054a0acc07502b10f1e02d83c68793016c1e4520f86f2483a8fcc03d23f146e602c91b8a64b0ab496146a38d46090a991c60f23b54c860ce928d80ae4a3298fc54100414c7606f811d80ae047298dc27126331b14358c7630d61046602b81188d6f1adc0b0815f1d091ade76081631ead047e02b819d023d1a9635b86a48cef) (ReplayFast.packedGroup 6 0x16c09390b9215a0f6444b4fcd824e424a7adc0a901360722796c82709a1371602d8057202640147da83d92a79220602b80551b8a3cb46f748278e7202b4054809b0996145c44088270392444a796c1211b51209e05480ad0a2e3f340558057001e00141af8827236a3d6c09691151e5946d602b80551b8a0c04721511380ae01546f78f5b1f69220688980a90e7202b428b8fcd00b6016402a88810bae08da7bdce351fd6048c7bd511381521ce40568517222546a60858339021d3d6e054809b001e0014091812703923d6c88ac30d021d3f36054809b00b2015c02a8e111f9a049c0e49074a22702b4055805b00b2171c882c881222622ee88285612229220644091a70ac646a2440c5650ad246d2397d4250e5d21d61a3926510730d94417c6ed0f351ce6a9c8738904f20e40dc88268e7302a404d81c90e72015402d8de91be20164400c5651bb91ce625794df061a2204a9f954100b2015440088bb105e21d429282cf0e621ce436086ed05ce0da40f49543855e08caaa0c00f000a043c054809b0392016c02c880501f63d547ae85651e9154fe007800529be0c34440810f1e3f016c02c8057024e04b478f8f290aca3cbaa9ec89d037221baa9dc301213954de91d87329103132c44b80ad013611c423b80a90392015c44095371f6e54e646481b910f154de44b80a901360724093805b00b242e483b90af0ad20f4c85d90a71066048c31f84a306023d42440c0a90136072402d83d907be2204093909f09464e660918f5491030f7c1ec857300b6016402b90051f5e40247fd85d70c7e0ea49cc8ff106c62202a9ac3fb084554cea54921caa630dac1e783c0aa5f1294087552d806e0314033552ba42a0f0aa94c44f0785549e05880a1039154961b98412aa47036c0b1814089d313a40ad552189ba050a08bc18f01ba045aa8fc3810bf1547604d809906e6011c010551b81d6046aa8cc195022d545e1d780450ab554560bc8112aa27112c2c88381082954463048b748e431d34390550f8e5a1afa3d6c7ad01ee03ec4d047ad927e03e456d479faa1e1e7c07d87acaa1f03e407b8800a52b015c94a473d8ee61cf42a5524185ae04ec920471b8e3605aa924c07f249154363088622a5e34bc41f9550b89961b42a84c5370a9552b62f085e32959541e23f852d0a5e13bc9c593f4aa0b067ca1b542d89f250b42f285e10b124a14318542d89f250b4a7b55038c0a1862a80c5e5091e153aa09c53b268e504c2cb54ff881610baa7ec5730a6a152c210870b0e8550062ab855500925002a7dc07f29f31dac3848426a9ef13e426f473b8a6e1cec3968588a9eb168c29c8588872f0e5c1d38020a49305bc9248498a60f002498354f3868e0d9aa78c043012953be30090c88ebf1cfc3af53f9a7f21d12989c07900ee4c4aa76c60f0a72476aa75c60329d30cfc32154e7870a10baa72c5ff05ae0d3ca3a4edb84d63b6aa71c60f0a6a17f48ed54e180f201d427854df8c221892a6ed26b0a41536e2f98556a99b01e403b934700e6006400394cca9b30e342a547678ece1c5424954d78bf64e8aa6ac5a10c65534e30e94d1a8ee1dca79ccf4f1e72058473e54cf8bf612cc9d154cd885e11741db54cb85d25326364877d0c39531e2e885a10c853a3ea4f948106263a3aa62c4c70949530e2a694c18e821b12a5fc203050952f616780f705d14aee16782e8a1b33f4c18090d8a09f413c95d54bb8bf618aa1fccf4702c239d21fbc3f707f2192aa06d40d0c553a3e03980751d1e5202775c26904ca3baa864d21125953b267648267219152e629b854ca96f01e403a850309e1527e03b949f296e05840b18f4aa96f527c03980771cf2057c75b53d38bf612cc3b687890e2a4f4aa5ac3fb0b1152ce23e8494a94b01e403a94a4900752cc07c80f7100552ce3d080fb0f5d52c678c8e6f02c23c6aa57c015000e042a2c7c537047a0fec2c754ad892a52ae17494a98d921c5aa52c47f09e53a3ea5283011e323e840b28e8ea94f045418354a580e601d480c8f3502ca3a7aa51c76b0cae173a36cc74d0db11d863b0876aa9431dac3a0854aa93f01cc03b80751d42406c0b28f36a93b52744258345105552761a0949b869e224aa4cc65d0b15196e183865b0c35525e3b586570ba5525603c807726c15206039807528ff51fca404eff9f02058c77f547fa8fe3d440b18ebaa903520480f549388fa52468ee84e0a9071b24a41465b8cb61df2a47c3a9041d52361689252a9170d049275489802a028c08d54878e22124aa42c5fb2759520e3be861aa9033cec0b28ea4a8ff057c0b08e7ea8fb058c761547b89f2217aa3cc043012151de300924aa4f316a493c5475847a1e0c95b8316a8e7078c0f285f8a8e301bc1448672a8df500c19d808ea8db035c23a546b80e210d437f5469817a030c6bf54678c1618caa32c0d328c7067c05a546181a6517e0d080b4a8bb113c1e44275853609d4a2dc1d704b151660cf829f06ad515e01d8066a8ab15d42bc85711915514e2bc9451a366443c2b491a4a89f11f4270544d8a6e153aa25c049269951262fd94478f0a4702a22c2b30419510e9d3858aa8831744a1fc6570ef150f69e091c0a87714d429c8b8e86173a1c0958e6e86070c0c2f1830aa87313741ff52dd808a043a040d2dd010150de03b82a5016950d613382b6a867))) (q (ReplayFast.packedGroup 6 0x429a7cec05720011cce7c78f9d24123e3caaf95610e660f6429781271eb9558602a80571b260f64797555fa4125594399c05500b21ccc6cc41cf839e0852aa9c23d231951ae2d39453868e519a904cf8f24123e7402d80550a5e015c937cda3232a3ca2904cf8f1f3a016c02b8f2900aa368c7ad9195824e3d5238bc71723271b24176512589e2137446350b5836e149a7c7c67b224a464c8ca90b51f1e0f641eb84f728a63e6a7c7d19300b6015c7c79103a0060f848034f8f8cf644948c99195216a13dc02d812b1f1d435630d926f05d13e3ea298f8ea16b42d41e680ad013611c420e805900ae0154025800f000a43541ec8f911f3645348879011085210b4060828b032e46ac78a946b004a08cc332808305f64cc286ad0b5079a02b404d8471083a11dc2e5805b00b2015c025800f000a3e3c8a390032206394c0608197051610a4216919d1e1a01c421a946b004a49fc332808304d6057490490d4a16b0f3485a5195aabe464e02d805523260f348ca90b52aa5465633d84f728a64652a64c3d507b63922a29d5610a61465602d805528a5449602d8055224a4654a29cda31b4e46ce1ea8daaa32b44948ca83d907ae3e6a8cac05b1f1e0f847c951258cf6016c8ca912509ee0f34056809b00b2558429884770bae514c1ec83d7221e15a48d9545380b6015caba83e12af1465627b83cd015a026c02d8055232a558429884770bae514c72b8de90a3a2322a29c05900aa514c88ad1151c1d514e02a83d5119214746f8519580b601548c9ce2f1c660f5471b4e539ca6464c1f091949ca70f747294f9187a60f641eb91989037003c0028337299119ee40d867b1f22514cab883d72aee0f6402b90b72af7049c80855778a5a55848b455718cf63e44a29957100b6015c29695772af3400c09390aaaaef514c1f0867b1f2255c4296957580b642bcab9c05700b6049c803488d92160acc446557180b6468c1f091a6aac3003c00282f902fe0422a29c67b1f22514c296805b00ae0154aa9956107aa36fc0948de8aadf05e40845561aaa614b402b80551b8e04a46f8555d9c3e099c3ed55559cb60f3c728555380aa399c02c80551c1e016c2b28e569c9b395c72683d11ccd4cbe04d8005265d532619d8108a91f1824a4192baa8a7016c02a8e651cb20f547354f918cf6206c02d80551f2214a472c8e6b07a23e747274f918cf63e441ef83d300b614a48d34f918cf63e4440d4fffa99248727cec4a31b893e4600780051f22128c8d44f9180ae14a42978fff024e429278fce3707a238b2729c3df234936a62f182e88cf719ec46448ed8d824aea40dc81b0cf6015402d8da31f223e4c1f08f8f0a521ce42bc88ec9037206c1ec83d71f363e742948f1e903701546d483cd10361ce485a84d71b4d206e02a80571b2614b46cb81290a52369a33dc51b2ac219ec02a80591b32016c6d187338aca36aa33dc7330a361ce4ab083cd00b6015433d84d71cad1cce28d955c8cf71ce4aaa95610cf61ccc1e6873909ae206a6fece6d07a2394a40dc3cd015a026c02a800f000a00446fe8e6708e20bec96e83d10212393419d948e8e671ce4ab083cd00aa135c719467baac21ce440d95550a4a1ccc33d8136903707a4ab083cd015a026c02c805508ee206c2eb823290370f34056809b08e211dc0f4805900aa55bc11a8059083a07a41e6873900aa012c007800528a6554c2ae82f902120b140bc8183103615e47098e6d1bb6364421d829700da00bc3ac545380b2016c46a84bd28a555be02c81e900aa08caab5c06d0eb155a690892baaacf049c8535561aac20f3402d95672ad20f841ef956b2ade3d6c855556f8e72016caa9956d9eb6427aab5c3df079a1ce402d80572ad6554c0938ffaaad70f8402d8057024e400aab4c05b00ae401c7ad8127215d559e1e6873907a60f641eb956709ae4662ab3c3d707b255841e687392aa6559c7ad90b6aacf0f5c39c83cd2ac20f6402b83d3024e4044aa99000aac35584ab2c3d91e3f3c7c7ad8f5caac71b041765561879a1ce4056809b00b63e4c23883e107be3e3c7c383cd0ae615e447e83a909b1557e02d9124aabb1ce4aaa5125a24a0f84aadc3d722c545067f18127211544968af83d922d5408e892826722813aa6754902302c63afa754c16502be3aa29ccc05b00ae4e647d755598c0a18c2aabc40b0b2d555625e88d4aaa7128c26c55518f0a187aaa7c36f07fd5536054800f02aa0cd40ad481b8fce206c0f788fcaa971dccaa4c6c105cd551e6be8d971af205846ca4d7d9afa35fc0b18dca9afb05940af8d7caa8b02a404d954183923cb2a9fc6c3243954f616794eca84b14d42a54f2d80ae0154796533f81f6126a973c2cf267d46d69fc9422a22b016c02a8e690ad2395a849d2e7056d1ce684990130e72188a889c05900ae01547078fcb024e41ca85ac8c9097e225a809c0ad0152404a849c8c9212621e4054809b00aa06e40e48deea127232443c90930152026c02b81b903923ed2849c73910f22324054809b039206e409590b4a027184428b48279c6604a46dc4739815a02a439c8517104d3cb64408f2d1b3a015c02a9005824236e2796c057110201546f14dc5801e00148d448819102049c0968f2491033d3c0918fa8904f209c796805b00aa3d6c6e28e591cd637bc44084a31c9e0f44a9e4dc59b8a) (q (ReplayFast.packedGroup 6 0x320ab08c4b31a01583e25b8c70a6530b3c99492baac1b0d1c95d960ba4ae18cab04c5e90929496619f92590c39581e06a8476ac0b1b0c95d560386e61552af6d5ed15c558062bd9550abff14d406d55fd874256caafdc1b702dd57e69d9816eabef1c5424c55f58a6a15bca5047118e221262af9c1b7096249aa8eed1dd29ed57c63a8875d0b9d57be30585a70c6157b656f942d15b157ae23e8535059e4c8aaf4c5a719cd579e2688628abcb48ec1765563aac61dcaa7bc47d29ed578607e95e0abc718449b755ddabba34daaf0c1b72bbf4aeca148368abbb13e469355db86d24b5430d55d9815e072223cc52708f2187a9d5d3ab24aa4b2a5ecc34517b1575e0eb855aabab02ac01055d3895e189a9e9c0fd27a5496696a9258aba3075c2ab55cf8bfe49aaae6c60101fa501a105c20b0ab5572e4ec80fd19d9572691d82e8ab8f17ec2ff8ae0ab8b169ca3355c3833602d2ae0d24b0ee64982adfc5a10bb156f62ff80fd2b6956ee1a292b8aa07492c3b99502ab734eccad547fb805a1feaadbc5ff2b6b484417655b384061572ad8c4b109663232ad7c2030aad56b638b849a912b00b444a55ab836e05a2ad4c4b1156d569e15385d883bb07741518260ab4b027c04e82610036054aad1c6110c8956860db8c4eab3f12c42598c72ab3b1344311559b8336071aaccd2d70c65565e2fe9590ab2b1254ac9c5e905d1564629b93e6a81b17fc07e940cab1f0a9c2e2558d836e5572ac5c4b109662b0aa7ec1b724d546d62b791b49dd717ec9d940838ae2020a764ceeb1d913e461c494fc810b00bc0424e539f22394aa16c5a5285954860c99520a8cb0a7ca32558981861d521adc5fb06b519960d38664aa73069ca9c5469818251a2ac3c56f284556161558218ab070d1c932521f835a487aa37c0cb28dd13a60d384e8a8e30a94a3852378b2648da8ebc2a323ad56068e68270aaff105c20a847f06e612aaabec14909e155e60069577887e1052abac06d00de4eaaab9c451054e02d2ab3c53927cd4fbe1dd86b127dd4e9e9d38422aabb4ecc0b5547d803e08629d3c70907754e560f78270a52f0e343b7523382921cf2359c6b30c0218aa826c5ef0c4d409e2658ffb894a3e3e2f786229e3f4e9c30e4eff8196024a756c045022137f68b391710b0e44a26e0c38d289936f61c694fa9b6b3bfc8264daf9d5a51f48134c958b4e168c64a4d7b957a318407e898a924b515464644e981de13a2400c0c527291d6648e8925071a247a39ec47f09dd1bbe0d381128d2f0774919467b833a031c94b4665889213ac28a45c18a8210242cb45bf83520d7a200c1d5043106262df80b30b81020e30385350105036e16791da81071cf430d402d80ae37f4400802d01060f5c1ec90108107015c02a8dc300970f546e3402d900237f402b8055005a0f4c7fd402d8d2e3d6c02b8055100237f433d83cd015a02ac04d8059009600447c78db31b6255746de84711e3e10742148d7b1b8200b40b2843306de020c332867f0dde0ffc20084db0b0a55346d780db03121d6409f828f062209846da4f8f87b2015c7c795668d2f20046fe867b0d2e0f6429780572acf04b47db469780ae01544008dc700aa200402b80591b6615946fe46678cce1a5c0f9555d8156015c02a801100de01ac0368db51af636bc13d832904b1440e23e84929003440c6fe867b00b20154aae81232ace3e3c400557185ee0c3aab6c4ef0835559e02a8f8f1be155961d48470aabb048433d526ba4d6149aa9cc4eb02a951c61909224a733030c71446ab84821aaca384ead82ca057c75651038cf6048c33d8125220544961b485270e6a1baa881c0550cf603cc054809b024237b488181c1095a22dc07d83391009440e1e6867b01e601540908ded00aa02a404d93991cbe3d6c2968e65038205d48928dd89e3f026c002842d28dd37f678f867b1bfa048c88153998026001421491e527ea0eca881c05b00ae440a78fcf8f1e3d4cbe15983689f3b089c2ab4f8f8a5e3d6a78fc67b1e3e03cc9cc8dfc9e3f37f4096867a9bff04846df4dfd80aa016c02b8dbf0cf637f40908de88107059405d80829bfb3d6c02a805b1bfa14bc72b4dfd80aa016c02b81251b7d206e2f784a68fb717cc25547338752506c255467b8cf61ccc7ce87db1bfe206c02a805b1eb654e46f4481b80b2015440d8e090aca394240dc3cd087202b404d8471083a11dc02c80550096003c00283d11b563d6c6f88e131bfa175c714828b05f2206c0848d9102f201ac01887591bb537f602a85691bf937fe7ce873300b601546ff47db9f3a1ccc02d80550fb637fe78f8e2e8fb73e747c7805b00aa1f6c6ff8da29037206c9975209851648223edcf8f0e663e743ed5209851e385a7fdc3d11b8d1f6e3ed805507a236846ffc2f91b8a132418747db8156015400887db05ee37fc6d58d912ac2089c40d83351c520964aae4dff80aa0a0c9978daa8fb701546d58dff0aba0be440d87db100a07bc4654f9d9ff60f7c7ce8f8f241214bcaba5561801e0014084555f824e3f92904cffb07be3e7402d92091eb642ba904cffb07be3e74ab9408584d602127fdc05b0e663e7402b8ffb2412049cab6520980b61ccc7ce8f8f00ae3fec2978127213d3e767c792090a5e0f641e987332ace3e72904c3d907a61ccc02b92092003049c80052099eb6) (ReplayFast.packedGroup 6 0x57ce07e85ff2be618ac36492bb171957ceae784b118e9573e0db80fd14db17fc315876d0d261c540b48a6d092956a6551807d08be17fc1fa95f32b5228f457f55a9ab5206dcae755f38bfe2c14af98ac4ad4312dc63554cf8c0a533aa43c5ff290d5a7e22f898cad3b0cd44e65697ad2e07bc2ff862b0d9203ec17656978bfe248c3b687152d2e0e2c258933ead3717fc49e92890c56168437685d9055e5a660dc8368aa97552c8e0569788be246ab4ac1ef2b795a4e2ff9210ad2348ec923960905d55a0607e94ad096e117c644565f80f605bab2bc0fd257659bc50853bb8bfe18ac3498789247603f417682e90bce4f9c11d826904ca4eec1068139067e0cbab08c2ed05d217a42f184990a92186aac8c46127a633fa9fbc5f7065d327e2ff862b0dda16842ec82af06d208340db8c9ea5f72aec54284b72381328616492fa993f2a141a38b04934716a455849978b5227da352c385157615fca84407d86660fd403e83352d161a944cb891f134625444d0893703de14e465e86c50e821d342a685890ae216844d38c0b8c2219024cbc33300fa5a2c35283f5132e302c5238ca116ca4fdc66f4c0b87ea327c60d8a1d18162cb49fbc1ef00fe0b3c9fb86c505cd327e1fa8c9ea74f16849434c9f8c02327c94485a10c8e0cfcb40820c993f180464f96911489265e03e968b0d4a0fd456e8adb14fe17f44ca93a715c12656307891d8bfa1d662b892ce8d4b0ccc03e83350eb21a9448e8997124e256c4e6838d126b07bc29a82cf27f2153a48ec3f5066a24d44ca96930a6e24744a7899903de0b3c308959105cd26562ff965713a124d649a85ff0f125a4c91d8995123924d62ff89590a72183c167878901b6534c91d848d05d11a962ff833507ea24d4352893e93ff03f4b08965f29591d66199807d0eb20fd44ff568d83de280ab44d23b05d55646ac886c4acc71844b30c4cd0c454f1e95d8a0893ff03f42ff862b0d924aec4ff968d16e11d6657583f50eb217fc9e396932cb32c2cb2bc5390ed61844ac8c74d0c8216842c453c795a22b2c9d3c6112cae19023acc5ff0eb21db4925870b0ee65a2456589e58c0e598a3acc9ef2cc2279203ec33500fa1d644d4893707ea268c94bc60114791d66199807d0eb2291c650807f15ba0fd49d34759ad1601f41998758994f010404a475987ea329c30087590c0232e61fa8a3c994f279c5638adb00fe17f49e347598eda1c2c6539689149901f619a807d13625a2c3ac499b8966534a3acc333066a01f43ac85ff0ed61d341fa899b197259bc4e9499b8ed61d341fa966f13351d662ff83f5123a1d643bb4995932a253c6e0c1ef197b0b3c1734cb9871a17fc3b687892b221c2c39f842504d2370203ed68b066601f465e8a3981fa17fc1fa8a55147201fc68485ff252d28e651c8cb8aa3f0dfca8f540d83de56d265ec3f52d1627c203ed68b00f928f63b5874d2cdd01f603e8333147929b623d813909dd28f651e80fd14da01fca0681392cb129b62ff876b0e9a0fd4b37862b0d9232f251ec5ff0ed61d341fa8a3d2d2659bc53656938bfe1a9251ec76b0e9a0fd4b378a3c93ff17fc4ff4cbd997a5a360f782ec93ff282435289fe80fb01f4b45d6032aed59be29c85a90b111a961c6877683e31c2c210407d86660fd4b4683112d1659bc1c685ff0eda1e24944870b0e7e0a4c2128dc100fe01f40e881f10d4959be1fa85ff2cde2b4ab45c5ff07ea5a2ab48c07f278d5a3e09c93a0ad1b17fcac8968b8eda2b2c4f7870b2d1301fc21153fb80fe09c29b5d3fb0c552d5e2578628947328e45ab81ef059e4daab43c44b0169569e2f784eeab03569c12d4acd80fe56024f8c5ff13e22c1c566838d0edf01fc3b7555d93e22b3403f955cad0b01040475669859e59a2b41c5a12d030abc2ec567f868e493ab3ec7430e8a1b2438a967705d55846b0894acacf715c430f5605868e5812b3cc76d24220ba438a96778bd21262b3ac0cb011d59ce38a849aace3511c547566f959659b62d49288acd70e042a2566983d20b9a7afd60308293d167a28f5f02c23a32b33c48702a213bab32d3b302d1598e2b8861aacc30e340415593ab261262b2fc4b708ce31bab2ecd49068e2e4aa56c6012959596e30080fd295b52b49d1565989de0dfcabb55979616565c58747818f021e6a66bcb5f068e335ab2bc5a125112276016889cacab14dc955554b859e552ab29c429087e1294240847f0835594621f8476ac9f019c119564d88be135aab1d5630c39592e03c91bf094a129c1b9964981fe0082b23c43f083559160da926aac3701e4b0d8020ac8706d44bb564188aa106ab1fc0b106bd4c0603c84a5094e0dcc980563d89ae129ab1dc57b0afa324ab1cc00d2c370dccb0d56378afa1542b1ac00d06e658ba9e6c3ab279958ce30294d2ac631d4c39f9508ac5f12acb16c0e1021158ae2fd85fd16154e2e9c58530ac530d04a1e5627805a229ab12c02d114921be016886eac470d1ca1e48a3805a228ab10c68b095603ccad5561b821212aa964c2a52591004e009961aa5bf4b7c30e561f8e6a47f2b0ec01d001a043ab0dc0ad0835586607e948cac2f49549a2548d8c025232b0ac44b054e5852b01c3812c05569e14d95a6aba30794ae8561584c2007c20d55ed95ae57b456e4f1f8c0e3c7ca7a5613896e31ba641c4b3096e)))) (q (q (ReplayFast.packedGroup 6 0x2afc32e85390f061cb4b3785892b92277255fc3a908fe12ac30080f309de14e493c8abf27d616842f68b390b124f8c167875303d25a2293cca3d18a119761d4847f0956118430080f309de04e41fa95b90c02197429c858924f257262d08abea77b14fc0fc8556961705ac03e8b0b0bf61e243ba83a908fe4ef42525597a9a61e242f195c8a7d70c8c32253bd8c0e4ef2585d68b02d51a9629f81fb0aad05ae03e9233066611fcb3384ef0d4a05ac3008b0b27d6565c49581ef0f1248ec65e895eab2f30b423f84ef08c204e4acb8a6503de180423f878924761cfcb3655978c021db4348960c96171a94686416b82720fd44fa963908c225145858aaf2c562c0c3c4876d2b2e06dc39f869102d205ac079826909560e14a26558d80fe5632b36d44d2b6e0bb2352c6a527d6596603e8b11095e594a9f5c07d08fe48ccb339638884b1db403f86910e161092352c07d24661a9449f8995125d1a9603e923308fe599cb1c8aa30bf60fd43c487750e7e596457492890b422afc230847f160a4fac25286d10d4959662fd876d0d2211fc27781392c1b06dcad580f32c1a129ab1cc43f2c721052212c42502da56de1c280f3095552b6a6182eca4f359bc69e4c8381e64fd2544c47f148f0124479c045095501f603e94ab11e62a2456e8cdf0666291c0f793c716c92a2603e94ab2cb20cccadb8c8311e601f421f841b06fe0e0430083f5295a168493c86111512568a93cd28919ca306c5b1834724f152b621f94ad08be18041fa8a3d0c0233945268c6703de15ccb2a565991e6320cadb807d087e2b6c2fe861507ea59b4b2c94acacdb17f41fa966d15c54a162d4966f250a519a930d23b19793426684825a990701f4a558c8324c223cc03e953d07ea595c2d0860125123322b2bc43f2959195632a861aa4c301f4a559260abaf580c20c526191e6320c03e95d72a7a333c22f86010f121dd466892610afe3172af5c34725cd575e4798cc88eb3181c3ac4c8391e62b524f8d66f250a2bd2479c07d295627c403e88f30c22568caf1841b06fe0e04544c31f0bf123ceadb846100fa23cc54485ff2bae320c5cc95eb1a4d320e47995b70c0e17fc22f8c832745575e6a08d2f27a65a72544cb07161e265454454f788fa33ea479c07d13e256dc22a83f5295a168447954ad802601e4b3d8646a3bb17fc9254c9fa42654224f8c07d082e01f464f89f107ea52b419a85ff138a47744de54ad866a275a943c0fb0929342629f95d694ab1b2452a4c9f93e201f419994ab082e0fd4a9e8335193e5a5cb4d8930993f17fc4e189d323ba26ea5bfc049076d2c4630394d295eb16a4305863094e311f4a434a558bc60b9a51cc0fb295927c603e94ab0666327c03e85ff07ea27c407e8a71147211846848a5503de1e243c1923b24860bac1678b8729ee2dfa4f8c5ff07ea2bd458889f108c21e0c57f924329ed105e21f8461082d29c66a1940d14e132e603f816e993f01f4a558c9f0bfe32e264fd5b70666327c68780fd0bfe0fd43c4878324761cb422f965703de4a1c175838b059e2d3ab39c1ef2ca956de03e953cab5b18bc1064c9f80fa54f42ff83f529562ba49448461193e268aa9ec43f082d52aeb019646a78f0b3c3008792a65352ac24d528781fa59f4a264a098bd20baa409d6730e851dde2ff967887b70fd43bb407d80fa0f6c40989ff157e16e4201807908be119444a80b493ff053c1aa930b09dd204e1ed83351026282457589b1250e27fc689528781fa568ca868323095e13bc2f985570aaa07a41c295ac902701f41ed83350666204c5048941124e27344ad81ef0a6a32f436287410a9a15ccb4f4a09957e16841fa88f38bfe14e4943481387b601f4199881307ea2824201807911e603f499481ef2b6d4eee257950ca65303f42ff956914154bbe3079328a58f07bc536c5350c0e4b1a479cabf0b725a044798d4125de568a504c5ff157e168453695a3063e0c8c277847b14124a24a9e8b34941303f42ff928927764f1c50486bf0a725646167860f0ca129b62ff928914d92afe32386410bde0c8c2774a6d81fa17fcac895691725204e201807914da2c1c4098abf2b4659ee1a992ef86aa4bba55fcb0f01060e2c22f8abe94db17fc1fa8a6d0c2a184432096598b424a24b2c4a6d87ea11842ff8a6d155e2a9c55484b3271b492c97dc7732cf529b653685ff0f121cfc92587730dca4e3422f92fb158657ce2b98b0aa5f717fc925877325f612cc9ebc60727454e369c68b031616565c0db942304ca0da29c6c6070c3529b64fa89ef132a277a1edc3db14da0cd44ce43db87b629b403c833300fa599c22f8895080e4a5c21485550be617d42f6820927194a5e2ae8557075a4f5a1edc07d08c229b403e833307ea0f6cb518601252e291c66f81ef0c561b24af956a395ba2b6c2fe966cac1b12bc93555f3997a2d925a4d4c105d90f6e5718ceb149a339466e860103de59543b58741289a117c6338c2107b653f2536c33514da26dc19a83f51691573e0dc926a96932d244d84a6d80fa1184536526d83d2155a536ca6d185e0fd493655a983d256d2936cc29169317fc51e4a6dab5203f403e845f2be629b45b7860d068e4aecb0686c10b421b9493685d894db03f4199807d08be0fd40db9605140629b4ae784af0962188c2f893bb169129b6acf81b714d9) (q (ReplayFast.packedGroup 6 0x484ca2656eb8896547c20d52a580b64a92b74c01f09111e4e0f78792adcf15cca1156e5a982153a9dac4f7276a568ab71cb312dc303ecae756df859e46d2b39c5fd2ce55b7618694dea16317f4b2a500b9f2a402c09090b0adb75b5431156d9807e043ab6bc0fb26515b561f58554ada712fc62e56d1897231aab1ad63509e55b3e25f8c64ad9b195c37456cb816211c2b64c4b915755b1e2d084f718155b16075811cad8703540e495ed816211d2ae0c5fb2b812b765638ad715ba0fecaf6476185661d82a4bc2b3292d5b060dc94dcad7f002c00d810ea4bb0e1c258925d22055af627b833f2b455aee268950c89c70fec8e584e30bca13dc2c485a118155ae62d29452ad6f17c431256b585661742b40c01f2d015ace07d9252ad63112420a56afa9da123492956ad897628e2b55c4f70c895aa623e83fb09620e1c24984210e121c4ab53c00b003e0ecab52c03d04655a8e104855cad4312ccb505443a886186ab4fc4b509723212633ccdd097a319ab4ecb8b09622d32b4dc2cf0c120c1260cd69b1831562eac58ac3160612c4570558bad3a562c25e8ab4ad3b2aec25b8ad8ad3712f45fd569796c212dc5a256898132029c23b568180361224919559fad02567c2608ccead03331cb508d04acfb00b444b567b81fe12aab3cc4490896302ab23c5390b46162ab1cc609150158d62248516ac672bc427c8ae4ac43130457355518bf655428d6c4f90b520fec8d651ff88a247fab0dc3fb16d957962618c6aabb7180492755cf859e494aadfc2df05c20082adbc609165d223644687e6ab1b591c217555d885e032c23b554985660d92a81c29b04b550b62288642a7d702cc28852c78f06490c8e5525986e61052926c605299548ce16f853f0bf1474e1fd942c9dd70fec2104da9897e573a69cc7910c61303e2f7849d0c452c1e41c863295ff514c1a38838955757943574a6f8c12534a531c6e506d1288e0db89d7996a05ba4e6c5a10ba125061598940936307a42ac4941836e1804493d24d06d11a3e13582ec8bc70dcc20c4425884a15ec2c08c88884b34fc2bf8c9082db474c3b985e72a9105ae2f193f880fb0ea42aa4013802601f40b5847f2cce48cc230963882d701f4199847f02da13bc09c923302d60fd4b4584251556250457f8b07036e17f4aae44258c0211fc2778139084a275c4e6892703de4f1c4ad416d82d62bac0b6807d08fe13bc919816b1b5226c423f84ef0646568c19981390d1e275e300876d0d2203dc0da81688d1f30ec69c8d2f14c607bc5c38347082f32f497386bf055e4714adf945282db59e403e847f09de04e4919816b02da2c3c555894115fe5a2c58389e501061dcc1c2962082db01f4919816b2cf2105cb45833308fe13bc09c816d1a8232fc4ea8c4b1a6e29bc5cc81ef0d1e14d416791d10d1905b6511816d139a4b1c493416d88fe13bc09c816d01e64fd4abf84ab095e112c9b783850c8e180c92c89d6944734bc9638a62882f0ccc03e816b246611fc27781392cf218041fa8425082e32fc4ea8c4b2b1a29ba20bc3f500fa05ac23f923309de04e4b3c8601084a105c25793f501e626c40b6ccb52b5605b4607807f144532d630093b2882f0fd403e816b08fe48cc27781392cf218042128417189b0dccabb4417895603ccb198416884b32d44e2842514c5275e0418c429347135c2524417989a35344eb81b71dd605a20b5c07d02d6268c264843f2ca6105c20a847f06e612924d1c9a30027004c03e53a189f233d2009c013066a10fc20d801f003a00341bf961a934705ac03e847f09de268c30893ea934701f4919847f09de58d44d19576a50b0b34929c60124a5268e21489a2950b17f464f49a380fa11fcadb923309de36a41fa84a5095e540c2fe8a852bb64a1494494fd13454a164989285154f0d1c4a94a85960a2a9c9d08a84aa072c345549503068e2a1aadbc07d02d6180431586930ed61d34919847f09de36a40a7967b2b6e10a41fa86012512168423f840300f258bc25584a5151200e431085d908ca4bd411a55b787ea56dc2148139095603ccb378c492b56274ab3dc3270bf259ac00584292c5d56deb378d34a95703dc0d99604a7430d1c9424da988fe0ea42ae8a892c5d05ae0b5841702d654f46d48aef02d636a4adb8335066652ac1fa967b0c024e82b3dc60113a229ac6998c47172606dc29c924b0f124f9c372923b06d2099465e567980fa5934b29566d83de4f1aadbc07d1b5205acadb86010f1248ec92587310852129425580f32cda59e4257851f09f23462b3cd2bb171559b695d8b82acb313e468256578ae252126d4c16b1b5254f2a81d285161936a66d485fb02d60fd4a8194ab27422ba2b20c53f0aa958360338238abb72ac4ae78b04aa0736a40b5807d29562ba42fd87890eea17ecb29845f095e2bc4a81857f238229eaacbc5fb2b2d572616794caab7312bca6b4da982d659646d455b7890259026d4c41906e60dfc6d4807ca7434a242d096569b5317ec3c4923b094a12ac25780f31b52534a93cc1b72bb5474691d873f05d656dc2a74b0ba3a2186255fc47f094a4fd432ec373008e0ed20b5c16b0cba5a2a347c07f27411976585816b00fa11fc277813924660fd41d484ab01e6197455789450a72118458195ab0d1e1d34b3785892b922c5a32ec07d161605ac300923307ea) (ReplayFast.packedGroup 6 0x22741a39705059e552c28e86c2ad3b034411b5697ad2e5a72aecc09f2bb15d4e023810eac175f7c628550f833e06129acc09f26b1497604d80ad08e140161a2960b259509b611e826c910322046f190051b39447e4fa94ef142d445ea87858aa19b09941b250c3873a12042554637868a585cadd92cb047604e435f859909de47142d084f70c6d42f6bed97ed2f52075c7954be3ab8e4974bd58be32ea60d14bf44edba22e3b6c85e4ec99d92446476e826b217d3bbe03c97ee9dc74f94b4584ec9d9b3b3488f8eef04d24332766cecd04ca09ac7714ecd9d9a099c86149f9868e0d144fc580f86822a3ac06c5fb124d5dfe0a3977eb0170a6c12e58098a2e13c2c03c29b05421662c02c2750b315fcebf993b0b0070a6c12c4fb3847a0c5a696cfb31a595b2e04e96cab0035e5cbffd7b90bb15eaebd58bceaffb44fcbfdcef304d64342bfcc0490aa934b66788a711a595fde0eb825eafeb38cc7bc81231fd15fce29d94012fb55fc60d2815aa75708f49d5575f99f65d7c68957ef86e60082be2c373179310fc2094bb7af8a2edc25b8bc8af8b12ccbe256a999e25aa469e4f2b816609626d3cdc31eb2369c0938f2aafdb14ec2cc859d0b665ea6b0184129f675ea46614dc3afd6370c0968fb2afd704840918decad53353464d8cc32d5234b2bf4c4f90c164ababf3cb0f13e95d4e66d8cb71606321468f8be7070e5d4c96557b586fe104a693d65919f52f8e57c8a5f17c65e446935697ad2e12f4bda46c38d860b9a1c1c5f70bea0e0aba3c09d2e8d571e30095c6af575f44bd59486afcb1184a0157e3855a1722abdd0b72af6399abdfd7bf14e95f8630693e8afbf2fe41a08b9eafbb0d141b357db8a764f742ce81d72f795f661808350afaf121c0a397d32fab5ac427957d389da13bc20a814724295f46b9d8cfa8d4f32f435393e8af9f051427757b5967e2d142598b4caf2f5ed42ec4f81af2e3e02bc8c23d2c2d5b3ebc896ceaf9b2b14aa58b4eaf9745b48b5856122bd5ec6bd897c9868a2ecabe3c2d128e9579626095e4af8b12f45d857c3983e0d145e757c181d617e21aec09f013a0d72587ca9b047a2c3abdfcd4d047a2fe2bdec59d0b6a0962bddc2db05ba00829ebc5fb27ad1e3e021878e896328d453284b114955ee604f80a10b915edebb6969eaf6b111423857b3888611c2bd8d6fb180144f689e918706264172b67cbad069e2ce2b4fd69f2d9e336abd7c14709e55eb61a2863525ae0c6abcec5a917e15ddebbb8c2caf1b46fc01080ff094d497692e8c3e98cf5e74bc68c66af572f3c5e1838717795ea664d838719e15e9e5e892cb15c55e965fc93ab162d5e8e1a2959906355e861a2834716395a76b4e8b68af3f12cc58d4c199832301c60f84b1187d306660c84b709663002bcecc9b19e212c469e578d896e12cc643525daf1a4972bcdc34517895e5ebcb8ff2af330d1418b579782463902b69c4b52da55e5630985f8af272e8c1a78b2caf230d1c1a28b28af1f0514279578d986e13e461f40e381c603942fc578b833e0d72b0bd2cb068a585abc4c2d1059e2c82bc3c1c903095e1629d95aeaf07495c318525d982230dc60f925d180d5e061a295c4aeff121c277577d94f22a461a78a90aef7334425c8c74aef3305425c8bfcaeef12ec60a577580820242bb9c485082952b60f794acaed35da46655771999e12e4639576f897628fabb6ca3f096e28aab09d61319955dae66284b718d1327e1c58c9eaed312e4637461f8bfa1e1430f47d5805a1f52bb3c46707695d9604f809d06bd0e0e1c195beaec714dc2c45761846e515c118575f87f632aabaec4f72b055d6e14f835eae531e24a42873f2e515d663028d16aeaf11f461156018bfa580230fc61d0c3e18242bd8b74aeab17f49085753a952440aba8c60d068e16941598b06ae9f20bc319574d868e5d2e3c09452ae935b8455b574781421462ba2c3470f231e44ae257438b4a471aba0c3530b72190ab9fc61119f55cf623e8a3eae7711f466757398ade168cb2a51cb88c6114c05a47218e42472ab7fc2cf2dfe29bab9bc0f3094d5bfe25796ff094d1e4e2fe879282d705ac2a6544d873212aa270c5e909c14fe69fc944cac3f17f40f787890e7e48ec17682e701e6179cb0f84aaa4c31e249308b76ae6b18245b6573383ee08140105731824204a424a572f8d5a1b92b96d3c716d15cae3048b70a88f17eca238b70aa871e243678305041a0844aa157298bbe1532b2ac5fd24961e0cb2a875d0e5a17441328aaaac6358c455546ab85121aaab93c1ef14ad5c966e08a56ae4706e49275721a9521262b8fc0970e5213eab8ec5fd288934865bd83471a415c6e265950cae33568cb778510ae2f0b3c07d82e8ae2b17fc957571383de4982b6fc1ef2dbd5c4627b92aeae1f06e4b3f5609896a03ec3c49253248e5822b86c33f28895c2e92586e5265d587e1c2854e8f33587c3cc472f8e5e1482b84c4f919f15c1e1a38b8eae0b560c92b8cbcae075bf43ca57018c1a2a02b7fc0f324a55bf62fe924aadf713e461156f9813a02c423b4aab8a6e162a138c1ef155609c2b7bcb432dc2317aa6ed6f106cd4ed692594dd0dca4ed2892c4bf037244923b2c7650ba92736159944524960cfc3ae89cd24895bd61539244ade7498cb78d42905d15bbe92284512b455bb62248510a427))) (q (ReplayFast.packedGroup 6 0x461aaa0c0a90136003c00284cb0c42043caa0579189a6369aae4c3412d511ec63d893d910b115b60f482328427084c2b64feb90f20d1c4194fcd9fd63f3471a55458c2a0c3caa2860301e62014ae48832af0f0fd42cb576d89822322886c05900ae4434180900eaed3165420a56f181fa4aeab54c2d106313fe62b29010918f232446d84f9118d3f1602d805900ae3fe47e285691fe15a861d18554ad3f12bc9eb564b81fa494aa1fd43f0c3559060908366ac57048c0908df0ac4f0b44328562585ae0d0418256158b624f72b09c5952c29021605e80848ed31804b1540db8c02036a1fbc07107ed08fe11f8768ac1b00cc1ea836b0a9212441c9468fa4961e24372923b0d1e0da2a02c5ff2809575e07c9406abab011c913810aab77184432082ad2b45553e01c8066aa9b131c298552b8a52188aa8cc23b0509532e2aa93bd072d4f0e07e921c8767011c1d953ab81aa4b0a8d1d27122db48f490e5169a782186a893c2d1223f03dca6550458b6e4f0a633c2a128c12edeb7897dc913b010c02381848cef02bc05885c48c6f0ce419d863708c218dc58793bd0cee0ea443a855d0aaa07a42f984ab01fe225444e8020912b01cc03c842e8cef18dc58784d90cee003c02a8057013602a408781c9112a5894b508da68cef136431b8335161e4ef45db85550be614f429d825f078e319cacf8e4d00425dfc0a384430a2e02bc0d585c9061e0d648ad916b224e457c8a983d1208a0c4c33b8bbf0b5245b2726c07500f213ca633c637176e155429e83350a7615740f484d92b1a54b4acf8c669a5b394c7264c678a1e0c3c1ac915b22d6454c719916907be5ec488f4bb78c6e2c3c9de8bb70aa60c3c633809f05825832633c30f043234b41648230983346c48d183d91cc92ede2ab81e9066a54ac5db93bd0c6e2c3c1cd93ab183218dc1cd8335277a54acaa68b0f2756036426c815d18cd4d5615685d8a51710d426e954e98cf4ef412f830f06b241148938fe922a64d54341928b2a320c048758219078e0aacbe54c1981d603a4bca4677861e0d6410c9045224e454c7f4867721d52edeac58c1918ce5a7cbdb96132f222edaaa6d3bd0c6e2c3c1cd93ab01de03b4bca552b8c6e0cd42ab84292fb54eae0109753260b01d4039809901465e1a92ec2d1068a1b0a88fd7cd1a3142f62f785f101e12c3e1d696a2822f1a0c94581168c6f0cec31b40c5818a024243ac53d073a1552428c55d0aae14f41d947fb81325e5a31bc8751bfa1fec9de90bd0bb2116c31b85550be614f429d84ab0b9203fc05295d48c6f42f43fd845b0bb221d46fe93bd073a214431b85c9014a02acbc64637a17a1fec22d85d910ea0cd49de853b2f7a18dc23f97a890a31fec85e8875073a11b46fe83352fca019c22d85d90b424ef4257849d094614bc0c281390c6e17247af82ab10a208cc07681e90aa617e430194d7185a5db488f8bdb2f4656ec5874be3825a04846db463790ea0e746fe90bd0ff65f94236845b0bb20cd49de853b2f7a16d42ab97a917c607a431b50bd90ea37f43fd8335277a60042ec97970a765ef4a37925d01aa15548f2964b1dde128c0a381849bfb0ebcb51486f8982130c44f48518a5e14a40c293c500ea553401047fb90ea42f410481f90ff615542f9853d094a12ac25780ff27ae589446c80208ff742f443a833503f2154c3fd80ff09425fa23fdd52b095e21d41ce90bd044e4eac164820901220cd40fc81e910a2602c16082af094e4fd424195d7242a172498287fb2c4a23649df47fb8362485443783690dca1b0443880210ff600b465e882c90e3130c44c486f90de30a49df8dfd0af221c2982c1852a9a4c12a95d0bd10ea0e74114822727560b24104821b03f254ac04896a9037a4a6429797f4a75742f40fc8209059221d49d585550be614f425580ff242a11c29d5d0bd03d22274113821b045207e410482c910ea0e749d584af2f1a029c23853aba75654ae07f84a32a565f7a9d5c0912d52549c23850bd85820b2443a855d0aae0ebc29f82191a5b0c3c033823490a30b041648875066a14ec2aa8557073a0ebca3c81e903f242f4bed847f081e2f8c31bc7fb10de00b4b13863710a12f8ea52978d1dde02d4251977f028e06840c24875866a4f94bf997ab2c825a8c2ae85550a7a21d40f48be30bb25ee422d85c905560c3cbb04be3ab3e2f8a43ac2af2f56155429e855d03d25a8cb2083352fe64f9469697a5095e21d40bf853109ee5da4bb8977b0c0e16a4bf74875af4a5eac2aa833527ca5fccb2096a30aba07a429e82af1a5a0b2404882c12b8e21d40d889272ef121d625782af030a14c4982813909ee1fec4379625005a20b443a93aaaf4b5eac2aa855d0a7a089c10d84d5078e5f7ab54c1852d2f039c4404d2dad2e2f8e44e8be32fae5f4c90a80210146145a5f1cd2d2d52181c5f1576daf7e5e929d5d6132eda60449d58bd0b02312dc63a57efab8e34e2b38c4f70a614c162989305030934b6ae38d2d237a59c2befd16b22be159487557abaf560cd4bef855327ca489c0fc97e985c65e52befc5570bea17b49bb803d061e08e2bd5d227066a5eac10481f907660b8c3098376ad535aa4a6b8be2af570b042ab85f50bda14fc9bb8219007a5eaab4bd58b1832319caf59696ad53535cb5457ab861e08d244ec7fb10de589401688a7105a) (q (ReplayFast.packedGroup 6 0x219a6c2cd851bee09ac70b5895814e028c28c5767862638f293dc63f06bd392605180990032005400388d9312a3924c4b830d023636fc93d8de903921184bb3527b802a001c09081291b4649ec72b5897919a15bc4684e4980e6362c03c8e551c92107c21788a8b12b537c31280a7014a005c98985c90432624e72e85631c15624600f801d05c5623e26b9414b11b002c03347db87521f6c9f14f2389e63c8c27643998732101c217588b80ee01e49a3420b875e082ac44c53f03f64f8aba7c3452e9e5f7207ac2d501ea0ba2c43c0f9127162162b885751611520e30494831979620e2f382e6b10310ac065843f08e561fe1f9842d819610b47d2587d843208bac3dc535294161e607e8990b0ef18248b45875934e03ec4a2587399c615bc6765543859e18341a393c703d2550ac38c5b90bb161be2b88ce0b0db2bbc07d8cceb0d73934288431d847a0c72c34c5b130cf611c2ec5865acf23d7ac31d0ef1fda0c048ab54438a72168c2ba9442b0c30d04106534385a24d0a1bfc37f09ce106ac2fc4e70a21617615782308ddf13cc37784eca9d31684a74416b83de05aac2dc5a129454cd60059334b0b300fc04a585782764ae2c2ac3a90949319e2288c66b0a70f34af25851881655f2c27c30f046161361dc84c70769612e026804f00a636fac24c47f2fbd611e60593512489556627c9558818b00dc06258458082500ac1fc04709493a8e1a782d7062d1a56c1f86951d45610e215803f2805610607080e509dd60fe0b28ea2b07b05940af8e9eb07745442b290e2a07f01bc036903eb07302e402f58378312170c2288644b06b0a9c130583388820f22933d18d0682499a8d7c3890a9520be41794f2a3430354298510b98562f6468b5109a20244248cf8569235d44068d091010ac2442a8d0c5650ac64682810cf15083e4662753cea702c6057c75e4ea79d4e0594810543fa87e3a0a79acf351ced407680e8f449e873a1c7a181611eb1407680e8f350ad250fac18cf3d02c23d4aa1fcf5502c23cfa79acf3502c23d2280ece771fd315a47414ea39d72057c75146bb879e12444c1469582c64072333c16502c640a2042d43f0ba900be017826b0cce02120ddc1bb0d2a1aea413c8270266049c7f44fddb06204cc0938fdcb06336dc0948e26b05f006c084582d80320ed2864c5fb21914bfe29d92feb057038c08452ffb00e4bfac14d47304b1609e0d2832d2711609622495249e5f049c797415589b60552025c04b1b7d401e1f083d7200d608ea399234b0430ed400e8108b03f607c1eb83d51bb5607e6ec83d920b96076a6b86091681606e04e80b108e560660a9981180126042c0bc2d706313c8e0d381529b3706ac94c4be39e462f8c6cd4f199e32049c6ca581580de01b475042b583a2099415a46a39cf639d43518e78b02701fc6555811803a0ed2c05c01f003a0b8c1bb58018072043abf9c0cd0391111e94c811d013a00240334379888e0de41e557ef837206d44b957e9afd231040da897eafd306e40d989caafcb0dccb584309809e014418457df881613cabe6c50309dd5f2e280843f09d95ede25d94d682db48f4938416b82da177c0b5416d82da186abd8c0c12126017abd5c2ab08015ea6024820ea6db0c34103936d0aad5ca62bd85fd2e515e962f984ef09e60e04b58576f8892104abb6ca4b096a2992521c4c10976290ab55d76f14ad13ee27d81410d021c92af8c5cf0ebf1d7c2a555ab8aaa5ef421497f2ab1f46fc252440588ee10142175561887e16cc2cb5545882213b2956d5c5255a561a0f6c1ed25955506af88588aa630124777540f8856503a9dad50d095e4ed2353c60d0d4d4f662b4856322c54a460cd807501aa4a42998c19b02a54bf60b9819b02a6003c7fa46fd8dfa000a976c04d25d9493621c9530a21b034402a81ad25f9404e219836f0781403e12e825903ca165a7ffc3f101a214a4bd94fb58b2a563a791c12d024e3c8a7ccc53b0b313d6e0f4936a91db16c42ec48c78b6216623cfc79f11aa201441988c9098229ba3cfc805005a225c3cf84cb116e03ecae788328f3f54343cf47b1867e5aaa3cfc79f0f62236c30295b88f632354402879f118e03ec3d888b6918f232446d880510660b3c43c8feb2de52166091812d1f691ec6265967c8f3f216446d88ed27aa1dcc38786050f3e02b405485170136015c02a88051eb6231c9fa88b71b4e03ec0e18fff092a057423d87b09eb7015c02a900f1cca048c7cc48edaeda216642c88c90f3e235439c88c727ea12d445b48598f3e015c02a8f5b1b4d1e7e46d800f000a043c05680a90a2e23243cf88c70e72201446a883310b203cc8f188ed0f29216641984c122191e7e05680a90a2e1e7c39c847f01e6201446a88590f625db4168924c90b3003c00293308f3f02b4054851701e6072c0078005100a1e7c998847f0f620b44926862311a91e7e46480ad0152145c07988790a3a11fc27781390f3e0b443d88cb52b551e7e5db82e90f621b1c34895aa839755143088739118e17bc80981cb09de04e49ec88c91066550428e887911b6216496286d50dca5f720e5d5450c2202ac054835f0e72231caa088c90a3a12bc0e5956127ea236c3cf8feb1ea15516aa0976d11a95506aa28879015602a402d805911aa18441af883311b60d1c01688972a8243de8be90f70aca) (ReplayFast.packedGroup 6 0x3d440938f2687f30fe479941639d66405c0b18f469177028c04c807700ea05740d980f703823cc47a583131ea120362b185652e9e049c7f847ed814e028ca5284c90a211f9605380a5262618842e488bb014a029c2e4807900ee1aa488087e51fa204ac88847e580ea15842c3903309ba238a3e6c1b7124d1c9e42f823d11c51aae11e885f07f62152354c6a90ac6158486d46a9a276159486e466f8aca39721e0c1631d69090612083c1014a01cc03b801704321aac33787e511621c9c11386a90fda23ec13487cd0f9e20343e948fb9bf615946fa47ed9c36159470047e587820264052866f04820cd419886ab002e08640518015000e1c9c1138109038201cc03b80750d521fb42b28e1b1bf61f946d147ed80e601dc03a8e011bea36643f2c2691afa1e72393c3c104821aac0528017043238142b28e2e8cdf0f0412086ab3116029c05280a32b5e0b142f685c306660d5c321866e8d57029400b8219045208b4355936d0662211c43488b10e4e223a355c2af0aae17d42f686ab0c4a02940518357002e0864423888f10d21c9e1a0983a8d570294051807700ea0cbc19f835f29be223c40e8601041909061e08727048222c41998331067e0294051835f0fda029400b821900e601dc423881d0fd2183c167984f03d208ac65e86bf0d960c142b290231de91a16754943e84830f0439388b1120a0cc418880a5002e086419f988b0fca08cc0f486ab108e20743f4860f059e32f434286bf05621b2ca5382408d570f043f28727116223ec18880a5002e0864c4580a3002a543408d9899048301cc34282410d53362c2b28d828d0b388c2b28e028483612c05380a500f201a403b8075048215842b28e011c1a37346d98e1504ce0a24219818f0b86172c93f4241b09601e403b80751caa386c6eb8e0b1b7e0a3c0e98267031e03743f082410d561aa41fe868502852416052801704321c9c19f83c100e601dc198882b0ff20b3c30787e504661f4c0f482e70d7e1b2c18285651c36362c1338e2291f71c9c05280a306bd23d630094448fbb36143ee8d8104ca361a3eec26704d237e2393c3c10fba1c9c1e0888f108e029403b801700ea0864488880d10d20cc4197881d0bea3d6c2ab480d91f60d042b28e068e4f0f043ee80a5002e203410c866f2a1a568c47a884f11f615943938e0691eb14a405380a300ee01d419785f730d520361e087dd11ea2414ad184f72a1a12bc0528017043214a4406890924ea24466aa85651aa524263dc833510c1203629484af02ba4c4403980751afa2034a7e81b71aa1203603b807510c20cc41979285101924161e087dd0cdf02941e0988b014e172400b82190cde624a47ac3c10fba23d433788fb80ee01d470d97671bad23d6ad1950d0c220c4405380a3013201e40398015000e005c03a936d05c623d49b3852911f6154c44a84710996043c0c28803115236946bc841f1b4123ee2fc96d50aaa127426848f5814a005c449c21904651f7646c87dd0fdb23d4a6f47dd912623ec3f683450fba241403980771d9124161a2822b043e60ea3eec7e50fb91fb642589050fca1fb2482c341311624240398077047a463476e91190dae09ac91d90bf197a081c41048fb91f6217247ac099000e23d2449c8fb1126213a47dc07700ea0cbc2f885f50c4a08ac2ab489390561f94c4588890fa608f404c8007112623d6115806727fe0fbc2ae48939112029c052807729be224c1a78e4891c317d42ab47e580e601dca5f43c187821f9446c48b1814a028c1ab47e58132001c03387e5061a22b23f2c0070132019c3f288ad87e218a23f2c0070132019c3f28015115a22c4c0084cb24e617bc1f684a49163001c04c8067014601cc03a818508ce5fca456c225000e026403380a3002a070408488ad1006132c93985ef07da12a2456c007002a04243da807300ea3cd42b2943e8fcb026400387e511d65432422c07900ea17bc27947e580f201d48d685ef0fca13ccc4a47e5a35a029400b82192626062403a80770bde026403c8073000e13d48988629045a08ac186828500ce1f9422e9109115a21141fd88e10ade2392422c8f50ade24123f2c0070132019c03c85ef00ea13d498980a3031201cc00a88b12fe6542cc00818510061f94481856f12211f967a288fb108a2064b3687e49e8b01cc03a81850ade169c7a287baa26302640038621226247dc03348b1831222c28d6c6230132001c475c3f100cd22c647588ad915a15bc45848eb80f24a7448888eb120a46b4472529d8ade240c47488f523a62382898c3f12d1139262e485a92261384616282848e4f01dc03a8e01062637321e0ce49078219be2b280a5002e086405380a300ee01d47008dcd0cde1724c4d85f506be381c1978313109e20941a3886c8cdf029400b821907fd0f06052801704320f042b283ff8ac238521e0c565002a028c052801704320f0408d8db28783029400b82190c5a0f04708863f00ee380403a8dcd1c0e0c4c148818f01ba01e4706843300e6360c02980a3013201a41ff83cd20261bdc94e8681253e04fc05d815d038237721ffc8990ae623321e0c0751b9a063c03c8e0d06de10cc00c800709ba13fc3938725253a19bc1e083ff079a0f4420e83b51c11626e03c80770b39626605180733132361c95a9468b13302f405d92b51bc137de3f28905047a))))) (q (q (q (ReplayFast.packedGroup 6 0x214c12081f1294a1adc393c7a110061c9c3fc46abb1161aaa393c85d0c2a06cc1878f4e8d6f20240f8885d04820cc435b87270f691e76120880906621c9e42e94a50c2a0294051807300ea0d5ca4088250f3a215c393886c8f3b217405280a306ae5204a52861500e601d41a0882110621c9ea5b84bb10e11ade3d3949f0662213c3dc988b066e222411e87d28b1f222443f88730ffe213a0f8c86f03e21adc3d48727066e0cc412085fb0ed61d343e9888910fe21cc442858f109d1c9e404886f03e21adc3d48331048217ec03c8075066e1e743938a370fc21f7c40887ce8e4f1c9c03b807511562154457813b0366406a393c07300ea01fc39387ab10ca06cc09d8e9a8e4f01cc03b872703663ada3d5c07f00f201cc1fd81b31d811e763db87a50f761eac3de879d0a6e0fec11e93e6902304ec0d983fb20491ffe11e88bc8f73242412047a9866209042fd807900ee4d842cd89030b4218148e382410ae2218c1a288848d6f07c442982410d5715c440841f190de214c4048015000e622c0f881090ffd07c6355988b10de202403c807706620cdc35b88bf0f4a1eac3de879d047a0fec83f81f10f7206e43d341f180ee01e419b879d31161ef419887a5047a09042fd8099000e361403387a91c3a1db41ef81f0917f0cc4404807900ea22fc51b87e10f9e0fec09d902503661f4a45fc331101201e403988bf115e01fc466886507f63b040d9884e919b20240398075027608f474d81b3111122be42a823d115d22fe198807700ea22f442a813b203606cc43948bd80f201cc03b807500fe3b8475083fb0276219235bc33100e601dc3db88ab0fbe01fc3938eb7036621fa355d88b10de214c4048015000e042c3ff8331066e1aac3db87df0e4e527a355c80910a621bc003801502161ffc19880a300f201dc35587a50f561ef43ce83fb047a3dac83f812102363f5a355c331101201cc03a949f0d6e1aac45f88af10ca1f8407c807f027639c2355c3310d5624423ffc80b0f421ffc40a83fb0d6d21c6269889e90df0904230845f10e221bc2fd88bd2c8a1ea245ec5790481227e6d78f4290e309042bc889e90a7214c07b8241117a001c00a82e502ba0424acb824110e215c446646b780f201cc03a86b71b7e40940b28eaa90a7234412088091b421ed419a807300ea061407984c10986214ca46886090a7119ca4688529b432c4412048bd85ca001c00a810f1b8620240398075030a200c12085fb1b4222f4925876d24a61e243b98715059e48ecb088830920709042b889029b87090440482e5000e0054087807300ea061440185fb0eda494c3c487150bd20b3c91d82ed03d215741c284991061368612088091b4136fe03c807300ea1adc7a04da185ca001c00a810f00e601d40c288032b2d36161d1941b298922f625d88bc90e312bc9f688709b070ea444a4d81848235562ba881891cb15d44724d5385666032404c80911a323446a8c57504812ede26393ec92230fec51b48098146026440481c8921315c44424905898e129a404c9050482119c4388b1110112416051809911bf0ce40e048bbaa22535a44dd3b324e120be417958290bb529400a80072351216647794a5118a12d40518099002a001c44781c9037246a40398075030a3d6407c87c09097029c051807900ea6022422c38d280920de13482671ec5090612080a700320f2a415c2c50bb11e8e2fe92888d5317fca2242418f460cc405280a3002e08641ab824110d2213c18694df10da2094c1d42418f46090402e88d9014a028c1988357002e0864053807900ee01d418694df046a20840ff88370c4a4c4c42285190b92442435490f909ba1c9c3ef48219042526c4154821904a0d04425480d804a160cc1c86e10cc51f9611e9266884f01fc21347c3a112049c7f047af82463dca3d1c24111b21e8c3d783350146005408d8099000e01d408481c100ba2164091812d1f411ebe43e80a3002a046c3d180a50132001c03a83570f5e04240e0880d10061f943e1882502463e8a3e1c007002a0424410886d11761f0a406c07900e601a403a89051ce23d0479d8f3f1e6202e4012829103160f6421992ec8f5f0294051835710fa0054039800700ea1ebc0c280f3021e1f9440648599e323cc2412c345068e209241bd0490aca40c23d1c0a5014601cc00a800700ea1e8c3d78185066a03cc08783570fca21f4406c8df10ba20dc404860d243a23ec35f81270d964fa23f2d50d0fda568a3d7c0a7014a028c04c8015002e072408d87af10b20cd444d86290c46180c42282190a321f9442e887d101a0d041a2884a901b203446f48fb85a22eda44dc0a325692166a86852b2b451ebe05280a326e11e8e05180990382029c05280a301321e8c4019295294a1ebc26587ed00f2048c09688591f623ebc26e889a8f5f01740988dc28f47001c00a8109014a028c3d7950d12121f0c3d3811b0f460d7c1a388fa9213028c039801500ea3d0c095811b29611ebe0038015021201cc03a87af0d0a21f405280170366159410c8f488f5f001c00a81090f421e9c48487a5095e01dc03a87a3059e0ba435f86c70d961c54488833f068e0cbc3e185f72b4639343f687b729661eba488c60f060a0c1c2b2919492130c4405280a3002a046c1ab890891370f6444d4909920a0c4c47d490580ee3d2c0938f2091f7) (q (ReplayFast.packedGroup 6 0xa662eb84768527068c73b8c4d05320a4ca2e8e8c9b0b007408e429987ce0a626bed47304c135560d185651ced068e0c381a31ce6306c0ce819b0342067c6bc830b1ce23a2473f806d1cfa088410e8e8b1cf639d4060828d1aa9068e6c28187024e0a6405f8e6f1cfa06a40d181ab043a088473f8e711d123a2c73a8e7b051a01b46aac029174e3a0c1ec843925d92e9e1f398328dff10a4b654437818603047398c1b1af10a66743830b02660674739429385320a4c7454299887a10dc74481ab06150a4e5d3804d00ba061c14c82931aaa39bc73f81a3033a39c4739806d017e1bfc73e86b51af910de21d84371d063a141f3920e85330a640cf8da19ce6049c6c2cd511af10a666a88d79053201b4738819b024e39ca14ccd791cfe0a640c381271cfa39cc110821d034239ec7458e751d120304014843d25da0f641ef8e830a263a026c0c2211cf935f61108e7b06c6173415c4d55833e3552149c0b1013a02a46bc8293053239e473f95051aab06a473981271cdd113e22783ca9837306c6a8c2251cf933665088e76983739dc7458c1b189b15947414c1b87d2306c0668067001a54a260dce8d1d162e9e2b18e769643046c07497c094cf062c14686fe8df30a2c1478e7b0df239e250cc377286528462b28e8a922310e44888e8893f739ec1168e7c93f30984199825a9327099415b437f88920dfa48fc429189924560f88e8a922310cc7428079221924261158e7c9207046c73748e5843a39f20ddc363031606ea468c0b5119b110c9b748bf8592034411c48bd8976130466c48af85ae51d2444cc390966306a34ac6951e71020e44488ab0106582a455cb9518920d045f74889ad9e020c442c885166a0d3c5d44885868e0d14591487393f627e45088341143121c6200823890df42446f1812b1f51219eb67960a90cb5b3c431c863068a1eec1a3979e90c75e4c259885f96660d3c5d34857984231042598c5090ab29d453384b31499214e095813102663c6a418c83104d2099474b48319d26099c7dd4825983e25f407e8aae9043290cbb648199032247c07d8914903303dc07c89e6902b113c155947d079520468a08e2c9017007c0f0855707712026283936e8223011c08847ff87b220323fac0fb01f2251a3efcea71ea51ef67db953b20ed1c7e23e871f09bd1eee1a2834716411eae28a884b016909ee13d86230a521eac26846bb81da054a318c0d12a9d09ee3d584432cfa1ce42f785f10bda4c4c3de87c9269211b4230852d0a524e7c31481ab035a069c282827b0b3a0cbcc128413003a0034a37863105f254ba318c18500ce1aec342889f00ce5dec3ff87bb1ca646ca13dc7390f7a14a431493132cfa17b43e4939f0a0a069c0d5852d08c24d242f787ab088646e413d86310bae09dc2cb982508260c34116801f003a0034c01952f066a1aec44f87ff20391aee3e98da68c6317b43e487390f7a118413d91b9262659f49cf81a7035a06ac294852d26921eac2ec85950fbe061431881e927621aec3e983b1201626144d789930ae640823e9c99d0972261235dc89f0d0a51fc1d886bb025e03e47538125079e3edc2a48c608d7752c479a812906023d5c7398f53083e2d4a318d3132cfa1ce43de85ed0f924e7c0d387df0a5a118413d81850bb2168411d85290c5206b40d5846d2692180c3d584f70d76515c17b82790fea369c342947f2ef65de40d983470ffe365c3e983d30c611ffe0988d7c8d774ec41d886bb1f7a3d9409090628d771aec094812f1e391fd6a2b82f71b4e5decbbc89532e0a24e213dd46f04f6002c12c83351dfd1aee0c2905f20c23d1c0b186ba8fe72dac5e8834118411f865ee8b79068230ba3efc7390f7a14a431487ab05f21f7c19d810c8fbf1eac39c87bd0a5218a42ec91b90bda1f2423682f90b2a043419a92252f7a623411947ab8e721f7c2218623245e1eac28796cb034e61223efc7390f7a132439c87bd262659f42f687c9273e141423086030bde13dc25291e50b2e16742d085d7094a129c023862905f21f7c19d8279276260823efd1b90476129425382f901e60e148f3823303d2489419a86308fa72d3c53d978305d918c63188b5312a6280c540860129f518c63188af112722a8c3e7c1b32e9918c617686c50d7e1ac48e28631195a26dc9fd8a588f93601c3dfc5b50bb11ef62f784432416145cb6581a72fbd1eeea3f8bb3069e2d023dcc0f72bbd1ede06787b5807a019a3d5c4c90a2d1ea6a0083b08f4b07e49d84739aa1a52542d89869181613dc29487388f3b03f4b3b92528e4f14e4a5a46b78bf60832355c6ed25b1163e16b834128e90906c4588e283e3090442981f11aaa163c0f882410d56217447246ab8d6e0cdc3938311311607c440486ab04811c9e2c787270662217c19c87a50f3a213a393c58f10a62024120880b0fea529419a87268b1f1ea42c781f104820cc42ba88668b1f163c3d4c1f110a636023d0c2b324cd163e2c783110d6e202419b824103e2622c355c5750d55163e0f888530b1e354440c83390f7d163e07983110d6e0054003815d027604240858d8309b6622c12087a10b1e0cdc3e947a18bf606ccb3246b783e2625a355c07300ea06143df8df7293d07c60f8833903e2214c12085fb06761f2419a87f50ff21aac40a823d0f064adc8c687f28d571aac12041f19012) (ReplayFast.packedGroup 6 0xd049388689302d3d6e2f782f90c4d3d4626486288e430fec3904f4f84361762390c7210b113d2e07b95ce9e93497c1824f478c123d162fd92ce9e8718043b5862b0e821b24c41854c8bbf14cc2ef94d50b313d0621d85f32fbd3cfe26093d49e771804b044f39897a4f52799d31f0b3906ee0dd958892e303dc07d89709e6336842a2923900160422792c47f08161bbc2554f2181a6070278ec3a10ab913868f187950daa1c7427083189e37054c0ac81a709d93c66023961d076d01ee03d88311f7209ac7e94ef180f6099c76d4ee78d320f0a767c00b0036042a764c09f26bd3ade00d801f2d4e4a5c1db4eb5957a3ace559838d15693a6e023934c9d270334a824e8da64e1912604c341069e3022745c43528711b6611e96468b17162c36c83169d133b1420f90a69d0f00fcb3a4e85818e3a0e01f808e9d031a641e34e7f890e12140fe4e7daf7617e273dd7a1165d1cbe27c872e842b08542bc85770ae6351273cc5052f9d39de00f825904be0a9c2e04e7588164d82739c57b06b539c69e5855888330e0420c4e6fa76201249b14e5d8b62190a724c3411c5b06ccc3b4e07858261c26fdd4cb277a4f2c1cb96a29bf332f492b94529bef16d49a74df5875612aa6e6c1b3249d36e62f094068627455c8948313208d368600e800d0211360607c80fb127935e66bc80f901f6250a6bcc9a501ee2b7a6aacd55133e03dc56b4d5581f203ec49d4c1b983612ec2608cc69aa301e402c82ab2d0d336603c844928bd0a8e1518ef11d9e09947734c9793b203dc5894c1b9a0a12d46674a11834e5bb24fdd7f513f63c940988db893f704ac0928d9c9327355cafc492580d60a24133927e922b15bc29a95f09223035c8f9486f904e21ba484c2cf223d240e07e95330935239698c82e68e570e7c25646bd8b423e62351c1292a9519d611e8ea28cc3129c1f584aa89ff06b428b443b8816167221bc78b085d10c62ff949286170ab4a3142b5821a2202151c2a3224209a486742a384d6099c8624297834a543a149c2a126b9091e21595792805085649285710ade325a0d1c1890b8e112c2ce40299c0e39bc6fb80291d0660cc0148e491d0500a60148cd880030134000402983460a8c73c82ab1d1a085421b80291af23a2c2e688e51cea4e1c12385850b0e1ae47428661123e4e5c74041a383460a4c74141a380b2068c220891501690a4e02c8e8b034607c405a84450ac23a32123c2891325085610a8e7a847f10a423942159d1638b40f881a30ac615947468e8305424a92014c9fb00523a346a885631d1500a674581f100aa03440d18215088202d421b82af183639cc01482ab054e0ab473b8e791cfe0d8c4848e750d460ad411f83011205085674180d11d1607c402a81a30aca158473b8e8d05564b0a0cbc37b0955063e29d855a81df035c6aa4029803a381c7378e5d1d06063c73880ed01de00a4218843b087210cc7468e891d0a13ac20d85910bf218e48f586651ce614a414940299c0e39bc0078015034600a47448197042a3a342288df8832f065c73b8e5d1d060c2c14b82468617065c73b8e5d1d0610dc73d82a1048d0a5e0cb8e771c0e39bc14b80d9055a0a9c73f8e79032a0c0497c42159d66065e7038e6f1b42306c6bc81971c0e02cc04f80291d12063c73881a306164c5429581470a21065e0148e891c0e39bc007801503464e6c2218e731bea02d2014c2151cee381c73781971cba3a0c6c08e7b1cfa10dc112821d09fe35e473a80291d0d13fe1128e8b07b235e2123c5691d19085672e8a111d05063e0c78eb51d1a003c00a81a305424bdc75a84451d19063e75a8e8d088a39ec21b8e071cde063c14b806d009e244433a872b25c24aa474d8e770d7a0c0473f82151d6a3a340d1921f1d12373473c835f1d3639dc0e98e071cde063c14b801d034618b427f84db09ba3a1420d8585048d37367038e6f03463ad47468e7b042a1af474d8e77060239fc90f8e89002a003c05a8437031e0a5c036804f122219d439592e10d02036400e8dcd0c5a13fc26d84dd1d0a165420d4dcd83465ee41b0859506223732488ce071cde3a6c73b86bd060239fc73d82151d6a3a3472e8e83034610e493d8e888d7b39ec10a8e5d1d06381c737800f002a068c7498e7f0d7a10c44888dfb01691af673d84370d793a4e10a84371d3639dc7038e6f0e9e381c737800f002a068c7494215886e3ad47468e9b1cee381c737818f1cba3a0c14b80d9003a068c05982ad054e39fc73c83010626085435e8143087210cc26d8e891d0a106c2de85189d6b3a6c759ce771cba3fa214ec29d04313a6e72e8e831d363a342b08e8a9d53110c750c5290a213a6e00d95849beb03446fa46bd9c0e39bc036818f01b20a5c35e4e93886237e26a8cd511ced3a1e14b91b91cf201bc9764e5d88823972724ce071c913976703801d078639261f383e9061635e2716cd811ced085634192bd03a60c0410a4e158b2255b2703c1a325310a5e00d828704320a5a6fdcd79024e03547394df9816a37de06a80d11ce637d60938d789b9b548474246f986661a5c1974297801e39dc14b8e8d0346111437c4dc38c8217b42cb4d5585424b0a626c00d00cd0a4e0948e8683473a2c1498d79034639dc6aa83e9189935561498d791d160274033800d1aaa47a47414dbf8c2a0c3a149c2931d15))) (q (ReplayFast.packedGroup 6 0x537c1af882d23ee232441981c903723dac3e183011f5120b605580a929be0d7c43c94df00b60164016882d114e0d1cc1d97eaa8a3016c02c9450afd7016402b9862afbb0e8c9b157d78c0e5f062ba8f44af3f12cc58255f58bfa57d2bc1cfef231d5dee644947514615dc62cb859d054e60a23d5c45508ca1eaabb6cd9b2536568ab1dc1e91e39570e31185ed0ab14ede2f784cb276d0fe629f81d50aad058e0b183f8884b10946a0963b1a953ad603a95c29d3b3ad456d83871595058e0b1816502be3a72b19c933128615f449f4a2fac662b9a258ca2f09613b1e1328ec686c319041b04eab80d601c475544e789ce1124bda576982765e8abb3c5fd0bfe338abaec4c709595d3e8df84aaae3f5c7c7d380bd1d215c7e06180bb1d2d00d6248803507255c162fc96ed890e121401056d39736313c1a08bf48a33190c28c50bba17642bc2b49076ada314ec7eb56cf8c8a433c29854438c0e510ab64c0b108255ace676890316255a1e26b8abeacef128c086424383a60a3c1215675a3721662b32c52908dd1ebe3d78e2a80bf017c96a80270051595e2259768aae70544a19c48701e14e5e03b95728657069419586baa1270304849939692c7258ca19896cac9313e463a564780264f12517c4b7096628bab22c1ef29dd58465ae84bb16ed20de41b8028ac17353c2b78d48ac1333c425a8d3c98cf190c6338644a08f035c23b4fefa08e3fbaa6cc24f1f31204e1c6881329b11e063c095c4abcb579463984bf1a091c8609d8720ac0b0cec4da55f9814202c40e055f188965492aebc5730a6a46ba8f0c4f723c1569626394c5095a56862418108ab2f61542f993e2a96707a4a7754a98c1613e431a4f499e920d9aa3ec6c10a41501e31184af28f91c8e162820327621c8c2ec47678a6a0e2c3b35049a95252ca80ec13b2a75226e44d96c915b1226e25f84b515691c8e19d82032b661a9480e46db8dae1b6c92386910e4652cc824851d289d10c623e813b0862501c28e889aaaf34aec92a9438aa770d043699438aa6703eca3e552f87424d8aa8dc5fb0eb12efebe48bbea4c7001cc1647b1a496148639886e50372498c3d8852088f3160423c44e189f21382a87c44b08254ce609d9338aa0b080c162855d0bb21a949d8901d885a4072a6ed605257606c435f8531238a5d72a6ac19f1d19532e6cf812b1e4d364e0948d92a97f01cc14254b5868a493a4d4c80105091fd63fa89a901ee2b8aa53c00d2b19527e298819d292145b609d8a7781fa45b2270c13b09c1252653b894901fa2c6a4b1d43312c5526e03684dd086a5c7aa49c1f504020082a19d433292625fa088d2270221524e1a7894aa92346840e08530a90306c4b38416da43a06cc0b653c986ce1b9437386c10eea4f229e0c1b3278151f6a9994b2a8c761d407c80f715c1517e1a3834514ed5106c078a9ca87f35849275339a6724b12a1cc341302d50ce1a2834112c1503e07b90db0bd2494a9fdc2d12d654fa67ae962b1f6d48fe35d923f02a54f560d988faa79b182c2d4974ea76706dcba7536f95fa24fc0db8aa8a6cf06dc4d4516da2da4122455c0fd11554d7e16781b701fa0d04a6e535d9ee642240908fe0a69f604425549c5ab4a0a124bcc979187606cc4e24d3b9a7656844ec5327af120ba298cd1b904320aac7cc5315aa2613b2989c15f2fb90baea5482eaa5f314ec2ab9401282522ae0db88fa910b221445552f7868a5aa2970c34f24c9433e06a90ce9e7f06e479f52db83424d9a94ec01b25390a6606b82989d270154749429381ae0a4a96ac02530713ed621f940e9d0b112c7da417d82fa3a12961c3f10c614a9603598148ecf17fc3b351bd8c0246f294ec0092fad4a5609297ea93ff3f4cbb843718a1a27fa0cbc371032d4a264388236a50b17ec3008af8942313ac5085269808a49a293dc109021a011ca0a404f809e06543395271808a008496e820f073a563a11fc43f047d497e275920ca4af17b42fa8e80a4570c8c96d4979836a06e44bc4f3fafba4b5479f520b86b2455a8f9d50b0bde49ca8f5c3a910ea15542f9853f09564f34b2451e38d9e0c128e6c5a7294546d63039656a367142c9b751a983724ed28a1c13909e54506221809d0a2d44ee26094d6a2631324253512b81be03ac2535121aa364a34253511182765242886d4410c350d6e2d3835aa20306ccbee45d38c6648ac2e950f98b4e5d3286ed415123e4f1286dc5ff2bad433e222830aa18b17f46e650bfadfa1b9284bc2ab046d15ae29a85730ad506ee06181baa0ff17f49275061a34211ca82fc2fd0219412607e81689a5707bc8da49db9a5604ec4ed4ef9a2563be41339142a08f169c2d48d4a9fdf353c2d18d4c8f871f0c7154e39a12e3fbc0938e388533111414c50338a1a13c427681a50bde1922818c0b50a1616ec27884ed0bde17cc32494310b3d408e03f91cd04e540862fe85ff18c103a607482e2a03b0a141999834a02f134c23384d4a01714eca0f86369fe3102c37784870216011c01f94fe9fd312ec6684fd78b3a165c15385c6922b169c48a4fd389863f4625d8c5c9e335b4cb688cc69d2b05fc0e2483189463c6203dc07b10623a527dec0d303913eeec4886989f730844c2e4fb184ae079a7d0c0470946489c0874f6ba0d23f0c0938e049ecb0aa410c4f6386825c8a344c13b0366) (q (ReplayFast.packedGroup 6 0x444427b985b18150f6e0d9916c86370cdc18d8c7d17fe28b45a1834128890c6e23e8fa9063630145a582d70672263c09d94390dae14d41ed431b863611f43c192b718b20c6c23e83390f064adc16b891b12de1d8446d8baf231a16841fa898d1f8b08ec2cd45d1a88a28aa18dc47d0ed61e0c3a08657256e3f1409d911109ee302cad185a1067e174418c831b0bce153413289fc9f8b0ce44a64fa99916300c4e68a309e5b0d049284c598276444462bd6bd302d28565dd8ba1142a2a4c07d862b0d924aec58c4a15866e273450a4c53957a5b845a34baf8a6e5954a3a91db0b4253aa59ec9fd14730cec4a646bd8d7a3172487c6b10e8246dc2a6823b0a66166246ad5111e89233e7a38b408d7b1af44678c7d18fe15ecb9a976b2909233e81086bd176611f429a8b4105ae4c8a35ecc8d28aa181c4879484862b0c5446790210d7a315c5d78c5311aa316423e8b3d05ae53b246ac6110b62397460581ad285e157a3d1c005273d1d2e152900f11ee608a35ecc5d062a233c81086bd11aa31a235ecc7908fa1ce464485390d7a478460546bd87f64e9a2afd3610d7a231a18ac31518a90f6e307874a862b31a45d9902114720f6c3ac902108fa1eac2b88c930a6e0fec9f387a3258e0c542af91da87b728e481083db0eb31d6463243db94720e34467902107b63b3600285b111da52546e1859726a217b472e4a399766233c8108c61191a300c23e890b19120fec96386070a724bacab3490f89763232485c8ed055e61845a344df87f60e3423e950d095e440c389870d0e9a490cbb196c709bd23fe59e96e1156523f600d96e891ef17bcbda84e726c9236e3b096c723bd23561c693bb14e1233e62a8c6d18ba0e34afa8c7091970cec4c248c98c0e3d12461c38d2be9229e8cd919709ba414a3d5c38d30f50956002853b0816167412b82552dda0eb49b14255800a5f7c0a793db0816118423287ab1bee09542cd432d800a5f7c9ed840b065a166c2329204914b0254a78803f0955228e04a94f10082063a450d80701920b2a44bc897065a5f7a44bc40b2666166a446d3db30a217cc43cc40b0876609c2784841800a5bb4aa28020907b140c2f985ed09da16443ea48338c22132440b481b800a4c7a40bc0050a0652dcb6787d4900b2d0455b89852de231723f3d87918c91f5628186408f8b5ad4b7e875c8f3f0d4c2de86428ebf4cbcb6696b48d7b1504bb7465984761af22eac5030a61153e6cd80e70e790e4632c852686d3066c0b881c083ff035c97a41cb8af605aa056c36b072102ae03f827281531f74766812b00f5026e91784c9103501560f493b08023136c209400580225a7cb3e801100aa001202dc5f709550166300878880af02440c2405591aa0c34453402d840e4ec2008c01100aa001401681cb08ce225a02ac0112a1a1e7c43c80ad015602a42e3805511fe23dc41e835f068e1e0404d8fc480ab07fc008950d015602b42e3800500aa0c341b44055aa1a016402b945100b601547e785692029015605580a906be01540958e451fd6236a02dc05b00b2015c02a8e5b025640221b4c0ab01520d7c05685c710f2016c2b7890f102e210430582cf068e3d242b187d483ff0044a8680ab015a171c02d805900ae015404d8805201204cc6e385651b65026e0948127147100463cf87c5005a21e4055809b00ae015445288fd03fe00440dc88c908ce0b2c4468fdc83ff015402d8005005a22941f983850a6a01641b4823303fe0c3a1b4c2af058a242c2b7875f0ba9004647e853500aa21e402c801104660abc85f8368802323f43f3805500b6001401688a507e60e1443c80a9013600440f497a905f6153c3a187450e6a1bb4997890b08ce23240e4852700ae015442988279b6204946cb479f8f8a1e7c46a480580b6016402b8fcb1ff2400a3cfd67d104e233c02a805b07e60e8404d80ad08ea59842f6950d10f200140558059061a56bc165823303d2201446d879f1065209eb3e805b00aa0fcc1d187c5000a119c0e580a901360724464887900b6016446181b9096a3ea20e5c623061a072a3ecd18f21fa1f562b291828f8b001401686072a363cb446785750c361df437687c51142209c11382030fb21f52413c57500b201549d88233104e228a3ecc87900ae01541598fdd265d1f16a8d88cb1e5a233c02d805507e60e8c43c86070aea186c3bc8657237602ac04d805920e60b2c3ec8233097607a410391bd0f8941ce02d805507e60e8c05680ab2f0a170caef9450904f0abc4134f2d90f202a404d805b2cfa119c46481c9098206e479691129f5341cc796d0ab0aca42da6e2c341219a463251cc05900aa445246fd46f0309209e3038826916f32f4416c6c92975209e2d1910c8fdf14d406d479f8b4e37e2007c38526c5001641688df0f3e235402b8055000a003c245810f13f612bc4138a390fdd209e02b8055000a003c245810f13f612bc8e087730d825c5c402479f916e237cb3e805700aa1e7c4fd882701e620cc402887900b20154960479f898e1e7a46fc8df1f52371479655df897622da46fc0a90136237a7d4d67d0152026c02b80551f5207240e084c7020a27ea7d4d67d105a21e402b805510de131c46a8057119206e47d4805510de12bc02c8f6b10660c04a1e52c1a582577a453c4cd0f3d20b643c80ab0152026c02c805700aa) (ReplayFast.packedGroup 6 0x433632291ff0c85425e9e297f0a10b1844917507389ae12b23d8c5fd0f61414ec0583b49fbb3f7484250458c223bbc60550339d1a0a5c3225031846a40c411847b7846a1edc1185031819e019a810c2a1212d405684a8e37024e3fb2801c30f25113fe6c0d8e8c9feb02c42e14feb8886191a7e5c0f913093f162848b3e862b0c5462e49658642157a18ac3152d762592002c0052e9d3ea600293969d6b001475a4f43800a5c12799c0052dd93bbe00296ce9d6f00149344c67800a319a73fc005292539f600290ce9ceb00148f54e71800a49c2650c005194137ee0028f329bef00147384d7b800a39fa66cc00519b1322e0028eb6990b001473e4c7d800a37da63dc005252528660028a1898f30014a9840ef800a03ba185c0050615234600288d098b300149e54c57800a611a629c00530cd301e00292fe980b0014ac74c03800a4eaa600c00525212ee60029044976b00146fd4383800a0e0a5d7c0051ddd2d16002978c96870014bdd4b3f800a472a59ec0052e652c6600295be9623001494b4ac1800a4c021cbc005072d19ae002866a94ef0014a304a71800a50da51cc00528c90afe00282be946300147fa4a2d800a4efa514c00527352856002920493fb00149a841fd800a07f205ac0050169263600291c880430014010491b800a46fa47fc5b1049e263218ac91b08c2285418a896513fa23fc1c680f90c22188c2579404862b0c5450dc33513092856b6e896493fb2594b6e8c52931b157c3204965931a25944fe8991158627fca0749fdad5a2ada4c6c3350629259619883149237317448d96dd2e922d0248dcc6d18e631c44ff960087b7140c9ed431993fe521a18ac91b06320c541ed89652d7618448d985030c8a26344e6c461130126360d28153090e48fa4c0c5032f9a5dcc278496f871a260248dc31907b60cec5d9902112360ce4515878924762adc6e08b4092cb0c6439c83da929b49546e0491b8676300c5188739191208f43c192b7231a2d1a1edc31907b61184810959f18da4e34639490b800a16c4a4a840b1cea233c819824b08ca40c2467c5b1081639d4aab900f0bda1f9e1528e5c87b70f6c62e45e189aa14c21edc7e718da567c1ed94870bc2535c63948058b621b7c32085ef0bda13bca1888c68fcf0c645d9831520421f343f38337119e242a3f3c7e720421e2491d8804919f1f34467490b8a0632245188539047a52649f385a107ea0b1e16387d48fcf1f9c19d8bb32042242c51548cf919e242e3c192b717fa31bc11e918d1681233e51a899513f91f9e18a8319176640843e6959f0fce0ce41ed833b14561e24a4394050e7e54040f78ab68fcf242c60147cd8b62140c3ea883d0dbe17bc46394312f991d660db93b48db706cc07b953e8ba30acc3e643198ba25aec18c46bd881613c22e8cc7106320c5481085d08bd708f42c545d18c22140c322833f0ba22ff46e689848ba318442818645067e0cec2e88bfc88634e2427843db871a315218dc503102e41842f797ca863331c46368c730af6233a18acc5d204210c418d831507b61af418c8bff130e31dc55c935f16850c66810847d0bd6300c54f8b2b180225bc07e82d10a6a183c09d86db06325af492045eb88fa40843ac87e70276246c29a85ea923704ec5a28a7b036e29da3f3c933123625323acc98b157a35ec5a3813b2af11af65dc8bb512ca2a4c23e80fd0a6a4bbc58c45eb85ae183c2f5943887b75b74218431b88620c6c810833906761af43ac83db08fa1f9cb22847d13fa246e16894e28fcf29ec39c82d729da2baa3accc03157a2d1c16883410e725dea35ecbb9176a2a4c23e87830a6a564458c42eb88fa03ec1759286896317c42fa82db1cba48d44634431a04210c43ac8c6088632ecc18a84b12b3e40842188c79271a31fa218d02118da4e34642899108621f9c48d8ac289630ce45d986bd062a40844c6958b09625914ad88c80931b263419c938d1586591451a498d867232345888abc8d7b0c545d98c6d131a0cec35e8c7f157231dc9e989868d7b567c35e48db84c260d415286428d7b11f419d86bd05a2592c46d498d98da4084acf891b86724e34603899129fa321218ac31508c20c6a46dc991237a55442a494868d7b2b0c8ee92fa87b72ae4b228a2c86371af4810831b18be2ec46318c6117f65b7455a83db13060cec51482b303de243c59f43db82761e0c95b95c9167d0c6e35e861120420c6ca8694df095e0f6cb6e88db18fa1d8456048dba0425b7446d891b17fe2ae4168964b130e2d0c19d83412e2e28b436082b32679246ea8684af0c22246c19d898d0ec22a7a4c6ca710a9253bc4f19445068229ea48dc47d2a1a12bc538854929de58cc5d78a7a91b7184463c8abd0ec303eca0343db976a11f43b68715061a4a1c549431b8d7a408450a831b07b6236c63c8c7d17fe2ae43b08a2c921f0d04973476183de1d843b596730b42243c63d48db91b6322c519898f1581236e23e88db139a246c4c649cd94362a7c4c7c1ef1e8526364e689e32dc21dac3a08a7b167a07bca1148db980628c455e88db0ec20b443c183f50b424adc922833f2ef63f149a243dba0420c6c19d83db157258644c343db8676408418d898d180a2b041ed898e931b408418d833b08fa263451c8baf82761e0c88892b718ad28e6b708932931b408451c891b88fa)))) (q (q (ReplayFast.packedGroup 6 0x7d448d8ef30cc248e406f80e1038a038c30986390c7606bc15f531f85165ec2891d84f23720aac1428219001651ba868c82b10413cd61ac81c5035d3bce0848021072a0012672c0f30cc132262f985f50bda03c45f2c1ab035219125d0ce2b211204b47b94863829e13ca15fc1f1057e2ee42ec482190ae20845a381f108ce2e841d18bb508d6116470391ed1a1202d427a860710c656e49f680f30bf6535c3c4962124764c9a5d0c8630ae233fa431c6072275215e5a384672fe513d6170835502960cba243c4870a1a053427a48558d0a15941e0cf35307a0f0480c4821968e119c5a3931f17ca218c41083350c0e18542fd81f1174211ac5da800901220ce4a6b88552f7618ac364979f03d20d6418788572dfe5fec106486383e25a841d193330be659ec62c4821968e119c98f833917422f9498f83350c0e2d1c30a85fb03e24fcc410846b176a4ef4004825f0122492c3ca8359061e218c3198ef32246158c133826921c644fc10d90d096c312ec5b04be597ca5b1c98f8ce5067215c46a18c8916192f965a38467263e339430385fb066a4f5c2579365067215c45f280f327ea4e6a5f2c5fb09821e2457e93df17c93396bfa8ce527ad5fd65a384672e0e4fca9b2c57111094c7e5a38467263d33962b884bb19c94c7e3039365263e535ab63c57117294d965a397f327e612bc9b283a32b1d4d969f997f32fea17ec92587830f2a1cb42b896c72cde2bd42d483f509ee514c9e29364afeb13042b88b84ae0f15c445e56c7ad8e5c1c621557385c255cab63d6c71a5e5c4462157f38c2a5fae60d93d6af9308e411b840105561762bd3c3a5072a2d0a592d2cb16495e7ebd388b72f3d5eee5c684b316d55bfe1a087f309662fa2ae6c1b329e541ee11e907aa92713dc417546589662b9a504c0fd0f12573491d8a089743117c5a345eb85ae17aa5a3c1f1168e2e849de82070aae17cc29e860728ca4baca4954658c2a5192b5ed6cb18052e862bc8b4706622e827e9c07f2d792d1e5a38579156d322616785fb2f752d1e5a38fd3191217ec3c496ff247617cc9368cbc991315e45a04b478ae215e47e985fb19122d1c16797bba9da5e3623d96feaef7135cc2a577381fa4ca27e9cfd327ad4c562f69314aed707a41c2855cae9f1b543768dc4ae93381c10c57338dde4fd2b88c783238a560c1a3851d249d0cae281832a93b7276c5fb432b86561912b82c3d51c795bb68af83d91c655ba6a968238ad9f032cb424b3583e24d12591cb35170a2e5479f8b22ad9b0d1c94956c7966a25649288b84ad7b03e401456a582b605142818e8cacfb512454556559dce62441e34beba9ca2faa9f5c0af27d551462a99450a62b17cc28193150fa958ce05082caac03113c9a58640abbf3e649a395c98b76104aadfc3a3098e563e0f894e32b1e1292ad8c1e929c5563e24084832a61559e07d84bb2ac5551679984ec872f0e5c2ac553f83f20082a98d3bd04120082a75c0e52ea5538e2ac85f3094952ee29e853f25d5528604f80b308e94cce00483af266650baa49d5b9094d4cce43a81f10aaa17cc2f69332a8cb27fca6b4ca9896632a2a30c1f1072e515662c85548b6716cca925451893a17e2a1bd6b10025496eb65925aa85f07c42ae855728530ebc62c509183e2316450c85549ef338cc7bc812d2121506e1d4941b30a9503e0108c5927cf0e6c2aa53cb83e22c462ae839b16214efe232845501694eae91c80e2a74f12ec664539f872a2d129cdd39b19fd4e7639e84490ddd4e6e9d092ae9e633cc4c1553978a8616629c6c00b00360424330500fa01e166a9c5d3f130321cf2377c47f0ddd4e2623f85f8a70b116423580b4a6cb30e4aac8c32a6bf12142438415266213c2560d33d15814bae08392eaa6a3145c0d384f2a68b11b405a533db07e129a999ceb709554c8e02496a4a63f1304683530187ea4f12963c47f258d4bfe0d680b4a5f703e46dc52f581c20562977c4c11a0528f61fd8a3ca5d7040401052e7a59650a496c52c795124caa960c1e923794a462e68364a4cb273c67093d316113f460da8526977f31cc5d0d29116822e847e88bb30bf649945df8c68a5234a444c24fd19fa26072949d24f03624a4a630c4bb18c14a5e63484f918d54a465a08bb3062a2cac5d08bfd18da512419c833b156e0b5c51581ef25214a4eb888530a5231a9c09486c2a4cb1e0c604c34f238a4adc93284f71812605a7f9c82f2a7613dc604c1390e792efe2fd93388d570acc3554ba1862a31d25a7c21522ad2cae5a78b2b169e30245d04b4f977e0d04be48b4e93273fcc720812721351ec603f89928e9717f4a50471b8b621d2c72e4315862a1c6c3d88c6ca50f0d042f547b197fa54342578611245e1ec463552418c22381c92052718a1a568c934c1a50e7949562888e8ca48718442d88e5d181606b423094951cba157c15287a2a2870fd48a1524188ca234238dcc6d2a3631ca272c71b09c9481611e8aaaa3ff06e4b14474b8e96157a8f5c07b02561f728f0d8370c853bbe48d84a6991b3bbc3204c81991a130464051cb88fe4fd4be6850327154726c20927aa38308f49ce51bf88520be42555197835a45b69f58356a22b027c9c25113857a0b0c05a5111813e0aacb27510da3ce08ca87ed3690c8d433eafc85c2a12f13a484b864482b75fc40ad85090c89) (q (ReplayFast.packedGroup 6 0x1a14aa383d31d4e00a47a981611e793d4e7a983d31ea9400600e83b69ca3429c8008e50ac4f58ac6e3562187ea3e42b03d17122d557763098a188b3f483c2cf545da1d604ac7e1466f89a23c6469643ff8cde0ffc7054e399c724f647b5459fa8ba167aadfc1a30b3156e61538258ab6316642cd8079103518ee31d8612aab7011c1db466f8ac619ba883c3d3220d4a5e00e800d0215321e04f80af038531a634c92151dcd1cee94b8c692c92321a013c73b297100960138025005155567299554a693110c2985171aab638da8b2c3a908dd325664a8c7096972d2c681515ba69251746054d83a536366c3224c999b06456a5e5cbcb047a2912631c9a719b606d46b1926a977708f45254b4bae12345a519cc9918c62d2c5dd94e51465327e2fe8c9ea1e34594878856522e148669568cea9c6757746a64d839c660f4c8af45e5a432581a2a5c5ff0ed61d041c5854b0bca521a409c0f90ade14d440947db9b061f6a84bc483212d360e6c183a921865634020800531121e2aac8c4c3191d563e23f946506e613ca989c3151589176e2ed9484a5ef4bdc989921caa873d7c4c084ed0bde5a92a9ac2ab0c8554469658b1ea9d7000cae0439b85ba0b6c2ad839b075a0082a6acc590aad31862618c60a9775d5c60a546d87524fc2a32c47f2faa1cf2a26c3851509512600188c8a85707a407987da944306d451053e7836625ea9f1c39d16854e7690680129a8704744404c1d820603fc62c4ba396ce2c6cbc08b6a943b34fca358d428db3287460e86d917454bee31883d31c6d4bbe7648a30a5b7081c78e529d93f20cba733cf9b1cce04b485b4057a532039c98e809d033a015a61dc5391ce916ae0d98c3a842714e42d58212a4730ea42ae49c7a7c6360ca5d87da92f725ec0dc89c69947328c0d9964318710dee1e3837b0949466e30096269917005c645480b83aa202a1c0c5f307010cae2f8832aa2571284a75512381aa4b6a79fc01d2539323e18a8c8e9de314f49f34eab80da3aaa777c5fb2ecd36e6240944c8d1f18043474925817a24922edc5db1b7113ee0c984fa921318244844e15855e3bc2645c00b1915299e0618a669017002c40543818702385273ac6012b2136f66c18e74980f622c6034ca392ee06e44e14c3b837224f2610c9ad096626725e8c00d0116011cac64b97a336469c1e98e6a9713460472283d322f12d8637784150162044c9ce432b8bee0cacbe64b5981624e2a5a3c5f70906120459e82fe94132824a624b01aaa2185456ccf472c212b3e1a38c3a94df1fccbc983470f763cfc58d41af835e2d9a17dc1f7040a0bec7774a4d8bee513416d92eb1bea2d0a506c0030c2a2834b089550949353543224a0d80063d1a504c3a5072a4bac48d8904934b000caa848bb80063d123cec5fb25f65eda385cceb17a23084aa98a4c863b0b5c18e40038aea000a0d7cce719de292433a8bcc81b715c46a34003835e22ec0d78b750e1606bc3ce8003067254446888d0b15da14dcbc680da8f3b2d1cadf870a84ff09fca154003a8da000c0d78b4712ba54444d281af0f3a535a4d2c1af28da2d1c001895d084651224aec3a323d924a6895811c9183131ca0a941708fe5f2cb998395082922ee97788ba9043007420a479d89762d9a184c57506111c2e0d788bb084712ec666439396c212cc5ae43098ae2273a001c0030aea06bc57640038aea4f5c2578003247206bc5a3946d07465054a0d85fb12521db4506895d16b22e5c5c0870b0611000e0d78b47000611741c984230aea2c02211c3930aea06bcb3e4393968e000c22e83930aea06bc5a389a52c7620821c9cb47000611742ba81af168e2694537857103d23c745c8430980fe54d2001c575000507ae0f5946515b107ae2598ad4800748e40d78b47079a1e742a38aed2a2217ec3c1876d0c561b2c3858b750d920b3c65e95cf061200cc4d996f101ea328c52488c100fe53ec0f5842306da000c37983928f3b48e40d7879c93e75a7ca0d49a593e626944e3895d096629ba4f9c5fb0c561b2465e85fb17122d9c2598a08925317ec49449438c0e0e8cadc958e925318ac53782cf0d9212bcad882e68f3b17ec6de879d13e62b3c584894315bd1e762fd862b0d921db438a82cf197a550c0f7854912521e745244dbd972217ec506912312ba36f45ac49439b7a250aad2ccbd16cd550e670964b139d20860d7882086c3110c2228360a47348e45a393652b4951b60d793338ae2342a932c4c119fd48e65a3923908ba499291cd333035e2d1c30a81f1247256ccad78203085a17b4aa182bd272651b44c691e1035a1902a36d3930bda06bca3684430c812c0658084b315bd22ee0d788baab4b06bc9f6c57127bf15d46855265abfa06bc2ba857124c94cce9ef8b4726664d961d195b2a6674f7c5a393ed266606bc9b253eda7ae06bc2ba92eea6cb17ec2b8857526ca2c229efc6152472080cad9842d0666550c15781af27be4fb2aa1c2852372613a9f6c1af0bf608342ba8c2aa7bf15d48855265a4ca34c29cdcfe1025638aa9b2cc451722550c6a3533380c60fb4ad25239835e4f5c9d3857b15da5ab4666512396ce15ec5b150d187e208da410d1c30af622f20d7c821066e06ba779c9fd0c81215e1d1855c835f208419d8b4708b211ac22f882108ce0b1442b861503e2541486891230402) (ReplayFast.packedGroup 6 0x2d3c17f849b201e007c2cf4b4f866e0cc42fa82db2c56027cc038e7b2cea08c224dc35901e6126c8bc918117120f3c961918694670cc41ac833700b6041c0808a33289217140c488671bee1862519c05b0202041c19b9031237256c48f1806719351716a2480a5014e171202dc05b05fd28761ac931d255915465a384aa896f0f741e78e3c884b3cf42978db4880b221443384b70afe521216cc9d11a8a29ac62381b305661d920d7c33106b20cdc19c82d903d20bf40fb8207040a5a24202825f084a154469f8bcb143a28cc0d78b572a0128761ac8bcb03122872519cd3f0ed606bc3a0838b2b0e28ca2a8c005070a1f842a846d983125d9a2a8c359038a5e4c1ac8d610ed61d049ad4425866e0b641038405066207dc12f944903d20d645df88670aa22f2c64894e50ed615f4212874129721b622a8c33705b2081c202833103ee5a2410282fd03d200141c294491a1a10962fe8551084a484c90c440588de0b641788205040e0cdc19c8331169e10149a69729876e17b420444058f16101404f80d72ba70344944521593a625644bb89cf0bfe5d1269fcb2b110a1fcc1c58d3e969f0cc419b82d903ee11bc102820705fa29343f08b4f0c4a17b4214972896970d645a5459fa01e15042cf4a4daf3612aa1cdc3b530222ebc2a0921485b311bcb4497e505fe17d41cd82d92fca0bfc2379689149a06242f8833128920d64ae986250c31574e59588672a52574cbe542d9afca0bfc16d85f508de5a2419b833906620b64bfa963fac7e58ac2cc98071e555fd6950803d00c21012bf9c4d92d715946b28842eabd30714af457e5afca0ce40e2931d09a257a2bf2c46f06620d6419c89c7038a4c7431887c316564c740e29154af972cac442854b0fe55e7626c959f230d5e0e4338618ad73567c8a956b7ad6e0bfa067c067019e5ff22c9c81b0b2601dcad84b598bc65f945ac957e921b0cc426b95e512192d3e1ac8b4e997f32fc5e15649a9c23ccc2774fcda8920d647e64e7b9cf656141184ceba7ae33ac739563fa3c658fa739c4231fd2169c739563f9cf65924155822eabd318c44374e7388464e9c7398fe899d74e6c433490d86b21f848a945c58b8a2432489c0b32c7d243603b8359120e1fa44348913121a219ca134cbf98222d6c51d9553197d339e8c7918307b2391a534d79d17f12876534924b0f2a28748ac4bbbaa4e4c325d1cce917762f3a50ec5a3188628745c7470b99d616a4af446d9871633a20d7cce70ed6492c315874d0f2a1b7436c81af0e165ae45d150f58ac6158487a5633840e063aa72cbed1a922e4c53594e519c554063b59405290e1d04a804e778a82102673b8408ac23134cbcf4be997d231041a08b8ca42b3f5c059962aa3c7027c05085c68b27062440d8593014a4852810c5412d3d39ee15082ca88eb111423a4c9ba042171cb1992888e171c2c5b54bcb8bfa2f2a3f0cc9b0fc1249621c892488eb11d403283f299df183431991e30f2d326e73d834f2f422e92647cc9b0ae2323a675ccef0b4633aab05c0d705954f3e44287f3165654a42fe838b30f5186610a97828937221443387f3096e15fc1c5849b0e261c543a0877b279e186265dd6111976338a90cd44910ce582a673d21919cd35a65f68d45188e5e046a44cdfb0de33b225bc867096e1fca5e5c5ff1ad22f2c66f57bd85b60a7611c829d04695d662f6969eac172fb45c98d4105ae582ab94c59d2b72165aa42d7292eb2521265dc387071632eab08c38907163292a72d4e51a81582e5f6947514d54ab6956852f0f854e6ebbb9611068e3fa2436d449031221b206dc0db2c154ab69cd9152a387221453688669ac307146b04b4b8a1e2d2a66ec4bb117a13048e192ad19b95eee0da81b3187d5edeb0487911a2929be4338a6f0976258c433978d14de03e42ed4d618bfa328c6b04f35a63a4bd42878f34af3f306c8a94a0992362822bcdc5f33136246abc9cca321115e36442857110cd57b640d9794a1a70d640e2944910ce1f0a6b9c09d2bd9352e28783592892219c69391571ae645dc86985491a9514561ac94a50a295d9e64a9158aeaf32b45a9834718195c26afc869eadff02bcb3e9288ad8f0f1c69647f38fe65276bcd9792a8f70624a248fcd90ce21b67f7915890c332c44cc4515a912029c05181c50a2a1f0c7e6949d10c251ec43656ada9122202b52c5fd28e934fe69f8884a2ab54a480a4cb197862d6c6588689182134fea9485509697455c5a5915496870d640e28b2b0f850b6616c8b431cee34faa94c57311094aae2fe92aaa01f0f0ca94920f0166403ab4fd7bd0b2d555600e9554acfb02bc04e82caacf739041e9917cac930b2cc3e4f2ba3ae08ba2cfc3c91e56167ab21d4f7281158ee20886eeac6b17f43b58741284534fe2fa84091685036e2ba80da969734fc5a5562b84b256faaeac5a7238d55562088f22a99304cc84a52158a8256c490a85c6881310242ce53a185ae162e11e85a90b154ce61f782369fc358d42774d4ba672352269fcd3f0ade4e846874d3f8ade33fa693cd271a3132465398d4b17ea2e6c67694e51a9d2faeb7e8d0c8f5f1ebc7f04a6994d22fac5c84a33946632425f5cd4719c22fac69f533993a234945f6933917254fa625195d49ea70f04180947e9e5f13747314e53a7d204b47974d2d9a5a394ca6495549e7b))) (q (ReplayFast.packedGroup 6 0x3584673862b0dba0b2c95785a91c65167e4338885284a181c2618b0a880b0194202846705fa01942cf8039117e019a2cfc2fd0672167c69f44058672167c76782fd0aba0cc419b8405053a1574456835914de584225bd70727ad101694b835909a218a45378bbf080a403c31884b68b3f0bf4032855d0662041c2cf846717962efc30988bf2062019c14e801f24ee0f1c24f8d2c8b3f040417e855d06720cc42ed8619023a1e442cf90d28c33019417e88bf0672071408381010aba0cc41ac8067023a2d0c8aa87c28bb70ce4083833700ca0bf445f810105e60cc42ed86190c4e1b643c8c4cb0c511b663f086d88c4f176496182c10c4d1b661ac85b50c4e127caf681f122ad189e25294150be63cd4c4d93848c3308e411a91b9052656c22edd03100ce46e411c82992b61167e6a583f128291096103846107611016a24886706b25fca0d7cb472c79033e0ce912080cb033c1988359035e47dc032947a8737479c14e4065819e01940d791e723ee0cdc198802d084a033c016839b067201940d7859f08090e6e06781af23ee0cc41ac947b00ca033c1d281af07360bf40fb979b12090e6e03280cf074a06bc8fb839b0809167e023929708ba0ee20d7c065019e0cdc19c81af0c520fbc2cf84758c52132c19c82fd1d9e17aa0d7c33106b20cdc23a944903123fbc4338d75035d11d623a833106b20ce40168a6f0bb6186420281e922a63bbc66e97b68c3311d426945eb87de0a722edc33908ea0cc4016929700ca011c1dc8ff114de2d2a23ac065070a033c19883590746020c436833106720cdc0328385019e0e8c04181c506b211d49ae85c5a9124a64bd38b47015e59f417f84a708024ce223ac065019e0e941cdc2f3020212841cd4065819e0cdc19c806523ee18a423a82fd07e2167e0e296ff2532220223ac0cf00ca18a426586250be20ce417f8ecf07e20a72032c06503120cc47e64065a3da0cc41ac833700ca07a417e81a32386167c11484751dde492c3ca876b0e8212bc9eb8d692b0e34522cfc331066e47b4032842583d20bf48e1842480cb101403280cf23da0cc41ac80f308ba167c2ed85eb0c323bbc2e246199ce6454a2f5c8672736164a2edceef01e612bc2c98ceb0b8b34543c88d188b3f131c25294150be6120422b8bc91fad126e129898c88eb454cb5597771ee6453c89f84910566108c676444f820e2822032c33106b20194a3d41afa892219c925862b0f2a1b74a3382ca80cb47b41988337067201940d1844f035e4a845378405038a0d640f48475271e4d7223ac1c528fe454c66e8f73229e12444d341af889e01940d191ed06620d640d781e923865e7a227c0650346134a202cb4f05fd06be19b83310935068e02d84ab03ee0814bcd4065a3da0cc41ac80f3080a0194bcf87f310ce164c259886517d1019620282fd05e6033c19883370672041c25281c5263a17cc240979b10de4a8403281af089e068c2178474880b101426945938fe65e342ed8866835f06bc2cc91d70461101617981070202127c1cdc6130bf2150c2c942cba89229d4a248d4d17f23144aa98b9e835f601c16540cf86620d640d7839b1656033c20286d926da0cdc198859f0b8a189c2f785f1094e17aa2e2c59f26da0cdc19884c9076217142f5c2ff040a391a2e2c337066217dc2f885f51b69167e17e8a32880b033c198839b16560cdc5df82070c3251246498c95146a2d345de85390bd5033e198839b066e101406782fd03ee2cac1ac86d90b3e515c312809f0bda58aa2cfcb2b084b0d643d796ff2531033e1cd833116560d6436c833107362cac1ac83370672109422380cf05fe17d416d962b1d924d72067d2a1145600e40674425835e0e6c19b8331084a126e17f85f505b658fa212cb2b14391016198839b23da2efa1cdc33109360bf41038205073610141db801d0fc20d6408e91e70f5d1016198849b040e10142e2862909362934198849b080a06bc19c83370fc208141ac878b0a524ab4073811d01d64a64277801d2b1a606a202c39b09360bc4102820703ee0cc419b859f1c8e10142128628896f37dc25b967a884b126c526833106b2126c19b81f7040e0814178839b1c8e0ce40d782fd0fc212bc3c592ad0fc2167c1ac80e7084a326c90a89a0880b07a41ac8405042a3242723d34d2e520ec2648cb89149b0344a2b439b8936081c17e81af06620e6c2e284c9209a44c22e2c18928920d64bc1439b835e126c17e8331066e07dc10285c505e2081c19c839b2f3644c425386131b6a164c8f396ff253203c40ab852927b517160028a4d095a13242e2449b89363244b5b4db588525dc2648c1af093632449b683391ea22afe94b955a94674db419b8331157e28cc1d84abfa6da0cdc19c8331099218c431385ed157e3b24adf91f11e552afe29884431fae47942148abe9923126cb5b849b192236d26fbd1731c760f5c8ba4db5835e126c19c8bcb1a7f3b3c14e4c9ba29e0e2c4ce4c91a58618a25e5c4c91eb6129224dc33106b2126c30c947a96af0ebc9f14619a76218620d1ce850346085c0f346198c320cdc19883b1169e0bfc519ce772ab5186619b8b4f05fe041c3189031053a326c8dc939689370cc41ac849b289206247f7886722f618642ad85f50a7a0bfc51983c7230528ce1e983cf1c8e4b0c8c4449b94660cdc1989633042a) (q (ReplayFast.packedGroup 6 0x29b43b9974f0ef915c62b88e488b3f274c0d9943d08ce56422bfcbef12da15c471644fb8a2a138430385fb0d6e5a0c8e344e180ca0c3461684e11892265459d44e180ca1454198820d061a4fcc2618467177d0836032830d06620834a24886709f615fc69e84e1066e5efa2bfc065061a0cc4106944910ce15fc69b8be7171634cc2cf833714c9167e2fe88ae8aff13ec032830d06620834a248867037215fc83f8b928aff06e41b386e3238a514c2d48d1289f701941868331041a512462584fb066e289227dc86716722eb416b96a5188d13865fc8b9f03721b4c8c6420d866e0832260cbe90f76217a212c5350bfa1834925862b238e1b3437286dd2c4a37142cf439b81ba13ea18bc1b920fd0c166908c30841b0ce42c28065061a0cc41ac85150b960e6c26088671ac2109445f924b0c561b3436e84e105ae0c5c29a860f060a15fc927820d2fd2030c9c391c70b3f158c955457f838a314433a91c70ac64272270cb392e462e2a260c60709825e347a244c18c0e0d649eb8eff123a07146518ebb098229844e1807f19650e6e28a845f066214541ac8065061a2efc041839b10ce167c2058d0d0afe071427084d90a9e25742b986d88b3f019418695e5066201941868bbf073618641ac886709ae13862b9918687370cc4032830d09c2102c1cd857f895e5cccacf439b89c2102c303833100ca0c345df81c506b218743b8877d0dda25dc2bf839b0dde3c949e283851b36167c36c439b866201941868bbf06b20e6cbce4977838a0d64651888516460d9c84d8ba91892302426c44e1866201941868bbf09c2614c8da495d894618c40d144e1994625744428b23287a2ea461c897718661384624495d89863202437c0f912551866699886f1a4a13e46a444258c321092437cca3172635244178c46907317f4c3d473f90364e2233ad7bb12f90e460dc83908a2b0194186886f28923454437851500ca0c34198873f12ba0cdc51994491fde219c33a8a6f056620e4ae2473f86721cfa537ca0f149618344c8c5ff238d1cfe032830d10de0cc419b944910ce28cc33a95c50f361bb44c883650aee0acc39f4675a892312c59c86750b4a1834acc4a359926316c1fd8c7e93232d34ae6899090df00b428a473f9256169c39f4791868e471a39fc7910e7e283a3c8c3470f211cfe0d9875e8d57312cb9c8a248a2b019418683310e7e0cdc3558d451a9e17f428a46ab90ce1aac6a4886f14e91aae28a85fd1ad22fb45358c470d561e6a39fc60700ca0c34beb80db1a1615c4ae0451590ce145492587890c56182c36686e50f2a1cfc36e91c72b8a29cc6278b9b17ea58946e285632845036e06d8f44935308b44d44675a892312c59c8a250cea2eb2519d44914ea2fe46a78c51173e5efc3d04a1d836624aa4c5c0f9149525bebdd97ef139124364868133025236ea486cde502563eaa45fc96b1b9a2eb2456c5ef095521beb8e8c5090db17f46864865824e3fda3c8c1b30f011b667c18ff702424272313c3d922f9145653585150c3359746234593a22608ca03dc07b02461f7228acd45288a311a23ac4d52d8d10964e88dcd188d08e62fe967e835f394cb138daa834710145c44083a41e403c00f902080cb019411c84b70106117c0d1823900ca06bc23a95e723ce109428a447580ca08e425b808308c224320d7c23903460cc41ac8339035e3d448f38474835f019411c84b701061184198823903460ce40d744b7840e155c2fa82fe810712dc19c81a30472020c983859323ee18a40e2811d07de22022c9c065096e119c04181a3260e479c19c81c5034608e4b56851503ee164a28ad7bd05fd020e25b81a304720cc41ac8791010614541f784a722ae07c45a3451580ca12dc11c833908ce0cc428a8b470cc112de0d191e7096e0ec4b538207053912de03281a323ce0ce411c84b7302218647a8811d038a220230cc1a300ca12dc93191e7266a0a74c08859385e2577225bc2071bfa0b2a0d7d1e70a2a06ba041c1a3070a0cc4433808306ef00b4a2441a380ca0ddc22f81a30c520fc419c833106b208e4032837708be068c8fb84758fc207145d041a3834601941bb91ed04720cdc19c83310b261864233835908ea3bbc8ab84b70f06471436581c526ba454cb04811501ce519ca3f85630606257a30cc06506ee068c23384d28b27329c45f809288eb258c3f98867097603e42c941a386ee1e440d1437780ca47b411c833706720cc41bb86290c4a17bc2f884ab05fe579cc1993cf0aa211841ac8ca708e91546236945688eb455c202914f08ea1ebc073852f28fd11d64c1896f131510162028e3b07b245ca202c3df07a238f21bbc1a300ca0cc419c837708c22efc1cd83592416453c2bc8cba873754a43f988850716167a1bbc35909a229bcb5c41a384720cc41ac833903461544a24807500e6026405188670f820704a3f423985fa101411c93bd073508e619c8405008e0bf411c8ecf02164c0c14e4239880a479c202823908ea128417e8235053a184c93b4239880a011c17e806506720b2c55f84a30c52019417e8405008e0b2c11c82f306ed176e99a829c86ef011c309837708c20ed2165d3bd117e019c14e4239880a0ce455f840523ce10142508331177e0bf41ac833706720a7411c87b7003e4cd48dc927703c20f1c301829908521664377944910ce) (ReplayFast.packedGroup 6 0x8346238a6103e2055c1774319944a25f46088fd3183d0bbe10682070aba0e14041830d06620bbc2ab85f30bda4c545378ccf01e253dc5da831894c3055c186808314c2306c26981c5190325bc85b4a6182ae3bfc1868a60988f366c94d92990c8e02bc7fa4a618106345410682070662020c2ab85ed262a29bc5308ccf0bfe28720abc2f902ad2d665c48d148ceb071433a4b5781e64bd45a18b570ade1a264e88c47172634943448bec96af2984504cbc50bfa2d3c355c1b3136910369f8850311822d620abc30d041a055c504840d05de0cc417b8b5701061aac68a4b5783e20854482975d098e0e942f785f3123632345e581e70a12085c4c646ab841a28240ab840d0662020c1868b570d5617f450e8be92bea17bc18a8385298931260d88b4e9413055c5044c39835e2f9e68a8ba18ade3432504c30d01063bfc5048d15061a020c436856f188e2f9c5354a09838a126c5d08cc114e6276469d807f1d89126e0e285fd1946359a206c157041a1034198857e881b08340ab830d081a07c410a89052eba0e942638a090bde17cc47b8c8d0a12126c2ce440d861a020c68a81571dfe10345ab4beba4022922206c5fd041a020c186833117d610345378a1d14c328944be8c11186e2eb409d807f1d5d287650e924b169e0cfc3ae8363298d10362f785ed14c212ac482859d076a1034a924beb97d619242a1947311ee165c604c5a117df17f4a514beb8bde17b453084ab120a604499a8baf04b216f42cb4b57861a020c16c4157841a081c9d8855d0662055c2f88beb16ad055e103855d07460ebc1ce83312762083418693bd0aae17cc2f684a71b06135c98a815701e200845f5c0a5116247825f4c5fd0c561dac36e87412bae32fa355cc4f0d56311a5f3c5712e152b669718ad896b32d649e24bcba3b24a0c3214bc593a206cc69289d117da40745c94ba986ae4782585c11d16150c6e26a831a82af606c0ab46758cea289250ed445143a493a5d0cc2d24961d748dd8a56972b0e74b19464984b248d405780b30b7a19225c4c571169d192628c8648968727645fa8b43189d2d3e315924f0dda4cbc50b8341141d2d363e08869108e223c34488e68ceb25f460886750f61297e5128a17141e24ac3448a5e969757d45354b4397361a246944a61801a17b44968b3b1b86166453086469677003400585bd0b760964209859c96470714585cc1b2f2115062cc859b0a82104a56cd2bf0c8929be0ab81a514d3069c3224a61a46a0a941ab801f2d9128ce9ab8640932b2f8c7a68de102463e9a041c33701050dde3c6958c81070ddc0414977a76251224b0cec31b1e049c74c495d906e3d82496c6392ede165a43cc3f31a5a0c52377c019112a117c1db44099036102401045c190f2626a2c5c5b1292a138672e864113fa23b2041c3312892162c10684e1040a07dca4a859f0106246c4ae8515125a17b48108373081a231ca2d9235015e129475086de81071bbc2c5944909c208342d882050c2a25842e0845f08c211941db8bbf0106515cacf84d1193125862cf81f7041a14544b0892c8c33381ca2d44e18b160834a2494950b621bbc19884b105fe0ce42708107020256c440d91d70b2e25b430c845f206125b62d89495020e040440d85972b620cc4b1d8805081e4bac2868253194202d4068822e89c34a5c767944909c224b422f8631053925862f690210c32231a4aec5b108c211544ae88c70bda3974996864092bb516c91a80af0a221b7a496c51517925d62491d80311d92476b078ccc917f206c010951f0b2e16742de825884bf06e412f473fa94a1cfa457c5a72d6921e62f98e4c90bf08343e7c5030baa205c8d08ec92bf217bc75a97cc8aff0f6c2bf47bb8aea2e423bec4bb17891bbea2484fb0b161bbc38dc20d0b621f34230833105f214542f785ed09565f142cb46efa892162c27d861506621b662cf820d292a16c4369845f05f2135c25684a7075617bc241891b2b623974320825326ad1b4e2d886b78a2a17b430fc8c70b2e18664769803003e2f222cfc20d09c35254402850d0a1613822c5c3390662181c2c58bd51e8a0c2461385fb1b9a0d045b8458b8c0e3d142bd93328aff140c8e5847f2aaa13bc263857f3036044a2bfd3f127164cd41da80af2cfa086499144fb8c2a13ecbf545158b621c6c32044fb8846185423389ff27ad108e21193a7288d108e30f84230c2a15ec56c43db8a0620f41ed88792615138665088ec82d306cc0b4425f8366248a106c33700ca0c341988515041a081c9d8944910ce155c29993bd0aba0d6412f833909c21184a78857f09f629d44ee97bf198601fc76e44fb8b3e13ec4af8b9903664f3227dc61905ae13ec2c589d48c33283c27d892a8b3f2ca44b58a690f9d15fea248867144a312c59c8c5127422eb2270c065061a08349de8331040e4ec412f944910ce0d640e284e1287e15c60dc81b3139113860e28a2518962eb433a907a841b0194198820d061a1096433951b1109083619b820d00ca0c3468c833909c20194186820d084a2e4c862895e884b13840328331041a109227dc1b306ce54ec372813b0daa47747518ba31fe633ea212c30d09f615c4495842513a115c60d9836717d61b9227dcbed218a25aa106c3370a2a083419c84e1066213ec2b88b9512c24f044f245718afe167c2b8892d13ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14079810101d62fac0b1833708ce297c6169859021618c45f580f310c21a245a6931d08ce0c540ab8ec914920b6628487a28217119c18a8beb0bde18c407988610d124c7423381570bb614bc252400582c6119c085820503ee040407581630aa20b6425584ad000a17bc2f096ac85b303ac2a89811023a22040b4c52f13f5042e07582ff00b617c416d810a82c70cdc08080eb17d6020c0b18beb30b22d5a0b1c101010600b407581632eba131c2e291e713f5058e18a821517d20b62085c7df0f6d040619b802d020203ac25b80f301064db461688210eda1e0c38a92b7131653dc24c838523d90406103936d01d6020c25b85571bfa040446c8c58805b00b4075816305ea0b6c16e81690215058e0b4802d05ba047416d85f701060cdc258816306563c8c03c8411167a00849d896dd0f62018c59142f1abbe0dcc9a34163805a0b6c2f880eb066e19240b485f50106166459d809529be058c6674169805a0b6c2f880eb02d2529417882f300b61f7cbd387b687df0274050925482d303aca6f802d05e6020c01682db0bea17c42fb80eb066e12c4324816907de07a46868d15174258d21f7d7710b32016c2dd952482d32e54aef402d81d6537c1f7844f005a05a417e808301d603cc18c8c1b10890c6676785033082042e0858039053905a6b6e844f0b3e020c075833705fe329c1f78319005a3bbc10281f7089e15fc25784d3102652dc799876d0f065f3434892b7027226d4a1c816901f22da22bfc08310be071460d84e487df113c0758337010611fcaaa94a5005a0fbc07998590202041c59e873f103618442bf88c7237225b22bfc57f038a0c6e33a8a57136a0c6c65543ef805a113c07582ff29be4fc49fa847f2aaa08141da83ef309a0714041859f0a9e30e2227c6d3089e00b407580f30106537c7778d0d199e21843b694f7071a57da227c6d3020e0404075844f23ea184424f84c90bf2206c05188b12e31113e01686d3066e187c0f481f70c32020c0798b4d14be616445f844f17d922fe10a831505b24a9c430461f8da60404083808301e62d3440d8337117e16c430f48bf81061b4c0798b4d066e297c016985917da03ac080810710360cdc49688bf0bf2007c24f8c47191a46e41298509131a40c2496c101020e206c075892d089e0a748188215044646e4151492d803e24b462391b904a640c411891f12a99311ead895c90b392fb62a486748da703ac17f820703d20cdc04194df0da634545d08bec8c33145430c81e697db020cb1a8d0c97d713248fa481397862f3c5f6896b10262fd25a7d24f169e5b4a535d48914d52e8e5258ca500fe269a535c8b10f8221a4747884694c3366c7464a099d4e60c401440eb867203aa422cd0d19562114667498b96d233a45259553179d20862ff8cce8f6313543d847df84323d94a9a40eb866e03aa3d8c215062a0ec44ff8cbb233103ae17c80ea8db32f2476645e3999e53dc1c689b5036649222a4c861038a26d418dc5710f61055e1c489b5036601fc7488d7f1d7a04ac2518ec281d70cc4041830d02ae3bfc10680eb05de0c6c60d84d3038a139618c8cab136a15c47618f5900fe262a18dc7cd05f6405c2ea42fb8a0657e49af898109da208499842ef8da605640b189a682b30c640d981591a2633545258ca5179e5cec1fd813b00fe13920f3c5ed118d058e4da815981f200a452f807f196103ae1778159023a03aca44800900360014330981082b3020c18682ef02b234340ab8eff02c608ac0e28c2d0ae232ac3ef89b482c70714186816327e24fd41f582fa82c7020c1868c2d136a32ac2b881c5041a079c25585ef14de295c0b1807f1d8a152475e41e781060c3436c8c2d136a32ac2b881c5041a178c17d831b141207c425397a70bde2f2c1d28a09094e17bc2f9891b212e079c44f822510a6551a504c3ef0fbf295c03f871b805235fc0918e9086370fb40d742fb89ae57948f38da682b30bbc0ab8159023a03ac233934e82b3020c18682ef02ae1c6c106840d185a3bfc18d81f7040a08ac233831505f606bc0f88005306660440ac87de85f7083417781570e361034041830d185a0c6c23382fb13a314bc25642fba4c614bc17d431b85de055c38d820d061a020c18d47df93a21a141ec91e72a8d17862958a4886373bfc703846704ba0c54c19831b0bc21f7c4e8c57313a11f7e23383150366282425585ef14de1a141e887de9413479cc08815910df1a141ec95468bc33bfc0d7822d23ce0a8c4da8a3b14d606cc7448f9086372fac2f7852f094d0bbe17c820702ae155c29f820d1c0e08642f68d831dfe0c34041833105de4ec42ab853f1c0e096c2ae83190636306c26981c50ae23d64761906321022e8c134886e8637381c2f685f50be64c544048a6f01e22fac8f381af03e22cd45da85090bc10bbe2ab85ed0bea17cc2ae8dfd10ae129c8f384d704664c541648a6f01e23164a1780a3038206ba0abc2f9061a020c0ab8eff05de3bbc18c831b06622d624eac92b13aa5ce44e8431b8662020c1868eff02ae0c641778d15041a0c6c073811d01d65f34504431b81060c3477f815706320bbc18d8a61036615bc4e84a619dde2d3a18dc083061a0c647778c49035e2824106830d06360fc442f42ef861a020c0ab8eff06620c641778c1b1a2a15c426981c51ac62d3a177c2072762) (q (ReplayFast.packedGroup 6 0x43ea44bc45f06290cb6a4a85b11216555c2f985ed065a3972446d4d10c35211699a97a88d1300144bb951b111a512434485fb19fe26bc5b881b72cfe343c928980d06820abc5ea833311da294c6a98d0a8d13225c422868911811f3e16f87ce8d1325dca8d972b2892343c5b888e11a1615d44bb951b0d11238616787cd0b621714a6995cf2c9612bc07984a7199123064bb88bfaa362ba2422c9772a3622344228b70912f546c4bb89ae8b8b17cc2e2488d92ee21b6a8d8c2690c30fd411d859c89330e3424c485f88f6466a42cc23b2f31211630494d7095e17ecb664841800a2bc2410c0051501205e03f83fb1e25204e0028aec8fcf129c99e982109491f6e30a8579191d0956c4582548f9f150c7d842138c1e084a1c0c44b07011ede9db92728f6301d49a2479d800a613a3aec2a122211d0e002932a8e7f064ca4d4721a9c22102196c32d112e2232369c0b32da11aae8e493f48d3b1cf4a8a938a8d135cac7a2443d87f62baa1cdc43d073519d606897968cb76244a8f4649801a4bc230fcbaf2a8918662cf85588bd74e4432045cf82463eba210c5cf08421684bc345e3aa0a0cf22edc1512b1d16ce29d859d0b663e622e2c8f70b2d167e2f98c1d0955054ec0d81528aff03ec5e3457181fa5c84b78454b8b623e622a4cda116c113961d184c729c512de0d380b48963095c19480f10041126e25d879c88fb4ec4001444f9f324f7412c80b32a49104647e9276881b31647a143ef81621052121c7010d3a090a18dc4451fd5079e12781e711fd0c660ed937a861b16f42dd80b485ff08f417ed47529d2526213fc04104fd0beea3988da85f3182416b865a85ef0b5c7a442f385e6267217ac5390e410bce23e89aa85b7183c5bb42cba8da1f6a106c5b126c2165c2f68204840f035c23841f7a6c6000a083c57d0a950016002830d29be0832002c3310009020e1aa8b3e80b7168ca4c400586720834165805b020e0b6c103800501060bd202dc05b263a0b2c16d800508be135c08395e880b70b2c16d800508be135c0e281070106016c25381f70bde2d1c3ef8a6a85970b6c2308004840f001410392db161e0b2a16dc33701060b6c6868d151742295cb7e875d237630b216ed16325f6457216dc00525b6081c4e384d513fe041c0418d6f05b5041e19b82f7020d08165e587e702b1041e1028107000a020c16e82f305eb117c0e28c1b1a1a134c18a8c2d199e15c44da838b01f2428c55f8f5885e73bbc5ac8c2c85bb118477782db985a1aac5a74107800a041c22f82f905b612b425393f5075617bc6c18461038a57941f780671b4d0b6e083800508be118426b4107840a0014041810705ba1caca0b80f31686117443682da85bb131c6868d150bfa0b6e5c48c2c820f08140418215020e0b6c8e581c52bca320216dc205042a020c61682db1a2a126c5c442db810608146168107042a0b6c5a18a5f05660be400284a71ee217bc16e42db820e020c1028c2d042a001407984a7095a17bc1c28d1505ba2d2c15982da85bb59f4a48845308c60a4c9bc851885b735b450e4107800a135c083850308fe46fc9e24107800a135c1028215010630b416e8b4314be0acc17a810705e618c416d42f59ee20bce231852905df0a4c9bc864685bb020c1028c2d000a3454079821505ba08b4b3e8f21253206ba16ec21505ba17bc5e285fd14390b7607984ab1bea0e145a582b305b6111c90b8fdf0242421a16dc23323721e2c151420591c200144e392db01061354102855723da2c3c70385ed0a7e479c6c1889305b6205c42c91b329aa328417c814d28650b6e04192db138e13544ff8b0f0aae17b46c191ed23ce381c29f889305b617cc5a68a6f29aa0be407842db8aae17b42f980f305ba53540788a6f236605346504205800a4b6c4e389ff09aa020c16d8d15040a0bcc17a8c2d14ae0acc17742f5a5b63e748f685f30852244427642f3838a590c6314205800a4b6c04189c705b634544ff84d5040a295c15982ef1f3a59f42f689111d190bbe6b58b8885b7001496d89c713fe135404182f90f9e0bbc5a682da85df0b6c16ec07500e6026405187c1038236ba16dc557162217cc2f68d8314de03c2102c97d01f2307a075d5bb0b85019604c8066800b0ce419880eb000a01920b1c5fd142505662d88a331cb9055e22586408217554c5ed41019816465c922402d8b3a165c2de945a800b5b740808005038a020c07983371dfe0c6a002c101000a00b40758503296e61040859297167a0c62085c50301d62d8446081070e7a007c08980af04320bf48184101adba0cdc0028083020207140858c1b09a61394950809500122c2a085c47f27ea198426b410181d60014016832b05f652dc17f85d503ee081c102840d1e661354be683f12d2d0016080800501d6537c04180f3066e30b4c2c854914bd040600281012dba020c60d89b5199e53dc86d410181d60014a6f80eb066e07140418c2d14ae26d42b88cab00fe016c6538eb880b70bfc2fb82db094e016c2f584d6800b03aca6f8083000a040408580f3066e34346168a5f0bc62182085c0830202001401683370216345477f82ee821730b46678eef13aa1db40ac81b301f21a44b2f4005800a03cc080816308ce0c5404180eb17d60cdc6168a5f0d1221841c4810b03d24d6c3a18691136a06cc65c410b8106) (ReplayFast.packedGroup 6 0x2eca20bcb4106821b6c465425984b231c43e28c730aea19fc303861b0ef2195cb5a8a2b082e31b4531c20312ed09660fe8c750b6209623e2c1fd18ea22643e28c710b62314a3e2c41718da1f141598c208f8b105c6368b8904764d1c0fe8c750c2214ec9d893630c4a4ef45a087c518f23e741158d83197a038c3608be314c52e2620b8c6d17123086bc28a2a97131f148db86af247632f45a047c5882e0154636467f83fa31d430085a104b231c433f8a2b2fae31ccb8692448dab31c41598c908cff105cbc28c6c84b3105c6368f990a7607f463a867f2b5e105c6368259276119fe20b8c6d1132314c7cc94d914564ec43e287bf130907f620b8c6d113218b436a8bb303fa16842d385a918e231bca6c8a2b0cfe18dc4c287c598e6105c6368f99047618049d8936303d22b3462a83a908c23174acf965a8cff4f7429d936304f6176421f842923ca3284a00814f0e7907f60fe867f03d2105c63693b118de18045c4467f8daa2ecc305867f160e0d1c5a0467f84ca19fa36ac60b05a20d143e290050c661e543cd86d50dda0764bcc92d9130a099419d8a2a8f8b105c63685a10b5231bc29d8f99047649b4b0b44178a8e0c5463a860b082e2ecc5fe8ab718e21f140f790052d064b9a3e2c547062a31d4305841717662ff455b8c710f8a28aa55bc3450c0257523e2c547062a31d420b8bb317fa20ac5a085a128a61e6c0ec88ca882f151c18a8c7517fa1f145a08347066628ac0f784168f8b151c18a8c7517fa31c42b785a70f8a19fe1998a2a8cbf001455b43e383d225da0fecdf916810196003806483f705fc19e41d98dda1b2436e92f683ab30844da419196320cba074c079087e5a2c29d936327623494a92837301d2119c23687a90f921cf463d814d2a6103a603c843f2d1614ec9d893632a4a0dcc0248d3f03aa06449b193b1009214ec07441d59af63212074c1d5163203a20eac1f91e8503a60ec80e8832334ccb4593631a7e4ec421f95250a765a84603819103aa1e9463c95730fc1076e13a85d883ab0dcc29d807901c607f496e4191ad164d8c69f93b10a7601241b980790322038ca9f4191ad164d8c9d88d25087e5494699846b03220124a3c968503f61c820c8d68b26c634cc692843f2a4a34fc29d84db276201241b9807903f231e479981d503b60644b2b85d92ae609d20c8d36307d60fb41f183cd0b963e642eb90f703223c0c76985651df506460c8984b0cbe390c7108e19124a38f232fd2d50cbe04ac33f8fa32a463c9a69fcd332d1614ec9b193b11a4a07e42f7843f2a4a01e463c84ef029a34ee3e4938483ab075498c4d33ad164d8c21f853b276254943d4847f1a4a1cf40ed847101ae03449ac8c070c2607e494486211581076e2fc81db01da31e2692c0790a763494603937d0f921e8a692c43f26c6549427593b106e614ec2738c0700f202bc0d081ab0a0a5b2c1f683eb2d4234942ec96571a66188c2f8832f1a6f1f844864d338c26076c63c80e310a534969b193b1009214ec2eb859904f248943df8b1920be12c2603cd250dbe16c422493630bb254942868c069a4b580c20a96b10896191a690c5550a7a14ecabb4c3d80a601c4219929e92f725ec0da93e7187933ae62289cf036e34c2530c6111b362984ad14cdd9c6238d426e8dd299b700141874ca7825204ac6f84859a1c645442b491588f7f0cd412cc1d704b209d43df97f68cd7329c1e883df1bd1179e0eb8005041d0a6e2d894951d9a23b406b843f0536179c46385ed1de639722f3c66b0a1a201214dcecd087e23b400285b11792150400f800d2c060a6c12c820f066a1a222efc5e710b2177a369d3470da6516a65dc1ef197533660f7935a997f1804ada4cbb800a2a3265cc04128dd29860d48a60996723f40ed4993833e0684ad148539b4e214c4c99295025e36c24c9c8531b26365a34cc6992c0124364868992996314ac99884ee99533a046964ca7a13e0f646f34ca5815221ca64dc573054532662eb8c568eff549c3bf4c93a4365eca647cc8f1f0132465a092671765323ea658131024a36ea640c0092001318e04f809d06ae5c62626d6f91d523a32254cf8f0951209e14f92448fa7369cbbc88530fa606cc4134c498c222ea4058850901d5311e1e483c70142313261cc197078d0a6614c8c56983b11142e34c05803600241074bed9af2169c3fa4beb8c025f1a5f4c3a30b3e1552075c0eb18152f1627c89aa841717cc105891a938f50144e34baf9cfe0a125d0c09f2ec12e569de8b0f281d2e2629c949896c314ecad54b598a7601f25abc26922352d3e92b93370aa92d362ff860115bd147e28f94212bdd2d2ea14859e968f13dcbbf8a2e968706e45544b3d836626b2479c20f2f5223ca59dc5ff0c022b52591c5ff0c022b6a585d23d02dd2afe52580fd125529aebf7852694bf59442374837805220dc1358f68832f36840cb4a5381ee24aa09dc13b2d5129266d08db894670e2c56347ab8bfa1eaa50ec56f1625284e020878a938f307c4e38cda93ab483c99b842e938f53f44d349af88fe3f824c5cca9193925b6022820e925b16a45754895800e00641db8894922302bc05885c8921701dca5f48ffa73e3012368c6d12b421caa102c5ef0be60812390d77f0e41055e66c815691ef54b421748e1881605142784205840a231a460d1810ad2))) (q (ReplayFast.packedGroup 6 0x510c96944a9866658145618c652c322ef2234d5cb1625115ea248c4b17320d045f8440583661a3c4eb4397a0165fb20ecc1d90c550c0e07b94bd036a2c2a17bc42923ca08fc237933507626044a8e941085c30b8449980f915690b867e580f7130505161138628822b257c07e8b688207133482240a988864bfa04ac5f30bea03c2049c4a32ea501ee2d58095015201ec002814504221a5c3b6924b0e2a1b343ca895d0ade2a2c5568adf24520d1c92785e92e620c0a03dc103015216ac002809500f607c41108225043a0844049811515622a3c5718a9d0c1e17fc3c39624822b001404a821d276224b4054860b022a2a2c5568b4d0f21045610e8225044207c42d5807b012a02a40818093000a4ec4305892d15022cec8e397451521024e9de80930bea0b841cb40938432027c7b2800527623c748dc821106660cbc19a809301ce15745da93ff021a0e140a884af099a277c56e4103815216ac0028095143a2abc58b8b132b8e5d1454640a9800a287457780a9012a01ec19a84cb044a001408181c505ee002c00d810902290bde26582190c4617bca8594a0820746e42659661013617bc2f8933d0212006c0708f65065d02a604a807b0b5628741108225043a084400280a90206132c3db91b905ee598404d89290bde11a422e933d09520424142801b080a3b2410c42f7828a182c22b8a8b155a2a644bd834705ed115e2b78aa926de22143c04103800a2abc58b883716262a6c4a2860b09ca169c9d98b028153025403d81f1143a087400280a9106e0e8c30c40a9844a07c403d85ab06b2132c054809b08ae24a408188ff042e28b469b40a9867616ac03d8221044a08740544145962a15bc58640a9a372132c31185ef094e4c7474a81830809025603d8221044a08740028cdb08be46e404a833b028a132c93985ef267a500c02b80a913d110161ac8ca512190516002821d00f6336c112822108be19242d5809503e2101439a85d908ce11648dc833b05564e1410c85c90016006c00f880b2806015c0878dfb25e227b45e484af0a4e05140d888de8c9315741f593fe880b001440a409580f6336c10e8005012a101425784cd07d619242ae88158eda1a5e2fe8b228c931cd45358ae6880b001466d809500f6117c112821d0c4617b42ab8404895310b4324808e880b119c0e2810d080a4bc46c28852880b119c0e2810d260e045608e8852812b336c03d82210b56089410e800509961edc93984670bde17b43018459012a61fc1f983a5094e46e40e292210212006c0708219015e1f244d7851715d628bc202811515e110162fe936f1ac904561428d390152265a04ac51307963684254407b8b5628741108225043a001403d8aaf15862c5c2bb95f30c162c4c9d886370aae2bac4a285f50a7e14f42d483c7012a571c08a93cb08c22c0cac593b3036e2a6c3978af902a23d9437c41158aba0e14002894515a25414a7d89f4812b15741c28005128a4ec46fe923915a2541404a89f50d2e1f7403f83d91ab653e203dc21d00f6001408a85570aba14fc91883a926b2086208ac1fd0ae62ba203dc5ab0442089410e8815000a27dc4f18a7b0ae617640028b0d150e2aa41a3860d237208442d082ab28a608643cb800b0036007c64586cf021e0f1cb128303080a2a5c08a976506664e0c03d89ee94f700149898a9f157a29ec2ec85a12e06514a4fbc5770ade2af24f1cb0913c315cc0fe4815843a157410e8c8b04320aac11085d9043a16aca6d8c8b04320aac0598f65000a4ec45758221044a20542ab85ed0a7a188c1e189f713c20cec19996770aee32545958fcb1f09278625785f519163d9410c82ab013e4ec457591b90422278c37c833501ce59dc4f049e38aee2b144f18a931656509a4fbcb1515162ab40fe85a9068e339a4f0c5f5070a07c44f0804318b202340bd80f093c320544efc5ff290e492c2f486cd00f6277c4fb922913c1205656f8577156916ae10e85ab0aae17b429f87de8b5700142d58ae90ade2bb22d5c1f1143a088411280050b56118422f83151c0e176410c93bf0016007c40a95f32a1a18444c99277093a19ac2b98b4315f9127624e83b68b5708845a08f650b56336c15488ed0c2248bc93b880911fa26040d287b08b572d047b2801b2372001411081f1044a087466d92bf171216ac5744b89aa1a0aa45c483352d960d5a5c4c01b00160aa4265810f270a0ceca0182968b5717f400d800b02122e24235808f050a27b42d5807b13c116ae2d593b493db0a1403d89ec971315cc18a4b41800a28745a095a315dd2d065a0800503e20c3c31680052a1a184492287df0556077c0f0927717124c4c26588fd0a1a4e125c4c3cd09a24e246494b4199b6568c294950c943b00146df495d95522a1ca358b08906f287450d407b80f620dc4ae4a55801660ba515c00515dd286e0028ae8930b136c28748cb91ce615c40e48998f7e155a3e2c1e91f711ee62fd862b14aa3d123acc2cf068e5bca33fc0fb096a148432fc6c10e1e56520fec1fd0cbd105e07b81b5234507f65fe81fd082e28aa12cc23d222e48720fec25918de19fc29c81fd18ea180444c8b4128920b3c639861118a616849438bb3066a2614b258c5d245e1d64635467f98e2105c51582b30cfe2d0450d86d583661ee233fc417145609646378bb3047a1b5220bc4170666) (q (ReplayFast.packedGroup 6 0x2e5212ac333011a07e4ac0845f0412095423f8f3308c2212cb5d832da892236212acef1011a08247268b19172a0544279832f080606b46509355277d023604681e50aae157458785f30bea17b429f8e4d081a054448f84f283cb0cb412a419380e210cc0c9408d811a13ac0f245c1a43e27f42ec459b85224382275c40b0b823d042cd814f0b6a4efa0f2c1e51c0e0dc49df844d800e529437741e583ca0234230884b089a0b049df8455029e13ac27f84f0889b0ccc046833503ca118442585d9089a13ac9df82ab04664a84338d10d085d13ae0a793f710c511362328a15055a13c40a793be863f32ec5c941e5811a0cc403c8407002613ac15381e5001606440d68461277e0d4c9be42a7802617c419781ad0c7a11849be41e5acd60cc4009837f080e01e41fa83350bf20b3458c831f04a211840f28623089a0a9a31ac7f513e24b4a153c4af08be118427b937d09a224446fa85d901e60abc153444d8bfa18046b08a87161a0d1c55442a7a4ea0a9c17486bf238a113430589f10c6a2b3c5c3444d971a310436a89ca854f2bac4f88b0483cb10a422f8461289213dc3b4988f03c909462868e07277d0236194808c83cb567c93a8d04811b0ccc046840b2b02094403b86fd054e11840f242a78a1a4efa0f2c333066a023420586fd2b020944201807708be10ac21493bf2b0209440f281e30036002c03b86710bb213dc1bf8a7703560cc42fc810927e21a5c30982a7095e188434a927513590ede93a8988854f18a411687d2811b0ccc19a832506420ca427884f30bde11fc242808d085e118422f845508ca4c4474d83b7001600f438c82a71f52096c0d5827b099e214a046c333066a0ca427884f3090a113423f832125421194046800b0086118422f84550e320a9c12d827b099e34b40fe471989e617cc2f784f12aae190c4fc80af0a2d1136226845f07851c2e6288d3d036e277237ec00500251bee0028a8a8def17fc3008a7e8de703e407b8a7e83c354b4aa7818483bf46e403a82ab08a2086405a801b03c2077ca9c859d0bf218e4bdc46f1817602f484346db83ee3d120bbc03f01c205dc08446d19ace4ed235ac5f30aa612aa352c01f001a083a340d885106d19ee7228865213919b61688d2a8c330d1c58344e588020aac7a7411981ce366c08c44db945a136628187d5055a1912262c2a30fd1124643383ce889f00d49ec90f0879f60ec8ab436d9f1242840b28f08839b028c0d380950041070e29697b28327562453386b482834d4428741298b2a4762091c0090666023208cd6c509dd0376af8844e8183136c8f24037879e07f201ac12920d200d47028619025241a429781c5025241a40bf812920d200d43528e04806b04a483491e7006a0fc4961852f006e41cc26c40378a5e13444568624806b479c01b8035095a00e400280e4806b00dc0949069018214b487690eb23ce439406e83cd07d2119c8fb90ef21ce0dac92686f70de200140868f671af200d42bd946281bb43ac094906909ca18c40338f670012049408c4037825241a406090eb09ca06f401b8f67024a3f0c06e937500cd037687591e721ca00dc7b38491018204a4834852d21da146c1e683e921de439c1b5924d0dee1bec37887192c1a00d453684c4806f05740949069018214b487690eb23ce4394318803902e20fa422e8005205e43bc873819303e2493401b86f73002587434080d930822f2436d81408183479c0608f670c6200e41f4800521de439c0f880e5006e43ac3148c1a806f04a48348171205e43941b5805321d600dc768803100d623fca0a81cd24024c848768fc3249a037437e40e5821a042407284a4818304a483490eb024a3f0c272819d039100de0949069030204a483484e5006e381406081c30a5e43aca2e81310cf63d9a060c0371c0a013421690e5025241a40c3819b0342067c0ce902f21da438c7e1806d02463d9c93e817d21be107421580c1051a43a41b684350cda3a2a01bc12920d254b401b880107e2001422e90eb0da204348fd8f67024a3f0a36dc4dd21d11a967b38123023e3f0a30cd0eb28ba04c49908f668b571bcc30c411982323f0a094c5ab1c0a1a947e18129024243ac9618f668d4b16ac702931d1ece04bc87584e5023a0024475464d800a043230cc66325a916ae02e81b1025a3d9c98e8f6a89cb034406b82368953184460593570c850eb630783470b4e2c1a1b7c00515b50af679997af0041085e10b87de83e7264c0e441d183d211f2019c33b000a541410195fd0d4a4ec4ad7855d247217b41c283ad06664cdc30c810d0066189431184af03a207cc1ac82bd18e235e48858f7f1f060f648f38d9e857b0d64002810d057a0dbc2548577165512a67c28f7f0b9a32541ec8f6f045a367a1b7c5771f962fec55a8bb116561b6c4c142bd86b2043415e8bed0fc2463a15ec3591f3e3e0c2d385a30e16258c575890317e507ce62487df013e0af4b2741d183121d746244033867648e4086855d266e4ec4131854709aa27fc25491a521ae3e6c029986d100613946bc92d300662c4403781d11e3e07cc06c836f0c9912a61c282630006581425485770b551866101855d2bfa0e14ad785ed24720cec00293b1021a3c6426886232b8e18649eb94628c333e6c00189c68a3329c47d4851880b714e402d45abad66481a272cd7928c6) (ReplayFast.packedGroup 6 0x17b420c92310c4a001422d846d044e025416e95bb2b460874a38929b309656ccc2282e1066a3a340c38435089a398472a8d8d1c3a2494712444d88aa2034226445587b20f7c8c84435a166398c093900c85c3043419e8355166a02d44018f9685bb56cc06f855d0aaa17b43128467000a089c2ec804b12224a6422d97e3012a48c423084193066185415381bd0a8e172c28d984505ba0b841b6c3350fc10b8608681af132a0b8433581bb06da0f441ef8e5485c304341708029101a369216ed1851c7e068c4068efc812b56cc06f855d0aaa17b43128467000a089c2ec845b246214ccc1981e9054e118402582dd2eda025216ec5a12fc60b7421a93c72c362dca21acaeb07f62bec5528ab9086a2a0a16ec2dd14fa2b4c5508ab3086b0d1c0d142dd96a6180465e82cf0d7e32b46fc860d2976194204ac0df0aba119c2aa85ed0c4a001416e801508da089c2ec85a1246214cc0f4825108c2012cad18bb906aa069404a80f308aa10d45648a3704b22f0222ac623095e10d41fd8ae505da1b1c38a8455148209645e34455a67e0e1c0fe443595d62f5c67b940719950b7606f855d0aaa17b43128005044e1764918853f0a7a17d415381bd00964b741049531212202946c181ae81bf10d400282a708ce094423081bd00965a2c16e81f108aa0cec298830f08ea38c484784c5024e3e847f3855d0aaa037c0228c5888eb0cec51a84c51f42155429e859f08e9131644080e711be061444e98450ab911560258461086a5d7c22a445787b23e1a22ac2a708c2012cb45845519b638c222ac2dd08c2012cb458435000a119c0de845508ae21d41e390a909230f640fe4457821a518c7ab4455809611841288467000a0b74b4581bd025a04cc0fe83df07b2115443a8531078e46449f48f8c88ab043426a8f94889b3c2c2b28ed485bb336c153846100965a2c21a800508ce09440de8e37212a459c80a94c9025a45ac7be8fa105ba037c2ae855525ba23642cf42dd9b423a1c77b85311f420f1c8ae82dd083e316a21ac04b28911036a248aeb08ae4ae45f843b7800a178a196d7f90aad0a9e233855123ce1572128c4670a5209442848e072a1a012c19687a284a314a402592f3054e18dc31493ff044e0942153c04b25e606b40d397470a524ef400295052b020edc48882a70bb23e7419e85f5065d0a9e31493bd00961184a829581000a06f40d381ad067a0cbc2fa8557054e15521dbd3bd00965414ac080051bfa21d497980a3034e06b40c8833c854f0444a2b89ff1ef1094648885d883b7045454641bd8a5e14b4025846108ce5a2c12881bd033e0edc73e82ad26e20cfc0ed928f054e07a40d8804b081a0cdc1998435089a58144658868889b07c43039168886b213c3d3887f30ae1fe2206d449080707c43f487c1120e22d440b88e6876f06f40cf85d9053e0d5c19a9490837b076c10183b708ce46840de8005067906f6153804b037a18dc323944911b22ee21dbc1db08ce4684a2b83b708b6012c19a83331d92070436a8eb5033a0cbc91189fa876f0a9cab881da854f012c0ed852f08b65434153862908ce14b47ce85d92f562444bf1822b0aaa144ca4883350fc20c9687b804f809e07f2153c5ed0a5e188a0edc1db0a5e4ffa12ad15322a20f5c7154251a1ba3b8a0f2c53d0ab5076e66d81db01a6012c233845b0bae14b44bb85570aba17d42f6853f0a26190431b88d91d9228e475a89f9065e086424840a5814a029c2e441db8bb2012ca2481db0b6e16e402581e5066a0604516833b23b207c426241e588da076c0e08509033e4ff432241db88ce012c31b846d12220702025c4611cde012a095cd19136a182c67d8c2d2ed22f6a027c43507c20f5c8c0404b83b61764c45846d18fa061c476853b2762119cab083c928de07942ce94132ba251c419a8325065209442fc8255089a46e402586212ec1012e30a8eab0bb2168423385470b96146c314949f0a6208ac0d882a7076e07f4025812b200d012ec258403081a10d4027804a886b5c14722404f809e5d5a206ce2907aa388a027c28d017a013c93f864f00fe0ae44a9974d136d100e20183d5087239aa201ce59086a39521dbc1fd06ff0dfc78883d71b210dfe1ea83e11b150a9e87b82a706fe100c1db8e648807612c0fe8403228e467420690568807607c1ec8e0f1cbe389c14a8402889b23b4309440d851a100e05e873e876f3064406437f9e1a159476b42a7a0ba45348d58f15221e40448d280bd08661d3a12ac53b03ca16749d89413064a076c23388ed2ba209442fc827b0c250946bcd93e483cb076c2ec988b08da31f429d87c90aaa119c07487a92f8a02a493441db88ce076c29d93b10aaa03a43d49471118e3e642d9922b243e1cf20edc5d727b902360ed8f98809302c404e80af03423ad4ab64041866a00ee0468331066600ec20584eb03ca179c3528a89080500ee206845506fe0234199833104aa1a9492f83f509ee113436a825126220a9c96387430d2e011402080490076118422f85c1076e0cbc31182cd095e483c31a84cf1e7a49d4929893c899f49d49298aba876f118422f931109ee483c267959f1a5a227c1db46d583ae560222ac40d06660954226808d06621a942308455080611fc1288140881b0234199833104aa1a9400996470807117c5bf8a13085d095612a94e12cce)))) (q (q (ReplayFast.packedGroup 6 0x17b441e8168823300140a4804b01721754a5b8503061e054c08c82ab09aa05cc9f880ef23ce21c20a9c005061e02e402585d50a06054c0b9811987e204644404173813a135439e93c527e2069448f86df047d054e002830f02920494a5b80ef02a65a7405a4153800a0c3c0a4804b0172175428184d90b7a17bc276891f0956434426a4149824a52dc2818c0b0faa191c00285ef09da5f341bc81a5061e113c0ff82a92ba631ea092c503087e1114163404b8a0602e42ea9841024a052440283db0096193426381530e79012e092804b08fe1932025c149107a0494195804b0c2217e2025c1730292140c1988125017252dc1b880ef0b7a26342ea92c33082024c0258109086a002c44941738a06052441e87d50c8e17bcbe694310b31052609285030292118422981690bde5f340b98647034a0c8c089417381720524281846108a605a42f784ed123e117407580050baa049496193930b660aac26a830f086a08ba0b4c4d90b861f520a4c12502d21f542228149130105a628185ef09da00146d095768293140c32284d90faa06943d885c2824b04942f78148824b04940a4c1792f9904962818645024a06940a48e8c824b140c322833526820ce409241578f9a2732092c4d90172140c2788c7b090a1754961833b024a1f342309576824b1f54149844509b252dc28185eb11c211cc0819002817352dc2818125017206fc0b897cd09e217bc26c815709b502e609280050a066104297927a810302e4040805e82731c5c24b4125a96e140c092852f2089049609287cd0a06001409c819f02e61f540b485ef09da004c1bc835705520c3c9ec803482e704e40cf8005024a52dc2db82ad177228e4066900282d3067c00287cd2892140c3ea85ef09da5f340099431268251641ab80b3061e07040b9833b1df2295a09cc005024a1f34a5b85030c8a191c2f785b70b7213b4be68a2d00264cc400e84610829049609c94b70a0605a4ad186450c8e17bc2d084ed2f9a0fd41bc80e7033603541868d510a5e0bbc18580350aca3ddc7f2812522bd0c2ec31944916e62e6ca1d954085df568c66d416981aa067ca5b850305de0c2c156844b02d20d5a177c19f03821f542f781752f9905a6abe81c08273140c021813901a60bbc19994590c8e0a8419d95f9081904e60218503027213c4276819b0bde191474684d90faa50c40a49347219d04e628181391816191c3ea85ef2f9a0de4002830f0bc605a40668eb50552113a0b4c50302721f542f797cd1816001418780e702d105ce0b992ee8bc702ccafc814921f904e602194b70a06112c09c8a2d0b860f6c29d840d234203342ad8833099a50022e7c9711261156e0029002881b52dc2818eb506164c2cbe64139889613642de85ef2f9a04e419d83332662007401984148273112c04f84d90bde5f3428195bb0b7a0de42f682ab055a02bc2d083f50ab64964abf81390292070209cc139000a010c0d8830f0ab251240f4840d079e14e42c496d30ea61d5c3a6923b0dda173c55792cb1759173e997940b1495156e00294b70a06101c0ba833d2cce247ca98855a8b8315d42bc8c708b670f6c23085c28a0342bc85383d31be1133e26784af24d61402267c4cb000a2bbc2658501036a58142659261099607a442b84ce8aa332f45bb45018996131c68244eb996a1a3cafd416f8d1e05ba267d7271a190c7e18f8a0e898b14dc0b144758c021db222dc41d0d111156020939c889b03942f99516886b11fc27793f1151258b2153d4ff08fe4fc40bb97de84a31604ae041bd87462edc263804501c9012e26a85d48087119c153804308c20b8427685030086118417082a709e613b4726804b037a039c128801f003a003429e88751e4621442aa8331064e3ab450c85290c2618a411587d284a3010c23082e11c9a0a9c27685050a0232843d185d9055611b4279804b04a20b768f394570ab90946391800504a208ca153d603054d046e2ae85550a7a54c2025c2dd0086012c2308f3f037a119c22d86371ebe0b842768e7909e614a408d817927fe18a4115885285c311fc9f242dd8086012c2308f3f066a140c22d9542854f1184025957684a354c40a8833c81bf2524176409581fa1dda021c251037a037c02184c90a61010e0218557012a119c23084e505ba10d417082a704a206f4002844d03fa0f642b28d9885bb010c2ab84e508ce02540de82a708c211d421a82e103fa0f64b5385650ac20b740908ddc886b118404a80df054e119c0de8455013610d223ad227023910d6913811d035d0b8623081bd08ce037c153983308aa026c1708095244e047421a4455812a119c1288461037a0014226cfa10a610b8615380df08ce60cc2308095037a026c6d18f55244e0474226404388c2025406f84672462489c08e809501be48c423085f508ce17b49bb80430a7a0ecc92b853f0c2a0a9c0de81af05c200a493784550aca15846cc95851b5911562a385cb0ffd11360938f2885c306f4153846724ae0b8421ac4191bfe37a220cc12d0b9d0b862a381bd08c2119c15380df0c2a0254918853d076617d42f69377008606bc2e582e1025a0f64406871a85c306f42308467054e037c29f8095246214f41d981af0aca158416e81211bba56146f942dd9b9256146d9409581be1854153846704a211840de804b0a8e172c2ae85553066) (q (ReplayFast.packedGroup 6 0xe4764930f019a039402183a920c1039619b833b009e03340238da1076a118460e92310b2d03362648d2c818f0cdc19d81c52bf2013c02284c9018e068435591e51ff5031e19d80d50381014e19d81c5066e57e4027809b0089013e0cb83c2808b0cec0e2804f08c2011402780c70b420cec19980530072071402183370a5e541c3f385f30b3a08ec13c86890255031e19d81c5008600e419b85970be614bc3f3405380720114027833b038a16c423080cc809f013c019804f008a014c18a82150676071419b852f018e479c66d91710bcd033619d81c5009600e47648333066e4f7487e85c50a561f9a029c33b1d920cccbc58045007257e40e283370a5e1a7c02980c723ce336c39640c781ca022c2174053a826565a027c33b2e11011601c978506763b240e28333008a013cbc58053012e336c5df84250a5e095204bd2b1019a37d40334053867657e40e28333066e1f9c04b852b19621cf40a6869c809f011401c833b038a146c76495f9066e098c0258097009e014c8dc8cdb04f209dc118404f80720cec76481c50666013c2ca852d21f9025ea9284131b4212aa029c62d0b0a17b42cc88c719b618ec31c821522c6455c894916f00a60a440378439033213f439287292552025c12280b71d6a0c4a027c33b066e29240e2807900723b24afc83330292031c9b486430c8a164429580e3094d011603c803906763b24afc81c5066617bc23f848109065ed4022804f018e052651c8c66818f01e44769881175d013e23f97b50bde01e41268595123643f432183ab0a563a4c43c4045890217cc01c833b1d92071423095bf049a246c1d5852f095a4ac40a481fc80730cec0e2852f00720cec02284a70902120c0e2852d2922028c73f4045818e00e419d8ec92bf2071419b81b1008a039429691e70a2652440cf819d06760cdc0228109002a03946d0841b06664bd413e82033022118428283370676011408480e50406604420e94912256488c6d0833304f219dc18c8401009e189a0cec33b066e011407291e7021200541c280f304fa07a40de84670a0a1314a24819c898b0ccc19d83372cc2180c39f8cbf15d6131438c419d86660cdc3b496050c56464c0ce4505a08a156a0cecaf90dde2a6a063c33b038a0ccca83403986763b24afc81c506660cdc3698039294a1cf42828a770a5628c414293f504c2006c93d4039833a031c19d8ec9038a0cdc297852d01ca12b4a48800b001a00e45e885eb25e2606a2f5c33304c238420cec0c706760cccafc8ec90da607140d8852f0a5a52440ce819f0e121c0c8f287090bd5189e3f088588bd70ceca48851323ce0ccc19b86fd046a09dc162981b083a0ea41d5804f0c46336a027c0a30bde180c253810901b2336c82286770e7e17ac3f0804e8bd717ac89e83ff0e9e07f444286268bd717ac38c874f8ade15cc638470386765244051851323ce0ccc19b81dd050a0b14110981b0c520ea41d5874f0bde1c0c253474f991a1cb65df842504a91c268f3838507460e94233833b2922028c19983370dfa1c24822809b2cc203cc301872d0e7f25cc4db893913662adc4b3472d8e3217f4afa872d175630d48d18aac8e5b1cb44ed8b15173a55e45fb472d97b24a4a38ccb7115d2343ca558c268e130cdc384871799b608d2384c22113f61c0e084801b05391bf614281dd04651bbe8d18aee818f0cec0e286ef018e3a0c7d289d08ddf0cec3778cdb0502071422e96e88ddf0cec0e28337099210b425680e517a205f2369ceb525fa034c4e246bd9e8a1ee4b1c46b3800a2b9a347d3ed17cd19ae66f857530e5196615088268cab264c95a46518c22495212fc25f14422462326c02b263d18d62fe862b02c61b24c41461f81f61dda309d7dd2891057eb54815f243917ae82e91ab23624694a9087032515179e66d916a85970ea41659597008a03922f1d6790829177e79f833c8bab1b4c4bb45bd8f12074691d8775197a074430d45b38bf616263c4857192ee48ecb3445038082292416583a906ed039607284ac84e715f413995c48a0321d45a244db9692336226cd4770a4113563358500893b412495d445588aa50da1bac37509390d86058836082b7012c0ad44b18096490a24bc041119d070e06a81c285b7181c16d4453963212c2210c7212fa51036a70861e87b708ac4d4436181660d8219cc26b14450cae30093b4861f17fc9da430d8d5a3e6411d91b686170d142ef42e18c1257ac1a381e905c10bbea5993b085c311f432a42dd81fa56f4bb58776858f18043c4877724760e144d882ec811b02349d842ad8b524012155c6570e121d048d783890a661082139c5a7245908fe06882dc845f15d40ffc61b0ee61de43568657037f46dc32c96b483372fa431b4179959a21843b741698f0634e439684f7260216220b2c6b303de0acc139860124220bb40b2970a82af4814a748fb282934c5cb63412587864cdc29e8554823337541e88dd6817336241e88d8a809752dc281812502321844ad195bb009611b446881a502ad012e28181192b4602e42ea84cd0c220494075816900960c8c746404b8232140c05c812501d613c402594b72b76175426695a302d202d406597cd01a22cfc0a486111642456c419818505c21ea418a8f3d035e05ce2b98577139d05a60d286bd3035054e50789f5149615c44954149824a) (ReplayFast.packedGroup 6 0x308c67980050d2e46a21d0c00500860c3c63f8ab917fe31dc30091a8861f5cfc12a830f186d0bfe16882fe861f010c68f800515f24a1433f8cd510ae5a8426781e90be65cdc65f4255808600149398255154a2b9c56b81b9061d0956300804324e6095466391a9182d09560218623095e0eb4b71852119e5000e20983a119f20014a8d800304aa2bca001d51b00062f7c12ac60704f222ea001d51b219207a44bb825500060efa1d0c549082600142628af717c231c41d081f70c0e186c3b986c107c64b2a262c45f098a010c0028ab918ee181c6de899b18bd104e20985050a930c5422f852baa36348a282c4130a0a31c430383a10db5141619a84c588be00140218ab918ee261c9e989f318bd104e1998cf905370a6ca2441cb83961314531841289fb32f4a884413898a0ed4209857b2e6a2232262ccfd076633ea0e5ccfd0766072c67d44b79f3208ec9d881e9239d10d629d9363283e5492117c8e5236d072e1da8a4f045e072c21a422f92ee07a41179448886b30cc5be85750c120acc042422f886a2cc4b9a822e886b15d4a41442583f214ec9b1802d07420372209c575077f3d1c5be43b5800a2b921d9c3b3076a308c0028ae50c22598466286110cfe33ca1dac3b3000a5bdc55c43b3ae3607f21d6c0fb0cbd09ae133826b21810ce6b29841484d33b6c70a8269218d0cde21483b286430f7c0fe43199c26396c2b48e6c81cb2b9cbc480e4862745bc2b291608543110c25b42918c02503213cc5b1011909de2a596150642301a138cad1128a01fc4fa424d8a9204320bdcc87145105360a686f11d8901be1df81fc80db0ea42ae93631b7a3bc421a837680d718dc4a3406980da1dcc034806b00de18242ba861a80df01ac126887b000a1fc419993ef0f9501ae41a806d0f2a1dcc0bd806910f61854304861b00d60d1ca2985a10ac601bc7cc91b919b600d2037c06900da1dcc304861b0d9a27942b1969b00dd01ae034806d0ee6182430d817b13ca15e4138806b1202225c12ac8ed058a0a6a035c24d066601a40bd825500d61fac3eb845f053509560bd806904aa001414d845f0ff901ae034806d0ee6182430d806b08f909c6034806d0ee627940bd800511f22bb4bc289770fc601ae0f4806a80df0014407406b80d601bc13c41e3ac0611520bdd44900d101b6329806990f609dc0bd8069000a1f1a034c17b00d209dc036806b036603dc0b3868d247652f43e5417b800a201c03481b302f601b403580f702ce1a34348923b0dd652f4176883b06725a620bdc17b00d201b4035806f036603dc0f1827102ce1a3491d94bd1086010c41f4279a63632f213bc06d00de0cdc13b93af100d09de199885a84ab001440f417b800a201a034c7b311ae0954034412985660eb2044c0fb0eb101c607d8cc680d30cd4044806900da01c4035835910f604a44358823068e05ea094c069011221ec1ac806d00e201ac0948849068205ee825817b1df904a6034808910f60d6403883451ae201b40379418811301b404484f7025209dc4268829258a4b5c9704277811213dc094827717a6208c0dc882e84ef01b4037860b2f5904a603480890cca23c4435889100da01ac1ac884906823a940c081b9203d0226035806f011204a413b817b1dc909de034827711ba01b4037860b10b65e8c43d427786f204a4034827704f201bc8968561225d09de034835882530224034833b00d6475c09492c906f205ec148827704f23b4c2b48efa84f318bc448886b0682212213bc7e11e09091e1bc844e81130cec044812901120cec8eb806d00d6091cc01800b04f210aca014247848e17647da424780da01ac13c41e380d601bc13b4089a54a0cec036806f0302406c2159843018a3cdc0968dce80d30cec30881e3062601a46058089254a091c95285b11f6902262ca8bca80d30c4c0f1967906761844036806f06320ed4922903900d201bc0369039254a001472e85910302228480d903706c621349d787f680d3001432d85a100da01bc6ae92a500d2104c28696b10302022480d80b51aa20a841bc902d206e40ec1b185672932221a209d6eb312248321dac1e306760c4c18c863f00de01b4820806d00de0de481d8561207d0c66b3c86111796165492281ad30be608a189c1e31422568cadd81a506ad078e19d831302f601c4036806f207a0cec18c923503c6475c81a861100da01c434c90550aca416a18cc33b06261844002806d00e201bc9228319207a412c5e595b9246e39740eb8181114240ac812904306c61f443fb81ef2ba2220a18cc33b02f60c4e308807100d601bc7708eab17960c4cad1924509d248dcbb8431380d601c40378ee128623aaa148ced91e2e15a47874255800a095213cce9f1d62158c7574255900e0cd413c88b904aa0cd442d425584aa09f6079809a84f3201c07d825510b509de137972f265d09569f09574849b001442d880700da01bc9d74245800a2a8a118c33b147d0856a5e94c12bad068631891e7095506769938ae68333266460881b7196d065e66d81c5212a25bca8d8ca2829b02fc9cc412b8b32543c2ce40e585ce2b9a029d57b194e014a066c1f11191031e04f92e480a7371c0998fb6809f12fc7e840458de6254407d892e80730cec0e283372bf2013c02284c92a1a0cec0e283372bf2013c02284c90666031cb9980532562))) (q (ReplayFast.packedGroup 6 0x4cc09f86830d0e1cdc32785831c5237c4722814d0ea904ce6e58dd9025e3652098c133101a00a43fa8d55025a04c442a872f135904ce73381330aa1100e7808e43101a462a1dbc72306d70d6407497da855b309468082ad1a0d0cae466986b01710baeb33840c857b17647798642855b182c15640a5b116029214fc33b002909fe07e849c84ef43d44604259a316147484e41e584b207946634259800a09640f28ae684b3381c39c80050c2223347af950d095e0b3c12c84d108d601a403981f110ba4c14454880326523e5c20f802884b30b3ca8684af04b207a42ae83852dad0966167950d095e18b417386c70e2a0794175933f195e0e1c00141e583720cac0dc8005276a17fc56a410b819a005402180050dee042c57391a914f1078e59b8b870cfe2d92085c10b035303ec076410b800a1bdc66391a9165903b692985e928110336046944916ee03b406683850aba07a400a80052b8e0234a24936b15dd03b600a80052b8e0234a248043198e086c5708a4b19d2307c2ab82cf0a7253b43b685f30bda0bfcbe88691179e0cd40f1803b09e6269c5d1968e819b005400295c7011a512408582cf01da5dcc4da833514ae0334689410b800a0234a248aee81db0b3cbb9808d289217b42ab89b503d20cd465e86bf256e295c689810b1859033629c82ff17b502e646680b51772176414f864280d32ed424380b480a30e740f2401588720234002804300a203b403496a108b211ac43a85d90a6610542d081a9000e005405181c9017203cc0848335019a21a43f4890704b220720d4c0ed00d21764b50923708d62fa4b508dfd031a0eda034c0510872023402188752aee01a423f84f309ae11fc0029415267a129c1b5956e80d303b421c80432f2e03442ec85b900d2155c29f889280d3010c076843919265e5c068809d013201a443a80511bfa4ef448d81a90bf2154c0fe84d7195106a658c8e8c81db01a402188cd0153175c06b86430c8206b414f80a9294a1442064c27f019251e42ae40b980e65294a248075030a100a028c0690086188c02880b90aae1574251930518a62d2c2db80ed1942156c64440ed80d2188c028804301721574251930518a616dc2ab853f10ea10e40469865075e0af419a92732f2e027432840b980d2188c43a94df24e610e402180b9075e128ca2893051c0e54c462996bd01da237a05cc0430aaa167c04c82272f2d014602180690c4649cca6f8439000a0cf4ba08051181e48cc05b80b90592104a0c6cc5909ea2ee205cc04304ee5e5a05bc3af10ea010ca2882270ff62c62028c069000a0cf4ba080430c4621d4939915b29be10e404685550aba34242f986b5148e4ba43c684e50456089c910962f01b213d4bcb94651d5202dc2a581fd038a135412f818d017206a4028914b2272099c78840519ca20f4c02880311b2102e605c83d907a2159470440b98b22166413380b907be3c1a2ccd14507be388a2c8ce1b07be44ca2a5c1c503fa2e5c26a825f0a0644dc78782672291140e1ec83d11c9d10e604680051b7a140c19e4069811a17b4b50807d10ea15542ab83c7070a10e42a585d9044e01a22a5c611289216840f480050a9632ac6898eeb0e0a1c9a2a5d28517064dac57c44398bda21d42ab855500fa023400294a52a620dae2ed85de854b155c02182290ce909de068889280a301441e9843906d6387c90481d30b2106a687f91071c25023604696152c064d8c1d486d90a9658546039431054a1cf413b9356811b00142a5808d27621efc086408dac2a580c2d896150a76622c9d885550b3202344769531085210fcab98ca1035203a22ccd1e50aa9086e0f480052e5a2b82034c21b0bae113a000c06900011646034864a8af701a4976456780d219ca27fc06924fd1146228863f09fd15460988f5c8a0f2b9c9a18bd28a0b141c28c44c5a836010cb2644b189623434300878924764ec40f485508963345452b816503de26d4a77833517b50f6e7598389146506d62eb8c0a811718b4001857316da022c5278535000a2b94083c1ef298632f2045c62d020e0f6c30884c50962022c2d88e5d035a302a045c33b1356141419d842d07b61414045862d020e118426284b11326027400183cd22b6019c26a81b5036630c2282c62d020e0f6c19d8461098a12c42ad89930162000c00285050af6159c2c88a090716331c60b81b70ae61b422c8c005067615ec08645678c5a159c001457b885e292420d4567937a267c2b98c9e8ab706940d395a28a9315cc54245058c5a000c67b857328991316039807903e25254471944d085d12c6316810724820f6e31684c5077e1844a95862d020e11b4258833b0a8e000c26283cd07621844ad195bb18164e4c31194df306614bc1998a6f04c20014086862d00060f6c4d58f3d2d9e023c119800b1ec909866be88fd04c113163168003079a131484296ca898b18443118ea906663a32209c4712f66578a1dfccfd00060f34b5d40ef81de315a1d0c1b31355041e083800515ee000c1d08cd307162e0416784b92dad041e1d08cc5000612e408343a1874233e4001857d19fa18443118003079a33cc61181b90eca0acc6268333149d0e868428cfc8397543467e400399fa072c00183a11a5231c4b318d1d0c22001457b8c352e3619fc66943a199fa072c00183a1062a33ec30892732cc2) (q (ReplayFast.packedGroup 6 0x3cccbc7810d039a42f4b6d406980ae06b40d380b101464ef4391804304f6560405289111de22c3c2ec819100d20cf46de84d0814b015c13d804308e2081cbff409187fe0c6202fc2770fb1015e02b80690122029402b87230122117c06483cd00be01a430a85470b96089c11486250bda15541f28e2f22c6203477a4091812260cc02f93bd00ae0b0410c806905921c8c02184d11bfa019c14980b7263a4a6439996ca816f38e480482270aba128c0d783ff08324652048c057059201a404882270c4a17b4021952709a201f4238409180861574a93956509a1017e9de80570582086403482c90e46185402185470b96017c04885570aba17cc8fc81c51f7a07cc19a8181033e5f3c05280b68123015c03482270c4a17b42aa83eb00ae01a402f82270c4a17bc1648043012213bc0ba959a8123015c03482270c4a17b4021809100fa1342078c19f2eb5024602b822729be08a49de82c104321c8c30a80430a8e172c064809106b202de3f080b68123015c034805f00860cd492d4069828a4ffa02fc09100ae01a405d975b034a028c1ac82c10b7e244c9de80050e46010c02f8dfd10ea246c58c802101e201b4103405f812201a402f40bb8e46010c099950c80d3015c16082c9277a001439180430f6e117c94d80bb29be1844af1950d0e7219041138f9d045a12bcac098650b4215740858385074e079460a811b1d1a22c42ad8bb500d20954644910301e61c4c24e874d15d61c9c550411baa1a063419a81f12cee06ba05dc7b700ae5d6c1ac80a3034a2ed4324800500ae089c31280d9217902961f5855c8123015c052822727fe15741f58723277a015c0528227276256047ce85f50aba4ffc11695a30582086416486150086151c2e584d11bfa128c1d4809101d24f1405b87e1065e039c0fe8293077a06bc1ec83fe816f0ef405d40a58086189431485ed0aaa029405b40bb81760a4c13b8ce681771cec20140b787d61342049c0931a85029602b86250bda155c11485550c52010c26584a300fa2204b65929880bf010c268405780ae017c1f8823e80bf015c02f83e70bb21114092405f80ae176402f9603014a02ecabb85b1016d02ee02b805f014a01e4021842909a24ef400287231bfa246c03684aa816f010cbcb976501d1029622f83eb1a41017e02b93bd2f92188425780050bb2111439186150086151c2e580b70aba15549b196a303d217cc29e814b079a117c265984500be0cd421080bb014a5f8c08d8131027e1f8420180fb168d04c63f98130827f0014021813f03162b9c1568bd2831717fc0028cbf145e5b0209fd4bb281102ee391833500ae132c22f8043000a12bc30a903302160c3c07981e5182a1274551405f8296015c265846b0bb24ef4be480b726c604fc2aa85f50be60014b51855d0c42043402f976d035e07c48488bb90ab603c202fc00500ae052c265810d0e4602dc2ae845f308a0f342ec9363027e1b5422286150086151c2e597e31222172494c828700be062c60a8cc7037206bc05d871a831702dc9b1855d0bb2015c09f814b079a132c391845f308a1114bf18911253217241438005021a017c02186d50c2a151c2e581af017600a438d97ef1b010536bf7926a80bf0014086804300ae12bc30a85470b9604c44ca81af28d2160c39b86e10d72198c15c805f0722367c07d8ae6829702dcb5193630aaa015c2ec87230086134400a80a52f72167c21b9796826330541c88cc6816f015c1f580050e46010cbe48621026214ec9d88e6f268e5f6c3df982b09a21ccc05b413fa56a1954488413180ae0fac2ec84450e46010c09893590b9204ce00a84d08263015c1f580430752134202bc5d9088a1c8c02185cb27fe188c314950d045617bc2f685550f1e144c02b86d52fc62444bdc85c9123e4a640e48287026204ccbcb98551e3104ce30a8547079a243402985830e921cdc37a86b9017604ccac48e97024e361a099cebf20263b0205dc5830e6e1ae440680bb1bbe3784a34943481771ae40c595890176389461e8e228263188c2f685550a2618a49ff822b0bb2543402b89112532612c02197b90392247c22297e30e461e3c10e86150a8e172c4b090f72af604c41e6880d1c4e37b472f81931cad04c62ec950d00ae244494c80432f72072431493ff043a1114bf1822b0c4617b42aa851321ee00142f7979730aa0db4086885280af188c2f685550a261c8c3c786292a1a176405293ff0412087411581e9277a001402187c900ae04cc09f80f3263a39c4070801d0262506c5a2873d2f2e5af4bb28053064a052c51782ed0d8e1cd41bf896114d605321bfc4bf06fe0536bab8a5100fe26b20a5cc1907aa0f8472c413f80ae188c2f687c92a1a176405293ff0c5208ac021814b283604fa0a5c0570c4617b43e486292a1a176405293ff0456010c09f81330c524ffc11586230bda1554289804300ae3c6460c93bd0bb21c8c5b087c90f1e17bca8680a5043a2e549ed93bf066a052c0e28e6710aa26b45e289b6827f5b2cb5e929910a504ce02b81fc82631c8c06c8b6080af188c2f687c92a1a176405293ff000a0f3422f87b7270a2ed41db81870296015c06cc3350219015e18880d90c4617b42aa85130e461e3c31486030be217bc9ff8209043a08aca8680050bb2168430a80430a8e172c078929b023e015cad381312a8e) (ReplayFast.packedGroup 6 0x17ec11781e50c1217ec06d87850c12186c22f87da81b7185406d422f8d1207a4002936b1619086e0028b0c83cb086c0f2822983fa15e47a341e5800a0d1c0f2951b08ce273ca558aec84371824a8d8f470af207f410d868903d208a4a7986e50d8232f489d86b2845300149e3936e84370d1c0f292652c46117c67542098d7e1b048e286e5252218ca0f5d2e70b9a40120f2c57506b5078e09b83ad0cf10756ac2801f078507362fe862b0d92492c36692bb068e5f84090924e839354cc60a419381ee32fa0c0c6012e8905d629c82fe827352f4a9b804e8223252c07e8a78810717f4908800515d64b440028aeb001e4aec0f1402da8920324041802d001e0014a8d811111d206042d884e08223020c01680c92a365cac0ba8111032604e4259888919c2268493c82b3066629120dfd51b12b20c24a41893e8327020ca8d944682eb0324041802d001e00142c581750303546c5738cc7170a34c44e180fd0aea523a0bac61502ea060418493d30cd506060ba951b2e5622320bad51b15b62a5c543936f155212ccb14408392ee07a49eb81930106095c064800f0a765a0421d81f90d11020e30a802d0316001429d800f3116020c7cc93470b764ec419685552c0607a41c283331632181c2fc8f4308f6577c21a959f0c3a1dcc3878181092607340df4083a76207a4002818b02ea00b430a959f0c0e5f0404141758c0e03241278615005a14ec2fd897703d21554a0f838529ae290c0ba817903a90696104897681930cd4064419f81a208ca064c02d2a36067cb9580c8833f25dc9eb81e9032700b4002877d29de07aa09cc1390aea34c209cc615096619ac4644111801e162a041d1bd15d900b6016833b02225f5c09c808311a904e604193332892020c025847d084a247408a4111866a00b2041c00f1012012ca2485b108c219042a0850908da1462016c02d289204e4002833d001e1e7ca6680831f8a1912041d449005a04e4002833d001e1e7ca668082805b1a240f48005027200b408886bd000a010c2ba8aec8223546ca24868903d200142fd89ef155224fc5659023055e0acc4768aec805b1a240f485fb0326067c01686090221067e34481e9116e546c5b84193aa361a240f485fb03264dac5b141938d1207a42fd804303261ee430b878903a215d45b34193a5821a220c0cc152976124a0a9c45d112904e6025800f289204e472e8809292a16c4320850905b211842af809f14e104e65318422801f04e4046800f000a180c0a980432f822bb20a9c139011a003c3018f45000a62142bc8467062904e60078192822b1704aa8400f801e060425d819f001d04464bb81e90b7a00b6ade8952801f06940e493b10c220234025800f034a072402197d103020014ae381e9040600b49b18425070a0bc419a823b0e2211a408a8abf104a0b3c117402d811a072400786110406012c0d297d1030200142f6936328020e1401683350222228c4da80fd0052604c0a9400f839217b4a0f808d03920694308804b2fa206044ff80fb276207a4007813883931844046804b2fa2180c5bb87ef1a1906963089449000a2bbc308944916ee1844a24808d00965f4400295c7059e07220c0c611199e069404681810086001430895c70c06512460a897703d206fc3c4923b0aea569457641cda83e17020dfc61b0ee61de435686570f72279c0df8aec834b06042f695ae8303023402580050c22571c30181812fa22b845b495ff19c5060600286112b8e180c9d1951b16c631847a3808d0c22119c335408d811a06040cfc0050c22571c9d2418da6c65122046c0050c22571c04681cd031a067c0d28d130c22168c2f68d0d283e07f42bb94a2834b06940cf81e5011a07340c681930c22344c30882cf2e72295cb259604833f079404681cd032618442f6821b198e33b40cf804119c62f3c1149645149508a630880052b8e58147968c148437064cb7081e4839b07340f2c61116ed07360c982cf0c22060400295c70bda333c65581e5070a0e3468681cd091e15643c481e92d21079616796d6811b064c3088181000a571cbe8808d199e2ddc16781cd09261c5423a41cd99560e141c68d0d26c60726a768d12833f086c2ab408d8c22064c0c0808d033e0724be88ccf16ee343473a86bf0e1a125407e89b506765c920e4c5350a7235020cfc08d0c225f440c981810bda155c2aa821b070a124c3868b771876344a046c6110bda067c0e48d152b5e02320e4c19f0c2234540d286112fa2064c0c0860308be0c545bb8d0d059e1d9a0d2c611199d067e3088ccf0b9618440c9818116ee33ec0cf827f1369067e308833b096230b20c9c611145506362f685ef2aae18e49ed418b8b620234a6c82788303184460d4175931632aa0a5c4110fbd05162fb86bb31225f5209fcb771a2a295cb6f8d0c8267133c2694131848e4f72092cedb04d23b1c774411ba35646c426e905c8217112c05b40c9917a535a05dd42d0c8902de002865b083502963cc94a880d322641cb4057800a015c27b87230c2a010c034950d0e72005425780a5014614340d380bb0216117c18796d5176a07946448c1501e6127438f843d15410296021872300d20054a8684af0c22233470380bb0216117c23581e510fa02d2034c05700864df40348057035a06ac0d380a3277a010c3db845f176a143c0748009003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a45be8143010a169c3db875f011315dc0fe402f84d2000c034802f011603945be8b7b02861edc26481fd0112169c2bb875b0ebe47140d896712bdd0396045802f04d2000c03480e5099204dc13e92ba81cb01a468d805702523472045c02f00d2022c02b8cf4811709a4001808b19a604a45af408b96da01a401780032e2e1afc8e294530b4e08ba044c069028615dc457402f81120394034826903de00bc04584cd2dce07f2045c00304d207bc07286010116484417680fb16bd00be01787450d924b2c17683350afd039613481ef00d2132431185ef0a6a44c425280f3070a5b94176408b826e3702044c269000607bc172802f02ba0cd45e980e505a21afc8e286cb256e06745bd403d859e0d1c361400384d201a467e950d095e000c26481a91989000e0348cfd2a1a12bc308800309b22dea001c003005e0cd40348cfd007a015c67c82b32a1a12bc30887e509b22f4a001c269000600f60348cfd011633d2001c26300d233f400183cd0c22015ca86824119f20acc0ca8a6119ee14ec0b58089007a17849de94df27620cb497c82270812038c4ca416b800601a4264912519e5045e300972281130efc03440858c0233f4042944519ae3cec1824085940a29040448a5a807b02143008117070a00f467e81810f122d7c5bd9247096a4cfa01ec03d00d2015c01786110766537c1e6822b00ce4ec404f809d066a2ea208bc601005e0cd431586c909fa03260f4855c810b08fc03484cd23ee08ac8f395c280d300bc67d808500d233f4064829f02d6045c5be416b80d233ec00185792a3600bc0348cfd010a33ec06483350c120a7c0028af318662f7c168834105f24354090916880d333ec08b944902d6098c01780850c5a01a467a416b805e0cec08b8cfb289218b4042802f00d2297208bd51b19f5021614d8cfb022e14ac1238cfb000a05ac552825113d60accb9a808484a30cec017416b99f60944123816b04d300bc19d8a4e84a3045c67a42478aea33ea08bc00519f617ec12381171549091e1288b8104a233ec017826904fe07a414380c9048e1ee467d428784fe07a4128826919fa0a1c15992e70523065458f428799f6298c502427f92ee33ea134c0051505094667d81a5311600bc53180050c12094467e8003019225dc0f481f904d216040ff948313d509a60178cfb12ee07a457b954b095e1402128ccfb000a0d1c1288af70ae21b9c1b383e30d461a9a128c34719f61824531800504a20b844f595490c3225dc37285a103d20c32128ccfb14c6001415989eb0ae225dc3cb81e928a61734a4140dd8a7625dca0f85d526c607e406e424f871258da0e5c1ef0c6906f61c4846703f90676306834f25c24b14319839b060d065619a802e82cf14ec9a3812b06e64d8a034c53b00d104de1a386bf0d824714372958329020d9a09ac38b03f9045e2c48b30805f0674002802f03fa045c09a845d0d1206f41274135822e17ec09a8251026e56a43444137805e067422e81fc826b045c002893b09362b5a08bcc2316da045c4d581b3005e43e400141179356045c0178003026e52ac09a814396fa015c5c04137805e07f40ce800508ce2bda09ac02f000626aca5589ab01ee04d41488a04826b045c09a819d005e07f423389bf0006169c09b89bb0ade2fba09ac005033a00bc0fe8467000604d45528af703661e041a38a82826f133410193fe826b03dca4695cf06662c7a08bc02f000600144e08c3715f252ac5c1402f826e33ec0e5814301ee5cd4261951b04d206ccab193c925be18744849127223e07a43b9877b05a60b5422d868b0cfa04d40178195022e059a134d73518660f8cab14143800a04dc57c9735098609fc30e4117822e050a0e5c13713825cd400284c329a624ea09bc9ab050e0ed409b8b6d2956072a09bc1370742308a09bc3b5033a13241288005021a12bc66283ad0cf204dc5b682cf26520f7c98b8f5c833b00140ce826900ae0a1c156893b15ce2bcc0db85fd011633f4b3f8a82855b0a1c0ce826900ae0ab4316808b0c22000c4dd8d1b16fa12fca3e94bc855b26ac5b68cfd29560a1e5988975000a3d2c552426984d230c461b9449049e0014552897527a63054bee897703fa07a425e954b166109a61348cf284ff4a143c2426999f6093c0ce9449031633f413497dd03fa3ce43bd8735097a42d44d54269833a51240c58cfd0c0a09a413f899b133d09fe0c58005250a4f4c66b925084d35124002893b036e4a140ce824f1506062cb3f8cfc833b33e4611800515ca09a40ce89ab0c0206dc1438cfd000609fc67d93bb24d50a1e30081b7030252d458f419d84d2001457389b90c0203dc908819c84d309a41438f4b07690a1e134800515062cc45bd8b810c020a1a14dd44919f50a1e2e88333140909fe25e847884d32554002893b12ea26fc0c08005127625d430089b91b52000a12ac1b70a45094607b80fb133d091e2c08246849f546c67a4247928607f2117ccf500ae33e20f2c7e1238d02ae055886c837f09440fe40db800a2aa2055c60901b602ac7a285750af2225c99940ab81b6512434480ab037e16c4a4a8333057a23b42f69804837f546c30485fb27be4b3a055c68903d2185400285fb03ca06fc055936b0d0102ae34481e9000a546c304861b29061dcc4f78acb15da1ab415980aa83cb0a6c06dc1e52a36) (q (ReplayFast.packedGroup 6 0x52f450f833b12e504ce0278c2b019604cc09cc461184904ce0278c2b165e183431680051546032c0958c270bfa18ac3648dc1143e20ac2d081e51a720104b7d40cb809e30ac0958c270bfa04e450f80cb18520b144158b2f11da1684307814d185d032e0958c27009e30ac60681330272287c0028aa30bfa0214162882b165e168430782cf02ba30bc308950d027e12bc9fc81e9019649ccb6b8c1481972784bcb9631019654620aec5a10c5a053619981e4827f0e341c48c1524e607f209ccb2f0256309c29a8c0d010a04e42b981fd000a2a8c6e086c50e8233641c2838d204e305209cc12b184e00140838aa282673034122804f185604ac6138133143e0cec2338b2f12e608540fe41338256309c29a8b2f1b821b1435f87411cea575c66c847b03fa0e141c68138825f07bc26d404f800a2a8c0958c27025e07f42be804f131e287a027c12f03fa04cc612812b184e17f43b687350676013c4b94133965e021409781fd000a2a8c0958c272dbe287c1998ba502661844025950d245e000c25781c8826730bc3f08272825f04bc606845d184a04bc6068031182a001479d8aa2825f02140978c250256309c09984cd0ade54343118c2f0bde24543d583850273531460a413383fa04ac61383890afa17f4099412f8256309c2fe812f03fa15f41c48133950a30a4099876a825f04bc617812b184e001455180852a1a132c09f412f848a04ac61385fd0ed604e4614813303fa04bc09fcc15071a187a099c57d055504be0958c272dfa1cc404284cb02662cbcae780f327ea000c09791fc827317f429b85a523a6000c597860d2dc205a2095c139181a00145518601010a04fc308950d095e057460a922f184a0534042805718560cec095415d965e0014b708aa2827f04e46068005154604fc0ae8973010a015c6158c29185e1694300860b0a7228f4001817b02d305a460a417b8c0228f400185390c16502c3c18d390e9a13dcb37833507ea2e9442f84ec82bb001455186010c561b24a5e8b2e82730014551808500ae30ac09f887d172a3bc409c8c2f02ba25cc16e8c150752506c39984c92b6612bc1bb9841184a13dc28f415d9852180419d8335143e2e9416887e128e904e60428005154618043088b2f027230549089716827302143db8dbd245e07f44b98139184904fe09f8973000a2a8c19a82ef174904fe9d881e9000a064c5514085985a546c613800515460214adb944912ee07a4bee9567182904ce265860124ea54345978c2f2b9e320cb7d412b800a2a8c3008a1f025607f425f8133184e0cd45d282d10f060bbc93a92b7185213dc7d9833f2b461f82099c1ef049d04ae50f8aa30f6e309cb368b2e8253012c0014031a3e600c2036c3590fc2017a024d68d16e100c601885fb000a01b44a1804905b612bc9d6406d88ba04ac018c00500610126036839f094a113439540318062000c024806d08ba04a4682406d88ba36f41cf806d095a12bc02481332a3633fc6138bd523fe2dc2099c0050ed20e7c0368133095901b66de806d0257546c055406d820a03cc024806c81574994a23406d97b652345774049866a117402494492a360e7c22f9363032e02ac3dd4049809201b41cf93631a1901b602480051a1a0b2c66d896f038a357c2674049866600142a3813e80630124095839f009206346de95b327e25294002806d282e5124263817b282e131c66d896f006101260c69449282e131c23f839f02ba0654217839919b60124018833b12dd012602492b4832b06340029449027f117c09f8aee831b0e7c00282a682bb11fc1cf93f1085613cc002817682570e7c9f8803f08fe5294a2a80e1085613ca094caef136a105c5ed40ad95de03dc4da4031873e422c245841d079a3ae41f883e70062378c84685ab01590456005800d0a8902160fe84c3022901f603e8a4d025200140ae812b010a0ebc0c6412b9b42430a042c19502ba001419e812900fa0674a24988b0a76021403581a90256153cab995308353622c0eb891b30364a6422940858c2a336c094818d03fa128c5a78084822b01ac08a419d82ba00140948b59059612bc1d481f72aa1057609494490c2a05749b193bd075e0e74c4584d71689057630a8cdb032a04a4a24988b02ba01f40c6839d075e06745a2833503523e6413a945b23ae2e820d4c53b2b7204ac2948720833b1e94094418d831a04a20caca63025105766de812880fb25dc094406b83fa130c4d2803b825214ecad7812900d6185403e802d0c6e07f4261860726c60e149d88043005a10a49ee97db0b4200ec001861d0ee61dc43bd870f238a1cd48818c15198e149caac936680d704a44bb820303fa130c303861d0ef61cd43b9870727e601f401686150252010c4bb81e90c6e07f4261800502ba46f403590b515cd01ae03e802d025218544bb81e903fa130c00291bd00d501f60948a6302520054a24853b276201f41b581292892185400a988b0a764ef443a8dfd123605ae58c979482bb304c60a8a2712fe0e1c2134143a5b20994bcc4129aa3608a45b840e58b621902045ca470e850216b0396ed07aa0f84717406987f24c6201ec5a70ba500be02b846e8007308c0028ae504d201a401781b9000607bc92e803d052101a601781b9000601a4042834729e61b8c8e295c5045d021601781b90a3609a413180030c5a) (ReplayFast.packedGroup 6 0xb453241eb805a28920f2c02d14e9074601687e8839300b45c541bf805a31420dac02d1a9d06a60168cc2834b00b45fc419d805a34620cdc02d173d06560168cf0832700b45e1418d805a285a0c5c02d17e905ee0168b2882f300b45e74167805a2c5a0aec02d141d056e0168b9a827f00b44be4139805a25aa099c02d13b904ae0168a56823300b44fa4111805a251206fc02d13690376016895e815700b44d34085805a344a03ed051231613748c2406baefe000a01dc47f000500b6016807d0076546c05584670076546cb9593ed1e8900ee309802d805a298c27d402d89f601ac27d8b0108fa07a401d91bd005a0e4a035c0df0c0a00ec2fd85bc805b037cae084fb00d6010c01d802d16ea11f40f49693197900b627d847d03d2283429d80df0c0a01ac01d80050bf616040fe952f005a02140b3823b01ba1e2416391cf03a20acc08840dd88fa07a42d995bd122d0216042802d09f606949de858103fa518406f806b0076599c27b847d03d21814ade9715154e04aa042c02d09f611f40f4803b000a0372016c4fb141a037c0358043005a021419a817b09ee1814b8a97a10255037e27d80df12ee07a48de803a81bf00b47f4406b89f600b4035803b0b662daa035c06b1829037641680de80d753ac27d853b0c0a010c01d85fb00d603740fe89772a5e4d8c0f4838516ce28045a881ff02f207ac4a883351635037630284fb16ce25dc500858102b501ae0d2803b0c0a010c0e883470dae1e5ca2995830b4213dc7cc93dd047646344bb81e903f2520c0ae81f7179a0bac8f2403b827e298c01d806b0d1207a406e853b0266181400285fb1e8a535c0fb8385097604e2035c0dd02660014035952f037e2bb206ed4eb02650216531858103fa0cd406e403b827e001401d8aed0c2a2a0408c808482f7069439081f912ed04fe00288be807704fc0bd8467007505ee016951b027e010ca75821a827f00b4a8d813f06de086c00294cf15cd04fe531813e82e7092c2da854081bf32f496580de82df0b8c2fc4169853e066a035c45f00d505763028cbd0412520a09fd4490a76062c035941f027d056e0f481fe82af13b400141538e7a000a0a4d1c5061504fe9d8833506d504e6563893702f2279a099c02d1081046601694490bf62bc41a394452f0a27a2077c2d705f9038e9d5980081b306cc07b816e8197492c31594ef0dca1b746e240a7a64608cc1ba8742813f027c053950d0992001406c409f8196012c053950d09920014b0e9203099a14a460584450c22191404f982301c617d40778e9b23ca4d1c07540ef800a043422285290c8a03bc070838103064d04217847281df00140ad96d9070210bc7fc40e381c617e4087800b05c5032e02580a72a1a1324002961d24060434961809f0c2214a43228c0b0526015c2d88335275622c475b8132814f029c23080ca814f029ca86852918161114add86110c8a14bc26681fd013e012c00180050196118c07780730f1e54b4c408b3f264a0cd42ad9655020706bc26a810307be04b422b40cb8c2254342948c0b014e027c14984c901960314c2281328207040c09c84dd023104e62818e588207392c1e88e5481df061414b8075167d032e19a9032814f027c308950d0a52191460582930a5e13340fe84c9095e012c002929b019603bc0d7899503e2029c081813f02723334001849d16e904fe576813985660102081c5771af103be002809f2a1a132440c80ef03d2012c25780032e7a040a053d50d0a52302c22295bb0c22191404f800508da029a081ccbf2812279a077d50d0992027c065852918160a4c09940cbaa1a027c30885290c8a302c22295bb099a001403280d1014f02d41aa833c813f543404f80a70456537a053c09f0406132404f833b009613343088cb3014e0014640944b06660b8a053c4cd099207f400280a70f5a15cc00284c9021a18442948645253614bc0d740a78992001408684cd0a52029c0fe80cb1b563e2c1e98f9281971324002810d0096027c26685290a5e029c6058445050607f400180cb08da0afc199855b1e7a15cc3088005199224fca03896881971844294804b013e133429780a705060ccc5378156814f302c2228333027d027e04f82c32a1a027c05382810195029e05380b101dd032e26684c90196040c29481b508e5040e01981528197133432c8611016a05242ad8c9908e60cec4ea810300660014264810d2eda13340fe80cb10de04e20abc00509920434bb684cd03fa3cf4065813982e607f2081c22d29bd027e3088139050a027c0ab8c0b088a242c09c8611050a027c0ab8c8d099256ec60586450206012c0a6835504c2584c0728473029619c20abc04b0a12141204fd50d0c2214a4322809d013e0ccc1ab414d816a29c4b7a413f8c220014b2a4139aa1a1324266952d0267012c308814b0465032e00284c9021a06ba037c00b0012003408a82e3009f12242fc4041809e30ac065812b184e021443e800515462cbc1678133185e1ce430882bd1852168429a813f0d8a1afc3a087470e9a4adc73a9763008201bc09c4041810a18440f781572dce2e940fe8041006252ea037c085165e21f43078611057a168439c8c292a1a00145518877143e117c162833b03fa490432a89732fde15cc2b581870606421ca84821300de1d8a09fcb2f000a2a8c0958c271b82))) (q (ReplayFast.packedGroup 6 0x24866899322da3a32004c00f0c22189405e800f0c22006402580092b4602ecb8c921b0ab62f940438029181e0bec0eb861124e61ed48ad804b007e104a014c005001e184493981fd0032012c05e80092e322f94ad1921b248a042c05d915b00ae104c054842f2a5a00a426a81a3132a0d8c0204087aa1a003a004c00f0c22188c007861124e6015c00287390012303c0439053266a604408a816e810f003c530861124e6456c9a080090f6a303c0eb873905f6012c70388cd06ae156c01fc0a9083a015c002883103fa184402585cb221a029c131833b050600fc0d7886f132a1c6ca3480870cd2193c15b828b0512419201fc1fd001b328c2b981ae8013003c39c8005268218449398019007e08b4032952d00ce002c004800d11b62ebcbf881e1067900fe007873914c24d04308927322b607f400c800300ae012c00283610826194405b842f0ab606b40818029807e060c7984019801e1844077862307e2003c02b861101ca053407792730032067c74680bd1e7e0014025802923663284071810f028a08cc10b9384828b1d0c274912311bd043e79f80050016045403187df05c617e411984e91972448c0c240e3800a4b74071810f028a08ca014c007021e4c1200cc00f01de184493980bd029a056402b8005049a05d4003801900e607c440183b91f2e22a4014841f1f1505d60ee80bd029a003c30880ef000a03940cf8623095e015c9398697009632647ff846b270a2ee4922833f0552020c11981e902ea0104a7e8bd32612141a0eec19f001e02f40a681590861067e00780bd029a05642ad850d09e105d64d68391008103be00786110c46003c0a6804b01de49149a0841281df003c308817508fe075c07785b92366529402b80b501ca022c650819e83af49dc3ef417580961342077c00f009603ba0acc611000a196c2f1414d801e015c22f81e708ca117c0078611009605640a68bb882b3314c007414d8c4603be93884d081cb039422f80e5001e0cec05e84650c22015c025862309a211fc938923f065613ba072c00f0c22001407280ef027b3eec1e340e5858a003c308862307e2039409e8285046651bc0a2c00b0fbd04f600781f5040204f42ad850d2c9104f600780bd0c22001419d824d009611ac0f9862307e2360c8d982bf035d03be02580ef001e015c0fe84130762034433740ef817a003c3088057000a0cec23f9271247e5e9427781452711039605e800f0c2246cc0ee8bcb11b6075c07295a30a1a01dc0a680d10b25039602580bd001e184417d847f01ca117cace40e5817a003c30882fb00962f2c46d824909521144a1884850bc613c205ec739001f02f40428375001e03942f6858a81cb231c49185b10b2e231c24b949504f2012c12980e51cba1b7c046850d270a5a1a072c8c704a616c42cb8497100a18f42739828801f0dd405e80850b621adc1ba80bd010a083422f91e506ea02f404282050096268c007815927d6039205ec375044e03bc016817505a202f43c9815c817b089c0ba800501de1da41ba804b0b9602f40f58f6303ed02f616880050ed200b429c823d05fe0ab405e800f05f902f6016853906ce000cb8982ff03de08f416886af0dae1d4c9ca826d063a3ecc55591c1017a04f41a6904e86cf07bc168847f23a21b5c3a9831d2286470217fc94d2aa505d600280ef0ed20dd41b340ef844e0dd429c8585000a005400795c702ea085408c830901dd05d600a8539000a0b4417f860f02ea0dac0664175800a571c007817485ff0014ae3800f05fe05721b5d5c703fe0d3c24691da844f0dd4002822702f6063430082cf06d600b400a80cd2d5e05e21bac723000a1da402582f100820a6c1488f2d052d0db68dc88c70bda150c3ef436bacda05ea1b3c215044e04642c7822886b74ef4ba44267a1823b2c13390ca869f0464ae7815c8107001434b808312f234bc9da8c4283cf529444a417381ee5232025c04b013e1184128404b813e012c0b980848097012c001809f08ce0fec021802d1f2207f20b9c41d008600b42d8834f02e6079c2f6800f098e165cb1081fc869f16c420e804b069e039432189650a290d3e20e804b0b6217b44638597237247bc66d844e83cf012c2d885c502e617b400785972f8a12920b9c04b03ce05644048172865b09a40f78272864b331c60a925101550c7e0cc924f049d0c6602180d5270a18dc0e3430389ee591c1814147828e000a18ac1b709d500b60168d0c815b00b40564271805a09c20edc02d03b506660168198861f00b418f430d805a25ba185c02d0e150c2601697e6860f00b45294305805a572a181c02d1a4d0be6016946285e300b4b0242eb805a3fba170c02d192d0b76016882485b700b4be142d9805a596216bc02d10390b560168846859700b43e042c9805a23ba163c02d11b10b0e01688d2857300b446242ad805a222a155c02d111d0a9e0168cce853f00b468a429b805a2dda14bc02d17b50a460168d04850f00b45774281805a2eb213fc02d187d09f60168c4e84eb00b45ad4273805a28ea134c02d15a109460168caa849f00b4608424b805a3302123c02d196d091601688b2848300b44cc423f805a272211dc02d13b108be016892a845300b45574227805a2a6a10ac02d1519084e0168ae0841300b459c4203805a2da20ffc02d149507e60168a7283ef) (q (ReplayFast.packedGroup 6 0x23c0d8852d29220cd468b804101ae1bec47d8b2681af04dc95d8aec81530ea4685408fa6922784044931d0c62027c23991e32eca035c04780a90ac2124473440d79a8e31145c883471219023ead7878f263a18c404f80050a36144c9a4847301ae478cbb2808903e24ffc9de821d1ce2024402f80e1011e415c8558f0d1fba05840dd40e581c60224021829e81c727840164011887e0042066c44326fd030e16c819c810300ec0ab40138106004a037c5bb010201bc6e140bd87a607f205cc3d703f902de1ee81fc81530f540fe40a787a207f204bc4b903f9023e1f081fc811b15f40fe400389de000a043c4f30005020e20580028103103c0014077829e000a039c407000501be285800280cf0544001403d8c1600f201cc03903f9018e1b98336809f015c262404b887e0ce201fc031012d00ae04f81f280530004075402780ae05a2012c1a703bd008e0008636803f09a41238241049e0664275401988ea1a4406c401584ce005476f82651dd900561358b56801f09a44c7827280130e240fe400180120002006c4d503f90026199800906da0cd400697410fbe0b7c007835514d21be2007c7df002e0af42eb88cd00161e2c1ad84012372012c05c93bf270a300c06881fd03aa4cd401484d4801b00241b68611010a0014199804b011a005401285ef066a381c10c800b003e1e2c22a800d271a012c0fe96cb29ce00aa006c611005a012c9c281fd0ae6065a004c33300120d54058809d001a003c19a80192b46143401186110c46015c476804b000a49cc23880a7149208cc509958c80470cd4002810d00120d5400c95a30a1a000c00785d911da156c30880b10c464dcc5f2899300ae1684002804b066a00340c380af014613441e6845f1dfe08cc0f493a90d4a020c1978191059a008c01381af10aa253c4ac84df12a1009e0028697004e0bcca764027a8fe551c1e086851ea60a54a58971f0f5a15ec42a8433004d0066007800d19b608da007c0090146175c15e83550c8e17c4006809d015e0a84197800f275208d464c8cda801f00241aa85d70c8e028c15e85f1013a02bc150832f0096023400a85ef19320034002825711e61c5a006c00906aa027405780a3009600342eb82bd0c8e17bc2f8808d05421434197822d00323b348f284ab2586003a00cc9f9003e47a4227400d80120d5404e88ed066a4a8400686110c46568c1f8850d1ffe019c8f394a6801b23b40048005010a003422f81fd003200b42b982872ce604aa015c5490059006605780a3277a2e5412d84f4801b002402588ed2d960fa41f883ed06aa027405780a306e254f4006800f0c8a0a8419780630705003e2f784a50119003605793a90f390026703800d06660022006c8ed1d9a035c63d40098056003c9df804b066a4e1492d80091932104c0508057000a0cd411988450d4a0f0c02b80050c22301431292e903fa012c26a8ad900190026025802b001e4e140fe80850032035c01f80152b3e002201fc02d0ae615b48584019810a003c9df804b066a4e140028bb9016a31ecbd9933b22120c6c320833f011a005400c402b80960cd400793bf270a00140688bb9016a31ecbd9933b08260c6c3208085067e17b40469109054a0066b23876900060fec18f400f8096001403a8073013207c41998335001e071c00c82d705920aac16a82cb059e494c0db86671d89006630891ac801f01dca4a81f1013201e40258005066a071c00782af0526006401286110c46302c3f68803295e3d747b68f9f1f2e161c4bc402583e2021401681d105ae0b5429c81068033012c0028057002a0b5c16482ab05aa0ae4af082ca801f001c00b8005046607a4107805705ae4f1c16a400980ae0332000c04b000a18b42e5800f00ae184400c8003001202f4631814b00de04042dc85b7021619440c389930ab62f941308623007e12bc13193730bae013c1e683f108be0facc25808f004a13dc0d68081000200ac7018e0b1c0238340618289010d00aec2592090056385c70d8e1d0186021e21984fe8057612c0158dd11b6e5f64710402b83a6030c27f92a307fa398c2b28e54800302fc000808701520a3c0e980b7263e13fc951802b07fa049c7fe40b7824e3f7c2b28fda815302a486c911881534c7c01591350aca44ca000c001010f021c05480b72f6200ac0938fc6816f049c7e040a98512166a043c1271f7d00060008295051e0a2c88c4001817e021c054911b223a10cc00040a9a63e049c0158fd4810f02fc380869b257a00ac35c81b9024e0aec7ec40818c5a1494398871d0ea202040718087051e02a412180b709c6513c64e40a981c61ef40728301015103967d390931f59038e83b906d20ce41ac1469092816f021c1a8828f213a02a684c90932105021e83c864d20f902066ee8db11bbe372cbec8de4804b00940408deb1b9613746f7402584c6012c2e58025010e18440028081011f2b9c5e98761198d021e043808f20ea406426e9070811f4c7c0158565114d021e843856520cd0096131804b000a0cec012408183720102012c10d011e00943428081135a5fbc75f404f8096003c30886230012134201fc03f001e184400280570032002405e804f029608cc32c82930951013e65986a5180a0b8c2a2804e807f003c308804b0c4600241f884d08053328c64d825e8013006400786110096) (ReplayFast.packedGroup 6 0x571c0ec821281930cd40644103832a3054ba88202819304a43f08095019203a419d814d0206050c0ad4103812a03a4094833b05361f840a686010302040c0f2414d8c0209f410481bf0c1a57520a1c1f9019718040654129811e03a2064c0e9012a062c047828102f606040d24095800a0a1c0a88005012a04a4a7795c70f064adca3b86e505a200040ce8143025502560a780c9054e025406f41298192187c000833302520014ae3819505b60cec192412982a20014ae3800102520654109815503fe0ccc0bc833b0299055609480050426010c01680c9039504a60028129050d05460028229182a04a630f80c9808203a4064833b025203220a2c02d03de04aa094c12b066a0e1409481e903de15740164129a9de0a5a064c14502a205541c2812b000a0324143812901bd05560a88043005a0e3409a8145000a0be40aa8043005a32fc230832c82ab117c13440c9800a2b9c11f81f72d2a56f4064802c82a3051400295c703fe02ac109862b0d2603620a2c0052b8e00041998287028a06540bc814d83b202aa0a2c333052e0014143948d000a0a1c07e82f0825f0a4414b80df054e06744558040825303f418a4113a59604bc176408f800a051417c808f0666037c02084050255023e002814505f2023c094811302f230540b680aa828b0a9c19a8113a7f60a5a047c2a701f6306c076405b822604fa007c00f029a051407494770dca5234047804103724cbc085400f80020a7c02d800f05220514002833b02a209a40b9824082a30cec042812907f600140a285a329ea1d341dd876b0222177417a405b801e02140a2800502a22b9c0fb823d0c02016a0a8c12b02a204a40428145047a18041dd9477275e2fac31586b10e9a1b9436485a323aa1634122824f07fa0d0c137932f03da55aa0a8c00504520514188830902321e8410a400f800a0a1c007814502e60bc2007c0e9028a003c0fb827f0566054401681ef121e0722007c00f02a30bbc0a2400f828a0b44002802d0ade34ac00795f5291a230c1c2800901e65d740ff4145828a037c0a7c335052d0536000829e828b03a40758f4b02ba006410440eb828a0014075414bab9e08220a2c33b011d02ee9bf80bb130904fe04396b1000504ee1728275065a4f1a06ec13301ba060409f4139831e00b209bd0891c561f0c096928d1ee5044e0708f1b07de044a097c13901fa05e208ac28700820a7c47a812a82030a6c016810b01d207bc0808cbc80f301e4043410fa76200b2085c33b025504260708154820706d40df87e128890406baa802c81df037409d817a81d70a6cae7828681d3001414340e3aabe423206dcf7d01b63dd499b8f770922367406887b481b7029cc198f7681af39ac7978dda811f0014056405f82ce03dc09940158fba124400a40499c8612448bf403d994602344bd402382320c1c1a7401f807a007c04780d70d1d007e002801f007a00040b381f1070a0124013802d0a6a0cec01181e48093000400f803d037e001404781670c020e141858049005a066c49a948b03ca0ccc0d24049800204cc00281670c020e141d48723035253ec0f2401f807a023c00f8290804707bc0b1401f808200f404783850092001400f83a30ed2008c19d830d066652d414b4023805a14d41878162803f001401e808f01c60ea406b80230e46017c120826904e603dc00f405f807a001407183a9011e035c01196cb03e218b49ac8319085a1c8c06d8049070a017a06dc601022209c40db8d5680bf037ca7d8a028093017c002804880bf0d1c01d81b9014901261a3862d007a023c28981f10092038c1d7839d0752035c9ac96cb06be4ef4074821900be111439185c90a7605acb4f4049807a0e8c3b4970e807b03ac2fe803d01b60fac1d28c0f000201240478513070a01040778d07000a2bc449a81b914b2522c1998bdc81df0104077800515ce52ac49a89ad06762942077c041068e49cc301800501de5fbc052866102120384a49815281df01041a385fd00020cd41ac971122fa15848e340eb807a036c6078049011e015c0028ae90002010467f8d0f19ca1d6206dc03d00ae0124047800513c22ba43078001059e010467f8d0f068e06e47a485632e9900f604780d701b600f44f08d0a81cb5d94489847681b7023c024803d07da00c41f5950d1ae652841af92992d86243402083471a2d035e1d19164809300f45ba805716e20014047838501ae303c02b89e107d6036c2fe800100822de454097ef0c6a52d402483331639036e19d84a701e620840978a0281af303c02b8385170a17f44f0845f07d62d540028ae701ae255c19d84a7140e03cc09740d7966600046e694fb09820ccc503403d8ade00f404483a316e100f6044808f0a260fb41f583a30ade00f2054c03b094d00f6a8685cb006235cca50835f007a0104018950d0b96528460e8d7306be0b3c0548d3501ae22147a5833513a5035e30782cf00be08440dc8f488153169c1a38cef0422017a01ec5cb183a036c10d8347015200f403d82af10e102a602f83470435023e04783a30152035c072856f14350396233881281af119c3478601013603ccab440a9811e0e8c2338b710ade2dd2047c0e5013603cc264809f000a023c02180a913c22dc2054c04113c22ba4a6e8d0e811f03947a88005013603cc264809f246202244f080a93036)))) (q (q (ReplayFast.packedGroup 6 0x2a02061d45f2ef902ce60a834714fd028604a8936809f02c405080b30886013a05ed33706f502deb8d8008815b2ba411c8a808137026c004409596ba002460a800515aa52aca5e8cd10d82184404f950d198e12bc290408d80120dbc02b800515bd0216004861106c25bba037d4df0011010e037804280ff04d4994407987b63a72038c07115cd017e27c89ac80b7007c2f281ae80ab006c602829c80a30a64004404f98f60202021d55d08dd00de07d81e280672e9c1e7402f805e00cc71e80b722f900ce01b80bd1c8100be8ba8e3b017245ca016c0a7064238ba013c49101c5008e0b881c480433a3405d92b326fd00663148008801f00243db802e8013001400780212f0a0022007c04100420ccc14b800f0c5a0064143860124961e540048043068a015200cc2c7001200640109365004611bc01087230011008e0108009003200c4011400f8012008400280270066003a013c021050e0ccc0d2802700be5232013c33b0041008ec44820b2ef5008600280410186008c00480210086009c134824b030209d2013c04f0186008c0048021008600b4013809500fe04cc138404f818600240108043005a08bc11d8111056618040469496804f030c00480210086009c08c813303f1009e00480210086009c159804f1025009e01180090042010c00c802700764ee401688a50226356488a960a809f180408940218046003c0ce8287004e008c01680210032043c011802d0c0218ac364941d238a009c0278009003203cc17681e900a24ec40078019010a016c1818af48043006401d807500125a84bee88570a7e14f435a8a470042016a027c02d009e04aa016c009005a4ec4013802d0032002401d807500f2051c5a5855680f3009c011802d0032002401d8051027d00b600c800910ea0064013803b0046003c01680a9066a01e40a3806b010e11249868185018a5dd404e835d19b61f8409b407980320024013803b00ea54c2016c019004e00ec016807580ea01e2016c01901fe54c40044027825600b405680fd050e18ac34981f10032002401380d901bd02b606180ad050d030e01180c8815b0a7c0c0829a811b00242d085a5096e0212016c12b005a0a1c300876b0cae46ec14f404f850e0a4406f8941053d00b60168023001e002402180c3066a0a1c14880df0c020952011c02d066a013c0468022809f00240278018811b00b4056808d15da180419a811304750236046801900620222056c0ad07762bb2056c6e9066a1dac30081030221023632b91ba805b00b405681e5031a0464046800e815b00b414b80ad02ce032c0cd40ad801e03a414b808d85a2002400c9253285653ba016c297001200641a282c7050e04543008129004e037a004c101008204bc0758349069603bc01685fd0c561b24004808d015a0b0c128812b01be0374002828703de03d40e5902305ce0e3c0de82b10bd20b4c06183f723bd03be0748041005a0cec09781cd015a0ccc2fe862b0dba03bc004c0090216119c01685fd025e010409c833302760a5c18694b482770cec09cc12b005a006401d961f01d1042e020812f0216040406e81f9000a0464099c18102b9042e09c813305220cec00c8009007653141ca8385120a04bc0208333011a00b402d801f021504e6020812f005a0ccc0bd8005039a0a1a099c333052e0104097834500820c5c016410b8bfa18ac3c1874b0dba0522004c133015a1f84002828701d602340168251001200b40e5810a82670014143802d02660ccc046813b0012072a099c0ad0666010401681e5039a057206ec0dd008104be056819c811b010408080df011a02b409780c3005a17f412a8290825f001400c812f06660a1c01d802d2c3e04aa097c0ad033a0a5c0978345008104be080808d005a17f402080df24a20a42046c0e9020204bc04640ef8fc203ba097c0ad066600b40978040811b00140568133011a0792099c08d03d60a1c080822f29560572046c28702020064018802d03de11844c78cbf011a0b82097c0df02e606940e6817a825318ac36e87892476057c92740dd800a02b4094823b01ba0442094c02d0bfa044e0d9862b0dda1a4c99780d915d903ae02080df218a00b2056c0eb005a000405680e9052e0a7c336812a821f135c05440ad800a0cd414d8287015a573a07ec601050d0326007819c815700ec04181410106020204ac1f9049601fc11d40218042019c09f405b8076016a047c0892399015617594668033025402a88130032032404a8055060a5234199818a8033025406480550476204c0fc801904f9015607482e50192015416e814a80ab0324074860100aa023c199862b0d92044a047c055025202ac07480c9011e56f4099408f8192015407480ab0c0256f411785a7292d015607481e901fa051402a808e81fb0bc40748333011e02ac08780fd0c021db438a862b0d92592c9e195930bd2064c1c284990271043e0748601025218ac36480ab01fa1db438a808f2b26043c1c2818f005a117409a410f8666032409740ab829a07a40a180e9019202ac047833303fe0594087414d81d24f1c101414381d20b9406480ab0c0205e4a4687890c5648ec36e81db0682057ca45410383664cba047c005050e023c0208103012a0bac2ff924b0f2a0674a29829a820702140ca81430666040c0ff414382f2001460a80c90156) (q (ReplayFast.packedGroup 6 0x4600884c1005e013404d8631263a032c07585ef00d3129402fc01f00a5013600884c1005e032c075809b0bde4c74a62801f07da014a017c0110982032c03480110982032c05e80eb013617bc01b84a480230d64008804d005e017c02b806c805f032c06780d5005e12b43da8c8e805f02f401b802e809b00441ac807b00be032c298809b009a01ba03dc05700220d64c19806d0196026c037c02f0c62007c722918701724602036c00500822dbc6838ae7039a33fa02fc00515ce2f4c6818d0716de010402f978080d7037c034c05d00a900461ac80df01d617bc33084a5263a004400f83ed0cf5018e221937d0dfe050202ac055094900be318802e809b032c2898129269500e603185a10072013403485fd0082176423382af124e06e45b7402781be04ac013406980ae2dc2026c0630b4e2dd201cc0630b4e2dd4002804100c616a42d08057009a2bac543810b0bfa176403482af007256b4882404d8b4220ac02b80630b5201345c7943b141627840f794ad0a9a03dc3a2895b0d920cd4592404d80c6168402085ad0b5e18b408585d900d20abc160803f00720244882862f04ee0d94bad85bf01e21b940c386c1009a158c2b08fc9024e41ba026c04d217602fc2b386a1025a0bb409381cf1f9d018e0208063000a0d1c2d385a115da015c2ec82af06ca42fc57440698882483c1e1837d0b2d018e020805980b248ec03197e1059e18041a392cd249d018e300878680bf0b3c3ca87970f361b0436786ed05d25904bf0405d8022129c02ac5ef01d5004628983ed0021000e03d8002808f4ba40014045844a000a021c0e9000500fe116800280730884001402b8456000a008c01101aa448c1b48152802300dc1ca8031002200dc01580eb0bda05fcafc80f5038a119c7eb402b800600e411080d306d200ac07593930be201b4078800506660cbc19a8a552a0500e601b803102fa043c99080f501aa007c8918369023600e422c8467038a576419a8133020a0cec2e4807d10e604bc12e91ea807303ac2f880d5000a03d40c4836902fe3b2452a935304324a740364037808e001401f803907524ac402181c3018200da021d12302a500fe0b8962c807300e495884a101aa10a400f912306d200d40434039a5620014250865d0fce05c404381c3006f007c01ac11b01ae02e401b4015802a0a8a019d6e116dd008e054802302a500b6a2289e8803b027c00e4027803e0fca00ec0bb01f9006e22280fe80330104bf78b3c8007006401c8027253202c4016811d003a0f2c00d80af0432027408f929b263a366cb6280e701de000401980350fc20c4c19a81230d2a000c02f89b6807300b402b8027000a111c94c811d00aa02bc1629288804300840214037a33e469c26e9058805b009c08e801d00364a6405880af022208642e383cb089d009e020802d00de015c00c8005006e2bc45bc8d17004e037cb708cd0804f00b40378057004e02249de80c701ca0864c314037805a015c002803716ea2bb401c85a10b523444034813080730b3c1a38aff1bf21f146774037806e00b40378057004e169c04480c7183a35dc0474037805a015c0138019095e037c01b8039198e340c5b783ad0f2a51aa01cc02d0032037c02b803916ba33340dc90f880733cec01bc005005a006406f860b00ae2bb44108ad50b4e0d1c4c8402d808200e40028027005a00dc57380712b9d00de01b8039000a00b434b970e80730014540802d004e2dbc79d8b5c805b00dc0168019004e071431681332a4e2eecaec800501be1dfc06a80dd066a3ad42f78003007207ec01f87af1ef613e4260402d8032037c0168c472586479c022805d2116029c84a405d8032037c0168c47258601148f3805d1fc6029c7f6405d803200b496180df0242036a022cfe5211a04847bb402d800a006406f8881106220445d3802d202900de0378041004e00dc68381b910822de4687853513c2041c84a8a590676071201bc00500de2bc402080270032037c002806f095e2de46688d07059e03ec0dc96f3006e1f8419a805d038a0ad2021c00108de020c0214027803203bcc198063008a001400c80cb004e043404f82b50f5e5d949a940458032032c002802700d6011404f87f500c603bc092803501c2024c2b28fec81c3009c04f80e11fc90496a9680052372087c1118125050a2062070d1512eca4d4c090908c812715a4090974b008101ae00280190196009c08680ef01b5018e00280190196009c08680ef013e036c3fa8045068e173c07c8c14804f006409c813b0a5e14a40779337019600144408093202a018c070806b004e337209dc0190272032c002813b01ba17b419d855511025afc4b6829c827714bc00c4139866a027c1ac80190a5e4b0c3f0935c826f479c47b413593c204d441c4133aeca4e02097c6a508020f2c03640c381865104558400b8016005c00d881b04ae56fa095c3cb078a04a624084a4801346a4004409f813e002202bc0570011046617b8008805700ac004411589520022014c0290011044e8ad800882235db4004410f8f6e0022085c27b0011040e91780088203303c00440ff9816002207ed5a3001103d6a86800881e7491400440ef899a0022075c623001103a6310800881c7184400440df8996002206ec6250011032e26480088193343c27c8cfe812b02544a840c5868e) (ReplayFast.packedGroup 5 0x4c00f806d00a500760028c38802b0034c19800b0002261400d8013002a030400f8017a17242cc26e9028802b004419a80188027004419a800d0036008a007c00d017a00340058007094a007c0078034801b006c06f8007094e4c74034400b800e004403a801d02a60204033807706f2003406f803107e60e941ca80f51582012c40d8d3b2942002a006c01d01020de4008815300ce005c00d8005009e0084007800d008e05dc01283330026097c1949047002900960108005001e05dc00d800d0022081c199825f06520052007c429001e1972010c0070022129c255802f008610a408c82070bb20c9ca8985f8803b013c003801b004a021c00e91410a2e06ac010847101be009c029402180220cc401880ab00e61154b7c401d800e0094043837900220ccc00b801b000203d406f8021003a0ea4011401d81ea037c00380e303ae01d400e402580220ccc00b800700ea019c03b83230a2e03cc01280e3000203d406f8021172a0072010c0df2cc9007604580508037004419a800700361294253805d266e00da00dc0cb0389001e00885ef0206001c19a81c4800f17bc07580df000a040c0808007002e30e40114017866a0042003c5ef01d6037c00380110bee02c477385f3020200ac2ac803f2a5a00ec0818017130a127c00296f9066a5b2c19985d9026e24442ca801900c603244f082a31eba248407b89e8800f17bc07580df007e54b4003800502061204080801101a2297c2ec979718fa115409b40178bde040c01d8021002e00a400e80cd003500a62f780eb01be000408196f8803b17bc022802b000e040c01d8011003a4dfc1a98029016a1f3c030891a804317bc07580df0225005e2f780eb0002127c06f803b02060404008800d005e5be419a80cd194600f44bd8c0901fd001e2f780eb093e037c0818483020217dc00b80070132028c032930518d20704011401180b60084008809f009101b6251806b803e06ba010c06b0022000404f805b08de004407a809f01c6008419d810109460eac8f3874303ae4c14028c0510465016e00880f5022201ac000809f0042128c8f3805a80430044000809f01c60214b7c80c70042170c08a406b816e0042024cdbd001d00be399800e80470064006401186b2004428d802f0fc2549caec928100d60f240368023009213e40a98c010101008e28d81b1014a008a024c04922fe462c8fc80a722ed01b600880050fc2010408b8af0805f00bc06f835912521f84486805581be0fb402a402f802200bc25780410fc20e42031d0ad2172029c85240498092462a026c005027900be07585ef094a004428d835900c6007c3f08259230d))) (q (ReplayFast.packedGroup 4 0x2c00a80fb182a576c00bc007002a002c07d8c15068e001c07d8b5c802b2a040048af1002a0d1c0204015800e002c576804115aa17fc07c8939067600b2007c007012e2b52005c007000a002c56a85ff000a002c004800f15d6005457897012e862bb200acaf1018a0102007c00f00120054002800b06765e14003869724962a54578804112721b9488040158666003a009c00700f1004618b8ae6801f0014020800b1502001c008800f00160d1c56a86a913d10046005800915e1003e409800b8082002cae7948d001e0cd458e400f996a254c06c8a0280170cec00595cf06662c749ea8952801b001c5ae400bab9e2de4004c0f5095e002c004800d000e03b460a400d800e027c0068033198d00260208007000a027c56a85ff00122b9a005c007001e027c00280710082001c002800b15a9003e00380fb182a027c002807101ea12bc006c0e309b1002e2ff8008800f006c00580cb000e12948f3809b263a017a005c00d0016001c0d0400d80aa002e0069833001a004cb7c8011066a003c005801b002a005c2518022802f0034009800b2df2033400883350036001c01784ab0232007c00c8016802b004419a801b000e039c084806b0955003e002800b000e004407a933d094e261400783352c59004e0068011066a007400a801b01ce) (q (ReplayFast.packedGroup 3 0x34003800116d600e43058095238e0cd4a4e400d826a003422f8008801b2d4c1c6861f0007001c006804100062b9c44d800f27a24774398400f800e010400180090002172c0468ae301660042001c0070012015c006800f0006028400a8013310e001ca0280a0802b118400440038012118419a80070012015c00680130762003c00080c306b245e48ba8043000643cc026856522e50036005800900020034578804115ce06e4056400d88ce0022005c05700130014003800b002a03ec0048cd1000e005400580fb199a001c00b8015001603ec60a80f70032048400697e10d9e1b9c1b282b3000e08c44ce4019800e) (ReplayFast.packedGroup 2 0x1400680030016001c60a80090002003a005c00b0022003400180fb012e0b3c03f40118012003400080030022010402c84671e76341a008c0070012000c0068001182a003e02c8cd08017003400480010016000c02080591a1d0036006800b16e1003600480030c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39457 : (runProg 6 (evenMask 217) (s39457,get4 s39457 0) p39457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h51 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s39457 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4274,(R Z7270 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5212 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R Z5591 u96 96),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6806,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,(R Z4446 u96 96),Z7430,Z268⟩,⟨(R u94 Z1116 94),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2117 121),Z5687,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z6893,Z3443,Z3443⟩⟩,⟨⟨Z476,Z4691,Z7612,Z476⟩,⟨Z1358,Z5400,Z1358,Z1358⟩,⟨Z2429,(R (R Z5798 u43 43) u107 107),Z2429,Z2429⟩,⟨Z3663,Z7006,Z3663,Z3663⟩⟩,⟨⟨(R u94 Z692 94),Z4991,(R Z7780 u116 116),(R u94 Z692 94)⟩,⟨(R u65 Z1704 65),(R Z5485 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,Z6717,Z2683,Z2683⟩,⟨Z3868,Z7141,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,Z7299,(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R Z5240 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5616 u96 96),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3107,Z6830,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),Z4490,Z7462,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5341 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5713,Z2171,Z2171⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4928 u43 43) u107 107),(R Z7641 u116 116),(R u12 Z547 12)⟩,⟨(R u94 Z1475 94),(R Z5424 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5822,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3738,Z7041,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z740 71),Z5015,Z7822,(R u71 Z740 71)⟩,⟨Z1750,(R Z5509 u96 96),Z1750,Z1750⟩,⟨Z2825,Z6740,Z2825,Z2825⟩,⟨Z4060,Z7173,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4358 u91 91),Z7342,(R u65 Z67 65)⟩,⟨Z1044,Z5269,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5637 u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6852,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4579,Z7505,(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u12 Z2261 12),Z5750,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3564,Z6940,Z3564,Z3564⟩⟩,⟨⟨Z621,Z4948,(R Z7690 u28 28),Z621⟩,⟨Z1554,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1554,Z1554⟩,⟨(R u121 Z2550 121),Z5858,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5034,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1787 u43 43),(R (R Z5533 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2873 u115 115),Z6758,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z4116,Z7216,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4396,Z7404,(R u84 Z179 84)⟩,⟨Z1075,Z5292,Z1075,Z1075⟩,⟨(R u104 Z2070 104),Z5666,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3353,Z6871,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4628,Z7579,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5776,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4965 u91 91),(R Z7751 u28 28),Z654⟩,⟨(R Z1605 u91 91),(R Z5466 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u51 Z2619 51),Z6313,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3829,Z7083,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z853 65),(R Z5195 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z5563,Z1838,Z1838⟩,⟨(R u57 Z2940 57),Z6782,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4240,(R Z7248 u28 28),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4280 u43 43) u107 107),Z7277,(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5216 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1903,(R Z5597 u96 96),Z1903,Z1903⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z288,(R Z4456 u96 96),(R Z7444 u28 28),Z288⟩,⟨(R u7 Z1132 7),(R Z5323 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),Z5694,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨(R Z487 u76 76),Z4720,(R Z7621 u116 116),(R Z487 u76 76)⟩,⟨(R Z1365 u28 28),Z5405,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,(R (R Z5803 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3675,Z7010,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z707 7),Z4995,Z7793,(R u7 Z707 7)⟩,⟨Z1724,(R Z5491 u91 91),Z1724,Z1724⟩,⟨(R (R Z2740 u54 54) u61 61),Z6723,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3876,Z7146,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4319 u91 91) u96 96),(R Z7305 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5248,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1951 104),(R (R (R Z5621 u43 43) u96 96) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6837 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4520 u43 43) u107 107),Z7468,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5346 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),(R (R Z5718 u43 43) u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z553 12),Z4934,(R (R Z7650 u28 28) u116 116),(R u12 Z553 12)⟩,⟨(R u94 Z1481 94),(R Z5429 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u104 Z2485 104),Z5835,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3754,Z7046,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z748 71),Z5020,Z7831,(R u71 Z748 71)⟩,⟨Z1755,(R Z5515 u96 96),Z1755,Z1755⟩,⟨(R u51 Z2836 51),Z6745,(R u51 Z2836 51),(R u51 Z2836 51)⟩,⟨Z4076,(R Z7192 u28 28),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4367 u91 91),Z7363,(R u65 Z71 65)⟩,⟨Z1050,Z5274,Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R Z5642 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3263 u125 125),Z6856,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4594 u43 43) u107 107),Z7513,(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R (R Z5364 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2280,(R (R Z5755 u43 43) u107 107),Z2280,Z2280⟩,⟨Z3570,Z6950,Z3570,Z3570⟩⟩,⟨⟨Z635,(R Z4952 u91 91),Z7715,Z635⟩,⟨Z1562,(R Z5450 u91 91),Z1562,Z1562⟩,⟨Z2576,Z5862,Z2576,Z2576⟩,⟨Z3793,Z7069,Z3793,Z3793⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5040,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1816 u107 107) u115 115),Z5544,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2877 u115 115),Z6763,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z4192,Z7220,Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z194,Z4416,(R Z7413 u28 28),Z194⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨(R u104 Z2074 104),(R (R Z5672 u43 43) u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3378,Z6880,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R Z7591 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5384 u43 43) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z5784,Z2334,Z2334⟩,⟨Z3617,(R Z6982 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4973,(R Z7763 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5471 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u51 Z2632 51),Z6457,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3837,Z7107,Z3837,Z3837⟩⟩,⟨⟨Z864,(R (R Z5199 u43 43) u107 107),Z864,Z864⟩,⟨(R u104 Z1851 104),Z5571,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4248,(R Z7253 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4292,(R Z7288 u116 116),(R u65 Z26 65)⟩,⟨Z917,(R Z5221 u91 91),Z917,Z917⟩,⟨Z1914,(R Z5606 u96 96),Z1914,Z1914⟩,⟨(R u121 Z3045 121),Z6815,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z296,(R Z4467 u96 96),(R Z7449 u28 28),Z296⟩,⟨(R u7 Z1143 7),(R Z5327 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5702,Z2151,Z2151⟩,⟨Z3456,Z6902,Z3456,Z3456⟩⟩,⟨⟨Z491,Z4728,Z7629,Z491⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨(R Z2449 u107 107),(R (R Z5811 u43 43) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3710,(R Z7020 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),Z5000,Z7797,(R u7 Z719 7)⟩,⟨Z1734,(R Z5496 u91 91),Z1734,Z1734⟩,⟨Z2757,(R Z6729 u116 116),Z2757,Z2757⟩,⟨Z3880,Z7155,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4332 u91 91),Z7323,(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5252,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R Z5625 u96 96),Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4544,Z7475,(R u71 Z331 71)⟩,⟨Z1196,(R Z5351 u96 96),Z1196,Z1196⟩,⟨Z2253,Z5730,Z2253,Z2253⟩,⟨Z3531,Z6931,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z561 12),(R Z4939 u96 96),Z7659,(R u12 Z561 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5435 u91 91) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5840,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3759,Z7053,Z3759,Z3759⟩⟩,⟨⟨Z758,(R (R Z5025 u43 43) u107 107),(R Z7849 u116 116),Z758⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨Z2853,Z6749,Z2853,Z2853⟩,⟨(R (R Z4086 u43 43) u107 107),Z7196,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4374,(R Z7368 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5278 u43 43) u107 107),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z5652 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3327,(R Z6861 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4612 u43 43) u107 107),(R Z7522 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5760 u43 43) u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3579,(R Z6961 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z644,(R Z4956 u91 91),(R Z7734 u28 28),Z644⟩,⟨Z1579,(R Z5454 u91 91),Z1579,Z1579⟩,⟨(R Z2586 u54 54),Z5969,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3803,Z7073,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,Z5550,Z1821,Z1821⟩,⟨(R (R Z2900 u54 54) u64 64),Z6768,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4203 u96 96),Z7226,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4424 u96 96),Z7417,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5309,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2078 104),(R (R Z5677 u43 43) u107 107),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨Z436,Z4671,(R Z7596 u28 28),Z436⟩,⟨(R u94 Z1319 94),(R (R Z5389 u43 43) u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5788,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3633,(R Z6990 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z679,(R Z4981 u96 96),(R (R Z7768 u28 28) u116 116),Z679⟩,⟨(R u65 Z1689 65),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u51 Z2668 51),Z6577,(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3858,(R Z7126 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z885 u20 20),Z5204,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1862 104),Z5582,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2957 121),(R Z6791 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4255 u91 91),Z7258,(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4304,Z7294,(R u65 Z30 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z5234,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1922,(R Z5610 u96 96),Z1922,Z1922⟩,⟨(R Z3092 u64 64),Z6820,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4480 u43 43) u107 107),Z7453,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5337,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),Z5706,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3495,Z6913,Z3495,Z3495⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4924 u96 96),Z7634,(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5419 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),(R (R Z5816 u43 43) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3729,Z7037,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z725 7),Z5010,(R Z7813 u116 116),(R u7 Z725 7)⟩,⟨Z1743,(R Z5504 u91 91),Z1743,Z1743⟩,⟨(R (R Z2767 u118 118) u125 125),Z6735,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3885,Z7167,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4342 u91 91),Z7334,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5264,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5632 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3254,(R Z6847 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4555 u43 43) u107 107),(R Z7486 u116 116),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5355,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2257 12),Z5739,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3547,(R Z6936 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R Z4943 u43 43) u107 107),(R Z7671 u116 116),Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5441 u91 91) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z5849,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3764,(R Z7058 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u12 Z777 12),Z5029,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1763,Z5526,Z1763,Z1763⟩,⟨Z2860,(R Z6754 u28 28),Z2860,Z2860⟩,⟨Z4096,Z7203,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4386 u43 43) u107 107),(R Z7381 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5284 u43 43) u107 107),Z1070,Z1070⟩,⟨(R u104 Z2062 104),Z5659,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4616 u43 43) u107 107),Z7567,Z387⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2294 u76 76),Z5768,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3594,Z6968,Z3594,Z3594⟩⟩,⟨⟨Z650,(R Z4960 u91 91),(R Z7740 u28 28),Z650⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5461 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6057,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3823,Z7078,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),Z5054,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R (R Z5556 u43 43) u107 107),Z1828,Z1828⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6775,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨Z4214,Z7240,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4434 u43 43) u96 96) u107 107),Z7423,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1107 94),(R (R Z5314 u91 91) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 Z2082 104),Z5681,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3433,Z6889,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z453 12),Z4683,Z7602,(R u12 Z453 12)⟩,⟨(R u94 Z1326 94),Z5395,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2404,(R (R Z5793 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3645,(R Z7000 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u94 Z684 94),(R Z4987 u96 96),(R Z7774 u116 116),(R u94 Z684 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u51 Z2674 51),Z6713,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3862,(R Z7133 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u84 Z894 84),(R Z5208 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,Z5586,Z1876,Z1876⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6795,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4264 u96 96),Z7264,(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4276,Z7274,(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z5592 u96 96),Z1899,Z1899⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4447 u96 96),Z7435,Z269⟩,⟨(R u94 Z1119 94),(R Z5319 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2119 121),Z5689,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z6894,Z3445,Z3445⟩⟩,⟨⟨Z484,Z4692,Z7614,Z484⟩,⟨(R Z1362 u28 28),Z5401,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2430,(R (R Z5799 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3666,(R Z7007 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u94 Z695 94),Z4992,Z7781,(R u94 Z695 94)⟩,⟨Z1706,(R Z5486 u91 91),Z1706,Z1706⟩,⟨(R Z2692 u20 20),Z6718,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3873,(R Z7143 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z35,(R Z4315 u91 91),Z7300,Z35⟩,⟨(R u84 Z1002 84),(R Z5243 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z5617 u43 43) u96 96) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6832,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4498,Z7464,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5343 u43 43) u96 96) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z5714,Z2177,Z2177⟩,⟨Z3517,(R Z6922 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z548 12),Z4930,(R Z7643 u28 28),(R u12 Z548 12)⟩,⟨(R u94 Z1476 94),(R Z5425 u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5825,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3739,Z7042,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),Z5017,Z7827,(R u71 Z742 71)⟩,⟨Z1752,(R Z5511 u96 96),Z1752,Z1752⟩,⟨(R u51 Z2826 51),Z6741,(R u51 Z2826 51),(R u51 Z2826 51)⟩,⟨(R Z4064 u91 91),Z7179,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4359 u91 91),Z7347,(R u65 Z68 65)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5639 u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6853,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4582,Z7508,(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z5361,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u12 Z2262 12),Z5752,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3566,Z6942,Z3566,Z3566⟩⟩,⟨⟨Z625,Z4949,(R Z7696 u28 28),Z625⟩,⟨Z1555,(R Z5446 u91 91),Z1555,Z1555⟩,⟨(R u121 Z2551 121),Z5859,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3782,Z7064,Z3782,Z3782⟩⟩,⟨⟨(R Z806 u76 76),Z5036,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),Z5540,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2874 u115 115),Z6760,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨Z4120,(R Z7217 u28 28),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4400,Z7407,(R u84 Z183 84)⟩,⟨Z1076,Z5294,Z1076,Z1076⟩,⟨(R u104 Z2071 104),Z5669,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3359,(R Z6872 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),Z4636,(R Z7588 u28 28),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z5381,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5777,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩,⟨⟨Z657,(R Z4966 u96 96),(R (R Z7752 u28 28) u116 116),Z657⟩,⟨Z1614,(R Z5467 u91 91),Z1614,Z1614⟩,⟨(R u51 Z2620 51),Z6333,(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3830,Z7084,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z854 65),Z5196,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1845 104),Z5564,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2941 57),(R Z6783 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4243,(R Z7249 u28 28),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4284,Z7279,(R u65 Z22 65)⟩,⟨Z909,(R Z5218 u91 91),Z909,Z909⟩,⟨Z1905,(R Z5598 u96 96),Z1905,Z1905⟩,⟨(R u57 (R u51 Z3029 51) 57),Z6811,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨Z292,(R Z4461 u96 96),(R Z7445 u28 28),Z292⟩,⟨(R u7 Z1135 7),(R Z5324 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5695,Z2136,Z2136⟩,⟨Z3452,(R Z6899 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z488 u76 76),Z4722,Z7622,(R Z488 u76 76)⟩,⟨(R Z1366 u28 28),Z5406,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2441,(R (R Z5804 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3677,Z7016,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),Z4996,(R Z7794 u116 116),(R u7 Z713 7)⟩,⟨Z1726,(R Z5492 u91 91),Z1726,Z1726⟩,⟨(R (R Z2741 u54 54) u61 61),Z6724,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3877,(R Z7150 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4320 u91 91) u96 96),Z7314,(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R (R Z5249 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1954 104),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6839 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4524,Z7470,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5348 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5723 u43 43) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z555 12),Z4935,(R Z7651 u28 28),(R u12 Z555 12)⟩,⟨Z1485,(R (R Z5431 u91 91) u96 96),Z1485,Z1485⟩,⟨Z2487,Z5836,Z2487,Z2487⟩,⟨Z3756,Z7049,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5021 u43 43) u107 107),(R Z7838 u116 116),(R u71 Z749 71)⟩,⟨Z1756,(R Z5518 u96 96),Z1756,Z1756⟩,⟨(R u51 Z2838 51),(R Z6746 u116 116),(R u51 Z2838 51),(R u51 Z2838 51)⟩,⟨Z4080,Z7193,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z88,(R Z4368 u91 91),Z7364,Z88⟩,⟨Z1053,Z5275,Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5648 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4598 u43 43) u107 107),Z7515,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1232 u96 96),Z5367,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2282,(R (R Z5757 u43 43) u107 107),Z2282,Z2282⟩,⟨Z3572,Z6952,Z3572,Z3572⟩⟩,⟨⟨Z637,(R (R Z4953 u91 91) u96 96),(R Z7716 u116 116),Z637⟩,⟨Z1563,(R Z5451 u91 91),Z1563,Z1563⟩,⟨(R Z2581 u54 54),Z5869,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3795,Z7070,Z3795,Z3795⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5041,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5545,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2878,Z6764,Z2878,Z2878⟩,⟨(R Z4195 u91 91),Z7223,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4419,Z7414,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u104 Z2075 104),(R (R Z5673 u43 43) u107 107),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3382,(R Z6881 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),Z4664,(R Z7593 u28 28),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R (R Z5386 u43 43) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z5785,Z2336,Z2336⟩,⟨Z3618,Z6983,Z3618,Z3618⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4977,(R (R Z7764 u28 28) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5472 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u51 Z2634 51),Z6517,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3840,Z7112,Z3840,Z3840⟩⟩,⟨⟨Z869,Z5200,Z869,Z869⟩,⟨(R u104 Z1855 104),Z5574,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6787,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4251,(R Z7254 u28 28),Z4251,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4298,(R Z7290 u116 116),(R u65 Z27 65)⟩,⟨(R u51 Z935 51),(R Z5222 u96 96),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1919,(R Z5607 u96 96),Z1919,Z1919⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),(R Z6816 u116 116),(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨Z297,(R Z4468 u96 96),(R Z7450 u28 28),Z297⟩,⟨(R u7 Z1145 7),Z5328,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z5703,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R Z492 u76 76),Z4732,(R Z7630 u116 116),(R Z492 u76 76)⟩,⟨Z1461,Z5415,Z1461,Z1461⟩,⟨(R Z2450 u107 107),(R (R Z5812 u43 43) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3712,(R Z7025 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5003 u43 43) u107 107),Z7799,(R u7 Z720 7)⟩,⟨Z1736,(R Z5497 u91 91),Z1736,Z1736⟩,⟨Z2758,Z6731,Z2758,Z2758⟩,⟨Z3881,(R Z7156 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7325,(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5255,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5626 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6844 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4545,(R Z7477 u116 116),(R u71 Z332 71)⟩,⟨Z1197,Z5352,Z1197,Z1197⟩,⟨Z2254,Z5732,Z2254,Z2254⟩,⟨Z3534,Z6932,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z564 12),Z4940,Z7660,(R u12 Z564 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5436 u91 91) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3760,Z7054,Z3760,Z3760⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5026 u43 43) u107 107),(R Z7851 u116 116),(R u12 Z770 12)⟩,⟨Z1760,(R (R Z5523 u43 43) u107 107),Z1760,Z1760⟩,⟨Z2854,Z6751,Z2854,Z2854⟩,⟨(R (R Z4087 u43 43) u107 107),Z7198,(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4376,(R Z7375 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R (R Z5279 u43 43) u107 107),Z1062,Z1062⟩,⟨(R u104 Z2058 104),Z5653,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3331,Z6862,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4613 u43 43) u107 107),Z7536,(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5372,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5765,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩,⟨⟨Z646,(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7737 u28 28),Z646⟩,⟨Z1594,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1594,Z1594⟩,⟨Z2596,Z5977,Z2596,Z2596⟩,⟨Z3805,Z7074,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),Z5046,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5552 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6769 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4204 u96 96),Z7227,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4428 u96 96),Z7419,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5310,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2079 104),(R (R Z5678 u43 43) u107 107),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩,⟨⟨Z440,Z4678,Z7597,Z440⟩,⟨(R u94 Z1320 94),Z5391,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5789 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3641,(R Z6992 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z680,(R (R (R Z4982 u43 43) u96 96) u107 107),Z7769,Z680⟩,⟨(R u65 Z1692 65),(R (R (R Z5477 u43 43) u91 91) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u51 Z2669 51),Z6589,(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3859,(R Z7128 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R Z887 u20 20),Z5205,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1868 u116 116),Z5583,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2961 121),Z6792,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4256 u91 91),Z7261,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4306,Z7295,(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R Z5235 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1923,(R Z5611 u96 96),Z1923,Z1923⟩,⟨(R (R Z3093 u28 28) u64 64),Z6822,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4484,Z7457,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5338,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u46 46),Z5707,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3498,Z6917,Z3498,Z3498⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4925,Z7636,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5421 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3733,Z7038,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z733 71),Z5011,(R Z7815 u116 116),(R u71 Z733 71)⟩,⟨Z1744,(R Z5506 u91 91),Z1744,Z1744⟩,⟨(R (R Z2769 u118 118) u125 125),Z6737,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3886,(R Z7168 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4343 u91 91),Z7336,(R u65 Z64 65)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5634 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3255,Z6848,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z336 7),Z4562,(R Z7488 u116 116),(R u7 Z336 7)⟩,⟨(R Z1208 u20 20),Z5356,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u12 Z2258 12),Z5741,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3548,Z6937,Z3548,Z3548⟩⟩,⟨⟨Z609,Z4944,Z7672,Z609⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5442 u91 91) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2538 121),Z5850,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3775,Z7059,Z3775,Z3775⟩⟩,⟨⟨Z782,Z5030,Z782,Z782⟩,⟨Z1764,Z5529,Z1764,Z1764⟩,⟨Z2865,Z6755,Z2865,Z2865⟩,⟨Z4100,Z7204,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4387 u43 43) u107 107),(R Z7386 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z5285,Z1072,Z1072⟩,⟨(R u104 Z2064 104),Z5661,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3339,(R Z6867 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4618 u43 43) u107 107),Z7571,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5376,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z5772,Z2295,Z2295⟩,⟨Z3595,(R Z6972 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z651,(R Z4962 u91 91),(R Z7744 u28 28),Z651⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5462 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6073,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3826,Z7079,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z847 65),Z5055,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R (R Z5557 u43 43) u107 107),Z1832,Z1832⟩,⟨(R u57 Z2933 57),(R Z6777 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4218 u43 43) u107 107),Z7241,(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4435 u43 43) u96 96) u107 107),Z7425,Z247⟩,⟨(R u94 Z1110 94),(R Z5315 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨Z3434,Z6890,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z456 12),Z4684,(R Z7603 u116 116),(R u12 Z456 12)⟩,⟨Z1328,Z5396,Z1328,Z1328⟩,⟨(R Z2423 u43 43),(R (R Z5794 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3647,Z7002,Z3647,Z3647⟩⟩,⟨⟨(R u94 Z686 94),(R Z4988 u96 96),Z7775,(R u94 Z686 94)⟩,⟨(R u65 Z1700 65),(R Z5481 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6714,Z2677,Z2677⟩,⟨Z3863,(R Z7134 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z897,(R (R Z5209 u91 91) u96 96),Z897,Z897⟩,⟨Z1879,(R Z5588 u96 96),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6799,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4266,Z7265,Z4266,Z4266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u43 43) u107 107),Z7275,(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z5214 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1900,(R Z5595 u96 96),Z1900,Z1900⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R Z4448 u96 96),Z7440,Z270⟩,⟨(R Z1125 u118 118),(R Z5320 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨Z485,Z4712,Z7615,Z485⟩,⟨(R Z1363 u28 28),Z5402,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,(R (R Z5800 u43 43) u107 107),Z2431,Z2431⟩,⟨Z3671,Z7008,Z3671,Z3671⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4993 u43 43) u107 107),(R Z7785 u116 116),(R Z700 u110 110)⟩,⟨Z1712,(R Z5488 u91 91),Z1712,Z1712⟩,⟨Z2719,Z6719,Z2719,Z2719⟩,⟨Z3874,Z7144,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4316 u91 91),Z7301,(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z5245 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5618 u43 43) u96 96) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6833,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4506,Z7465,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5344 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5715,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z550 12),Z4931,(R Z7645 u28 28),(R u12 Z550 12)⟩,⟨(R u94 Z1478 94),(R Z5427 u91 91),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5826,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3752,(R Z7043 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z745 71),Z5018,(R Z7828 u116 116),(R u71 Z745 71)⟩,⟨Z1753,(R (R (R Z5512 u43 43) u96 96) u107 107),Z1753,Z1753⟩,⟨Z2827,Z6742,Z2827,Z2827⟩,⟨Z4068,Z7185,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4360 u91 91),(R Z7358 u28 28),(R u65 Z69 65)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5640 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6854 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4584,(R Z7510 u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),Z5362,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2263 u43 43),(R (R Z5753 u43 43) u107 107),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3568,(R Z6944 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z629,Z4950,Z7705,Z629⟩,⟨Z1557,(R Z5447 u91 91),Z1557,Z1557⟩,⟨(R Z2556 u115 115),Z5860,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3783,Z7067,Z3783,Z3783⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5038,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1814 u115 115),(R (R Z5542 u43 43) u107 107),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2875,Z6761,Z2875,Z2875⟩,⟨Z4190,Z7218,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4408,Z7411,(R u84 Z186 84)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u104 Z2072 104),Z5670,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),Z4640,(R Z7589 u28 28),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5382 u43 43) u107 107),Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z5778,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,Z6979,Z3615,Z3615⟩⟩,⟨⟨Z663,Z4967,(R Z7753 u28 28),Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5469 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u51 Z2623 51),Z6337,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3832,Z7091,Z3832,Z3832⟩⟩,⟨⟨(R u65 Z856 65),Z5197,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z5566,Z1846,Z1846⟩,⟨(R u57 Z2945 57),Z6784,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4244,(R Z7250 u28 28),Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,(R Z7281 u116 116),(R u65 Z23 65)⟩,⟨Z910,(R Z5219 u91 91),Z910,Z910⟩,⟨Z1909,(R (R (R Z5599 u43 43) u96 96) u107 107),Z1909,Z1909⟩,⟨(R u57 Z3031 57),Z6812,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z294,(R Z4462 u96 96),(R Z7446 u28 28),Z294⟩,⟨(R u7 Z1137 7),(R Z5325 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z5696,Z2140,Z2140⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩,⟨⟨(R Z489 u76 76),Z4724,Z7627,(R Z489 u76 76)⟩,⟨(R u84 Z1435 84),Z5407,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2443,(R (R Z5805 u43 43) u107 107),Z2443,Z2443⟩,⟨Z3707,Z7018,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z714 7),Z4998,Z7795,(R u7 Z714 7)⟩,⟨Z1729,(R Z5493 u91 91),Z1729,Z1729⟩,⟨(R (R Z2743 u54 54) u61 61),Z6725,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3878,Z7152,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u91 91),Z7320,(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5250,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1963 104),(R (R (R Z5623 u43 43) u96 96) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3211,(R Z6840 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),Z4532,Z7471,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5349 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5724 u43 43) u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3528,Z6928,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z557 12),Z4936,Z7653,(R u12 Z557 12)⟩,⟨Z1487,(R (R Z5433 u91 91) u96 96),Z1487,Z1487⟩,⟨(R u104 Z2489 104),Z5837,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3757,Z7050,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5022 u43 43) u107 107),Z7841,(R u71 Z751 71)⟩,⟨Z1757,(R Z5519 u96 96),Z1757,Z1757⟩,⟨(R u51 Z2842 51),Z6747,(R u51 Z2842 51),(R u51 Z2842 51)⟩,⟨Z4082,Z7194,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4371 u96 96),Z7366,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5276,Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z5649 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z6859,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4600 u43 43) u107 107),Z7518,(R u71 Z365 71)⟩,⟨Z1235,Z5369,Z1235,Z1235⟩,⟨Z2285,(R (R Z5758 u43 43) u107 107),Z2285,Z2285⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩,⟨⟨Z638,(R Z4954 u91 91),(R Z7728 u116 116),Z638⟩,⟨Z1564,(R Z5452 u91 91),Z1564,Z1564⟩,⟨(R Z2582 u54 54),Z5871,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3800,Z7071,Z3800,Z3800⟩⟩,⟨⟨Z811,Z5043,Z811,Z811⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨Z2885,Z6766,Z2885,Z2885⟩,⟨(R Z4196 u91 91),Z7224,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4420,Z7415,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5302,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2076 104),(R (R Z5674 u43 43) u107 107),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3384,(R Z6883 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),Z4666,(R Z7594 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5387 u43 43) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5786,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3619,Z6985,Z3619,Z3619⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4978,(R Z7765 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u51 Z2635 51),(R Z6525 u116 116),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3841,(R Z7116 u116 116),Z3841,Z3841⟩⟩,⟨⟨Z881,Z5201,Z881,Z881⟩,⟨(R u104 Z1857 104),Z5575,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4252,(R (R Z7255 u28 28) u116 116),Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4300,(R Z7292 u116 116),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z5223,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,(R (R (R Z5608 u43 43) u96 96) u107 107),Z1920,Z1920⟩,⟨Z3071,Z6817,Z3071,Z3071⟩⟩,⟨⟨Z298,Z4474,(R (R Z7451 u28 28) u116 116),Z298⟩,⟨(R u7 Z1146 7),(R (R Z5331 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),Z5704,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3472,Z6905,Z3472,Z3472⟩⟩,⟨⟨Z493,Z4921,Z7631,Z493⟩,⟨Z1464,Z5416,Z1464,Z1464⟩,⟨Z2451,(R (R Z5814 u43 43) u107 107),Z2451,Z2451⟩,⟨Z3713,(R Z7032 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z722 7),Z5006,(R Z7801 u116 116),(R u7 Z722 7)⟩,⟨Z1740,(R Z5498 u91 91),Z1740,Z1740⟩,⟨Z2761,Z6732,Z2761,Z2761⟩,⟨Z3882,Z7159,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4335 u43 43) u91 91) u107 107),Z7326,(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5256,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5629 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4548,Z7483,(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z5353,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u12 Z2255 12),Z5734,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3545,Z6933,Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4941,(R Z7665 u116 116),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5437 u91 91) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u57 (R u51 Z2509 51) 57),Z5842,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3762,Z7055,Z3762,Z3762⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5027 u43 43) u107 107),(R Z7852 u116 116),(R u12 Z771 12)⟩,⟨Z1761,Z5524,Z1761,Z1761⟩,⟨Z2855,Z6752,Z2855,Z2855⟩,⟨(R (R Z4088 u43 43) u107 107),Z7199,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4380,Z7377,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R (R Z5281 u43 43) u107 107),Z1064,Z1064⟩,⟨(R u104 Z2059 104),(R (R Z5654 u43 43) u107 107),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4614 u43 43) u107 107),Z7548,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1245 57),(R (R Z5373 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5766,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩,⟨⟨Z647,(R Z4958 u91 91),(R Z7738 u28 28),Z647⟩,⟨Z1595,(R Z5457 u91 91),Z1595,Z1595⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6001,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3806,Z7075,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),Z5052,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R Z5553 u43 43) u107 107),Z1826,Z1826⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6771,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨Z4206,Z7230,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4430 u96 96),Z7420,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨(R u104 Z2080 104),(R (R Z5679 u43 43) u107 107),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨Z446,Z4680,Z7598,Z446⟩,⟨Z1322,Z5393,Z1322,Z1322⟩,⟨(R Z2347 u125 125),(R (R Z5790 u43 43) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3642,(R Z6994 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u94 Z681 94),(R Z4983 u96 96),Z7772,(R u94 Z681 94)⟩,⟨(R u65 Z1694 65),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u51 Z2671 51),Z6597,(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3860,(R Z7129 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4260,Z7262,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4308,(R Z7297 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z5237 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R Z5614 u96 96),Z1924,Z1924⟩,⟨(R (R Z3094 u28 28) u64 64),Z6823,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4486,(R Z7459 u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5339,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R (R Z5708 u43 43) u107 107),Z2164,Z2164⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4926,Z7637,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5422 u43 43) u91 91) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z5820,Z2461,Z2461⟩,⟨Z3735,Z7039,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5012 u43 43) u107 107),Z7819,(R u71 Z736 71)⟩,⟨Z1746,(R Z5507 u91 91),Z1746,Z1746⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6738 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4056,(R Z7170 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4346 u91 91),Z7337,(R u65 Z65 65)⟩,⟨Z1032,Z5267,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5635 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,Z6849,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z337 7),Z4568,(R Z7502 u28 28),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),Z5357,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,Z5742,Z2259,Z2259⟩,⟨Z3550,Z6938,Z3550,Z3550⟩⟩,⟨⟨Z615,Z4945,(R Z7683 u116 116),Z615⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5443 u91 91),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7060,Z3776,Z3776⟩⟩,⟨⟨Z788,Z5032,Z788,Z788⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2866,Z6756,Z2866,Z2866⟩,⟨Z4108,Z7211,Z4108,Z4108⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4388 u43 43) u107 107),(R Z7393 u116 116),Z141⟩,⟨Z1073,Z5286,Z1073,Z1073⟩,⟨(R u104 Z2067 104),(R (R Z5663 u43 43) u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3341,Z6868,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4619 u43 43) u107 107),Z7577,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5378,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z5773,Z2310,Z2310⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩,⟨⟨Z652,(R Z4963 u91 91),(R (R Z7746 u28 28) u116 116),Z652⟩,⟨(R Z1603 u96 96),(R (R (R Z5464 u43 43) u91 91) u107 107),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6245,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3827,(R Z7080 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z849 65),Z5056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R (R Z5558 u43 43) u107 107),Z1833,Z1833⟩,⟨(R u57 Z2936 57),Z6780,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4220 u43 43) u107 107),Z7244,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4436 u43 43) u96 96) u107 107),Z7426,Z265⟩,⟨(R u94 Z1113 94),(R Z5316 u91 91),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2089 57),Z5684,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3437,(R Z6891 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z459,Z4686,Z7604,Z459⟩,⟨(R u94 Z1331 94),Z5397,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2426 u43 43),(R (R Z5795 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3651,Z7003,Z3651,Z3651⟩⟩,⟨⟨Z689,(R Z4989 u96 96),Z7778,Z689⟩,⟨(R u65 Z1701 65),(R Z5482 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,Z6715,Z2678,Z2678⟩,⟨Z3864,(R (R Z7135 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z899,(R Z5210 u91 91),Z899,Z899⟩,⟨Z1885,(R (R (R Z5589 u43 43) u96 96) u107 107),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6802,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4267,Z7266,Z4267,Z4267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4279 u43 43) u107 107),(R Z7276 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R Z5215 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,(R Z5596 u96 96),Z1902,Z1902⟩,⟨(R u57 (R u51 Z3020 51) 57),Z6809,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨Z271,(R Z4455 u96 96),(R Z7442 u116 116),Z271⟩,⟨Z1129,(R Z5321 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z6897,Z3447,Z3447⟩⟩,⟨⟨Z486,Z4716,(R Z7616 u116 116),Z486⟩,⟨(R Z1364 u28 28),Z5404,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,(R (R Z5801 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3672,Z7009,Z3672,Z3672⟩⟩,⟨⟨Z705,Z4994,(R Z7792 u116 116),Z705⟩,⟨Z1723,(R Z5490 u91 91),Z1723,Z1723⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3875,Z7145,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4318 u91 91) u96 96),Z7303,(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5246 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z5619 u43 43) u96 96) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6835,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4510,(R Z7466 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5345 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5716,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3521,Z6924,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z551 12),Z4933,(R Z7648 u28 28),(R u12 Z551 12)⟩,⟨(R u94 Z1479 94),(R Z5428 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5833,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3753,Z7044,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z746 71),Z5019,(R Z7830 u116 116),(R u71 Z746 71)⟩,⟨Z1754,(R Z5514 u96 96),Z1754,Z1754⟩,⟨(R u51 Z2830 51),Z6744,(R u51 Z2830 51),(R u51 Z2830 51)⟩,⟨(R Z4072 u96 96),Z7191,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4364 u91 91),(R (R Z7360 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5641 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6855,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4590 u43 43) u107 107),(R Z7512 u28 28),(R u71 Z362 71)⟩,⟨Z1224,Z5363,Z1224,Z1224⟩,⟨Z2279,(R (R Z5754 u43 43) u107 107),Z2279,Z2279⟩,⟨Z3569,(R Z6949 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z632,Z4951,Z7714,Z632⟩,⟨Z1560,(R Z5448 u91 91),Z1560,Z1560⟩,⟨Z2560,Z5861,Z2560,Z2560⟩,⟨Z3789,Z7068,Z3789,Z3789⟩⟩,⟨⟨(R Z808 u96 96),Z5039,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5543,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2876 u115 115),(R Z6762 u116 116),(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z4191,Z7219,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4412,Z7412,(R Z189 u76 76)⟩,⟨Z1079,Z5297,Z1079,Z1079⟩,⟨(R u104 Z2073 104),Z5671,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3375,(R Z6879 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R Z7590 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5383 u43 43) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z5783,Z2332,Z2332⟩,⟨Z3616,(R Z6980 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4970 u43 43) u107 107),(R (R Z7757 u28 28) u116 116),(R Z673 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5470 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u51 Z2629 51),(R Z6341 u116 116),(R u51 Z2629 51),(R u51 Z2629 51)⟩,⟨Z3833,(R Z7097 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z859,Z5198,Z859,Z859⟩,⟨(R u104 Z1849 104),Z5570,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4246,(R Z7251 u28 28),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4291,Z7287,(R u65 Z25 65)⟩,⟨Z915,(R Z5220 u91 91),Z915,Z915⟩,⟨Z1911,(R Z5604 u96 96),Z1911,Z1911⟩,⟨(R u57 (R u51 Z3033 51) 57),Z6814,(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨Z295,(R Z4464 u96 96),(R Z7447 u28 28),Z295⟩,⟨(R u7 Z1141 7),(R Z5326 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5697,Z2145,Z2145⟩,⟨Z3455,Z6901,Z3455,Z3455⟩⟩,⟨⟨(R Z490 u76 76),Z4726,(R Z7628 u116 116),(R Z490 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5413,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R Z2448 u107 107),(R (R Z5806 u43 43) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3708,Z7019,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),Z4999,(R Z7796 u116 116),(R u7 Z716 7)⟩,⟨Z1731,(R Z5495 u91 91),Z1731,Z1731⟩,⟨(R (R Z2744 u54 54) u61 61),Z6727,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3879,Z7154,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u91 91),(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5251,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5624 u43 43) u96 96) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),Z4540,(R Z7472 u116 116),(R u71 Z330 71)⟩,⟨Z1182,(R Z5350 u96 96),Z1182,Z1182⟩,⟨Z2242,Z5725,Z2242,Z2242⟩,⟨Z3530,(R Z6930 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z559 12),(R Z4937 u91 91),(R Z7658 u116 116),(R u12 Z559 12)⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5434 u43 43) u91 91) u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u104 Z2498 104),Z5839,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3758,(R Z7051 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z754,(R (R Z5023 u43 43) u107 107),(R Z7842 u116 116),Z754⟩,⟨Z1758,Z5521,Z1758,Z1758⟩,⟨(R u51 Z2843 51),Z6748,(R u51 Z2843 51),(R u51 Z2843 51)⟩,⟨Z4084,Z7195,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4372 u96 96),Z7367,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5277 u43 43) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z5650 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4610 u43 43) u107 107),(R Z7520 u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z5370,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u107 107),(R (R Z5759 u43 43) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3575,(R Z6957 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z641,(R Z4955 u91 91),(R Z7733 u28 28),Z641⟩,⟨Z1566,(R Z5453 u91 91),Z1566,Z1566⟩,⟨(R Z2585 u54 54),Z5872,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3801,(R Z7072 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),Z5044,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z5549,Z1820,Z1820⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6767,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z4200,(R Z7225 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4422 u96 96),Z7416,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5308,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2077 104),(R (R Z5676 u43 43) u107 107),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),Z4668,(R (R Z7595 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u94 Z1315 94),(R (R Z5388 u43 43) u107 107),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5787,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,Z6988,Z3620,Z3620⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4979 u96 96),(R (R Z7766 u28 28) u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u51 Z2667 51),(R Z6553 u28 28),(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3854,Z7119,Z3854,Z3854⟩⟩,⟨⟨Z882,Z5202,Z882,Z882⟩,⟨Z1859,Z5576,Z1859,Z1859⟩,⟨(R u121 Z2956 121),Z6790,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4254 u91 91),(R Z7256 u28 28),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4302,Z7293,(R u65 Z29 65)⟩,⟨(R u84 Z944 84),Z5233,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1921,(R Z5609 u96 96),Z1921,Z1921⟩,⟨Z3079,Z6818,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4478 u43 43) u107 107),(R Z7452 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5334,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2160,Z5705,Z2160,Z2160⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨(R Z519 u43 43),(R Z4922 u91 91),(R Z7633 u28 28),(R Z519 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5417,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),(R (R Z5815 u43 43) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3715,Z7035,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z723 7),Z5008,(R Z7806 u116 116),(R u7 Z723 7)⟩,⟨Z1741,(R Z5503 u91 91),Z1741,Z1741⟩,⟨(R (R Z2766 u118 118) u125 125),Z6733,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3883,(R Z7161 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4336 u43 43) u91 91) u107 107),Z7332,(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5259 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),(R Z5630 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4554 u43 43) u107 107),(R Z7484 u116 116),Z334⟩,⟨(R Z1205 u20 20),(R (R Z5354 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2256,Z5736,Z2256,Z2256⟩,⟨Z3546,Z6934,Z3546,Z3546⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4942,Z7670,(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5439 u91 91) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2512 57),Z5848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7056,Z3763,Z3763⟩⟩,⟨⟨Z774,(R (R Z5028 u43 43) u107 107),Z774,Z774⟩,⟨Z1762,Z5525,Z1762,Z1762⟩,⟨Z2859,Z6753,Z2859,Z2859⟩,⟨Z4092,(R Z7200 u116 116),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4384,Z7379,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R (R Z5283 u43 43) u107 107),Z1067,Z1067⟩,⟨(R u104 Z2061 104),Z5655,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3335,Z6865,Z3335,Z3335⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4615 u43 43) u107 107),(R Z7562 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1248 57),Z5374,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5767,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3593,Z6967,Z3593,Z3593⟩⟩,⟨⟨Z649,(R Z4959 u91 91),(R (R Z7739 u28 28) u116 116),Z649⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5460 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6041,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3809,Z7076,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z843 65),Z5053,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R (R Z5555 u43 43) u107 107),Z1827,Z1827⟩,⟨(R u104 Z2914 104),Z6772,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4207,Z7232,Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4433 u43 43) u96 96) u107 107),(R Z7421 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5313 u91 91),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2081 104),Z5680,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z452 12),Z4682,Z7601,(R u12 Z452 12)⟩,⟨(R u94 Z1325 94),Z5394,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2401,(R (R Z5792 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3644,(R (R Z6999 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z683,(R Z4985 u96 96),Z7773,Z683⟩,⟨(R u65 Z1695 65),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u51 Z2672 51),(R Z6709 u116 116),(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3861,(R Z7130 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z892 84),Z5207,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,Z5585,Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4263 u96 96),(R Z7263 u116 116),(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4311,Z7298,(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5238 u43 43) u96 96) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R Z5615 u96 96),Z1931,Z1931⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6827 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4488,Z7461,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5340 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4927,Z7639,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1474 94),(R Z5423 u91 91),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5821,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3737,Z7040,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z739 71),Z5013,(R Z7821 u116 116),(R u71 Z739 71)⟩,⟨Z1749,(R Z5508 u91 91),Z1749,Z1749⟩,⟨(R Z2771 u125 125),Z6739,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4058,(R Z7172 u116 116),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4347 u91 91),(R Z7341 u116 116),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5268 u43 43) u107 107),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5636 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3257,Z6850,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z339 7),Z4576,Z7503,(R u7 Z339 7)⟩,⟨Z1212,Z5359,Z1212,Z1212⟩,⟨(R u12 Z2260 12),Z5748,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3563,Z6939,Z3563,Z3563⟩⟩,⟨⟨Z620,Z4946,(R Z7688 u28 28),Z620⟩,⟨Z1553,(R Z5444 u91 91),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z5857,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7061,Z3778,Z3778⟩⟩,⟨⟨Z799,Z5033,Z799,Z799⟩,⟨(R u51 Z1771 51),Z5531,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R Z2872 u115 115),Z6757,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z4112,Z7215,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4392,Z7403,(R Z164 u20 20)⟩,⟨Z1074,Z5290,Z1074,Z1074⟩,⟨(R u104 Z2068 104),Z5664,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4620 u43 43) u107 107),(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5379,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5775,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,Z6975,Z3609,Z3609⟩⟩,⟨⟨Z653,(R Z4964 u91 91),(R Z7750 u28 28),Z653⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5465 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u51 Z2618 51),(R Z6309 u28 28),(R u51 Z2618 51),(R u51 Z2618 51)⟩,⟨Z3828,Z7081,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z851 65),(R Z5193 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,Z5560,Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6781,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4224,(R Z7246 u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z267,(R Z4440 u96 96),Z7428,Z267⟩,⟨Z1114,(R Z5317 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5685,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩,⟨⟨Z473,Z4690,(R Z7610 u116 116),Z473⟩,⟨(R Z1338 u122 122),Z5399,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2427 u43 43),(R (R Z5796 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3661,Z7005,Z3661,Z3661⟩⟩,⟨⟨(R u94 Z690 94),(R Z4990 u96 96),Z7779,(R u94 Z690 94)⟩,⟨(R u65 Z1703 65),(R Z5484 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6716,Z2680,Z2680⟩,⟨Z3866,Z7138,Z3866,Z3866⟩⟩,⟨⟨(R u84 Z901 84),(R Z5211 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5590 u96 96),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6804 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4272,Z7269,Z4272,Z4272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39457 ok39457)
