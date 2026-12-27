import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 122052770775128) (lf 155653)) (node (lf 11476983971) (lf 9371900851529957670964) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 134702523695130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 855765300040679444) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 131953878499386) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 134703462678598) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 1071939182068957206) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8412670170690432434248) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 792708308187611144) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 747687705076613156) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 9372063002007264231514) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 7453178237092054122508) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 104465953390654) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 900822184887795766) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 1103475378200330276) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 7010483406417541988374) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 954862086377865268) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 112163608428616) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107217) (lf 7231862355198526914592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 9371756723147742019612) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8855464086054305038408) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973270551) (lf 882780299661443080) (lf 5973270551) (lf 5973270551)) (node (lf 2007229) (lf 828759099599880230) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638229) (lf 9150539918246993887276) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 9372063008604333998182) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 7305676342096147333132) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 122058139484248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1026930672914726966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 134701315325990) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 7305676347593705472022) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695883) (lf 14227767303) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 828744803935240200) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 792721502327144480) (lf 679987) (lf 679987))) (node (node (lf 86871553228934) (lf 139648446742556) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503480342) (lf 9371954907919625748556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991321) (lf 5682263784414951669772) (lf 991321) (lf 991321)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 900818886352879668) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 134699301928968) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 76972793987084) (lf 15369789635) (lf 15369789635)) (node (lf 3473719) (lf 8191291221909447508030) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 1035953265466703926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 134703731900490) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7453367393773962166294) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 131956697071716) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8855446076609906966672) (lf 7674566185375712411656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958517) (lf 7674737335355692335136) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 8412724189696705167388) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9150611997831264501844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 5682272791614206427148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 101166881636400) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 136351522422836) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 1103478675661520916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 6051252713483388846100) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490121) (lf 936857580050448454) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150593965840568942644) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1103473178908606496) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 891794097059708948) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 10469212171) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 8412616119798322495546) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 134703731245130) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 7010483408616565243930) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 1144050653854679160) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8265123239698251857992) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 909828288926007304) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 119858310889516) (lf 1286173) (lf 1286173)) (node (lf 1144019321196232862) (lf 9371981940512506298464) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612319) (lf 6125039685380314759180) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178789) (lf 936856486981271620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 13422362678) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 1103490771363348516) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 720658410730946582) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980976582794) (lf 1144013270459334708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 125357748158536) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 5534689829625983565832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124990160) (lf 8191093047033168429088) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626117) (lf 1035913683047727132) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 9150620998433449492552) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856315781190) (lf 8191246156226359771144) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 69826438225983) (lf 909828290939273254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846764701413228684) (lf 8855446056262632734764) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 792710506137124876) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 7305793463174249873470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 1144024264971190326) (lf 15503581351) (lf 15503581351)) (node (lf 13893214411) (lf 1103490771766001706) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248842) (lf 8191147084731138834454) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579145) (lf 675614716802023432) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 936849888300892192) (lf 2007251) (lf 2007251))) (node (node (lf 2214780949) (lf 8486403079600620503068) (lf 2214780949) (lf 2214780949)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 6272559594774731063308) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 8781650069469870669862) (lf 3416479) (lf 3416479))) (node (node (lf 12819112095) (lf 1080962874132054068) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1103472078054785036) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 6493929535256949604372) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 1071961172301512766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 1080990361923141686) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724082885) (lf 16443179112) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 7453376400973216923670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (node (lf 696403) (lf 6272631650169745866760) (lf 696403) (lf 696403)) (node (lf 2007221) (lf 8781541979780278698016) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 9372062998708729348180) (lf 12685107381) (lf 12685107381)) (node (lf 122060489244826) (lf 6493929530858903093260) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326221) (lf 855780693203468336) (lf 3326221) (lf 3326221))) (node (node (lf 123156108132508) (lf 8412616116499787612212) (lf 123156108132508) (lf 123156108132508)) (node (lf 1630279) (lf 134700107235348) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 7010483405318030360596) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342667) (lf 108858631192646) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 9150611980239078457396) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 1103486373048336416) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 81370840498196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 9150503897146556252218) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 134705073340504) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 720660608680460314) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 810733698457960476) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 9150566955237920948296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714497172) (lf 101164197412872) (lf 134154714497172) (lf 134154714497172)) (node (lf 1693419988130267224) (lf 855774095059959844) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8855473108646722584676) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 7674566187574735667212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 108864000032838) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 15033172022) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 134701181108260) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 7305649325995941199894) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81605370723245044590002182) (lf 136348502523958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 139651399532616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 828743704423596040) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990543024) (lf 7674593220167616217120) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 9372062992111659581512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 936823495189987336) (lf 6510288981) (lf 6510288981)) (node (lf 140204310388959) (lf 101166210678822) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214846491) (lf 8855464070661142249516) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1103475376321282056) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 909828289194442764) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 7674737351848366751806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 1008922871206674486) (lf 11208532105) (lf 11208532105)) (node (lf 13893198019) (lf 134702523875376) (lf 13893198019) (lf 13893198019)) (node (lf 130857051963562) (lf 936849887629803542) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 828747002958528520) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 5972959255) (lf 8043735265026314502172) (lf 5972959255) (lf 5972959255)) (node (lf 105016045559979) (lf 9150566961834990714964) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 7231790286609372577804) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 101166478983210) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1103489670241091596) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 8191029990041315360788) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309887) (lf 891820484265033796) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 4899086345) (lf 4899086345)) (node (lf 10994466657705893576714) (lf 1144050653250650166) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 1103503967247908926) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 8781541974282720559126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 1008926172627337306) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 139654620758136) (lf 132503030833297) (lf 132503030833297)) (node (lf 679955) (lf 7305658325498614562824) (lf 679955) (lf 679955)) (node (lf 991351) (lf 936836690403262496) (lf 991351) (lf 991351))) (node (node (lf 102814874558611) (lf 9150395803058917769260) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 9150593986731289870426) (lf 12685058205) (lf 12685058205)) (node (lf 6510338139) (lf 7674521151578461880332) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 909823887658270768) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 8486421107193269551156) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 1103472078725873686) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273482279) (lf 8191075026037589147668) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178833) (lf 1071965570348154950) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 9150666023434607001652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 999887086058979360) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108012517094375590) (lf 7010456384819777716246) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112709673787525) (lf 12080021515) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 9150611983537613340730) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 855768598575562778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004465171) (lf 8412526031313100505116) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 8855446071655795523656) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973368903) (lf 855758701897170952) (lf 5973368903) (lf 5973368903)) (node (lf 136905708437688) (lf 909817290588504100) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397525) (lf 7822338316140471222316) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 9372026978707803340900) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7305649320498383061004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 111063023288394) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 16643981366) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 1103486373450989606) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960227) (lf 7305658333195195957270) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433745) (lf 1008908580441292858) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8191020976244990836744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 7822230220957683957892) (lf 125354795368476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437260579116744491030) (lf 9371900864724097204300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967257) (lf 1071931485487562760) (lf 8120967257) (lf 8120967257)) (node (lf 140204243271870) (lf 855775195645329446) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1103486371437723656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 891789697939456012) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8781541996272953114686) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 1117012562409111606) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 134701986414640) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 7305766419586253045782) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 828750301493461000) (lf 132506252353681) (lf 132506252353681)) (node (lf 1108019663920054450) (lf 7305793446681575456800) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972860937) (lf 9150539909450900865052) (lf 5972860937) (lf 5972860937)) (node (lf 105015911276715) (lf 9150593983432754987092) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 666609716570521612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 909820589123387434) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 1103464382010146836) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604253569890156580) (lf 7231817312605183361044) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 999906875724726340) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 134703328460868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194319) (lf 936831191771381782) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8855355999663247949896) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 6494019600652427411464) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1071944679627096096) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194820755) (lf 1035922479140749356) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 9150621008329054142554) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 6272586616372495335436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 1071953475720118320) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 8412670159695316156468) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 1103486372377247766) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273252903) (lf 828753600833699860) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 1071967769371279434) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 130849266532440) (lf 286725)) (node (lf 12013854883) (lf 8265123228703135580212) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1103489671180615706) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 882786896731209748) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 134703462809670) (lf 5436465227) (lf 5436465227)) (node (lf 17114718439) (lf 1071939182069088278) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1117019160485757030) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8855392028460266979400) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 855785093397463048) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 7305676355290286866468) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539944263818) (lf 109962706092076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 9150612004428334268512) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202833862863) (lf 693631314334793740) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 999903583229689918) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 1008908577555300406) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1103478676735262756) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 7305631311597431685142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 981883680853491723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 6493884492663606050824) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 7305649331493499338784) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626131) (lf 10469425180) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 9150611991234194735176) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376022039) (lf 882780300735184904) (lf 6376022039) (lf 6376022039)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638221) (lf 8855419034664868462636) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 9372063014101892137072) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 765688908372852748) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 12348883032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1035937872303685686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 1103512761730449446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 765694405930991638) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 131955623329876) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 7010438362724686807048) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 8781442900588476366880) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 86871553228934) (lf 7822320292945868685340) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 5903624713299868942348) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 91266445148198) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 954862082686631988) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 134699302060040) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 5682272796012252938260) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 936853183077679166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 1080989262411497526) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920104516) (lf 134704134553680) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 1008916276754251848) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906933904) (lf 720650713075810312) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2040053) (lf 891800693055733792) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 8855473099850629562452) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 5903633720499123699724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 101166881767472) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 139650057355316) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 134702523645972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 6125039689778361270292) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162443) (lf 936857581124190278) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 9371954894725486215220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1103478676466827296) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 7674755343157132083220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 954848892238331932) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8486403096093294919738) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 134704133767248) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 7231844337501482516506) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 8412697192288196706376) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308436063486509076) (lf 936849886690279432) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 792723700276658212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236565) (lf 123156845821996) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650795946142) (lf 9150666047623862812768) (lf 139650795946142) (lf 139650795946142)) (node (lf 1144037465621479630) (lf 7010483400919983849484) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195173) (lf 107764488273988) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 13690830902) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 1103492970386636836) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 8781370837496880168982) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980775231620) (lf 1105974) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 126457259802696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 5682263782215928414216) (lf 1712209) (lf 1712209)) (node (lf 132507124990128) (lf 738678306798600224) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670533) (lf 1116978477548355612) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 9371981927318366765128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856315781142) (lf 891787499989942280) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1720444884563640414) (lf 936849888703545382) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846763051944411276) (lf 9150593961442522431532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 792710507210866700) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 7674728344649111994430) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1008918473160097846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 1103496269324222506) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248810) (lf 855785094336987158) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 8191029983444245594120) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007219) (lf 101165807894560) (lf 2007219) (lf 2007219))) (node (node (lf 1543675913) (lf 8855337961075482624028) (lf 1543675913) (lf 1543675913)) (node (lf 1414164371814629418) (lf 9150621000632472748108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973385289) (lf 6493920523659648335884) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 7305703380186586021930) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 1116991671687888948) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 1103475376589717516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 828744804740546580) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 999903577860980798) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 1117019159478976566) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 134706147819630) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897103) (lf 891795195497594902) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 139653412798566) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7674755349754201849888) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 9150620974244193681436) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 8412724223781565628506) (lf 12685107373) (lf 12685107373)) (node (lf 122060489179290) (lf 7231799293808627335180) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162383) (lf 891809489148756016) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505680) (lf 8486403092794760036404) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302198343) (lf 134700107366420) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 1071965570348023878) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 8855473082258443518004) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 1103489671583268896) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846534) (lf 1071938082557329428) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 9150539925943575281722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 16442523736) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 828753601236353050) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 9371927884122838220872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098995421161226388) (lf 7231979435594699227144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712122612) (lf 855774096133701668) (lf 16712122612) (lf 16712122612))) (node (node (lf 1279039888305635348) (lf 136350985551916) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621381278) (lf 720652912099065868) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 15301640246) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 1103512761596231716) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 738672808166719510) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187979) (lf 12482723851) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 116561923440716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 7305577260705321746440) (lf 62128917192777) (lf 62128917192777)) (node (lf 974965) (lf 8191102054232423186464) (lf 974965) (lf 974965))) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 8486457149184428113996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 936823496263729160) (lf 8120901717) (lf 8120901717)) (node (lf 140204310257855) (lf 1071957877524906022) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846487) (lf 9150611975841031946284) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1103478674856214536) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709957996704) (lf 101164465717260) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 891817185730150462) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 1035944469373550646) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 1103496269726875696) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 101165136805910) (lf 1974509) (lf 1974509))) (node (node (lf 1140957193) (lf 16107044871) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353737) (lf 693629115311538184) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 855771896036704288) (lf 1859795) (lf 1859795))) (node (node (lf 5972877321) (lf 8412670146501176623132) (lf 5972877321) (lf 5972877321)) (node (lf 105016045559963) (lf 8412724220483030745172) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967257) (lf 7305577262904345001996) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 855777393594843178) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 112162266251316) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1103490769752735756) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 675621314945531924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 891820485338775620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 109963645616186) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 104461457227838) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143398363182) (lf 7674755344256643710998) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14026940553) (lf 1144034161180262490) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 8043699260418551283784) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 747672310840082440) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 8781587015776552484896) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 11543167020) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 8855464095949909688410) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 675616915825278988) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 936845485422542896) (lf 3408153) (lf 3408153))) (node (node (lf 2617548835) (lf 8855355988668131672116) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1103478675795738646) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 720657311219318804) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 936859779073704010) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 9372026952319524274228) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 1103503965234642976) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720617126) (lf 8191048005539336503318) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552868493) (lf 918833285130780683) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 8855473085556978401338) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 5682227753418909384712) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662138960) (lf 891797394520850458) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3557007381) (lf 8486313007608072929308) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740181) (lf 9150593976835685220424) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368855) (lf 855758702970912776) (lf 5973368855) (lf 5973368855)) (node (lf 16712106168) (lf 999889283538681892) (lf 16712106168) (lf 16712106168))) (node (node (lf 88521223397517) (lf 9150503889449974857772) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 9372063007504822370404) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 738667310608580620) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 114361558040656) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 17046683702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514207752328) (lf 1103489671985922086) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960203) (lf 747680007421476886) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695889) (lf 1144016568994218042) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 666607518621007880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 7674638256163890004000) (lf 974899) (lf 974899))) (node (node (lf 954862087519248516) (lf 126454307012636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578662) (lf 9150566957436944203852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794713) (lf 999873891047030792) (lf 794713) (lf 794713)) (node (lf 140204243140798) (lf 8781505954281794551846) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228112411) (lf 9372026947921477763116) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 1103489669972656136) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806339) (lf 891789699013197836) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 909831584239665214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 1144034160575987766) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1103512762401538096) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 855766398478565398) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 16644137080) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906966728) (lf 7010483398720960593928) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 991349) (lf 882793493800976416) (lf 991349) (lf 991349))) (node (node (lf 5972959241) (lf 9371900838335818137628) (lf 5972959241) (lf 5972959241)) (node (lf 105015911276699) (lf 9371954912317672259668) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 8191020978444014092300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 93465468403754) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1103469879568367636) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604255219358924836) (lf 7305604288900155785236) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162439) (lf 107759119564868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 123157785346106) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 1103503967650562116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194287) (lf 936831192845123606) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252833928) (lf 1117015861950873696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 9150503904843137646664) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 765686709349597192) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 999887085186564128) (lf 974951) (lf 974951))) (node (node (lf 120409073901723) (lf 1080958476085542956) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672815) (lf 9371981937213971415130) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604059) (lf 7010456379322219577356) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 882809992917844030) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 8486457135990288580660) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1103489670912180246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365607) (lf 855785094202769428) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 999913472794493008) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 1071978764487688286) (lf 548869)) (node (lf 15235080355) (lf 9150566944242804670516) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 134700510019610) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 882786897804951572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 139650460008506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1103512763877933126) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 6051252716781923729434) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 9150539933640156676168) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 882806691161735176) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 765702102512386084) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618171440365453450) (lf 112161729380396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139650796044462) (lf 9371972933313251541088) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862815) (lf 693631315408535564) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 104465953521726) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 1116994970222805046) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333810761) (lf 134702523777060) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243913) (lf 720658409657204758) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7526974222789667537028) (lf 1026919677798285323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 119860189937736) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 630578720528236552) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 7674584212968361459744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 954848888547098652) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 9371972920119112007752) (lf 103916265447573) (lf 103916265447573)) (node (lf 5570617367) (lf 7674737322161552801800) (lf 5570617367) (lf 5570617367)) (node (lf 16376496316) (lf 882806693175001126) (lf 16376496316) (lf 16376496316))) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 765688909446594572) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 122058139566174) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 1080973869248479286) (lf 11745419427) (lf 11745419427)) (node (lf 12175202411205714526218) (lf 1103478677137915946) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 7305703369191469744150) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 14228217940) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595529) (lf 7305586267904576503816) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 855785095008075808) (lf 2023669) (lf 2023669))) (node (node (lf 10134634630) (lf 8043681221830785957916) (lf 10134634630) (lf 10134634630)) (node (lf 16644513972) (lf 8855464088253328293964) (lf 16644513972) (lf 16644513972)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 1071947978161979430) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 1026919677798301748) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 666609718516678668) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 999903577189843006) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 1117018059967332406) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495237412451287052) (lf 16443179096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 882787996242837526) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 1026930672914726923) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497424) (lf 139653278580836) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8855446076609772716176) (lf 8191075019440519381000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007269) (lf 8191246169420499304480) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 9371954881531346681884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 9150621005030519259220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 6051207673089068548108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 1071957878195994672) (lf 3260685) (lf 3260685))) (node (node (lf 88521290514576) (lf 7527172400960118521908) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172895966150788) (lf 1103489670777962516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 6493974571253223391252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 8781587036667273412678) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8486529193584326639668) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 134702523744288) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 909808494495481876) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 1035913685262712860) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8855337977568157040698) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 134704133898320) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 7305631313796454940698) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 8855211860285916020764) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8486484168583169130568) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 101164197281800) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 792723701350400036) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236557) (lf 125355869110316) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 9372026976508780085344) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 7231844329804901122060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 107764488405060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 14227767350) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 1103496268921569316) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 6272631657866327261206) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 442379) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 131954818023496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 5903624711100845686792) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919390896) (lf 828753601639006240) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136348821) (lf 102265050841116) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 9150666034429723279432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557378146326) (lf 8781541966586139164680) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1720444884563640382) (lf 101166210547750) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 846764701413179532) (lf 9371954890327439704108) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55530505150531) (lf 1103472077786349576) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101313232) (lf 855785093665898508) (lf 15101313232) (lf 15101313232)) (node (lf 3309873) (lf 882809986475393086) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 1035940071326974006) (lf 11879637157) (lf 11879637157)) (node (lf 13758980291) (lf 134701583630378) (lf 13758980291) (lf 13758980291)) (node (lf 130857723052202) (lf 891813891356016662) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 675614717875765256) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 999900283084193824) (lf 2023651) (lf 2023651))) (node (node (lf 5972877333) (lf 9371846795140289593372) (lf 5972877333) (lf 5972877333)) (node (lf 1414164371814629402) (lf 9150666036628746534988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901717) (lf 828743704692031500) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 792726998811541546) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1103478675124649996) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859747) (lf 7674521155976508391444) (lf 1859747) (lf 1859747)) (node (lf 3211583) (lf 1071961172301643838) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144040757645852726) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1103490773108179006) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 8191246163922941165590) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 1117009263874179079) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 136355548954736) (lf 11879686289) (lf 11879686289)) (node (lf 745555) (lf 738665111585325064) (lf 745555) (lf 745555)) (node (lf 8523817079) (lf 909815091565248544) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008792731) (lf 9150666010240467468316) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 8486511200076538052698) (lf 12685107357) (lf 12685107357)) (node (lf 120410617757850) (lf 7305586270103599759372) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 8191246178216592326704) (lf 3211535) (lf 3211535))) (node (node (lf 123156108132496) (lf 8855337974269622157364) (lf 123156108132496) (lf 123156108132496)) (node (lf 6912811079) (lf 1103512760522489876) (lf 6912811079) (lf 6912811079)) (node (lf 61029942616163) (lf 7305631310497920057364) (lf 61029942616163) (lf 61029942616163)) (node (lf 3457357) (lf 999907975907491910) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 9150620987438333214772) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 936836691275677728) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 5903651740395191353366) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 1035922481355735084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 134705073422430) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 101165405241370) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 7379508363183486566428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 8412724213885960978504) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134154714382484) (lf 7305766411889671651336) (lf 134154714382484) (lf 134154714382484)) (node (lf 136905708437688) (lf 891802892078989348) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279038238836817932) (lf 139649520484396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570650179) (lf 9371981942711529554020) (lf 5570650179) (lf 5570650179)) (node (lf 1144036915530023070) (lf 8191075021639542636556) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 15435874358) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 101166210785318) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 738672809240461334) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1187975) (lf 12483387450) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 126457528238156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 7674512142180183867400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 747685506053357600) (lf 958515) (lf 958515))) (node (node (lf 954862087519248530) (lf 119857237147676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307680295) (lf 8855392030659290234956) (lf 34638307680295) (lf 34638307680295)) (node (lf 729173) (lf 999873890375893000) (lf 729173) (lf 729173)) (node (lf 140203773386943) (lf 7305766428382346068006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 8855473077860397006892) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 134702523547656) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101198496) (lf 855760900920426508) (lf 15101198496) (lf 15101198496)) (node (lf 3473717) (lf 8191246185913173721150) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 1117009263874179126) (lf 11879637129) (lf 11879637129)) (node (lf 14698504387) (lf 134701986283568) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 999900282413105174) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 693629116385280008) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 8191210140623480274976) (lf 1859763) (lf 1859763))) (node (node (lf 2214764553) (lf 8486457122796149047324) (lf 2214764553) (lf 2214764553)) (node (lf 103916399648939) (lf 8486511196778003169364) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 7453151215494289850380) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 855777394668585002) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1103496267310956556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219359170628) (lf 6125012668180596998164) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3547567) (lf 936856480538820676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 112162668904506) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1103490773510832196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 909809594007109654) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 1144034161448697946) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 8265060189303468556360) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 747672311913824264) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 999887084515426336) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073885339) (lf 900814488306368556) (lf 120409073885339) (lf 120409073885339)) (node (lf 851282596235411612) (lf 9150612001129799385178) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 8523620447) (lf 8191029985643268849676) (lf 8523620447) (lf 8523620447)) (node (lf 3162395) (lf 999895880608448560) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 9150503893848021368884) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 134702523662358) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 8781370836397368541204) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 999910174259609674) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 9372062981116543303732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 87968782811168) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 6493974572352735019030) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112710479093893) (lf 918833289358835764) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059301) (lf 9150666026733141884986) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 5903588682303826657288) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138928) (lf 891797395594592282) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5704491029) (lf 8855247889082935050268) (lf 5704491029) (lf 5704491029)) (node (lf 103915996995749) (lf 9371954905720602493000) (lf 103915996995749) (lf 103915996995749)) (node (lf 6376071239) (lf 7305793433487435923464) (lf 6376071239) (lf 6376071239)) (node (lf 3113076) (lf 90166933520420) (lf 3113076) (lf 3113076))) (node (node (lf 86322065875085) (lf 8265096202707324796972) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 9150666050922397696102) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 738667311682322444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 114361558171728) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 954873077803057206) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 1103490771497566246) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040960171) (lf 747680008495218710) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302667) (lf 1144016569262653498) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 5903633718300100444168) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 792721501253402656) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8412724216084984234060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 1071931485487693832) (lf 8120901705) (lf 8120901705)) (node (lf 140203706269886) (lf 882796792335859750) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375596059) (lf 9372062976718496792620) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 1103490769484300296) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 909804096448970764) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 909831585313407038) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1026943867054456886) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 134703329247300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 8191210135125922136086) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 17046757502) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 7231844327605877866504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 882793494874718240) (lf 958565) (lf 958565))) (node (node (lf 1261056276323024916) (lf 8265123215508996046876) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015911211163) (lf 8486529211176512684116) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 666609717644263436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 126455917625396) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172896167502018) (lf 1103472078591655956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 693635712381304852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 909835982286176326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 125356808634426) (lf 12550774955) (lf 12550774955)) (node (lf 1062962225558880396) (lf 134703328591940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735783) (lf 999881586957287446) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 1144037459715145824) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 9371864833728054919240) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 7305703361494888349704) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 1071944679627227168) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 1116987273641377836) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 9150666044325327929434) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8523603999) (lf 7231817308207136849932) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 891817192172601406) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 8855392017465150701620) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 134700241453078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 101165002588180) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 114356189331536) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 9371927873127721943092) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1103472079396962336) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 891794095985967124) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 810733704162213916) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1103496271471706186) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 6125039693076896153626) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1117024658312331376) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 9371900862525073948744) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 891813890416492552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139654621749478) (lf 765702103586127908) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 8043618172539877081226) (lf 116559775957036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139650796044446) (lf 9150621011627589025888) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612367) (lf 6051252709085342334988) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1144016568389681206) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1103489671851704356) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 8191075027137100775446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8190984947447971807240) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 738678305724858400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283283) (lf 1008892084880850972) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 8855473093253559795784) (lf 101716973625493) (lf 101716973625493)) (node (lf 6375923735) (lf 891787498916200456) (lf 6375923735) (lf 6375923735)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228692) (lf 8412724198492798189612) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738332016672) (lf 7305703363693911605260) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211569) (lf 130854232637544) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1117002666804314166) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1103489672254357546) (lf 120410416455883) (lf 120410416455883)) (node (lf 15235375275) (lf 792716003695263766) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 7674521149379438624776) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 909828290536620064) (lf 2007267) (lf 2007267))) (node (node (lf 10604437638) (lf 8265042150715703230492) (lf 10604437638) (lf 10604437638)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 6124985642184786214924) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1035926877187260468) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 720652914045222924) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 6051207677487115059220) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 104460584681534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 1144039658134208566) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920055308) (lf 134705074077790) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 882787997316579350) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1117002667811340360) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 131956831289446) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 720650714149552136) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 891800694129475616) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 8855464061865049227292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 9150666041026793046100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 6272568601973985820684) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293453) (lf 855780692129726512) (lf 3293453) (lf 3293453))) (node (node (lf 1008894837821505680) (lf 7822320306140008218676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 1103496267847827476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 828750302298767380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 999907975236354118) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 8855464075059188760628) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874311) (lf 855771897982861344) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 999880487445659668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150485882748046737466) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1103512764549021776) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 7674566195271317061658) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 8855419050058031251528) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154714497220) (lf 999900281473581064) (lf 134154714497220) (lf 134154714497220)) (node (lf 1693419988264583256) (lf 855785095276511268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15944730714125) (lf 126455380754476) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 7305631306099873546252) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309861) (lf 108863999901766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 14630469686) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 134701180977188) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 6493992586751244533782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647215) (lf 1138742) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 6493920521460625080328) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 7305658338692754096160) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283269) (lf 9150422815860589019164) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 9372026963314640552008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422855913029654) (lf 909801898499457032) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1720444884563509310) (lf 999900283486847014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302559) (lf 8486529189186280128556) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1103473177297993736) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313184) (lf 882806691430170636) (lf 15101313184) (lf 15101313184)) (node (lf 3375413) (lf 882809987549134910) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 1117004865827602486) (lf 12416508069) (lf 12416508069)) (node (lf 14698520779) (lf 134701583761450) (lf 14698520779) (lf 14698520779)) (node (lf 129757540335786) (lf 909828289865531414) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7600842271574581133446) (lf 15301959780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 5903651732698609958920) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 101165808025632) (lf 2023635) (lf 2023635))) (node (node (lf 2214780937) (lf 8412634117704157593628) (lf 2214780937) (lf 2214780937)) (node (lf 1414162721943142426) (lf 9372062994310682837068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 7010429357724455305228) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 792726999885283370) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 9150422829054728552500) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 134702523580428) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 675621313871790100) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 7674737355146901635140) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1117024657037197366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 134702925807678) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 891795196571336726) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 1117009265149542484) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 139654083887216) (lf 16174686381) (lf 16174686381)) (node (lf 680003) (lf 828753600028393480) (lf 680003) (lf 680003)) (node (lf 8121147495) (lf 8191291205416773091360) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 9372062967922403770396) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 8855446081551400173658) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 891809490222497840) (lf 3244303) (lf 3244303))) (node (node (lf 123156108116112) (lf 9150485879449511854132) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 1103469879702585366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273482311) (lf 720657310145576980) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490125) (lf 8781650087062056714310) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 9371981916323250487348) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 134700912541728) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071983720075411622) (lf 828747003898052630) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 12080701492) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511147) (lf 8855464078357723643962) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 134706147213416) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 8191210137324945391642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 8043591149838238384156) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 8486511190180933402696) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376071251) (lf 7674701293364533772296) (lf 6376071251) (lf 6376071251)) (node (lf 136905708437688) (lf 891802893152731172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279039888305586188) (lf 9371846803936382615596) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 9150666049822886068324) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 720652913172807692) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 111063023157322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 16107044918) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792580) (lf 134702523793446) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282196226605860028488) (lf 828753600967917590) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1302673) (lf 981886982677020730) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 136353133035596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 666607517547266056) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 7305676353091263610912) (lf 974947) (lf 974947))) (node (node (lf 954862087049461892) (lf 123155772080156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 9150539935839179931724) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 74773770731528) (lf 6510288969) (lf 6510288969)) (node (lf 140204243271902) (lf 855775194571587622) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 855758703843328008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 855760901994168332) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 891817186803892286) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1144030862041055286) (lf 12416508041) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 1103503966308384816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 101165136936982) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (node (lf 132505178546321) (lf 6493974564656153624584) (lf 132505178546321) (lf 132505178546321)) (node (lf 1728691) (lf 855771897110446112) (lf 1728691) (lf 1728691))) (node (node (lf 5972959253) (lf 8855392004271011168284) (lf 5972959253) (lf 5972959253)) (node (lf 103916399583387) (lf 8855446078252865290324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 891806190613872682) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 134699570495500) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219359170596) (lf 7010456383720266088468) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227973) (lf 936856481612562500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 11745468587) (lf 116560715481146) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697860) (lf 1103496271069052996) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114734831) (lf 8191264178321450680342) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 1026943869403299936) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8486421118188385828936) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 87967910264864) (lf 1040503) (lf 1040503))) (node (node (lf 102815008776339) (lf 1008900880973873196) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 9371972930014716657754) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 6125012663782550487052) (lf 6510338079) (lf 6510338079)) (node (lf 3195163) (lf 96764003287088) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 8043735278220454035508) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 855766400424722454) (lf 127007486173379) (lf 127007486173379)) (node (lf 65427989127207) (lf 738671708655091732) (lf 65427989127207) (lf 65427989127207)) (node (lf 3342673) (lf 111057654448202) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 12482723894) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 134700912672800) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 828750302432985110) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 954862082686615563) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 9372062984415078187066) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792259289136) (lf 84669375381530) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5704687637) (lf 9150395794262824747036) (lf 5704687637) (lf 5704687637)) (node (lf 103915996995733) (lf 8486529204579442917448) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376071191) (lf 7674728314962298044424) (lf 6376071191) (lf 6376071191)) (node (lf 2007277) (lf 828755801064947750) (lf 2007277) (lf 2007277))) (node (node (lf 88521223348365) (lf 8855392013067104190508) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 9372026979807314968678) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 828753600296828940) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 1071971072872398928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1008916274136809526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699776136) (lf 134701315194918) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906463915) (lf 6494019608349008805910) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433739) (lf 13422878792) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 6493929528659879837704) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 8191147090228696973344) (lf 811059) (lf 811059))) (node (node (lf 450583) (lf 136349911810076) (lf 450583) (lf 450583)) (node (lf 11437512780695877238806) (lf 9150593979034708475980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729161) (lf 5534689831825006821388) (lf 729161) (lf 729161)) (node (lf 1148553160883421374) (lf 891803991590617126) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112407) (lf 12080037940) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 1103496267042521096) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876195) (lf 999876089399148556) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 936853182003937342) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 1117015860944044086) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 855766399552307222) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 17046790270) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 7305631303900850290696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958549) (lf 7453376406470775062560) (lf 958549) (lf 958549))) (node (node (lf 1261056276323008520) (lf 9371927859933582409756) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 855787295844221098) (lf 8855464092651374805076) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558295504352788506) (lf 8781316788803793485836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 936849889374634032) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 131953475846196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 1103475377126588436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 8781343814799604269076) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 909835983359918150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 126456320278586) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027648652) (lf 1103496271203270726) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203907735759) (lf 82470352125974) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 1144037459983581280) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8265096218100487585864) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 792708307113869320) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 828753601907441700) (lf 974903) (lf 974903))) (node (node (lf 6862900449933387776138) (lf 102266124582956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 9372026973210245202010) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 936853188446388286) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 9150539922645040398388) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 134700241584150) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118798918) (lf 855765298966937620) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 1071971067906162768) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p32791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c39d47e98fa61fa28acc4c908ed1dd64338774a2af01f406b828f007e0242120c85710d21e343ca87a70432090430e82e2a2ab00b41f25153810e074489e5151805a005c21a83e2a29f0414018514d80d605060e38140a297071c0675039809a40e28a4c6f9205d451e37b90b4a28b0a3c06b90b8a287018c120514188ba2d22058c063066e02c289fc0f9092e033a89ec0f922771264067513985d6033a89bc697096d44d607681aca19b1f6c3aa40b1a19a02c23f2c8690fc90bc617880cea26703d40f3513180d60b34067512f894e1652896c035012944a6241805f072644a2895c05f225310441f7474581ba123c2fc8744a24f03ac358423f847e02c23b5c0b10ed6219c3aa8072a24b16748214745882e017c3a250bb8ed602c24bfc97f132a0de44b9486fa1760902427c86f109e1b0a891c05520b144861a4837ca23f1d643d450cda19a090a861c0110162430c3a147a1902a1e8288ec06903aa050a3ebc8570fad43ce08190f28edb1db40585043816212e4821876aa2370b44354426f869209ba88cc4ed0ae2157288bc571170944560e782cf0711444e040826ea2171b6c88547c790de1f1a888c7f70fa61da2887c7a1102a1d9a870c08501d60a94870510d8e1a21b638e885b10de21b2387c6db09d61534387474f8e9e2002272c4e50b4543b637090eca2171bb4386510990fa203e437880e90bb217c42e47718ee202c2883c80b103e220a3fdc86f0ff5441617d8310a2071334356510185f60c3e370830ea1ff1bdc2ba872ea1fb219480d50fb8c3e40aa87cc2ff06f20d32865c0e9219521e643d8879206943de2bd89a4a1eb126c067474781ce1d1a424c0b7017a2122879c06903a60502878c0ef03c943b617d90ec8f37219c3cd50ef90ae1e523acc8570eb143b6187909906991f1643d87c4a1a71e7486982e2a0d30124834476190d21d8285bd0b705c540be361871d205e2132875c7530e5d43a680e8820a17f1b0c85f8820a1cf41842eb50e180a2028a867c8690f39433686787948fbb018c87047978762418a3c8c0d7051e0b8a3a3c085008e028a3a0c7910f2e1d043a387550fbe43323b7c76f01611d16058876b0ede1d043a287550fba43368668072a1cb215c3ee50e38f2e20543ef50e183ee090286fc1d321bb01a40a350db833e079286cc0cf004a050a86bc09105c243563b090d390d21e9a868c08b092a033a867c8570edd1eb63a387aca19b00141f750cb810a067c424477b90821dea864c42f07c1431e4338790a18b127c2ca47db90ce1f6a3bbc0b10eee430e434876c847f08fc3b84183810e060a860c103028142fe43d884c847f08fc85ec7470f2d42ee3cb80b10e8e1dc20c3c0870216061a85cc2e1216f02c43d288670ed5212602780a28e9b1d3442450b58ea61cb2859c4ab08ed42c60438186870f128c2d64385870e03241c250af8cfa1ce23e1c6e70792143a3a8c7510f85426684c87c48407080c10286d8a15b428c2d050ab9ce238e42fa8e6e8e1f1414400870f0e9f1d3c43150a980f210e2853c1dd0b45429637786270e1540d6376872e8e931d2443690348f6321bc3d8509d8df60fb429445a58e3a169484e886c8ea721e43a9886b90d61c72851d09710311c563718714a14307fc018509f8df21cba3ddc87b0f751ff636f874b8ffa1d2c438c8710e3942764378818a13721e484cc87b0f5d417e18887b38e3a417c3d950978e9221b438e509589561aa2849c6db0e1d424629b83ed1fd5423e09f833c90a32144361508d89a21ab2845c85f0ff9203643d880c8e271b8c38950898e961efc19e50878ff2201643d8804a10b1e04841c85f0f65420637f853b027e14aa83fc2d5050941f636686c70e2541ee32b844f08ed210e395869b10f221ec421481b8b42139642e885f1035136e26d80bb09c941e60fd829d050941de1908107026140fe1cf903e969341dc5a4861d0c522d2a5a4cb4d0c3e2d2283bcb47168a188c5a15075a0ea34c42078d26a0eb41ac69984131a4941ce171879110ce1e92838c36b06c941be05b80bb0b1941b605d80cb03cd41ae212840d1a550fe603683f8a0d3019c077807aa0cf0da4180832aa0cb03040638030a0c71b742ed90618e3a209482fc85f10e107fe0fe81ff0db14176036849d07f1416e380858aa0b30c9c098505780da1c4c3818400a0ab071c0f250538d521ac41689051894e033a827c10909f9413624c904b8396163238cc7030e3107be081813283d307bc05b81e88e371b8c38d47178dc61c0438b50498b56411e24c84e2a08b03d417a504390ce1fc2820c2d10d1d40fe045849d08ad40f637482330bd140de0458399206d163e24b806d085e0e5c1fd458b8b1e032c2c54239892e08e281dc067092e10cc1fd503980ce03cc21a807aa06f11a424a8456847310cc2714229847208a401850358db61c72819c3730e4940c62ad871d101a40be43d886aa05b0804142502b8db61c342eb902990b6208e4378822a04f0a44812c71d0f46212c43950238986135406750218e5a407e42c901d90f621e280dc6db0de2150438750198226060280bc5390a662d5a80ac6db0de61c3a809c4f509ee00c2808c20105a6092a807c571201b13b42ad442d8a6e12b4216500b8a7214f4553500995b614dc557470b8db61c2a803c4af09662cfa216c3ed0859) (ReplayFast.packedGroup 6 0x491c2825253a1161f22928c5bf0c91493e40c85a0a49b05d42b4524b8b8600c2924c7230d51491e400886321254916275881121161412921c6ed2125490642e85050d72424a91fc22b066148f635b85d4a477170c2e08030a47313cc2b342f185d20bc291bc36b0e4948d634080cea46719dc39b523183c60784067522f81ea0792916c6530e4948ae0968330a443488434d52298a66483a913c233065548962278566a4470f3c2875221895616b290fc6c70c91487613e864a8f071e0c38e521b8b7e178a1a7c6e110d60bec3e2834ea43321b4385521784fa0d7a90ac6dd10d5484e36d92118dd6483e4369092a41b1ccc1b0520b89321364067400980c61f7c87290bd0ede00248a152098e4611da426c83310993a5e02980a49c37386c0dc92089c37386c70c81c11d2d386e0df81bb0386386a0f5c0f703d548260de81bb1cb9481e1c98417240b0fbc8668072a277072c07b913aa40700ec06e842300e548062e286488f9f0afc3b887cf06f947fe06b845f008202528fec047014947ee0e6810b02fd47e6332847c8ce71a4c2f98672a3ef04140e2819902fd467e32a919ea3eb05fc0c181130acd434e14481f521a547ce06684dea1b703d486d423f80fe018c16381bb047d47c63738724a3df07240f651ed807201ca890c5cd224147ae2ab858ca3d312642c951e7805a041c084840123cb181430586d8a3c713b4405852c9c9f458c72751e1859e0bd28efc6770d5147761d183a10db1476e1b8832aa3b3125c1fd51d78cfe1cda8eac6cd0e29474e243881ea3a30b3c8e7c1c9070547362d581eca397195c32751c98d121cda8e3c5bf0bc1471632991c38cee19328a5c0692295470606481e4a37f16e42ec51bd81ea137c8ddc6a70e4907ae2d581eaa373075c1c151b78cba1c928dac1c903c946ce16781d7227941460eb9050a36304cc09d8107065546be34791ad8b8a193a8d5c59f096946a633c80cea2cb074c0349164a34f41ac1f151a5a286003c1f7519b894e466a8d1c4a30801414616e9050a343128c1ff519f8b7e193a8cec6530c9d3fe61cb84a307f13fd67fc84931fe9466e39a9186a3330bec1a55197892e463a8cac4610125464e24b83f8a3231f14435518f872e0fe28c6c39707bd462e01783e0a3131b8c3925073857a17d434a90732285461e16e868ea30b00ac11d5183831204c28b9d173070546063d9830ea2ff193c2df85cd047545f61cb840085571c0438942a985560aa28bdc75900e545e6252839707f545de37486e3068945d63a187aea2e70b7439b5171892e1002158c4d30d610ab61588723055945be08487c2a2db132435850d38576434c138516b8fe212d28b4c1a30145451632b8724a27f1cd416e838aa25b41842ec512b80560434196823a9017202c36150e381da11cc05350d7872e0f8a85dc659056541ae1ce839b0db1415e0de881ea0130cec3dd87ae90f720742d0487381ae00fc147887290ef03dc26e4875a1c60fba439c07d21ad21be03e914490d3018c4374745857a1d123a0c0650e8109be040826e90cf0afc172485f8dc6415a42bd00b20112146036913e90971214895484180fa44b241fc42720d501ce02f80728bb31b742ec416580fe059204ac07d012909c6040827082cf01fc0b3416980fe05a21f7c06507dd024603e8090888b020c222424380c6090a221c0830885024e03e8092907b12c423143138dc20c4a188c6e106210c5637083148a0f1b7c283450b8dbe142a284c6df0a11141636f85048e1b1b6c38647118db61c42281c6df0a05176e36e85da8bab1b742ea45d78dba175a41dc85f10a120c642f88309013217c40447bf90be1efa412c85f104920e642b88388f1b215c3c6481f90ce42ea3f1c867107d1f5643387e28f971f543e547b98faa1ee23c1c7d50f05207640f881c9027207c409480b903e202a400c81f10011fbe40f87ee8fc3207c3f04833909620ca3f6c84b0fd9209e42588268e8721ec3a1482d90f620b23e9c7d310791fde3e987f68fb31f4c3ec4815902a20ea3c7c8150f1d1e1e4208786802321a4008478b90d21e2a38ec8770e39215643a871c90a721cc38e46c390aa1b0a426c8530d851d0e42686c280231d0c00851058dc24412878c1c921e141fe044907e8e331b8c38c507780aa41da83cc08920f108e60798238a09303dc82444578116115a055c0850155029e04280a68bc71b942f1432f8dd20cba198c6e90661092e035824a850b0224142502d811240b2288c6e70a210fee03683fa80f7019c03d40a5810a0292051c085014502a604280a8828701a40a145e18dca17822f4c6e50bd1179637285e48bcf1b942f345158dce1452287c6e70a1d144e3738512865b1ba419643338dd20cca195c6e90655406604390188303021c0c0417f810e05fa0c2c08703090ff603683fc87ff01b41ff51678e061c4a833c6e920cd41761cf905ca02301ac808479d833e1e728b2c2dd21e9458e0e390c180d24302890c5cb00611e8e081814580d205123cfc84b0f451e7607481e485530aa4392414180d20502120c0630f3e09043ce47cd857e0384170414780d2071c0a3427380fe06ec1a482c703ee0cdc139879d10d21f34890504d8b564132200c06d080145860e58594a2bf072c2c9515d8cee1cf23e8c0f709bd1f3e40a87d08f2b1e5442b87cea2b7)) (q (ReplayFast.packedGroup 6 0x39f29cec4e90a054e5e93592a0a23f447c1715393a72e4e4c389539b9c6633b40a78ea691c714ec29f88e2a727031c0619392a72f4e5c0348e7d272a030c05a81ed2733053c77a5397a72e4e5403480c3016a07b40ad8e26a72f054c9cac06d00d2019c69a8ccb0a4234a2421c6f50cd2210a9c9c7010b254e4668681511981379e0a48cc0998f331c0a781551b95331e6f3814b1c3d32d6663814919694e3e0a78ecca00b030c05a81ec9e93031c05a84e30cba137265cc06900ce332c672814919713d067f78f471e8217cc7a44fefa00a3fb42fa8feea00b17e42fe9004a5474a8c40b538d8e5e21ee43d8882a71705d40d35389841a4e1e16f8264a6fb4df48404dcd829e05546e6538580da01ac33e861aa7070dc439250878a56421c28153818b7a18629bfc6fb101642729bec805102d4a7e274929f210e420294fc11f253d191e32286470c254dee15e88688e831d048a1537986d60d829bbc1f326eb0b248a153738a1e04da8bdc4b522f61fd29b8c04701ce01ea9b7c01b004600a4017936da026144a887c4a507f50d262e2865084df032c05d81ec81231a142e28612801b0e6422b400186920a2c04881650002003488740918efa1dec3d0876504de000c048536b81464da61b6872482d315640b4510f8576443a3b8c06103821dc29b3c3a70db14d962b1903ea6c7015c21e83e0a6c3043c0a1535fa46216c24fcc1610699246648c811b023e254a48cc919023a27e286cc06921b14d7642d88230ba94d6e33e92798e0a1cda8b8c43b22e210fa283c3b324f2141c35e86c10bb24c6c18852798ffe200c41387b924f14d661d8862d0ba94d5e27985ab0ad247dc933535583924aea9a9c6ed0e154d461d99262a51316fc8cf92890c914d3e227847ca69b16f42f0534b88c61fbc41452718bc6178402c9270a693023c42987ed08cd4d1e182812706610f4e2b9855a87830f041e98030a2ab005c8aa534580a602aa8d6c08b011246b2988c6e126214d0e4128846a4d749ac4155341822e0c4a99fc22b06654cf60458089233d4cee38286830e714ce606080bf0116022436687030e024ca2857c705215d398e32986b09ae3045c2824d6b8b721b7481748ff8116021c2b548f591ea35c422d8d6a91eb117422f8e6291e323fc478857511e923fe2b8857b11fd4cde25890aca66b428c2d15333898e16d26f4c6531bd14cc61da85d4a65f1b0c4008502a65b196c392532b8db6483a80ac53920294ca632786510ca61a3a993c6db212e216c29c9092a64b1b6c991d09710b64c863789092a63f19d4355531d8de648a636d9228a61b197498648658f722194849531b904e1ed298cc2f902360c4298bc2f906214c56042808703554c4e6db828d1e254c463d99100a61f216c3d89100a61b022c04284cd08f54c1604580870afe15aa920c85510e2200492048a189d61412445c08b010e4c12443c887023a046c4504887910e047c4454dc39b8634fc0c68dc4a11f1bfc847530b89d214d428253098dfe04fc29a811d0a56421c2825307810a021c0d4530589e615b23a6c8530e9a1a6a981c8532603209c2ea48df895610f2457c8af06f2237a903c0352387122c9034de9811602248e14d7b9bd235ea978c6f3260137a69788de9031e362a844d08910fd35ee6bd8e88a5ff4bfc19e5301867a424c97fc75110c94bf61ea823aa5f7138c23d52f985f6417a97bc025017a050a97ac74f0a094bce3a58502a43319dc3564dd78db648626bdcdd7032235ea978c18b031a353a977c18f1b2522de2b988b6a5db014c05352eb8dc2425a103c20704121b62974c571101e20642d152e7a4e60dcc05252e58b2602dc27052e381f21382970c083091a207a96fc6f50e594b7607a92db8392033a96cc0f525af072c06752d5894a0ffa14ac2cb052a4b4e0fd8284a5a3012c03d4b278c5a18a45934b218c46189c30f8b2090f321e442c52cf8c4e400c7a185fd1fd14b368088264a5974aec067808706c921b636d886d20294b2634e874d10c14b1e6ac81531a7d4426884855c8683194432b845686730ce435d8340a2270a2488952c58d2e434a961c5590885443e145910ea583109c20e8e64a57f015409b510f8122443c88952bd8c1e092a958c03f25614aee04482d5019d4ae632b864aa56f044485852b580b200c2959c2bb03ea0a2413852b188ba0a3c04a90d505c54abe34b82e4a55b0734955c10b02854a0e24e9282a553073c1ae82d507054a9e1ae907e854f0a9c952c0eb014d4a8e80e872aa54316e42eb529f89d214c4282529d905a208294dc57521fe168c94cc81d11054a5e282908b10fd4a56115832a827704140bf41358276005c09a529387961782948c6d30bc14a3e27987c2a51b0b541c5528b89e6143a944c2d720f14a1e371922ca50b03b42705283873e0fea940c6df24ff1d2c282527d8e96142a93dc3430e3549e618986bf0bb149de32d86b087cf1b8442943dd87ba006c1f3527590a61d3434f527381da029a938c39907bd49be38986cd0bc549b617c926b8f720c3a934c5730b45499e27985108e931d2442d9242a4cb0c041b252638ff6208c2ea86bd0a05498627487fb0a05497e2798512a4bb05d40d5525b81ea16b40e59052a4b3134c2da52578da6178c2f0805907360f7a2f3c3d50bcd1f263e490832209495613e9070a48f) (ReplayFast.packedGroup 6 0x11a423980dd057a07047fb8dc125c200d4132875f01260c9c8c14cfd99e6100c06380b509ba1164271869100da01ac034805d003e004c7038f6b1cd63cfc48180dd03820af423484731fba36e4041848d25c200d485b875f01260a3c0c490591e2933ce20188e291ef4ecc011c06d00ce3d2401084030046238c036806900ce46f46934023804201b403380231a4e2f042b788f707d6100c69b840919e63482011c0210ade23dc1f5840319fa23ac2018cfd00461c92659c413083e34721f5c3eb0b5d23de03680671965186e03680670c3623dc659ccb3196e3a362098cba91ef186c9d493ba8c37008430d806d25fa3a3403483eb11ee105c20a88fb8a4e39fa47bc06d00d223dc21588faa5fb01b4034806725fa349c28f8cc4a5fb01a4033851d237b149c6644f499a0e34342098d1099e723ac392488d80da019c676888c8c37186c010490392063f442158fd2920710849d7461b880601b430d802325fa23e64538c81084231d2453c40b082e10547ed461b8ade100c392861b0b5e3d2444ac06d00ce229c41f88f9112a349247cc413082a34ca453c8a711f22252453c06d00ce41d469b461b8e4a031c06280c3016a07b42d691bd2376199417a40218042229c20a84111206186c67993ab1f360fac2da53ab9206186c01088a7082a33cc9d5841700d23bdc9dfc14f1cfd4eae2d583eb1f4133ce201840b082a33ec6798cec99f7008c63c4cf3882a105c20584030e4a23ac7ed4ced882a23e620b84111ff9229e010806d2772186c01088a700da01a42d588f911f739ac0a78ee28fbb0b0c3ee48f9804210ac30d88a70b5623de0368ee700d201b40a78e6e91d7031c05a84712756137a453c06d1fce10ac7f6489580da4ee2010c06d00ce008483a8d2b00da019c446d0751a6e01b40339075081a34ca1f5c01f00260c940d08130804301b403480670042341c66085211a19008630d890311d616ac036806900ce23e401083eb082633140a88cde87d70084036806707d634aa3d3c78b0f4d0fae03480670a423332164cd2b080e348a010c067016a100c06384df17824efc6528d3727860c9400f801311f601ac0338cf300da349c2fc93c30b56338c06a807d00d233240d9802111ee1a9430b8d3904b2225445382c9092233b41078868804301ac0338cf300da349c2fc872301aa01f40348cc90366031401082df057a1aac1f5828b19f60a141ab836d0cea334c0c6888c87d71a4402e83eb216d4f0e0338bc100da349c20187251a6e4eac2048d20a77f02d400992e724e64e1e32f872491f301b403388f9270e4ef66938d21081234da9c3c8f919fb01b40338cfd1a3a107c6954cfd80ce33f297ec06d00ce2f045de8407177533f620384131a4523e6481840308e2008c392832511f2007c009802127864bf409848f99206186c238840300461c9419284cd018a02d400f801311f223dc17a88fb86e604c247bc06d00ce23da47cc06b00ce4e1a47bcd0119fa104c67f40238046004c37386e507c523ae03680671a6a34a42098d3a90cb2194882481b864a1c9230dc61b103623ac208841707da4ef447c48eb90364e4c47d806711d623e431393c91a6d23ae9c988fb0806031c06180b500da019c9ca853d0b2634dc9c284e320e9186e40d939311f601b4033861b11ee23ac2a48d271fa24ebe2118fe891ef186c06380c300da4f247f393af0a1d186e40d939311f601b49df861b11ee12ac9c988fb00da019c47585492789186e40d939311f64f2c475854908064e4c47d806d1fd2186c31388f8a797206c9c988fb277e01b447bc3d511ee18b47f493c990364e4c29e88faa77f100c06380b500da019c26e93c9277e4ee469253c98806031c05a84dd00da019c9e2d3b91a4d4efe0368067107d4ee69dc842708523fa29dccfe108563f8a481c90300ce01b49dc8cb29207240c9d4c417082a3842481c06700d232a42908cb69037019c2cb881b0a6e32dc29b8597103601b40338d270a6e4ea440d8903278a4efa9e3c4091a3d4f1620180c7016a019c00f8013004234c45e08ced1a6e13747a48327257e10240988d210e4a4bf61b992fca77f206c0338d0c9207083440d8403018e02d40358067277e138c48186a504c94b3e2de85e292074e4c035806d0c2e240c2a792cf11a14f0e00f8013026e04cc9e0c6e927054efe9d480670a6e34c2481c3ed12054e963d9931690374ea4201881b274a4ef429b861aa77b100c06380b5082a3ff480093bd09c54e96201842b082e186e06380c3016a01b47f38fe10c36138a40dc06d10364e9421593bf200a3b8a9dfc42b00da01a40a78e6aa74b01b40348e6f200a4e9240dc4152726105c9d483ed1036240a9dec0c70186186a9ddc06d277338242158e068c374e142c946178c361b3430b53b380da3a36746842b082a3e42746cf8f082e3e8a40dc81b0e2135fe6bf8e8d031e363a6bfc191031635fa9d4d3b30852109c9d4806d1fd14ede376872aa76b113c32453b38a6e01b49d480671a4d4ec633280a108fd4ebe279858ca75b07cc9bd53ab8046004c32e865b07c14ea6033840f0822103469b53858e0a4e129d3c7b1061d327664d8cad193206346554c9b993632740c78cce993706440c58c9aa40b05242d14003801e000c90253a5829e3b9a9c5c36d27154e8e32d85e0a74316e42ea539f827e))) (q (q (ReplayFast.packedGroup 6 0xbe49a0548b81c24eb2a44c4f300b2521e02a8512a90b196c1d354838cb61aa25aac53916a9517e377945ea90319748c450958e5642542d045d18ba240baa3fc3b525e551f602c83e2a8f713ac979474b876a1d2aa3cc6c50d8e184aa3bc6d10daa184aa3ac2f90dc24602931d263105151ce2ba872aa8e305ec1c0915b0ad143ee2dc86ef21f551be17c86fd0e8551b617986b0a49717a42f183d9249551ae29c8b52a6374c6c18a511ba2361ac2a1fc6df287d15962b286d8a5e71b7c97954698dbe21544008812a8cf13342d8513985e644e2a32c4c90d51518e3808736a8c31b74a2fc61f2219517610a85b905f249ac2ec545b80a202aa8a4c2f92291516610a945785f20c3a9b3c3a526cd515626985aca8a714cc28254518e2a094c355544f89a61aa2a26c78d042d512e3338616a4db49b438e54498942033aa23c6cf0ad140960479024a88b014405253ef85de0aba84ac6672129498e400850a9beb498c9f74ddf9bbe37d40c68d5ea8231254a08544389f605f42b45441876a13a43a5543f89d249faa1ec3b5273950ee1af81cf030150e604590130a1e14441cc8125006150de37b857b21d550d60ee8938a867032c1c5514f8116143c2888399229d50c60828130a85f1b6c36e8a1091cf47dc2d740218042239a45fc021117d493e407924ea85b045c188431385f20c4aa15c4cb019d50a626685aca84f0bbc15b5425805a006c09b542382da06a28ccc4cd0d51426684c9198a5f31b8497c541f900220a21d3c3a7283d5016104940490bb217443f54218a8a152458c517585f245d498b534d87964d32a0fc3990bc1507626385b0a837216c38847838b724dd20cbc783032d49162dc861d26050f4e92283d28e971d2c28454198dea19a4395529f8ae24a7aa0bc24b04cd50563719236a8271c0c30943d389d60f4a5a5d04f0db120fe5a5883e8e1f0474387541189421ab2a07c5450a1550360098136a81703240f653238a724c8aa04c8792125501e26686b0a80b07ec2f154038a664c8aa00c4c708fd4ffe02c847ea7fb132c9fdc3cd08fd442e370812124fd217642e910aa7f31b6c36f89fea7ef19a496f53f5838a033a9f9d09710b6442a9f8d09727df216c9a953ed8f660c529f5c22f0bc5017602e850a91c3008447053e9820a04e29f3c6df075613a497953e585de1ac29d9c2ed056d4e5e30e9396a2f7037c8bd4001857e0002895c10322554d7630f935c87d71bd41f552af81ca4aba972c49925c919ce2488672a3cf12948f349038cb24eca3a7c03f0e9d23de03188f68ebf105c3af48a7914e240a944c723251105a60de8168964f187c593519581b2465296ec2cf25b94c262749308a2db19748b653cb81c2219a9e3c483279522560e893c6807b00f444a53db8c3a4a8295ec2db257944fe0eb913ea5cf03b497341eb839607aa90dc65b243521060698840a4a30c049ed502d8caa4942802c2d520090b4e169902ca04b409414953e380a208ea9f0c25f0d5d4f7e0ba856a919b129c451c2d7019d224e25885a088cb119437086590caa409403e80811126228c46648a5805e092a451c2150525227e3788dd6913705d49e94813823e4c2a232c89f0dba215432b889b010601f43f7881308c9227e32a88a488cb119403f808307560ed444f88a30a1d4f7636787129147139c279855f11454f6e1b4835ea2d303a48b453d98daa18629ebc5bf0caa178a1a0c3410c954bbe180836906c11d0607680a88007000c3a04e9180aa04e254ac6290c462a52446c88d25de3a429dcc0f901ea16ca83ac62b0c4a18bc5c94ced8b7a184a5a5cb4b20e920fe5a58d33107e34da5a5cced27712ca65b283b516952c8630e862b0c522ca258fcb2316422c7a8fec0e723f94f5602481eea7a713cc2b453d183a204ea9e7c5c900614f362a28dd6a7970e4422d84428f3b071c3ce53c9808a106c2e983b8a78f127c2b18590a78b195c2e5844d0c914e1e1b99386a787074c1c553bb83f2092a9d9c27d055d410e15f80e50d32410a9d7c05301454eae29a853b0a822d629aec6ef0b724d7240bc5b91032205c411901d0baa17cc395537585f240ba9aed35d0e1921862fe9374804301a443080212756105420b8e7ea75701a40338cc9082633329d4c7630f1a086297ec4eb0a05407e395901f21254b863c99142a147428c2d451bd8cea185a82cc563030140161a890789b070384680402389d6008a446c1910316360a010c88d02960082446c88d0a422182446c8610042019c0a48ce3111a019c80285ab1e93149c69a4cf38fca1112430c02110c2052c036806919e533f62118c74912b064444a48f7810207dc008489581aa024a430c06700da2184692883f1a4d218644a806700da01a4662802111ee218267dc6cf0a2123de033806d00d233142d58d290a3e349a475c6d30a25238e1ea92910a252256033806d0806238c69348618292337a3afc40f278d1d3e14780948c37218438843eb8cd217fa02ec8030f720c52011c74f0a05008644a84030042186c01188f700ba1d7c2058417082a33ec2b78fdb1c2223ac1f587248ebf008c03680690ebe33ce735842b1cdd1d7e01180210c3623dc02e856f0a3e100c0368e0719020fac39288eb120501766798403018e02d426e845900d601a4033805d003e004c67e8417114e38447bb8f431cfe) (ReplayFast.packedGroup 6 0x486aa8cc0191ebb0b2c1424f0f816e54626d6cf5d1b5a0a3c78755d98cb64c7aaebd47b170146560209194abab0c0419655d38cb616fc93895c2aba3073c85855cf873200c2ae6c3992822115aae5c0cd050932de7128def196e053c6e755c98b7e196c325864f0cf2571ea4284569c4b338c66481551c49338e0a4814b19c553861d28456947f53842a78a3eaacb02dcab253f98dc24fe29dfcef7277e34daae2c16b034e071c08a55c38b7e196c816864f03f656e255cc44b08ed008e55c8022ab83476488786aeab7f13b42748b50ab7b05bc2b454d3824a05c4a694a3f947a28fc2a28a46a5ff1bb497f9242ab770e5cad955b98c9e19ec14255b78bc61b542e085c3066256d60918030ab670c0c1828030a1c7014c87155b189321372ad7cccd0a4e34aa810c6ed2041407e376901eab5b0b6c12555ab95060de451c55a99efe167c76248fd825a0cca479c8fd0ae223caaccc5412b31569e8098031024a144255ccab115720ebc56354e3814211ea852d4e314a929ae37a8a6a80472bc45758ab1158e2b4c01190a4ab4b1c1c36c4a7794ee0de451655a382de15b2ad0cad10ae62b6aacfc10702121b62511c2fb05f2288aacec1ed03494fae2df93b78cb24faa84dd09b0e55150e256854293e713ec2b449cd937e0de44e649ed93e612b44f64543875e150c7ea485d90ba4eda583c5350a7e2c1aacdc5350a7e2a8aaccc5351589565e251843cab2b14d45b35569804a55a2ac9c53d1545564636b850eab1f14d429f8b04ab1b14d44d0558b827e28a2ac4c61f0c52284aac3c1750ad95616367850eab0707840cc928cab03394cabfcfa10a4e3e3aabec0b9016e0e2aabdc07b04c155e62d685b50b0648c2abbc39707f955d613492d104c555ce3108b9caae304fc729556f859e0e2a97ac8711bae209497a556daa960caaaafc3b52abd55ae36e87b2aad3005409b9314aacf26e410a8a18a95f1bdc883872a9ae313a437f813f295e14ac0b08807034e1fec6b851098dee15ec27691090e55559605d85948ea71d4c9fb5563a17e4f6aab0c36d070205b41b0555f87662bea579c3b515e555761bf86810e712bce1d98af2a98b0dfca62835eaab7425caacc85b20354c8e36d9322aaaf045ca65526ba4d6175aaaac6d329ef13d4a5c53cf8b8e4f3a8acc65d079245622e4c5c929ed554e0ba8360aaa30f0c2895107a20e14aaaa7c6c10ab9553608b954ca8131bb4a0455378dba0854438882521060c5418781170d7e54dc289554d87561452aa5c221046200c2aa4c3f50c31551e1c582dd05b2185aaa2c80110c64c82aa1c65d08fd5506a3a8a54a223444425a535b8cba550233ec67d26b61aac8d986a8a5eb1adc2eb461b904e186a388d2f50e2142de0728697058242daaa0c67d28c954fe17984d70d5d54f609f8e7eaa4b19749b454af8dfe04fca5746c38dfe0be43614af9876a0ecc57c4af5876a2bd2a57d4af0ab92bd61d98af4a9670c44a59852a90770be437f883a90530854a9247e18fc220a2a9dc531287954e625890a2a7db047c9f6553787561762951d2a30b4554d636e9096aa674dc413255318f621dcaa97c2f504c954b62c384470ad554ae09f86ff09da15c488c94afa95e14aaa15c49f0b1912f625e942aaa5318849504507823e0854283552782ea534aa92c2f9272d548e1a18716aa431ac412d8438aa3f4774200551d834e06a4a8dc04f026d5356a6a856ca0434084849551981961372a8bc3ed1fd1500e36d9402aa2b043c0a2537da6fa1682a89c0cb09c15446a57900ea1671104859550f8aea42b2a86d097212b206443e9094a49f493c2ad550b84661792a84c0b725194fce36d93f2a7e31b6c9f850958dee15d484a5507a9d2541602981aaa10313b42b89080a9ff0be4a7f55038da21c52946c365251a0d82a80c3ab25e546061069180a9ff047c82f54fd85960d7aa7dc0bb0b2553e61d5947aa9ef091c30c54f58c32094421d54f38cb64b3aa78c11729d153be32d85e8a9db118ca75c7ed0ffd53a60d381ab01d2029aa73c019005e0f7aa72c04d04c9294e11a85e88f2b1bcc3778a5286fb1e541be54e394be150c52354e194a2152451f52fb810a022c05980c125f5537e27492f2a9bb021c00e94cea9b753241af54d987f2185a4f2c4b109662792a6bd1190ae2493aa6ac49f0b25281e2ba8571140d534e1b694c706c253460e481a6a99f0d841b1808929914c1e043808906c53f0605980bd03da4c1a768ced11f82167c76a4ed18b36166476854cd9da63efc2ce8fc4a9970be482f54c9860e0c2401854c7834e06ac07481eca98b0b5c39c54c3819a1632a60c5750dee52fe3a9872aa97b0db4996c6e5265952ee2ba853910f64edaa16c4e70d8250b2a5cc6190c2a52de25283f8a69b19849a654b584a2185aa16d42d0a25157e0b0855ea14f15d485354b38f62201aa58c86b0dea19a480e94728a5314a4a57c80910214e9e815885b0d7e4e9a935c6bb24d552b633085e0a95718b46eb54a98cbe48daa53c13f1ac5417e370905ea94b0854a3a54a3809e03ac05154a18c3e375aa4fc07b04d55276212841f08263f3aa4dc6d506bd526623f8747087113962729092a05340a4385549789e6143c93394958732015c1f0549387561ec42898117262d52462e182230bc5523e82e8616a91b091c2e4820aa683)) (q (ReplayFast.packedGroup 6 0xd748fa5661893e0032654c1511951597e0ea851109ee050ab2ec5570301596e103907eacb3053c6e94e19836a3862b2bc3e1005a04c2b2ac0f909bd000e2fc8002aca710bc8cb56518726122c1f7564f816e032c26f4afd932e023c57e5647802e591ab26c2ff069957de0e8817e9b93075486e4caf9b9257dc657564b8f5a4f2ab24c0f30b6935e6040807f1af123de16188f6ac8f00b41f056458412193285cc08105760a2485c5643a07216d2b20c3730cb246224a3c1c703d925164a689470ae62512a66ced1299958fea6381c7034d58f60248136ac7703bc0f65639a1ba051405b801700f558de24e839f08014dde2fa93770f321f4c319400980120fbc005800f10d14b8656e81dd128146ae20691aa9973195465c48f791ee4b82b1ac7230d614e9e2bf8568a4d74e9c35b926aa74f4e9c386563381ba447c039563185b64eeaaa2d545273958be24184b6aa07016411d51d5868608cca81832b0e4647542f1562d8ca61aa2b15c369066116f611985bd06561c8c2f152f58c521b7497a5629893e115ab13c9a10a8e26aa4cec5530a9a2672ac6c5412b194d0e34d93430ba9589607781e6aba71784adc84692ba5213642685feac47171430a5621a026143aa75c4e3089211f2a08d4110cf21922440c8331101503622a856686f7070c1bd9322a72b4fdc87493daa647039424390b8a64301646d4528588d64a1241ec531107a53ac9ce51838bfa17d47c850898df2422484f51378cae4da2842c0e5226d1dae02f876a84130a1410486489d7f0e3c2038501076d37260aa814f1b91374675f8eb90a4e387265cc5bf0c95242633b86aa8b4b12c42d248f38cee192a45dcf2d066e3e02458c06b00ce099a454c0dd00e5226e99188d687731f5c1dc488f841a099a432c5c52439168e2ba939289cb01a465c84e51be2053c6e844e582960554713401f8dee422487f40138026231c06180b500d2019c29d81ed196d004eb11801f0026045c27288a9111e589409885a30e2624222d1c0c70186164c46380690de2219499088bb10c6226c40e88f3272a168c73e488f803e5032272c01f002604dc44788f3018e030c2c984e5018e030c2c99393118e01a429d88b11cf91396463853900d239f49ca814f118e14e437b84e4911f031c06185932c424e549c984f30ad2231c0349183210a223cb128199273239f28c1d3950a7213cc2b480691cfa007c009813103324e62842c01f0026460a0c9d0850325589629d88c6ac47588cb12524d8da21b3c0ba924d06da4832b12c8c711ae4e4c380857511b9588e99188c693f315a417f89f8ac4315d4463538f9caa4e3c687561f86da0d82b0ec2fb0699168e0a785a291e7231c2ba88f2916304fc458561b879e4e8ab0cc54509c9585e0a5814919cd585617d87429ce319a473856138cee40b2b08c06d00d646f290bc36b242d583e036806b0c2d583690e827d2935487632c921ca55f0b0495755c98ca65722b05c0a123f1179e33085e692070dac481474f81ae1d3a9a7c657269d57561b495d4a85f1b84a1753758dc24dd2120c2bd0481205e37a88168f9f06d43e748758bfa21d4430527d8dbe49f2b04c11d24fd581e11792ceabff012403d555b8db6556aaefc6f12219571e2a08dd6a52b0dbc94a54bd84921852a4fc5e129220f02a13c36f0e494e0e07b90f4a46b19fc91a535385a24b626fecdfd1a1a052c729487990f24d4a470c573213d0086372865b2706196ca5e802106e602841179426804322fc32d94bd0042133498686b105e616b42da81e120a50086a5e96010cb6524401083d52bf617843698513024a05ac45f803082d70214045847c804352f4b00816b003e019c03480b5018604dc0f688e1004214cc65b416b8cb605ac8e353bd810e022c2b645dd914e4ef20b5d4bd2c02196ca48816b0b7a17741a295c701720baca4f55c7868a092cae382f304c55496227856c9ea340047f384171a6905ae0b5865b0bc65244a5e95252bbe570c23495ff050a4eaca5e865b292258041e296070dca3d44087810d2b493d4632d9491068a0e141258e951ea23e0472982731e5905ae32d9491297a5804a9283c52c0e05ac2f180252b8611a422495ff28da033ab03c0312bce56760438085016602f4ace560584be20fab01c6cf0da20452b00c65b07b2294aaffc2eb0cf61abaa92d4bd0dca5492a6ec36d017a02fc1c594dca97b196c3729033297957f607380a6abf717041e385e08003035c00055f981a6481aafbc155029232fa1edc65b07b6294aae3c34500f6099aa5ed5f7297a196c2df85e10bc60f1c1ed82232b8e22fc44595a6abef52f4ae955f5817a164aaf9c5950b5d57c630686d8abdf13ac28454d38ade16ba852d4c929a528fe51f90a4a9a7534c01855ed89d252baaf5c0b9281557a60e290b0abcf015c09b55e583920692af1c03102e2533aaf0c4ad2a1d564e1b881ad0352048caf04de78a66564a663ccc719b2379c658536f878e4dbaae4c6750c95571eae195c92b8e07ecae555e1810e00c2aefc5bf0cb64b3c33a95c30c96573e169948e9e9b196c2f14f0b9ea23d841458db29e0b42c40d44da98116573a6d1c1d706c1366e6cd8f4d1b520a347854d9b9b360a241478da29b37366c1458f049e373c6c6df828f1ee927ce0b989f2abbb164c2b555db85960b4432555d3aba6) (q (ReplayFast.packedGroup 6 0x32da3d5caa10d9a49c4155905b099a296c3819011267222fc90581d103ae075438d85ab23420a4c4a681a514da08349eb8c9b1afa0f741a189310f5635fc48c8953129e0ebc7014d7f8ba6188479e8e651f5a0cdc49447ab9c221eac0a48e7e9afb14fc29a89429937223465083dd1936055c08e8d7d029a101c71485d31601326e2908dc294db4ce455088bf0556416c3669271241607444a685ab099a296c0ea84d90e0646841498a6d132d2bf60ac8c9a932f4f5c1ee89971c6637dc0a48ea6932f265c0a881571b8d29b6968959b196d296e97382a100320a141b68740932f06947508ea31bc235fc9c8494d8e360a4c192894d06e604d24a6c65305262a84155905b0e361aac38190110d9a49c426c86e3064a1914329813526d241e4adc96c304c90a4e329871323120aac550905b267222fc366927124161604266870323421bac367856f0ca6143c81b86490c9e199c352850f0a22015c38d832505265a0c14e93d72cad0a4e808826d0a1e144419287a3022e40e4132820d20f20db452d89d1062a1ed43d7879f203a1cac4a6899715fa0a4a52dd2d914b60c544df4a5b8f5e201484d8a5b213a29b296cc13f0a7e39fc66484171cd54276276853f213949c632995db0cf61aaa82dc6cf0932416c2c98f0f03a25492550c8bf0556194c35886a9223619e4389871b0d9e4ce496c8aa10b6a416c2c981d10ada5494a4b825927ad2a1e4468d7b150e0de429a8a3c950f14d45434aa1917e194c354867922361ac4389933925b21bac36686cf2c0a199c2b782ab0b6a416c2c981d10ada54949388aa110fa1cac5584aa18ff65b9c551853115415b9ea9a8b1495432a84554943d15455b9607896e3809a01eab02c6530d521ac433a91a12c091d7e3af96e31fae102c69956e3882210146915605ac0a1c6ab70c41b1fc15b7e93883dcadbb088c9eb56db825a0dc498a53358db64cd2b6cc08b01124672a29c4e928a55b5e0458089010e0d9c36b856cadab1984b6a4dd989d60474282488d911a3762b6ac3d502d54ca6aad9328ada71b9c91656d1802a009cb6852418db6153492055938cb21c9200ec88b003a02140148025002a009c0999593026d5b46177823aa8cb1974a3255dd818202f404580872bb95b3e32f82ef0d555b3632c91aca067199481956cb86861c621a4c08b01120d22b64c0350c6e034c3e9875c9d0b023c2334ddba35e19326c4cec5029e392a6c3c14b1bf535fe6c38e85031e3782675c5f91a59328e0c78d88994335fc6ed4c9f994233ac64f8289194533ae145828d19d54ca699488daa7b31b449ec56c78fa61e62b62c2891a9557d66a285d31aa14ca699c8712a4cb030405f808b01124ca267cc0c12be933a6044808706d24992650cca119d20a3c67c567d8e0a1714b3e524b8cc2492a8ecd28323b211eab61c01900f55b0632f918891d70f5447585e6abef15b4afb8566ad7f0dac14c82cf06ca073c06756bd806205f4a6756bb84fa0dac48182b501d60292b5cc36f04560abaac4cbc32b123232b59d6b313fd5ade07792d0ad6b1c7c35855898822320a507d589141a188c50756b3876a27d2b58c0df01ba314a898d1310c295abe24f84a70c911afe35f830ea17f42fc2ea56ad884231f2b55c1f32d530af48a156a788de0f9274bc4731d2d5a961258260a60716e498156a388ba45eab50c71f0d555a7e37186e72755258e0908962ad3b013486b569b8dca1b9c86b56998dca1b8c3739696a4b7153437286e72d22496c5aa861f28d5221e08b87210dce1ba498a8886ad2f2d84b4acb670c3a2d92b49c6810d555a4637286e72d22188c3148b5cad231b94373968f96be187c5b1496b92d618744b6525b8e3e496ab46d3530d51496e26982b124b64962b45c0ed01ce10f275fc0431d7d16369de858c86fb0b1c19b837d04855a2637c837921695a1e7988e57066e3e12b42c6dd22195a0e3739032ad031a0c2e287050c2959fe36e9060a7a315b49e88566a4d70854935567d8d06184a8c5c019231559ee02780aaacf30f542875353894e4d4ab3bc44f27bd59d61a282629beb0ebc3168df49b4707446d14cc580be01840328cc4ace70db41b2831b061204da439c2bf10e559c639181a8a20f1bdc883872eacdf13a437b90ff0aea14c488355fd808e57f2b36c05124e5581e02b850eab930de417f834a8acb15941b246638cc6581a2ddc5c52b910eb6147800f000a1e4c3b0878b0e9e08642dd83ad260559ae33085e8acd311ac0279272a75304140848568908718744214f7d899a11da745c675240137be04482d7270535de39081a6831706440c58d769bdb3df42fc8f229bd714d45b24de395d629fc1bc8a3481a7034c0394ddf892e0ffa6eec3b10ba914b63df8809067a1b042964d8d8b5a03dc2d74d7d9afa063c0c58d8c9afb35f40c88e8a9bb7376c6a94dd59baa351a43acddf10ea37666ac8ddd031a37ba43ad3a91baa07cc6ed88751bb206346f54ddb9bda06346ed4875892221d26eacdd5031a378a9d4cd511a8e354c24881f310eb0e3c2038874a723101c28089428f573b7477b84071dcd1e3e01f828f27521d3a3b3c78f0ecd1e1e0ef87870f5533feb349390997f32fc0ad814f1c8d32fe65f815119fd59a60ad814f1ca5599e0158130accb00a41f056638b7e1954aed913c840f081c14251f5839e) (ReplayFast.packedGroup 6 0x260048d3f0be2002c3188d4282d305a424687768013002486e423f8c12184436c40df8c0e57c2058c7370d9a1922057c1b7208500ce16890f48013436464c8009080600cc0588d52801335640048d57015e121c6ad81d51a7e072c0a88d42815f02bc6a781d303ae4272058c0cb016e119a057c0091aae037c11f80b1015e34fa233c3f9066b006c03d40af815e3562058c4671a8e00246ab80df066a06bc16380b08c6305446ac433580fe35040e681d12139037e06f80e3066908fe2f580331aa600246ab90d91932002c6a1823f086235446ac859f0066354cb1b80091aae355464d839115fa12d211fc0331aa6032c1ff4033806634fc0ea8d5b0a3a3562057c23f224a357a019c5211ab100260048d4b21b241c464c40099aba436464c800b1a86119c6a381af057a03840198403086635646a985f90012123c6ad81d50a4234fa019c0cb016e02bcb2784671a8e0af46ae90d9193240e403d92d12bea59ac00d80331a8a07cc31891430f261e2c10c82891a92195c23e86451abe536434a8b908c6317ac2fc87ee815f436464c800b1a8603842338d47057a357403181af016e1a447328d450c6207cc81c807b2bea53bc00d88e50f321ea43d290ef103e450c05785eb0fdf40ec6a947999a8603842338d47057a0b92318c69121b2326481c8d5d2bea119c6a38d4503e60b7c13190d919320af46ae80b71aa201142048d5300f6006c81d85eb22861e4c3cc878b0fa6086c318830d0f4f1c241a247898d4a138a2fbc02d0289090e2e286450c2902be05784671a8e17e424782431ab607540eb8d3f066e353a2f8d2c71931119e86c87a6872b11a478743359a86002c64c423f9ab2436464c81af178a002c6a181511a7e35340e6825704be09746a08d471aba352c6a2807f00c60b1c0f980e10fbe21a411f90b90eda1e243d285f70be20cd46a487e527961a6430e905f10aa1914817821b0fde35541ca804508ce1112892c1c71a8635340ad8c99039a350403f81d51ab606bc2498d5d04ae097c12e8d471a9635142fa948aa1b33564963815b038e350a3d3c7a7193142f62b08340a137183c746c4a508012a1e07a914a8fc7120c1c884448017002c3d3c2571a99002e0058d5885871a64543400b8f4e354c84d800b1aae4ca407780670586032429087e28f4f002c6ab843322490b0e24d913b22961e9a005d0d92136357499480ef00ce002c6a984a5217a352416180cf2296072c3d3cd3f0a3e356a161d09b1a8e35741688d4b01ca1a6473281f7058635446a295f5008a0a2474687a7043144966a3909b217a35240fb8d5d21b203bc968807b1a8a57d400d8033221e17ac3ee87930f16353410c825f2d89426e84d90d99ab201346ae80ef00f640e42188d570016354a84dcd5d1a8e357c6a8909b1ab2107c73290d8a137357434a909aa1b33514afa9376a17b1294077806701120b5c067914b0396427669f8d5b0a3e3562821c48722493a8603380f1019d1f7e0da82bf103d0b1604082c50edd19ce83592b487df00e415cc0df00e5002e99480ef1d42019c24280650572002c00783931aaa0fbc25086730bf2351c16d80cf035e072c0e48d5b1a9e1664821909a8ce703bc03384850a42147469f8d5b038e4ab486c935320a2350416d8d4b1a9e06ec6a380e526f50ae615c83ef9abe19cc84d42b981de3a8424282b907de17e4290851d1a8e34fc6ad82db038e129c86c42b9a65203bc7508067090a1f7c87290bd0fea42748388d4b0572416a84ed0e50fea3a8424284a71ab6166482d909b9a9641c612f8d4ca0b7039434c84b8857316646ad81cb019e0ae416b82db1a92351c0fb8f3d8bf2450a750c40d1ab13a3614482e29ccb09746a647e3a1ba34fa339d2af05821e943f186728f931f24b0e47cd8f9a1e1e0da87869c670bcc35880f304d538be7178d2108223f52717c405081634c270fc54d28d5382e32f82ef2d71380e7018ae51bc64d745784e03ab56378c9ae8df794660de453e4de19afe371e56385470a9a2e3a6e2d3bb04d533667658cd902a6387a6e1d5ab15e135fead58a770a8a35f6518837914f535a60a9815902b63712490c36b124135966b2828d051235a26b2cd65051638ba679cac5127e04844f0499d933a589a156c019014a0ab2452c60f094a0b6c45284009937326c705845f1aad326e230845b1aa92e4e01782051e9a0f92594cb29172532162c191d69887325c64185fd188130f602c83e4960f013c09c4aa180a61b943738aa095fb33cc3f94aa187325a9a543c45b2c5d29b6b6882b494b7296c2fa85f91909296e62185f31879265e029969a92ab562420784291779254e1cc83e2929f05ec977494d8e0619d4b114921a0e2073c1af491b92aa047c48d42938dc6194c14987249233047c08e8920911b1644aee80ce85270a4c3894875822205fa3d5c0f32bfd0a4e1498aa1093222fc15586530d9e1b4436687032672416c93891a109b213342d5920b0e3607540eb81d10b021eac32783672cc2115c016801b25ce21d4192937290eb069403d89191942223403d8b0715fa2a1c4538e8c8f572a84155905b0e364ce445f86cd24e2482c2c081d103aa16ac266870323421b3c14984990ca6404452d87ab0d4a0a5c324966108ae0d0c12f8259005e00b400d8f5d26e60db448c888d132e2bf443a49199afa))))) (q (q (q (ReplayFast.packedGroup 6 0x222c47855e382220612adcc6f70dfe29c25c0d5a1170151ce07b962487d718741f554118dee51ca8e6c1cb239942162449084a15f194ca08467d8cfa42ba000c1bb00010fbe21483eea1931b1c864411981f2046295ac067256956de3328d5e846f0dbc11b4b2781f22c9a7bec65d1ef9563eb48969881a700d40695285892a4a12479c65311e54d660149358a34b067c8d251a9833246a28e3c655238d3a2e3298e8a9af301f46bc4187839a061a74bc0ed1d2d35c629a8d70a9bb0dc4adb532f8dbe4cbaa38c36d2bc54ff632995b8a16f122485b52b181ae4ac23e7c0e10f9d20ee370883a8cfb4e1433e512b802e44aa671c14d19c54d6600a94dca32f1504ac751438b1251c2589c09927f9181e1cb860696132c4c2ba8b08a22b41748cb847a9147192432784a5114537166e282689983158c66050a180aa42827e7c4330f5534961b683731eb9347602a8031257e08ec1e39620978f014c1cc846f07c11d7e3af8bc71a3a108420c8d249a3b3f3c2138d1c978f2f1c7e850c98d9a1b548a14805872e43221a9c35322291ade36d88711bae209435b93588fc318b4402442d8fc210b2a0fc5b92a761874a0f9330ad370e147c2538d8aea4e32b41c65f2d0558669ee87c2a94304fc73c54538cd21d32a0dc6ef29414d4609f969a900b4d44a0d452b89d21bc42a290932c32216c42c87fb100a514c0a4852aad83135cb53c43f22fa10f2b4dc37905fe007ab49c3732d815a3617f908eac5f040c0878510a6c34d848608510a5934b24386562b8c524fcaa26d44d0ec5589e3329236ac1313a436f9608ac4b126c3bd55718a8255c2830c6dd0c4216e48308ddca87b16e41da943d283e1752920c11d2481588e16d82688f0f03843c34df58a9237d25e3cbc71fc158766c684df0b594e5e19481349b1323dc808835e8f130f741f1805308f50eb610a939685fb3624681411989361e22008c1f300c60a3c01f807d0f260eb43b0878b0022455c10b82fd0232417a43cc1b7036a21e2b02c5890ad6159c0e786cf0e7d57d606785870d1215ac2b386cf0da61cfc954865096031b7436f8b00abe3006c8c955e5821a0c2aaddc5bf004256ae1e593a29103113c9e884fb0266015c027934e87d716e4a0c888107d556a632786492b370b5c34755738cd233faaacd68d0d6138b629d85350a7e2bfa6b3c1a103d135967168d651acd553ead48f80aa6303d40f654e3827e0cfa0aec13f02b95366141820aa93f4c6c9ed548b827e396aa44cead1c6e053c67748f785b2092a0fbc1f711ed206e37186cf10361c52a35c24d0d55512608d94caa85716e499853ed8de6571a93ac4b124e917a632a85e8a77714c494d45d78dc2214c38e88270f721afc2eb53b59a8a1b4ca9253918aa6490a9b9c6e127d92cd6890919c8f0f1e1c9e54b038c5618a45984af995f22c0c1d88b348e2313a43884ca5829e054465253558d461c92499c11b023e24ca9a1c4f3089e4f4428952ff879659aa81ad035069b21f43e3880f2a9e0d3296dc06d2b7539860bf818503a2159a71fc8f51cc138b60468d651c5a0a3c71f52d9a3ba0fe296bc019005604ca963c2d92371470605c91c0a49700ac01794e724960f8a961c12902464f3a4fdc057234d246e48d811d023627ea95ac0ef26a945ce8b9873aa55f0de455852a3892a115a93fc48d258548ae02a80510355474e0828180a35304140e28180a34b03a402780a4a3030c140a2415d82360574a989316a28747741fe51258c5a227a87ac4fb09f208a2872c6e92b661b6284ec573254541d6329865905e92e46ad08b8e963f2c7c83a909d0c5a189c5c8509da0ea42745cb50d98b0256f285cc657276942762e790752ae5353e6a7862d205141c6017828505ae4f12821c44f23893b6e2e68d449d4f3a9c2e98eda856b196413e836b05691a6e258869aa077194c90d8059238d3d3e33b873894a70bacb4943c1a93e524491d83c114a53c3633d91a89e0f17942f486d50e460cc2732c3d70a2538be35c927e9bfb0bb413249fd86e6069a4fbc11b20bd255e016801b026125464a8811d023e24724a8c957023627f248bc91712a2046c4fb4917823a047c48b4dab937226ac258899a9b4b022c03582db28912d562a68b549b3b022c24f92d69a7f34fc6d58d9d051236925bfc96d023628625b6c57516d92dbe5b7857516fd372e0e2962499830744a154cb19bfa32c46e58159198132c60a9814d19612f1e717841d1a4d065e5e3819699ff18742dc934299b333fc66c4d5f8dd2509a6aec3c90a29356e1b8922a9ab309b465c4d5785f246049eb4d55aa6a55626a9c37905fe04fc2a092fe9aa315049094d4f8c5a176a6a6d0dd2c05352e0eb85929a93196413e864e9a8f04bca4488689a8b113c8e54237846e04bc1984d43814603b483d4d4181da028a3f4c36d23e11dfe33294e28ef70b7496d4765890e036422e855902ce1dfc3bd87e90eca110c00280929a7f34fc7a7828d1e1934fe147828b1e0d326e0e795e4964f0b4435282f49643038c8e94b1f963e2c9c5908b2c9933014c6d44bc58d1e12843274afd8892239632b920090d30c04b1547ef880641723ccc03b083a0ae23bbc03900e61d543cd92b28c630af4242840f0bf2416c3fa90e521de4692303c3a10a2517c632c82b688cf426c132403381f200ca005c2cd0495) (ReplayFast.packedGroup 6 0x4c48b78134a0570d740c15015802604a4ada4fb9871e0eda7dac8d106593d1632e91f08ab7116c2ad4f3b91620cc2712c13f11e9356609688d11ab5237e0a7971e91bb196432548d791a20cc246ac13f05f252ca468c6d70a21232e66b8e1d02a63af2463cc9f1b36054c6b248c399f61c4a45fc20d27ad22ee2ab845691631b5c28948ab8dc221c244dc0a70349225e11993d691233f3479d85f91f71217609685148ffb069c97381a48f3f0dcc157469f9f6a39722e8c5b926e916dea8091c6845f1ffc30e822e8a5714ccaa242918ba24bca117c5b92601031631e873c816b22ec729406d8602554a035c7fd261501a6096837100cf144c36b832c802722fc00980670e36235a033c06911aa14ac46886230026031405a806d00d6019c1488269041a0b7c17a822f11964f6c411884511be1a7a295c06911aa004c06280b500da01ac03386170cce09a416f82f50cc6232c8b388d7115618a437992c880d301a4b0888d08523004c45840c38cbe357a034c8ab0186004c035806704ce09a416f82ef00d201b4035971680d3224410680c300d2187c4658233112e0be418787b50f3e356414840c3917e004c036806b00ce09a4352843c80d3235c38d80138b6e231c45f801311ba14ac46a938511a2030c05a806d00d2019c155843b11ae07b445583ab0aa6389480a885b26ba1fec465940f079e230a2dbc8bf0a565b9c46a45a3879e471a295c01311ba14ac15588d68a57031c468801311ba1c14295806d00d6019c30b93810c32199c46585b70de240ac9c492c88a5701b403586292702232a063c6ef0c46571a009c52b0026031c46b86ed2126216c3fd85a311362172738c5271d01226e45f806d00ce18a421d88cb07560f3c9ce88c290bb01b403488139cfe149c7f4470d9f6a396a2d1c52b0026031c46b86ed2126216480e94190b461caa063c6910e4e031c062806d00d6459c468868f0cd23fac7a285f9200514ae00986910e4e031c062806d00d21c3446b91670a562344347851d0a3e39c2386c013117e01b4033853311861c34314843b079e232a386c6f700da01a43868859203a204c28e851f1cdd204e009885d2832168e333960f11a114ae00986910e4e22fc06380c500da019c8b388d10d1e506443e87fb0a56187421d88cb079e0d0c4618813112d14ae334806d00d23fc42908e8289cb16e430e85d480272354b9e889b0b46235c4638727018e030c2ba80130b2614ac461812d0a7215d499a81db09c9168e2d188c6913723549c9889aae7b22fcb73c4d32dcd4e4e45f80c3016a079492c51b786d246da44dc8c70aea4e4c44d56e780ce5b9ab9dc6d71ade5ce61418364aa0b015ca8257378dba491280cc4f320315cd658d862b17155cce324864f05ae081a9fac4c109a22232471c66111c5044e08994e8a4471b3c9114fa59f4a3e442938e5692bb25742bd89649ef31a4c34c8f7894172a743158a8e940f021c9fa4a03940e282c50154218dce4eac6494b57971650845ab5731886255dab97c397086202ec1fc56e188125b82b96cfdb1fd210147fe572b9fce3fec20790009b030394b95408380fa020c6c045618ac2127ca70572b81c63ae21c4c0bd19d20e22b94c36b06bd5c9e36e86df16c15c9632f82b095030de45404f6d8a42147c7b64fb59f6a149c28f8fb29f6b3ed42908fc49cd30fcca3b448b891639a42468e6c8917123c2458e769ce713b455d4e3f8db235be27d84f9006123d647a8e3f1ade118473957238cca50023e7c0830f9d5c8639c85948973122434b84b8ae3f3bf477385fd1d6956be2da81cb0b59413e286904ea8e71cec2d794730b593a266a484a12439386626c86ac9c2b2e2c2988b66837756bc69d41b98cb2173413d864a836706ec0dc81b3037e3a220ddce15036206ec7104e159c32385299fd0110c95361e6c38d02a0af0dac13e90ba96870dbc99f4b3382fa13ec08a42c381ca106c16148cd8112233243ac07f20ad0d6e0e7835b10e92bde57b8b3307662d0a88fc0dd223e480a271c0b70196138a505c57b14152e162bd8b84ae3b01840318e3cae3701341f257198ca61aaab8bcfa723063cc2b8ad5d507093dce29a854114a92e867ff86951ee52e6e5d08ba30c3a2e6ab89cb690a8e2e3ab88c38529924a32b87c5211e4d5c364db89b90c3a26cab85c73926a61cea55cc3bd15711dbe04082bb0edd5c2607c84e2ae0f1334b82c6b108f603ac9d753318dae13d427b954b1ab5498e1da92632661396628e851f1cb15c0e36e871cae031b4436a8614a75f11ec9d78476adff02ec06581e49bbb18842dc8ddcadfb09ec10556fb8a1e1454b7cc4f702614dfe29b84ed0ae24dfab7bc27b0b9a082ab7ac373127d5bce1069310a1ab1d3c86a879087970f2c8e3545f8db6517ab32c68324011ade31686b6a1f30054b3250358ae640d2500c16321f1256e0e49172870f125c1c349199232256c08d8a00ade3009409856ef8b5e071cb6856ed8d0e4802b73c06d087a22fa81ac163206924b6b73892cadd72c7c7d1422d843e08b401856e7adce2502b74c203061608fab73c37912455b466c681e50b5d43e68c890f89de737ccb0b8e289d873b0c75d86951de53b0e34c86931d855b1636f86e113a95b0e6fd8ec50292392ab4cca2306215a46808824b05b632e26fbcdf715c95896341834091e3)) (q (ReplayFast.packedGroup 6 0x49c0184aa5886616d2547c4530acd2a26092936c94e701e46fe4a418ade4ea24bac36b2c192516082813291c3404c8b7485989624d222b9ca89155258449f9434d86f223842b9816306991f163e28aae8f8f1974a0347c592ea27049008a4114522a3c581900b24865024539885b10b21f1c3e2964d128a058c5524b039452270490086db14e60bfc4988b030ade562c8444b038b5e16b49ab8a0115492a3e4e08ab09483379c4368a40949313342da4a4193821d245244a3d8af62c224bac9750a8221b2510c65f06e64fba4baca21148228f43739741270e25d251ed403147928869578a211646291c4e08b310dba2a3cb3b8b1110d61f161bc901d0f8a2c0c84f5755827e007a581c56f16065932b3bca8f05fe0de4592c13f0af64222581c16127a52886b3b8a21164a354c581567793822924520967727e52c969f98a899382292458193ec9443288454493ec960727045928b03165d5d4e3428687019d4bc61ee83e30732195c23d52af938248041c2919714523f1c54482ff255e562c9785201a40228a2957cb0113822cc45828b2309d21be41485201a55e29ca24ec68501221274900560f9cb634640a78ed2a5df4ab49774197811e065a987d64726d9486633b86532c1e3d3a89ac1cf27a5270615589c0998319dc3298f4f22ba1b443668cc106c1406e373955e9aab160c90c49c1955e355489a4975938225d4510901b042a4c3ab07d60f26e905760ee853b02b95d466b28153193d54ae0b1952aa287450c2bf96d0a037406c52355df95521b7455796112bbd5d3e8098510a8e751cc39b523f9646154c58a48e789e6499c9d3857f11cd473e08a8e6500610b9e17382ed019d3e1e8e7873c9abf19646af4db186de48fa6d7d1210ca1116e6d8845d08b636ba6d8cf8708c236c2ae8d5d12162161439d5301a60206aa89acb232e9e4c92846d315019e48c489a908c844b0894809574f8a822c8aba6c12d2ba93af665f8ebc91ab1bfc46a574ba92e48e2ba4c2672e8e098ab72c2672dca098aba3c0f100f558fe956963e95132a24547573f85a2588aa68c2631d42099a9afd35f246244d40674475817a032406581cf03925cfc9af84752ce14cc60e794d096175b6c09693310a212bce5798b0aae7703ac054571186a24dd2009c0132e754db6009936c919b004c4664a078026281a71fc0131c7d35be0098d6ea8e7004ca3950a180264282998c01326615c2e009970a845b004c11656bf80265c42451c0131145556600995589a3b004c68e5139802644e259ac013166943d600990f49b3b004c6ce524b8026492a9afc01326bd4f3e00993cea587004c96150e580264392786c0131e19434600990d09933004c64c4673802619ca990c013264100ce00980328ef7004c3bd56bd80265afab31c0132d7948ee009923a911b004c44656218026598ab02c0132c4137be0098deea9b7004ca6d525b8026496a9c1c013270548d60099234a6a7004c9a943c180260f02a38c01328e1537600994dca14b004c8524da9802636a2ad3c0132b4d56ce00995b2897b004c25e554b8026552aa64c0132991533e00994cea29f004c8a75439802650e295dc01325754b2e00992caa5bb004c96e42f180260bc2918c0132461482e009920aa277004c89d5051802641428d9c0132365454e0099152a27b004c89e50538026414a114c0130451033e00980cea047004c8114031802600c2809c013202555e633b827d2af157d632f867ca36f1ba48db5579a6ea1cdaaafc36d24594e16a2c8a28a4a72cb457d955f24a62c6a846c0132af1410e009865d0cee37a42279043270a0824b02827705e24234afa42098cba19dc227904321720824366974585aa3d3a3a1c7f905fe1d0a9c2c013019a02ec0659384ae8719dc8ae87370d9e1b342b492a911e55d0637483712459554e33b857f281e554c8ae86cf11e64aa49d355638b721becab1573f8026032cb27935eaa031c14a80525389623f5290cc013261a133432e858505e248622afc6d10daa0c0c7a7907f11e502861b980a12c1606ac220855e9bb3058c6ec92532c995cf610a85d6ae3f1994a1357178cae4f029c0c65727012a265448629151945a60299168adcf195c3748724acef29143148a46ac232ab43148aaeac1f0b5410491c92cb54dd68e2937511e502c600986530cee1aa44848de9016219248d986cd1e9d57a61778908a3931b3ca70856123914fd61da97369027204c80043d9802616fc22791cb05064fd46b783d9238d4fd6009844f0b7e472c14195252ada4fd41ab83d9078a5af2adac6d5227e192a9fac0132a4a05ec912844f0ca63df483d84d127ea3c34140864caadb004ca92817d244a113c329835d166a193482884d10133026423d549b84fa526c6a4519ba3360d74a92519b8cae113c6a2864d0b8a466a8fad2252cee1b4c2278d4523ea15aaaafcb052abe2c8aa06c0131ade503401855538afe1b4c36685670c82503a92ec36d24b9551636c912180264482a80c0130afe4c14a39940ea9671a0c432540f8afe1cda9c9c0132ad94e2600982212a96172c71f538588a657d2660ccc10c914e06341967d20ba48029bac5cb2c5124263298908a6bb15fc2d753359b924ab49e952798d0649e2980d5e903594b260e2819903c946960098085160e00c4809916f8786143a0cfd1a5033e) (q (ReplayFast.packedGroup 6 0x1ba467483011c7d29161fc875e947b28f458485711639252e58c8a4512950b2645382c89f1b12642d74d0b849e52e2682cd0b1f1a10a420d8d049f1b344420e8f8c97472df42bd8ba2a7274b4403d812f066539967329392afbb15445c557db87aa136ab54c1f300225aa25d0cba120063ddc34b8ffcafab177441f84db08e247c2546d7d515195f66581832cafaf04fc53257d3827e29525b7d0df1b921cea597d7d31f152c3e09f8a5e951b2e342bd8b6e948b2a345978a45069a2c3abeac57116dd3e9e07b84e083df0cac196805503dd3e4e7c98f330bf23e9abe9cd0d08163e3a7c4c0bb07fd342e7ce8d0b08463e22bdfd7bf06654bce36f8853104e0ecc2ea86bd25e5498e30e85b924c548be26992592b5e48baafdc3cf2bf55f462668d550b61133e86580a3099e16d297ec2db0e71028645092fd022e0282536c65f0112021453682b2a66351c49988030af9f03fc0fb57cd89da496abe5d1390d5939ce2748e72af930dacbe456c181765b02be4c30704f20d9449091d2a9cb00bc177822d0cbe0daca7250c58ac6074486256bf83ba262a91dc12b024a48ea998c17126625afa3bfd3b11b521dfabe3d5af03c95f1608e811f12294bfe11992feaf87562c35857c18cb640f2bc0ce7f21ba1e8cb1c81c72dab384469b81551ded226e86e92ad0f4602dc0e3889aab8b051486e810d2b8943f6a1a8eca91d7179cb6a90fd11d55dee32f836f23e150d6a1a8ad4ae4f0ff41d0850e9ccb1b5c73256d78e1215cab0ac6e12c2912e607284b8ab731bc4adc4b21804e2c825c9c1f917250e9624f83a486fb038c1be56bd8da25deab5dd6db2f0101b61b6806ca057073c8155663899a550aa4dc36b2935413e1cd904eaba70b3c82251cd81ee4732a56c5c12959020e03f8082aaa31b6cb93524b89ea5542717c65b2ba51ace3598e2ea17b0214b5e452d8dfe14b2120c1f30481000e20b80029643006492547df81c21f7a0dbc1b716412e4e00c8b92874b0e9485e47cd81c21f323b2c1bd0ec95886b6b9662a8df1964b5d4deb8a8237aa92dc6e128dd46ae994925a86fb12148d541bf837e0df2a6dd33d2c414c1e98394daaf7f015c8d853b38cca026c9d957bd87521b3c30c57bb9f6e346c2058faeaef71b5cbbd93a6af7341acbdbc05707c953de36794f6a79f1c149e757b58dae13dc27a954b065d3de67bc850eaf67027402d4a7794ee2b1ab08c3bd079a43922a7c7090a9d4f3e9e79610af63088411883272e9d23f61b888fcaf5f052c73f4389817e0e22bd6c6d72aa2399244fc53d113d5eae581954b06655ea618086e9234e27ec11888689ccb0c0c5818e652b655e9e2da93aaaf4b0e04bd1c37f2595256e4ad873aaf4313d49c94f7987a20efc581974e97433de45d041138db2567c089579f848e098c133820b059601e417a4a9b9536187c54b40a187560282bcec3f327b15e6e17a8dc4973f2e6430f8b9eaf3305d494652a5854a4a92b17d3cf2c0d5266b178144a52314e4a4c46618cc24a42bcbca630c3e29a2bcad22916b95e4e99486cf0b92404a681ce4b02a6340aa90c4012a415e4615e9632af1f0f2423f578d870a07a40ec578b8c2e1854b299584a96b04c401883bf26d951fe30f8de2a7cb197c9f24e878aea2daa6ead011055d328e21994b4994310f421f83f307c91e560bd86ef0ad61b5c6d146ef82f615b2319c8150c65062e65085f91baa062c6518e868d734cac35c86f30dde1e54526947f14c15376994823329b952662a68a5096db15ec5b651598cba13241e4949922b15e265aa861f1c3d2cce1848b32af0f0f441df95b2950b28ecb468a84af0b160489c5345af0a08c41109344af0b0dc48ed8333025256ca9a2c371202a56cc19647418e824d12bc1cf0f270554ce1b7865f1c1608ac17790112a660adabb9c08f2ee5238e1ea88e2aeb35d641574af7875e2bdabc0c12d26de356428884f704515dfe9e89266aef715fcbbd577daaca16c2bbdc35b0e755de61e3830316055dde2b88b76aeeb07442c95773823a00228b9d5d102de15fc8b9577193e65d7aaf8d5f100f55dbe07b8a06aedb18b43178b98aed70ebc5a25769aa9621a2bb3d3cf0c29530e06494c2aecb01e4b53563bac7657f40d6576381760bd2a56c3c529595d863448456acd7567c09950a180a201540d648e38cc2238cb358125214157ee28795fb09ea13dcbafc2352ebb088c01855fb8bca1b4c28750fd8b82170c58146bba6561d2435d4b5781720334270454f8a9e2d5a850d5fb0dca4ca42f086d30d9a42825c2d3292d4e10f405d8b848d7743f435d86ef0f720c3c50b575b8cf20032299c5390a662af2bacd44505654a461ea92912cf15d5e2b88b888983134426080cea68b4d14afe843ea93358dca4c572589321aa2b3bc3bf2b4d2e16b1b88a296d72e145b5564d8b9a192a9e8c4f327a158f6af3963d087d584680986d8ac1b02dc05d8590a9f702dca7d42378ca619d43544225846e0892b03c6e709e61b62ac5c4c509ae033a930d26110f9539613c82aea8531c8c355514fa80e453a581c12f160550262c981d10ad9466632e9198a80f581c28853efa652197426694292ab22922850d0a10a254ea602c94e4a6af16542d852af85de5c92921c3f5019d427e0eb80cea0171c8c1b04dfda04610fa591c10503090a4627482909607) (ReplayFast.packedGroup 6 0x45847a45227a32e3e028b0d193059144967d68d1908463f1a7a4c4250f8936be6fb8de32c8a59fc2dc85d51bba0ecc55948bd9bee44946e14185830a22de3749592830b3ed400e86e9024e22f428788b71b5e3d240c296ff22c23996916961c830b007409388bd0a1e04bc45b8daf23163d24374922d0b6a16bcab281849b5f5de491348bd8dae5e8245ccb1f1a363edc20a8fc6916f0f0c7324389846617a20c2d64f09be03341428dae803b07a40c280b319d20e246c38f83003a164697b80c1017a07a42c882fd271e22bc45c88b711793e0e97b8cc69e93525c9e84d1f81e6361a678cdf72c8a418a522cf8516d63e0a4d2c0b90495138e1c281e92ffd09ce066976283df361c9b880f10be106166af871b030a09cc4d28231148a2e7c1968133020a07bc119822119e207a4c0193ab026600b468f87c484e726941188a45173e0cb40c2813302120414a92802d03de195c13987192e2a4a3405b80cb1b46138c96883fb1c5a3d22b8ac719046204cc082802d03d25704b8a87ab19b1600e94680b725a23362139c185134a08c45228b9f065a07bc099810503d209cc66c57ffa4020bf25cfc3012b6641c45cf4a458e362912b8ace2d046608c41108cf1070a5c54b95d2011f015c5638c82330ebe361ca7d972b2e5a1c54a238b6aac8b378c3108df6a1cf1b7487355c187f6443c94180cd2c8929164d28231015608cc110818519e207a49d597ff22565704ad98031065a04145228db31d963a540c68930948b4eac68f928d016e032c78792d11489347e1c295cf07fa347c597c7ab165d573e2dd8e8b0cea573aae0c1e9005a04ccb8a4d1f9a3e096c12895c1016a5cb4519862114695ffe0c293ab134a08cc118822119e234840f489a50466061411880ab09b644acbec8133020a0c8468f8273846608846c38251017202dcabe8273251a0a12becd3ab2e2b5c5419686d10dae57543748cc71b0e096c12880b9016a081c7858972a25744ac0a256d3816a28a26a7c0b51466353c51c4185ada606129fec65327fa19220c2c9a5044208c4bec802d2026061418097ff1b0e02dca7d940d2fc106160168145046608841c29801030a5ffc6c3825101720a1438d827390ae02d41398a39146e18a45195801805a4c22bffc02d028a5f9e0f48cd8afcb032405b82f4afc3060494656a5a55a43cc1b054179a32102c7d951b181920a142dd9416934b269419991b100925f4a9c9c2f52d4926961958333134a5de42f4502585a609824d2c32b0666041c8338303025e1b449c980b9016e02ec1428143173e04bc0559067050a2c0c81281e919b23a8438a87c510ae366c4c289a50d6e26329c9d39306665f4e0f487a319b1572e1ff95cb2fd935864ac8a9313422cdc5a897d3011e058c6b049b78c3a26da88bd14507c9409622a93d0973f1b54b5b95b2972b2e7c311862917292d3e5a7902512dd2dde88b8b7696d72dac54657afaea6185abbbc2852fdd4c2622a95f694d743ac37c8a6a97472e8c5b38a6f261225b29c6c9ab12fa26f437f938caed7172cbf490650d1d5ade22691caacb3172c32854d5a9aa15a2a7ac3f320d653d2a50c43723ce2e82960ca8d1f41463603c843e9f370efc2874b8796ca151c5c34f61876a2d9a5bccb7911422d927adc4e119412dee1fa85c506812dae5b58b6d0c3a15d4bbb4b6d96da15c45bd4b6b9de618745b54ef396da2e225c8cef31f452e065c8857117013bce7cd8fa11ec21a6454642739e863d6c73f8e9f04e63f1a4d1d63707321144270843687a726ec4d4899f07a6268a6c3d2d100f601241994d1f9a3e109257fcd871c952bd657a8afe9ca35dac5af4b5396a60ebc59e499987620ecc4cc49b3936618ac4dc4e118cae4bec8904d379ca23dfc19b8f2a9a5f0f74bf34d23a16259c268fd7e107c532ce70897af1a6d2cb62ac8d2e914f3bcc0aa96588bbb20fc8c684259a462cb4215841f084a347a164c5dd114e32cc1644e679cce3332698c4db07ba34c2699c00d2b51348e5968d23084210646994d239a46109c7eb525388ee4a0c3af4f07805a0f8a6c9d6b72fc911d60eb8474994b39e49608cc8948f136c523476796160f7210ec03f051e455c3b3821c8b8735cc6528d928b83179478385c30b824052523ca4715f65282698cb2d1a435b5c26d9252965b3484596841b083a34da596cd3108463ff257dcb2d15f612c458d57fd8dd248b2b0bd617199946a67a283e09cf746a48e9964f0b692e6609f8d64952f2a5c5cc8d5314c5399e73d841d1ccd5fee36b84f516060cc2bfcc7070ce55fde32b847cafeb147c6b657eda0ba5fb2a95d05d25aa40b259dcb4f0af62cea87bd0f7137926964d2897d130226aca95890eafb356ccbec4cf79e5a054c71b4cf187ba0f8c1cc8657278a00b42e5864f05ae0a1409995d499d733ac67885f319ed5fce8cb96eaafe30f746d491ca9b5f137c24d90d1018236babf6d2d50ca13d26bf697f12fe6349e6938f4919915fce2088f8eafe339e47f085271ff5150e8038b4d16ce150c5c55781af0234dabf7cbc50c954bbe86f92eeafdb28f47d057eb85ae0a12bf4c64b0c9a022c89057e78ebe1f12bf2d069066534867ed8fd508523482bf1c05707c533ae2fa8ceaaf035e0470857e1872e20fabc0c14b2f015f7e016801b02652c768d88332963302e406481e69613)))) (q (q (ReplayFast.packedGroup 6 0x742ed93ed005e0e8c95e8af327fa08ac177826295e71c6c2ed83970712176c01792bd0746006c00e93ed094a2bcc115865917465d22579c5db005e4af41d0801b005a00749f684a50dd22bcc1f987070d46190c82091dd014e506c1314af3803a176c1cb8069005e4af41d0801b094a1ba43e293ab2e922bccafe85f71b265bacbec832123c9506e1909300a7db022c1cf9344a0e3195c0b5960b268a3f5e2e58d1fa0e25ada2edd6e70bb51a8e2b3856d094e5dd2350d5a9019a5dda2edc71b0bb5190e05c80bb0d1d18e689086430c7202fcbb5461b8dae1b541d492652689176e6af801d16163f5c2ed861b1a3e01dc35086a3044208cc93e83e49fa70e149f68f671b6a0a2c7a946a39a3e00742ed8fd70c361a8421a95fd0dd20caca0d86d70da21b5435197328d4300742ed8fd70c3610dc3508fd3044249f49cad329268949f62e593fca1fb171cbde4fd38dd20cac36b86d10daa5cca68fc01d0bb6186c37490fd0879186e58593ab00423f4c1ee82c91a3e295a2edc01d16163f5c30d939500ee57f403c92f5075610d49f8941b041a08cc12883e5073a4eac1c2927d0bb645067dd8fbf1f8e45046da45db9f36176a93ec01d16160e149ec861911360cb437580b5022e4cac93e541b803a2c2c9d593ed04c60b4c6cd53f185a20bd29f6c38512fe3eec7df8db508ba261297ad2f5086d4e5600e86e9087610f491e90e309362c9c2708fcd04d602cc07b860d268a41ac19081ac8c37007458593ab09b63f4c52b889707b9176e6fb8dc30c36176a97ac49b202d49f693e8a54a47b5cfc34797631b8946de21b918194ae1f127f1cdc321693f5e00e808b268a0e6425086e91fae3f8c80b90fd8d421c9280bc4e100f210ea7f1c01d01164d141cc84369faf00740459345073201a42508e2d1fa6295c26e80f305913f4e1c2972a9e0b07b47824ef39b46164a5b6cb6d1de53f46562850b0ff24074aeb95a10e553f3630b8ecb964e09a25aec6270c5a2d72579c5dd2caa09a252bcaf3293a3b2c7eb840d1fa529465288a57297629527d0d3ab15e73e84b9648a18b964a0493e88a109ce0ea422a8af29f435b847ea840f1fa13b2e20c84071fc534861ee8d209baf2c7c7e64daf873e51da5d1c3f32b5126f69d5858b17023f12385cdf71b8629dc2a4862d0766142c3ff8801104e218c91e870a875f26f41d78b6096e73c447d685d31f8d2d4e32995cf0cea513a5a7d68f16cd15266e1854914ed2d1e181800a967303dcb53400b84d6002c13346b79b5e48022a7c4db07ba153c7d68fbf0d6e39442598b52947f195c8e597eb0c910ebe1d783b3168d26f61d883b3166d153e51f854f0c5e4fb235bc62d0d6e4bcc9f88b3892cf506c6f1484991166004bd542cd8de2375c033c62d0c5e2b8200ec01d00ce2124166830120ce5754b528231128a46041b083650196368c4b38301252a419c11895d50266510c13681c906ee08cc08b955b283a1c6caa8820d137a33642d9825108662e8cacc955116e526f65a789bc96e7451ca2597a092cf419c11895d52fbe04cc11984d3236e194c11b91552a411c3e5b98b5f0e1e259a166c71b116e0b3270fd7c70b690b36bfe82cc9a07096c21f42cd859a08cc8958067041a36cc1c28d0304a256641c280b5264a28e26fecb672c1225b24b7cb692c1225ba318cfc71ece3cdc7df86311f6536ce4968df71b8615045cdd2f52fa52e565ca8b9a9a07340c7c04b1d9bee370c87d8de2859b00740338b1d00ee0054bdf82cd1091328e8e0904504d50b3613582672fca0b346fe4c0f898e195c23f4b8783d2303a5b5cfa316d63e82424c71b10912d6e2dc861d21cd29162c58a4490932d6c18080672ef208c4aea88492302368c06596a5003a07a45c393ab2fbe1004ac04b878cea336412d8ca30d5d2d6ebbc822b070a08cc0f48067225633649d58251016a28b4b04892296ab15345aa8e1f0aa6405c9ca8b5a90932e1cbbc823100ce5754099918102ee08ac4248233275607a47d18db31d2b3b2c70ac93f03ba2b6a6d9c1e91b6618a487e4db383d23b2c6d98e95031a24f25c3d8032ffd1d4e5c397130ea63852c02cdc314ee15344968dc31f3629dc08e8710b0075de4128822b070a08cc106806722564eac05a8a3714724bd451957ffaef208cc11581e922563362bbcc067003a0cccbbc8b1c981f1b74a1a8c0eafa75824561578d8f462c8c2c5978caf43425c438887d21164fdc5bc577980ee5f4ab8acb27087159fe9d58f80abe70794af95591a0263de2a3fc6d324ca404a762cec502a2392a7cdcdf728fe370a45ad1210cea5692033d5910462088403393292025019e00e959100ce0cb411093291cb922be45788b49cbb3e6c58140678642397403356498b965ebcad25591803a0cacac88e5da6525e1a2c8c58b17022c3c72e4185870a222c2c8401d803a06146c996491b0d10162028fae9f57103c2048faaa3030c04aea89452519389609f8a6e968b18b43178b451c4a298a0c2c71b030a0c04aea96a520ce08c48c08133020a4a341b081c919b14606374922d030a419c1188ce90442404caea8b0322de08cc180850f072e5a9466c96ff0fa220fcaef4f4981925f946e24185830a02f405981e525ee33620c2c185065a46046584185830a3d2411997bf0bd13d260c297df2fc61c6c3e281852fbe) (ReplayFast.packedGroup 6 0xbf630d83012baa0074b5280232b0633a49a286e90e320ea435c9189226e176c17e957d145611d426f93568753007430d95d50246419c1188ce922424d1438c80fb0602008c11992952e9a1ba41bb835f05021ae48c491370bb618fc1ee87151b8a1b3c17a8f8907511ae630d801d20ce08ccba680fb2fe5186e38d861a8bb7361c6c985da8c37007430d832d01f64e540918707025a476c1199551022e08c410686e9005241ac9b3938920e21ae442a88531002209c57188fd1bd64f6caca48fd97464f6c5bc461b8e36007407d86d524ca4d1400d861b1a4611541818305281a08cc190820d028a0e1458e8dfb11fa053472548fd81f61b54932801d268a006c1158b9f064208cc01188fd035a16ac8a048fda54a029cafe89a28c371b4438a801d01f61b5493293450036186c32a94dc8c370ccc00e80fb0daa49949a2801b06061b5c01185bd001623f422a856d0332590c552861a91fb007401180fb0daa49949a28303003616f46a788fd06661ae4acc8dc32aa2045c1c28ba31f0a5e845ca4ec5a7e256b413146b98a821ae26fac6431be92e6651c8b99132537d69f8939305b60982691c321045626961829301173e53a42e3c0a7016e42c22dec00b2e9226946c340fb803a008c2e383012baa560cba696cb0b7a419c118929519d24d14aad80fb278a37d41f986171a460924128836102da408c21e455d89da1574408908b0a0a2b126fad19707ba2abc1d78f8a81f7008cb65801d0b8e5d348338301252a16f4aea958319d24d1438c955b046203ec7628d4f1bea0fcc6914df58f4637d2762c7a319b2361c2edc7ab2ef903ee34386850f46560c38c9551041a0ddc1b0835f02da067413697530b2a176c811807901f60b7c9c7902721ed176e1bb85da9ca31eac2da4df586c20bf40b680792ea5353e1de8657089a131c23b4d23aafa551c05394228bb70d840cc816d0d0a16542d987ab0bb5171e00e85c727292e8ea1f8b668b8f0074691832d025a4a548ed85bd22565b2c2e383f31a9d171e014801d1a464a548ed85bd22560e1401196cb0b8e094430b86850d0e2e8a2e3c5c7003a348c196812d0246476c11882210b7a4a54b6586e91ca20b4c6fa87c52fe20b226fac5c729ea10ec3068df49ca309a47e68295236e10f4bf84df5873259626d7cdc3280629da691c01d272a0c140a296cb1a460ccc1198daf07e6181c6a74daf9a46008c00e833327b20944a3b82db00520c140a286852462331a691c305028a1b54b65801d025a348c1cb83f32a16353e8cb8b6a9a4751dc9ec82db064200740148305028a0e1401196cb0d0a4f5c5d1d23116d63b145c8c5411b852dae1c28fa31f02370c6fb86292ae228da034d3251b85008e00e9741003a01a467493450e32419c119974d00461c642c58b6b14a31c6c9d5471982ea13e422a856c8047007403483012e9a1c649d5929519d24d1401193c50b162944abe8a2b23c213845d092c094a3007403483012e9a1c649d58ce9268a008c9e2906704665754b52820d0dd20d840cc8a5107420fcc11f91dd09b634c469086eb04b6353c5d08af995f23942528c61704a23362254c5cb2cb21924954967088a311442544a2b819a50ca2edd6a506c2066466c402380464a1c03483010dd228ac05a85da94575b2c011c0690602419c00e8ce91456008caea86750cf62e44786816d06ca19149a28123022e08c4ba686e914a20e6c45a4a518cf6199c2e58ba309561a946e284330752139c9d58a511a074a045624a518de2491c4368a509747340c7314b9180f20bcc6e24a2b803a01a418080230dd2176c05a8301252a55f49f886e9226e33a49a2974d0d0a0fcc9d592f507320e6cac3858b09c22e422edc35f03df18f439240238e36008a05ad18705ba50ca011c069003a1ba489b8069003a0c04374974d20ce33a49a282332baa5a949d581ef0cf219d4011957d0ef6361c66c402380d2419c11083011b120074ba693ab2baa5a94119806d016a5b4c0118a2d147228ac6fa8a3283df44dc1ee8d2109b63e841d091e52dd501a600e8ba30bb6007403481ef2a7e006c016802f278a194c2e586492fd21154691929504560bbc13b8e690496098a691c0a7050a032478241ef80d2176c32985cb03de192494a8daf2a6507be00d802d005e4f14329927d2fd211441428f5d0172137435640698bb64f142ed801d00d24fb41d18d2307e207ba691cf3500d20e8c00e93ed005e176c6914f3580d20e8c00e93ed0bb60fdc0f74d238c921964ae541ef803600b4014802f0c92596432c8285017203240f74af38bea17cc79a49a381723712450c6cf0d9a0ea2034c01b005a00a401785db003a172c03486492cb2196414280b9019203340f7c0a71e0a164ca0640698b96176c00e8af3282601a40f78079134507be1cc802f0872002c1158d2280d300741cc80691c5a136c2ed85cb15e6504c00e839900d2115480b88a1045607ba450c4db071200b41c295fd0d6e10144508117260110162028fab1f52106c7d844059f6e10147e15017871201a400d802d005e1d7c005822b1e92228485894f091432c04551885510022282579c399071211445799017086d348e22884550b9600b4017928516ae1384bbb80b701ee348a579c4db2301176e00e85db27da2bcc7e09345072e41c2579c01d15e62e8e7e0934495e7)) (q (ReplayFast.packedGroup 6 0x26f6acc8f80929300741b780750e4640f42a2837112921d1c2e280790e1646b44ac87e106d22bec33389bd070a2bfc6d6958c95ff26f4aa89325228e25ba4dec92d14ee49046e14949803a1c8c8d680750a8a25643f0903d06de0dc41b48949021f0ea41068db3021e0e1457f410fa55a05146e490dd005a043c2b480cb038e507422b49598b8a1c8c8d6836f06e20da4374831f06525e7c30d894900ee01e4099870b15f6042406f8262929317148d6826704d6092416997e52046192c30784388c3704bcac845458c360074391903d06d20dbc1b885450d6e25243a3980511fa07a41c2820d12b247ecb61495983d235ec7c08b551bf63dec28089589293007430d85450d6e1c8c81e8369070a25241068b1d2cfd23f647e832e929300741b783690e4626f235bc89f0a260884118947e8a8b186c00e8723207a0da41c281170d6e59fc53b8dc30e2215146bf8adc8d6f0074194831f0c3601d4391836906de0dc4097850f03d21e8c36984f528fe33643a380790e162bec131909b129211f497a45c78b8e1ada388ca771f361c446e14afb8e16192c1698262954b1c1c36c88f58b9a171a30dc01d0e460dbc1b4807511ea186c1068515207a0dc41c293ab1f0224b46fb8b9b1b85186e2e291ad065e186c36b86d100ee43945cf83f325ea39a247ac01d06520c7c03a8723207a0dbc1b88369235a1714bcf83890c364f549d58b6a8e17576c17a461b887e09ac21d97e52bb621421c4c12f2c090b369958dc280eb007403a82cd0c360e248ea836f06d21ba438587150d9e1b44288832f046218e2385c32911e90e2630d801d06d20e243e282330e1529161c28aff1e92437230dc71b0c3526f619786d506061adebbb95db1379186e00e836907121c8c81e87c4880b0e1c1ff4389954a00741c4831d046208cc11082cd06d20dbc39186e90c3618e438d84048a93291435b9416880b0e142a48b1f080918e68d3863907b9101620297bb01e64b42552c01d07120ca41668221046211d2545d7df2fc523d68ea836f06d22a2c47a83dc951747541b7837106d21c8c45887150d9a2a2c8e097ef208a4092545c7230b6a16bc24c95a9206e11a4a4b4a459f52344c20a8fac94874b5c00549bd9bea4cfc13043898e360e224d1d283080922f632582d3117a09824a5c641129237d240dc7231036143a1c4c3890e174f5c38549498c8a2f14122820a8e171c2c166801d06de0da41ee88fd065e23d67eb97e28e170b3403a801d06de1c8c47e832f025e22c4ba4800b247a4044b26438991ea0b3400e836f06d21c8c1c48b1f11fa0cbc38595c1005e186a47ec01d06de0da439186d506065ddc05c95db1d8a4cfc131470b870a045c3858faf1f6e101c7e348f5803a227c093812f059a0dbc391974920225fa4321807b247922c68348e50913f22c419747e1af6a144a35bc421080e3452166c897059a00741b496cb06e21f143508385244d1a864968a77023a1c2a2edc5db04d50b3600e8723235a0b3431fd7b50a21153e06491c126ad0ea62e296ed25a6193a166c01d0e460ca409786e906d20dbc18f82cd048e5d221a6c89f1b850b362e291ad20260b3432582d3050a3d7405c957a859b037cba440758752007403a831d046208cc110836f06e20da437482cd0a9e0d348d3863987c61b3468f434d841a18e45808aa910a6209c1a68d43269d0d364a593db12922a2c5218b0d16560d3458b4639841a18fc391861b070a10146a08639017203e40798dc48c7f48046fb8a77076633c22a7c01d00ea08841d482cd04620ca423ad47f0a210b36119822106d20e141b796cb0b8a1f1451f844f08ea4eac2a482cd137911d639192fb04620884194974e88b70e1452243a9803a0dbc03a823309b608c4110832906d20e14391845b08ea153c35b861b0e360ea230dd5c10b96572a2a7d47f0a2511d61f096471b52172c350445b846608c4110832906d20e1439196cb235a17143e2854f08ea4db4b238da90c9e5bb483c40758c360cbc18186d5003a1c8c22d92fb06de0dc41b48b9f00ea18fc6fa97772572576c812463f803a116c39192fb0c360cbcbd6836927ae0e14b6587c50a9259fa03ac747009a01d431c45499b8637dc2a487e114ed186e31f861b003a1c8c22d836906de0dc40f487a32fbe4b5c66c804900f61f3c05c97e30b7e5dda31fc61b003a116c09781270c7e5d2245ed5db0bb51f3e3a387ab08fd18fe808863e8d734eac7e3463f8e463844bf482db2fdd186e00e87232d964b3c30d46398e4653ac23f461b803a0da43e2838510ae22f47c045dba9460bd407c847e88b71c6c22d45c7a24218e404497e888b7116c19786d7003a0da41c293d70f8a153c2888475a75611d22a7c7c51b861bc429e9201295637da22dd3d708b511d61ee854f075e3eb222dc01d06d2215c3d18b6a87531f141ee840485fb2bec80397dc81f7033405d97ef05ea0804130401d8dd248b400e40a789a610f4030d1dd20ca547a011c5c72601007630d83010dd20074674934500460bf438d80fb0e0e41ac9b391dd20ce08846c495d52b0608c411992951a9e029c1b0835f02da0a048118361033a05b4b528347087201e412d80cf090201847bf8f8508b62d22030c3a9169223d4030845b1f2a34dc7af87cf1d910ea6b8e8f992d0e3b3c3e78f62814f55f405a80a70951) (q (ReplayFast.packedGroup 6 0xce600e8343275634c411bc6e904070da48a241858a22215c27b8145196d04662a183af1fa9043e96a80a79bbe1aa203acf0d2f95007603a801d06de0dc439182370232080c08780a7030a13248b683cd077a0bcc9d7808b2b660cbc12d84c924921284b5341858e36061403a8119021e029c101801d06de0dc43918339099a0f6c3a3804d12a611ea1edc0750232043c0538339099a4c3400e836906de08dc0c2820306e21c8c52491c12dfe45a423d839907c60064118824b04c246c489c4339803a0da411b818500ea046408787c506521aca0c2c71b040601d408c810f014e0f5c9258237003a0dbc1b887230dd2061498684cd0e0e5ed4ad986d90d521904b834185803a0da403a811904060dc43918184821f08cc7a686d5065d029e38d82030672455403a810f023208dc00e83710dd20f6c285845b044208c418e8707014d0f6e19c820322aa01d400e836f06d20f6cb8d802f073249f21edc01d06e207a41018119046e1ba47c1845b04420f6a22dcb47065d0ce608c851126525ed2087c203046e01d400e8723021e0ce41ee94e70466002a19cc01d0e4601d411b8203021e116c1b78369067243e48c5964700163d74118932116690f6e18e97f8867308cc1ed8204830b043c0c2863e840708dc03a801d06de0dc42a283390e36080a22dc6ab2c46371219cc4c922da550c179874721c2028c00c800a8407080c03a85452f82046411b801d06de0dc41b487230c4e116c1c298052aa23dec7c284e3165221ac80e87bb03d25b0c7c09713027a4ab496f8d7b0bea0ce44954627a8b638cc054454580ea5f0438d8203046e01d400e8369070a0dc43e285450652189c26689a31ef9189e3e28329070a5a6c7bd8475875e2d743138af68653591453b8df70766153a101c119046e1ada08cc01d06524f5c00e837108ea015c1b780750e460ca408c8e3301461c6c11b8369070a080cbef92d702660f94005915122da10c428582551eba60147c0899d0e224c4c7aa4203803a0dc423a80750e46046438d83ab046e0da41c2845b1c06080c81c84310d6209547c2871183d2553c6f68ad68407007411b84750e36143419486e904ce002c383820282331c6c00e84750e4601d411b832900ae081408c88b1003a1c8c03a8237065211d402b820502324fbc8c5800a840b5244719807b0015046623a801d06e22a2c23a8057003a0c7c03a87230dd2049c2868119207201ec05982f3116a1ab208cc475003a0da43e28057065208dc03a836f06e21c8c719800b04d65b94051802f2316404410291d9107e0464325454f9bc6370c6fb93a10de215548144475803a01d41b887230a9e116c00e832900ea1c8c23a80491c6601ea23ac01d06520dc423a92d7046e002a2a7c01d06e211d41948075046e0da4a77871b0a8b0e14c02967e89c75e249924475803a0ca403a94ef046e0dc41b48723025e11d422d881b0f8a38cc03d800b005e0ff41644475803a0dc4097836f00ea1c8c1948e330146049c18f823706d21ba423a84e30a8a1c6c2a745458e461aa4a14843305d615122a7c7070cf219eca8f85458a1e4a2c21b86d32f1a4994ac544e3830a09ac133912120224674bf496372e2911d6ba4807b20220614135800b2fd22cd408c802f0cf24a0caa1875f08ae4cd42714237803a01d411b836f06d219d42dd847528520a54181832e846f08dc00e807506de0dc41b492d708eb19d42dd8f5d285108de00e807506d20dbc11b445ba45e0ac211bc5c50cea16ec11b82d32f15043e026903928da01ea084c1c726c103ee285800a80eb042400e837100ea03ec22d850b0e360dbc1b488970a8a01d444b810f021200741b880fb08b6142c1b788fd00ae5f7c1f28ca32665043e07d807507a2042400e810f0652088423a410f81f601d41e88109003a1c6c39186e90fc223f2084c45b0e2200741b8807501f6142c38d836f06d21c8c44b81090652043a285c0792072387a084c8970b8a007439191ad08b61c4403a80fb06d20dbc1b886e902120cbc36b86d1060a5cccb0883992e3609ac65197e50286331a084c8970b8a1c8c8d6836f06e20da4374831f00ae5f7c96b813307ca04242638881147e11242a782850c96037c13197e529a1116e38d88630a1600741b4838506e2225cc02845b11fa08347c0955116aa1d4a22dc01d06e2218c1b488972fbe03ec02b83e51102142cc02845a90c700741b4837101f60eac2858075079e380c0f4838510c65b0c97b863e90c7007407d850b00ea0f4439186e90fc30c7c093850d1549142e00e80fb0e220eac28583690d670e14b3f450b86e20da44968a771b86378408e850b1002218c35990928e2300741b780fb00ea0efc39191ad0b8a5e1c38883290c7d1c46197979f160503ee38d87e1003a1c8c81e8369070a03ec10683290d6e2c744de4545841a0ca458e8a4481f71f8447e87e10a8a01d400e8723207a0da41c2836f06e2045c07d874700ee01e4a0088bd02661c444a595992aa225224a5c5411f011c466e185410e21252608b8dfd12de5e845208a6a917b143c94586d309ea387c26192a32b5103ee00e87e106e203ec52145c784fe408a07dc01d063e1f841b7837106d21c8c09781270a1e4a2c2e386d309ea03ecad4894b117a115a3f0c54500ea0074391903d06d20e141b891ad12b21f844a4820d1b66) (ReplayFast.packedGroup 6 0x4dc409d81b586de17c209dc6e9027621a40da86d70da20c1418b97010d0a1714a5c801b2612347c03d95651cc906d643493710dd206d402683390c7106d62e281b529ee144a0dac7c5070a1a848cb8fc71ece36d4788862f051e26ca09dc6e9009241a418d83250f5601ec05980b72afa06d409d81bf0c7214342d9956527a25494a4b41bf8f8a02ec05b81bf25164d5a0dfd7df07f2295a0dad0c10b8a17ac2cb86e9068e5364946894523a6041480c940d0ade0e241cb86170cce06d455783a915c6150c29f81be875314fc31841b58ae606d429e901f2eda06fe7a181bf1cfd06d629e8630830b061458581b507ba5c5c0c243a1860a0c0c36a8371262a28fc22784e2870f171412396fc847303e48f094fd05e906d60c2885d003a0d0caef81b508da0e148cb863f1b8618bcbc041b5803a0d0caef86e9064e0c6c0da916105920e841fb839f23ca08fc472965504c906d600e834307b50616374818506de564a0c2c711070e0ea400e8185036a23443888387075200740c287d1036b17143748327063604bc093850d072e1acc36c4185870e1c4400e86e906d20c04b29818510d2093c30b87250cae18f4036835e830b00741d4830125de0da46748343036a2abc38883871d2e0c9c09387e106c20d7c14082830472593cbf0853f2e9607ac8a981848fc30074193836919d255f403691e10472091c13243878e22019c1d481b5003a0d0c557838706361ba4097850d072e20fa388c5c5075206d400e83430dd21f841c287c51b861c442a4832706360c94212919320ba00bc27a872523ca08fc32c86511eba09923f0c5c50752007467483010a2a5ec41c48789848e536235bc30119d217141158903243a09f417689212ea50ea643186e90f121adc1ee865708d2509c32b85c5147e0ea459046b790c60e1400e8343036a1adc5574789803a0d0c0da88630dd21e2418b8aaf0d420e1440d863e8f131f846d8801d068606d455788630b8a10941ee86571a3e1e2482e883e90c700743f08369068606d455786e908da206e8a283dc8fc300741a181b5155e5f7c5459161003a2a2c1a181b5084a2aba0dac01d06861bc42b981b50c5e571a3e8d6530b8a144493383390d9e40dc12782490c260244198872306de0b4c8d743878dd2144441f86cf0dae0e1c96c47118b8a497c28986cf09ea52e4123824f04923cec391836f235a1274169936d07f2192c8d7805b0ebe11aca7041b5836a1c4400e875390d233a4bd84711803a0d0c2b98711070a1a8429e8fc70c5f18bc3168a968e231c4411b83dc8e2306d400e83430ae611b41c286b78d4218fe8cb912488db00741a186e9060210948cb92ef0592125c82e92d90c1623943e88cb6836b171400e83430ae61ba4193831b064a11b409781270c7e143436c8397107e06d4ac986b389220b3616682648923171412382d30c1a36a432841b58c7e00741a1857308da1ba418d812f0a1a0e5c41f8e97064e0ad40da8253059b2c9c30b41b5803a0c9c31f83430ae611b4374831b025e14341cb883f1d2e0ad46748127028a33142e286d900ce0c9413282470c1a08e4036964f2da207ac16686b30aaa370477b8f771fd23c7480181b5057e124443746b38a7a3f1a1cbc39720ba479447283e08c7f007418d846d068615cc37484250592143c24b86cf25b111b600e83430ae62a2c21297df22c10b36317862d0aaa0b344d842fd953a25b45378b671bb22df2166c5c327360a3c75e4239aff645bc5814185a736170c75e828f132501b6abe8a2b09bd019e00e834300ce2c7c0c2937104be097412b806d03120c3458593ab1e3a37047bb8f43007e455c14781f3289901b6166806d163e08e43e283850a2a0eac42b854f1f8d08e6166838526e22c7c3748049064a1eac03d9145016e190c860971d0472370c7e382fd1f850b3603686e906d20c044349347009201ec05b97e1228a53ecba542398ae62c7c29e81e91e3a400c6e08f771dee3ff403e828f25c221e485b406d88da0da41808869009201ec4a2950880cf00741a1818504be097412b82cd00ce356c42e96db27b2013496d406786e201b43e2838526e24eac31f833127b208e4b8b83dd0232019c35c8f1d1eee37042f8828f12fd18fe9d581890f8a0e149b887ab2e2e0f7408c80670d723c747bb88731b810b3600e8343030a097c12e825700da11b41668325067314443679554859b00741a1818504be0974036846d11ae01b423681e90f8a0e1402487ab00f602dc19c90c110ae53ec9e982cd0c4f370ca668590859b0e1403386f1059a3f1a236c1e90f8a0e149d586a11da63f1ca1a80670a8501b69b886e906d20c0443480490f565a9403d80b72afa4a341af8339226e04b403683dd275658343928d210232295c81f863d17422d1454690008673041405b8181128a47c4a7d928b2e9611b491c418586722c2c0c24545914e585c65d44e386e226940299300830b00741a1833903d2138c19281848a8718ac57644e3803a0d0c2a1833903d21ba48a284e3231643e4b2387c510ae5f541cb8145160632da2a1c369067200741a1823709c6462cb238545072e4bbc42b97d50a8515166748b032ed1150e42b96d7148d138e26d83db884a577a19cc01d06861ba49d58d3106720f6c22dc37122890f6e9d587c5070a07a435091251a323b4c54581551bfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba4650817f048e061421d83e5092241aa0c2c3f3257a0d2480a417f84ca0b3459380f907e60d24170901481bf02d40338129025a0074192831b064e045c00883430dd233a40c2901507e61c640bf82570492328421d9273206e0e6c83580df036a0d840b0816d20464eac6a88ad1170215720dad547039212a20bfc01100ce33a400e83270636061480a83f302521ba42e280b5025a0c941a186170c321b3c0bf82cd00f210d4b2490fd02da1914b39417f87e6171430c86cf0c2e1a1438c8ca100f2097cafe964902da368cb398361256a16cc9d5921317023c6c6d58ffa816b087400e406d9f923f1c7888f3716e64dda033c01d0022019c03682570b8a02d47e784352b0a186205ac011003a0c9c18d806704ae01b41a183252dce02d412f85c50f4601e403b817f172208fc21886170a8206d444593d10356191410541b5870a2e4428581b4847f10dc1fa928b070a1e8c0938541036a143c19c86cf2ece199c11ccaf1228e1b7435a8b75164a29920dac1e90b22162c768417f870a47f40bf843100d217ac7d98fbf1b6a3c447b38f37090a01f406c932903e64dec0d797ae82ff4a2c21b903f047d02d667481850c3501b600e806704ae097c0088077064a0c6c19381170b8a0d0c37492d72cd604cc4a286eb00da47f40da80b51f9e185c333868702fe0a14acc8d9b12fe08e20bfd55106c205fc1bb8541228e2bc211cd551265642d4578417f86c20ddc9958af1158a1cb42749296816b56648aa9325294237f2036c01100ce01dc00e8133004a1ba42e2966b0d9e25149ea825704be01e419383430cae549403684ab1f9e10d426386172f5e07a49d5858b2f1a199c0ec86b726d60ddc05a90212b423c6c9c640b583d24b8477b8ea715c901b6374801d0b8a004403380772cd61b3c4a2952502660094375825704be01e4192831b068601b41d584310c2e5ebc3338945022e02d41c282912f1a165cacc8630816b0d846d190f10b664eac9958fd080db1ba400e85c50022019c03b966b0d9e2514a9286eb0266097c03c8327068601b435b9599022e528405a8dc305f902d61c29093152e216c3fd817f16e501b609981170146303c23c93ab0b161104a5083d3151a3c6a033c01d064a0c6c19385c500221ba403380b500da049c097914504720efc286842f0db21accb668387160508e621d928b07e60fd411c84d506722c0c1c382e0867302f4af942e18b8a091c105827f2a5d08fe1c293251b862adc7d68fbb08be36d211cd2e309c209940598247160505fe9858a7680db00741a18067022e56641c293251b8601b47e340b580ce0e1400e831b064e171400883430dd208e4093812f0f4602d41df83c90a1a4d8c36c823f23ca1bac13283490062082c13f81b905ea5f94822817f05c20ce49dc856f0a82370c1a68bf702a62eda1a6d09721d61ef45424339870a53eca6a85410c4d0b861c2932b1b86583a11cc23901690a4653b852b1b8508e600e97df00ae0f9410ec6e9042f0c948a2406d80da2bc2033c01d064a0c6c19380110dd233a40338057030a06acbef911683570efc58141858b8a1e22033c0110876004400e832506361adc674832706861ba405a823904ca091c11f861b2b324c94033413b8a82565205ac43f002101b637b95511a061b04562829115c5019e08b804389ce340a008c06700220dc40c4801d068604ec58f830d00864dc412f825d04ae06d403695df035a06ac434833103c2078c1c292b700f6013442e934f06523c4c7d78f691e7236dc14781f313320872036d37102521eac03d80bb025204b497881852bbd010e0088371003a0d0c09d86e90086577c98a833907120884118831900da4cc4383906a80db0e141d58b1f06dd010e008801d068604ec193812d0252048caef80432fc62c841ee839d089a195c9e291cb2b52190c808849b04ca1dfc9f8404380220dc43749593002204b400e834302762c7c02183850652346c7d784211f8d010e0918129025a007418d832706e233a48908425047209948088d8906be59cc01780b5145605d41a04011803a0d0c09d8b1f061a01b4aef83a926e2097c12e825710d20e1402183ab009a55dc2a7807b1f6e3c4c6398db71ed23ce432181f3002221846eb4043870a0d347898e011b6e3da479c8faf00860a3c06b81f3057a085c3c687a905c10ea600e8343027601b4aef833907562c7c1c4957707520e142a788b88753007418c822102760d0c3748ce9072e591cbfc439786465b9a1c4c3ab2bbe2c7c434838506df153cabb88b8867300741a195df027610946ef82c880db00741a1813b0dd20c9c18d832500da01243d5807b016602ecaef8185151614349a38317a24256920c2c3ff14ad01b600e832506360c9c1a1813b030a094c808806d009e0c5caef80a301563504321865724a62f1c32643178cb25ae2036d011163e1ba485d8d3f2bbe0c5c5458057268e55dc41f8339231601b46c4897f11710ce632b846911ea193a18bd011228a0c5c41f806d06be25fc2a44317a0224324bf64185803a0d0c09d832704ca0c9445b86e92bbe45140c2883f0e4a03e48f99074830b3e2494193f105ea0334165965907f504ee033801d030a097412b813b06e24dc445881ad06624c540f081e32ea65c0209dc01d030a095c12e825f00ce0d0c09d41bf9c02397c0a48ed68277) (ReplayFast.packedGroup 6 0x440df9159062e00a4c02955115d20bf4b8986f52b4243aa17ec01d06860b340088ae9099200a419481e9070a3b4c97082fd0cce17d435782531e6d0ca61c28fc6862f0b3400881bf22b214cc99241bf803a0d0c42b81be85fb2ba437a8fe2837f00a400e8343037e0e146e181e91c2a3b4a170c62d2d0906fe014801d06860b8422781bf2efe4eaa0dfc2e1089e0b34014801d06861f140f4838505fa18b418b93d1268648e41d58dc90a9e06fa18bc029003a0d0c3e2838506521ae217ec1e9070a50d46fb8ed285c300a400e83430f8a0b842a0862d00520b341c289671f8d0b866fb8a7d15aa24e4565903515c90b3600880290cea5194ae742398aaa48fa11bc4d31c3d06d636e9302830b4484b0340c7a68e04bcbfd9544816b0d940f791d281231974264978e805300441b497fc8023225c014801d0686004405a8af101221b7457140b580521bc4008801d0686031c11c80b5152e05fe30f93f2818f00741a18029018e02d60bf80b515cd05fe3788238816b58ac56f40919b862ba484b887d27ee2bb2008c011161602d400e834300522b8c170801d068602d4562801d0686004405a8ae32aa200a43749137012102d601486f1003a0d0caa880b5172a443205ac01d068600a49f9817f0c5202d45a7417fa8062afa05ad31d2f2d004600e8ce9005200441a1817f030a02d44348221046256420c2c3690602061467481b510d2497c59983bf2a9506d62798d47060233a400e83430dd2049c18b40b586020da467486e9024e04bcbf0912103de0a0c05a417f803a0da401483430dd255440bf8869041a08dc0da8ac515c60b34170cae90c3a2bb2166cae3228a024211ccb952b8d08de4348231003a0da4180818519d20d0c3748b330e0e4e220dac6f12b8e06d487d862924522d8a0dac70f0c465e520c2d2ad251a074c1b0417f805200741a18237022505beaad8af08227045caa8955b158a2b8c27480910e962d2205ad0132b4902464388069104a2e74a158b4c80d32ba455b83b52489019e02b804f181d016e02d815b02a2330a02dccdb02a63882014cd5f00ce2c2c00e805b049e0974118806706e200a40088091194259b403486170d0e1a14a74976f035901a6048805b0462004400e80670dd20c640148371262a226c12c80690b8a0d0c1f9954b0226182c6d79599070a3f1c7e48f671cb64c9434a8e2481231ba422d806680b700a40338371262a0044198805b2f0e217202dc06706e200a498a806706e200a41988011003a016c03b82572f3a56ca02dc01100ce0dc401483310b8a01a405a83050da21b5c02d95b319420fcc7349273012210ec343839909c606b491886a280b700741b883310b8a02d418283030686016c343868502fe014c0c282650c1e10f40da9505035a05bc07b923103d906d618284e2830b014c82281ac82ff10ec21f92bd164e099202dc01b0da21b5c2e2861528ee094c12482d307ea19445bd805b2a0a3264217816f26ca06b49af81db2756366c5d0897f135226ec9dd899e80b710fc02d80ed250a436406740b586e20cc418283031a3e4c541d0803100ee5eca034c067161600a4434823100ce1ba400e834300220dc4674913706024bbc12e8ca12cda01a4343821d02fe0d840b690231bde02d20bfcc9b071501a6374801d002200a40338ce910d20884118913704ba3284977824f0c2e05fc1f983f51eb655f4a3840679abe0074033806926525ec2034c01d068600a4033818524ce08fc11c866700d2499c0da42918e46235a034c069047f370c5c89324847317141a48239048e0b4c32587232ff6144211cccfb0c290616014806710d2088467482312e9d01b62e292b905a61852034d3250471019e0348185003a0d0c3338aff2aa22e447b9854100cd01a600885c5069206141c28029003a0d0c11f874100da01a418294771cd25c040a295b304a6095c16980df00b60eac21782911c3e034416697512b190b365d08f671e22434c7a9406d870a00741a1820d04b2093c6d986150dd656647e38f671f924cac34a8dfc80d308fc00885c5030a00a400e834306621c8c32582d30c2e01a4219826501f21c2a034c2d30c2e100c166807904be10c470f93ab070a2e84034806c859b0b4c1329519194108fe1a481850052171468f90b911ca4ae416982430c2e08fc969954b0192060c6a6423f802200741a182cd2b3208fa166c6570866132c3858264847f195c11f8747086211fa11fc65704ca5f94aed904521ba32da10ec35f03de0e2a0c2c01d068600a4434825d060208c467492ef046e037c12783690022328426a817f2ea606140f7c35f039e0d920c2c369003a0d0c014886904ba1ba411892ef046e037c0088ca1049e07bc0bfc4c310d233a42e286170c2a0fccaa58b332c0605dc1a082812045037e0f480b5a75632da014cd5f0051019e84b91470f7a5a3454f4029816a019c096801d064a0c6c19380110686037c0bf807904be095cafe80291f9e10d430b92f50f464ca42e286190d9e185c34286870cce5ebc91890d9035207440c28b91036b150411c4185870a36bc3864029abfa04a409686e9030a0f94218839b073200bc01486172c921a1c14295af275636bc7e94185880610dc1f983f5265204b42e286e9202a082c13f80cf03de0614ad793aa830b0e145d08daf00d905fe0918129025a)) (q (ReplayFast.packedGroup 6 0x8e05480110686556c0118061046608c412e8319113605c4ab081bf16160ca49d58cb704de2ce40f6417181520184118889b2ab60d0c119825d041a008c00886e902e20d04062d3ab15c6031465981ad9692150c7b04171aab60d0c05480110dd221741d58341018b2b8c2aa906280c302a4011834306e20cc41828b0b2756051418186d110d20044aad85330a9e32dc12f95fd1731008e05497410686008c4348233052202a41b89315046253a40b8954b04b2097411092ef06020044374955b065203140d6966d0b6215bc1f8843907ca01821f8c0110152008c1b8931510d208c4a7481712a961ba4119955b06860a4419480c5035a59b42d8856f04b2097411092ef060219cc1f2c7310a8a0f945378b7d1ae22d9a1f2c45b1d861a646e68cb4818b0c04ab08371262a078c062837f2596408c34483f10b061142062c3012ac21ba41b8872524a20314140858321190a4658580a8804702a41b893150022142c110823304620974a748023005a0a441f29171138245842ee450b81520dc498a801106860cc436883052ba24c04a7481a72a0e57f400d895b0b8221748b883fd209a34ba271cb1f10ae138c7128e7e89c7270426d8857200e3ff21d7c24b11ee4bf2054cd5f01510ca658f89c107ba465c1d78fda864b07a44c9893f14720ca455b40c7a5461aa2054c0a9064a5ff406343299c2a023ca5340a9818e004405481bf10d10a468098f79261d02a6aad834301520a440cb431b8d9a23ca148c329018f0d0caad80c70522045c18d832789c62bb218dc291062f0c9c9eb42918686556c06380a9032f264c49f8ab72ee62b12063c291022e02a41a1955b018e058e0f48196818f004418b801105220c9419393d7025e0c6c05483432ab6058c67480b505065644063843f887e39ec906416396462bb42a1816285230a4444b92670a1515562a18aec8a170d0caad850b15da0d0caad854395c61874574450b8a8607a436e943518390a469338011112e0d0c2aa9329163e144428a83d12b221b3c36991c90a1651ccbd8858505222e142e3864e8aab02a42aa87532ab60d0c2ae83312bc6058a054d45b2e761d1c05480ab04ca02e400c824a8abb09740088cfb16de15144ad904d1c3e02ccbd845558022556c1a1836919f6073c0b1c993127e2adc5688a8302c6023c6c24553aab62b8a035c06b16c1153e137904b12b5065e0cb899283374eac65b819b03da02e41428b988a9345cc9d340c790d20c0467486e9018d150e84b853d900e28e4568908115b514ce142907f0192033434585328a734c544d2406995c601a45624533ae421cfa1a4c63d0691138e571959915d22adc9318ac4832f24fc55b8e15032d132e00d80190d161a2414284570c9d12a6325864d0b96115a0e7c183039e074439d44918b1256f2236d46f009e0ad222fd1b90e6d116e6578de519ae052c70e443fac3a032cb6843f98e6258a432443f7825e2384581438987125b621f9c03108aa2cd21edc6771bd20f4e7a787370d5246cc48443cd8ca6294c96943a99eba24221d0d12100624d9c324864f0d160a121cec7cf0bb506164458184873716e430043898da64ef21c3c57f260a27cc9a2802f003650321b7c7050d06171430a86830e0a49e49638738869b298c3118a6086972a5454d4349acb61ce2194c329002237a432986770dd20d047a283250a2a14441eb86cf09ee404cbf48f4f0e6e09fc8dc43418ca619dc17086cd067323cc32486530cee24243548f5d005e4a8a194c01102ff37a4ba185890b0e05fa18bd14311cd0bf6029802285c319dc90c873680db1c14341806c85a715fca21940c818b03141af42cd8b8a2d2a11cc01106d233041c08ce906fe19dc32986a92b165754260867d138219dc32986a91bbe4eac1ee8b2e837f0964484417fa2722422061c5cb0e0a1a0c8ee8612802749340ba80130db100a612796808023225c01480c3002100a600e802902fe0d0c6e18df7002206fc5a9945f1bc505fe00880c30022194c9e0817f003a0d0c49f8ae300522a0c5788a39002206fc5a98ae90dba280456882ff0df21b7438e90eb1ad61f2c2b784e713f105fe0df8029002205fc57280c314761bcc5a9946115d505fe36d8011037e1bb40bf977b255e379c907417f802206fc0148b53047228cc0bf8a34847300740088029037e2d4c11c83430ca61b6c3a485550f8a513c3339688847329f40bf8a7e837f00741a181bf15b606fc0148add14f6354c51841bf803a0d0c0148239002206fc705826d15c628e45788a830dba4644ae442398a721d2411c42439afa2b7211cc86d147506fe0089741003a0d0c0148385002206fc11c8dc3170e2a0c84b871d0f7a1f2c51c82ff069609b42dd8ae90dfa0cec0f48af11c2a42d42fa8ed6847308e412186f1059a3e6cae342cd8de20e149928741059a1b6cae390970c3e216c56b939115d50b360f494351b16154c4d38961011e2cf2121c5bb1d160b4c12186eb059a2e443a4932715b90b3674582390cea16ec1698617207e090c37581e9070a4cac9d5928b24ce10c43d1805a84731f14ae78239156e2b8c8308ae884731bc43e282e10db608e490741bf80520044329801d06860b340df91590992554418b82fd089e2ae4aee8ae3110241ec9d78ae907560f3417985b92b6658d4198820d22590bf600e8343059a) (ReplayFast.packedGroup 6 0xdfcb1041bf8702253a021d3ab008506b6062866523f20adc23f84472e1106aeaad800b00221c1401480b5024e06a496b87a300d617143418b092172013c19241a9aa02002a093c06b060233a40058d47024e58ba0c1c2570c1210ea0bfca732486185a097c06b06024a54115800b0e0a0da467486e92f52015cbdc894527660d841c092cb097a1a341fa86170227095c21e40b580d60c0401480b500161ba400887052fbe0b3205ac6e9001601ac674836906020044014812f024e4f3c14180b48053002c008806b2baa00a443440dfa6020bf4a83406b80220dbc00540238dba42b2005d27b0015007613e80b480171ba400e8203003a5c5c008801d2b6e007400582090226002c011801d2ab601ac055c67728c901a61798e188047007432e823325fe5804102400b803a1ba4b8f955b00d2008c00e955b001601a4576854301564a3c0f48e1502fd02ae005955b00d22b8ca9a853c8017556c0348023003a002c11880df11ce02aa06fc0df1ab902ae0058221003a044c0c181a907ee5ed4bd680aa835302cc05f92d12f35060e05b92d11e9102ae92590dd0306473a005c06902260074aad80ab025e037c46d800a81bf0f242678c0e801702ac09789c101be04bcba4801d0e46002cabb88b107ee3d24135883f048a44f4b68400b8f9e0e74122800a80d3007411988eb25fe044caad806903d2465c74a4069803a4bfc11988eb232e044caad840500d23e3a0bfc8571ded044e00e8397022505c6ba2818482274f5c089955b004501ae03589c080c319dc8cc4023aaa22b8c51c8ae915062b14274802300c21bf42dc8742822700743748113042e35720b1c53b15b5044e00e8113089e5dfa089d3d71382556c035c53f15c628e45748a8315a21b7437e85b9027e0fb417f91e280d32ba41f68aae804724fc08e8ac4803b008c00e817f00d201ac01190672baa556c11981172e9a0c9c374955e81f7565cb5340df82c60caa054c6df157d01ae011801d00d20dc4374922d112e01ac054955b2a46037a035c023003a01a401183870dd20dc439286590226048c09481170caa48b4054955b00d60cac36b86d10daa0c0c1a495d1075e05c40d4895b239a1c5c2c1816301f648c43458651207e598421b4171abfa0a9c130406baab60834a91955110a605c44138b2900d606b49504171aaa205c4035411386e20cb419982310a7102a65858069804600740118717022601a401180a920ce08c4119822119d20b4c11c80a900d2008c8338231044233a416981132ab6008c05490670466037a089d5232ab6008c054830120ce08ccaea811306d25a941108ce900d21ba491684e303564a2a089c0230152419c118822119d20b4c034c1cf00461c5c37480a90046419caea8369245a01a4119811280d301a401180a920ce5754110823119d2404c72e406981520da401190670466556c37481bf245a01a20dfc1bf039f008c00e41bf8dd202a4180802320ce08c4674822120264a54aea8369024e448436c82332ab648b4895843f09c5066e5b283ed160902a601180a90039065e36e912c830b19dc22f8f4e82ff008c38b417190aa214c40088270bb21af42dc850916c90466250873681f723bc48288e912024fd448340df95da2b8c5748ab715b6507c56240c587ba27049d584db023102ae197889f0da20c0c07d83af2dc902a6054802301560c841818305018a05c2055c0c501520c140a283030dae008caad8b430abe02acb5e95f701161154aa5803127ae548c194807701bd02ae0118b43018a02ac38b819a815702a418186d100462d0c29980c50daa556c19987230c96132c0558717032d0316054830506061b4436b8023018a2124445831d063e227c1d797872dc903160118717018a556c05488db06060c8418f812f0046186c0b1c3030b79031605483030daa1b4436b8023168614cc062831d1f69031637483330e465ccc325889f0d120032054c0230e2e0314054889702c605fc0894171826601240054163aa46008c94a832f28b605c4062c0a900464a54aad80c5022e59ec093812f030a1c044738162818b499c054c0c50152225c0119295164659ec08b955b0f461c5caa88ae31ac2510455b40a980461c5c44b80c500464a5437481bf041a0884054955b11b6186c58f89c115c61e5c55b41bf818a049c097955b11b64484011929506561c8c0df8677067106feaad80c5022e236c01192951326225cb3d816300460cac3918127025e448494a86e9039e0e8436c802f209e47240df94730c92404413f858523462334ba490232151073e093812f2242008c0e7861b00165d2458f8255202234fa0e7c723005e0fe40df901104fe098c82285ae837f5fa4bb0864e818b008c94a832f0e2e066caad8cfb039e2dbc46d80c48337516c0b8d55b032d03161968723065e08c411092950dd25ed408a83a081530b841e6831a80d355440348aec804702a4ba0955b068602a4011812d022e0c9c18b802280c34c2c562402381520dc445b80a90046018406283012a4d0316054837100c258fc1a1955b02e20834119825d16165d0406241718152008c1b880612c7e00441a1955b06621b5c18184911616531cb1d93ab196e54c40cd4061804602a41b8801102e221a4030833082e302a401180110afe27cc1b89315044208c4a0640618afe27cc36b86d10a91))) (q (q (ReplayFast.packedGroup 6 0x586c06381830cce19d4322932d25ce0a74389871b0da20c8c1b3805d00b629dc298824280bb1c242018691277e170c35981a5022e0174b648d1880bb29dc12183f900ba278a359c1350c4d0a7638381ff2642567c31341838192471c9eb8059073216fc32d864b2852533c9db92d2818f471c9eb80590b7e196c37286a52376192c14e9079018e53249cb8182893f196c8ae8677093e471c35486ab001a1624a6d46a39276077456b46a1927a077456c40dfa4ce144428a84f701bd14ce02c83cf0d11078e687855919a102760f180c70cba132404e8689050b16fcad540c78a661a2402a8051050a49740f1801b009601640638e8b22e11a7e26284fc8d1b031c05845dd80160d12299c6e50cb61a7a164c15102a6339a0f1c2c9050a0db499686890036016402a805121424974b3181e303c20224329922d018e3c3490f42c9850a0db499681fb00164f8c1ec925d0d12012c00d868d285e540c14086a106da083404490a12456076c0e292a719820b242998675221e1d7c28a93ab212e1aec40c8b11166249a458d453383f61a24025800b0d1a09b435782df04b2540c1068d05285e409c4c142c983b6002ca1795030ca612ac9518877270644ec32484970da614cc16493ab147a428c2ee8fd88d430db434681fb01121a8426086a302da48ac34446a380424cb469289088d43197404e91df2b761a22063c6530c8a031a34fd36905091a36371955f050b07ec14282950cf65c62304c6090812108c66f468983f6002c11d43e587ca5062343c5310aea13a4a0894af10fa220c3fd881d240a4c2a339c2150ce519f610a91be8ce7002c4e54663898e5e3a328c0d70edd000e06e82bd000518fe01b91c28c7b3a1c5bb46399eea18c67b68e490a3a3912317c26f0c86502c3474627996e35a43138ce302ae32f2313cd69195232b2311d7990b29016e02d960e8c37396434f46099db2105c66e4607918e25fa300c0171e0d177657a8b148bb74f7428945cba0de411a2e3c93103ba2a9a19ac3ff07fa02ec19a44bd897a0ff22e0c49b0d1d16f64a889190cd2246a2d9cec31de23bf434b8ec088a3131c2d695af08a216522c8d6371bbe55dc23b4573841a17a22afc5310a9315c42a4455d8cb65244b0094ad0061155629b95e08a9f16fc717454989d651ec8569031075642ca29ec28d1e9514e62d09299283114ce11d9503290d142e26095428a1336a423d44fd8ca63c3435444e3a5d24462265c9a10242243a25fc5a90b4215d497044bd92ae181a22fc9b71371116e4ab924a825704aca82851288a3195c05d8449097e4eba21fcd5d00ce0eba216c4d324b25564a2a43b1876210b46ee40e3842a038a202ca190c3a28521fcd26128210fde27486fb265d0fc682e911508f90f9687484e4803b0dac00e43d980aa08ea1e6c3b307622aca1ded6772c090ebe3e196f91ab905c636786d302e1087607a8a06837f195c22683bd08ed01d60f081e300e9068e1b69359299206fc10e40758cae068c23d808b089201d204ec09d27fd0e9604e93fa874308ec0fd917e873b1134018424593e609121cbc2530c2904666ce8118870f040ca8e4343868651c20b8c17111e50d867db85fd1e7107be1b5827d06c207bc198422d945252944c141ef86020c2411640858cae0dac13e82b5013e026c180808529924c1c0f797a5018a1124326436186d609f448182b50602021404f94c9260e28ac09143598b72496a1a4c27d043908e66f48677208642e436986cd04723d3a1a1c283260d0d061bb933a86731f548b54333889e3524a4d86d304710cc613e88650d0e0872197c055230a04c218bc307062d080e3698202865b0ed4284432b93aa49ac4c343298aae40fa193c5b92f990c96329931e863f16e410a90e6863b09fc105431b8a22501cb2b850e86334cf41ec43178b9a5362182c02729c90c0e36983a48603172cb5b42ff89ea45ba17ed2230e2501ae03596e885a71b848ba42cd8dba42fa153c00b2ce90a4602791a481c71b74ab140af81c602ba130c3592b69067e027819e848b23fca064239aada466c8fa42338dc65082118c5c52c4908ae06e8776824703ac85e405384fa51bc029846d002e006c92f822b0daa048c92a422b9a923a2422b42219f1a16d210bc5bf0caa193cbad8cb8840b13a4b0a4203a39219220f6c6d32476144a0e7c59323d2129c35641bf850642920d6c677197106ae90083ed1bc5014ea378053056906a60e880ce83070a0c1ab81150061060629d90a682ff02dca89412f9aba4bec80941298cb60ac2093c27d063655e2091c921030103163458689019d02d637f80b48187014495240b590164202021c6770ca6471432486cd02e100a607c84dc8023131c951400b8022548c005401396b20ed459f400b80160044035830106d233a4374802900864b0c09480130dd201ac00580110e0a0c040148ce900864b0c36c8123025a13f4035830100161ba40614043802201ac674800b035657d40088029016a002c3828127035206ac097806b037e198c180929504560da4674955b008603140c18a73035a494413a817f019d06b6539837f259605fe346817e818b4b5cbef80c5035a4ecc02789452c4254b4bd140438016556c0358011005202d40d48705024e0c0408b86e900861b62097c00b0cc61c1409392d72fbe01ac1b48057025e) (ReplayFast.packedGroup 6 0x4acc0f88eff26421af432881bd03823a4c0858e36815f01f403286df1e561c3405980af03b633bc07884451e4102ce36b86df1e56121c0ed8cef01e23c8415f82bb1e463c7c05987f30fca1914794839308ba49fc22185271d26155c71b835d030d076e03781db016e1b6a36bcf330dda3c8407a8ead01e233bc05b85270dae38da376c07d00ca1b7c79584870e1a034416084b90fe2207c43a81c10e15111634c8f3081d303ac0738268800f3cbc00380e91e5211146cf80eb0dd91116797800701d23ca42228cef01e21bb679082c105761bb479944458dbe3cac243870f1e4203d4756844502aa37e2387c70d01661fd435ec75901a5111603780b70e1d03a636f8f2b090e02dc22287f50fe61d643f2876101d23c8407580f501e2367c756845d007a1af2387d0c1291103a638686df1e560afc15d8f231e3e03a46cf870f1e4a034cb978cee8e1f4f1c8ca85570ab206248158e9281d3039c0748cef1d5a0554a4490f31bf1111638686df1e56034425a845d1b3e03ac2228f20800f1b7c7958f2f090e1c340038d9f01ce03ac0748f21088a33bc02f86df1e56121c06887f110ea52249568e9281671c3436f84451e55001e79780071c6e147c79640078dbe3cac79784870e1a034405d80b90166001c75680ef150e33bc790803500e61d743fb8445a0b63cc20dbccef006a1b7c79584870e1a5a8a003c07d0dbe3cac79784870e1e1f540db80070e223ca422e84448e23017c677807920b91c3e38686df1e5603443f884b508c211747928f2920ba3cb4218815b19dd1c3636f8f2b0176100c7968419081a3c948c78f268e173a4c9568e368de706240c68e93020a4162376c6451e3d1b7e07980f904d11af635e94888db7522436bc1550d7b43046fc46bb97d61c9235cc4c108f51ade10f948c8d6b4aec466972085a713ac09082d28d5f0bec4fb461b8cb2485c13e86d52fdd0fce0be83f28c0f22fca2b44e38a76138a2fbd55b19e5178e8d697528bb7176c48a811d13cd176ebe2811b128516ee12c871a8a63186c386452b8aea21eca0844c78ac658a219ac499213d0a8e09f82a28647100c19a957707fa377c016814519490a8e20182a3066a55dc1fe8ddf005a051473342a39cde051c3d196391dce38240aa8d2a8227044c191800b05450aa64e2861d13910a8e4ee89df0c3a276a089c4c70552094c12b824f02261b8c8b690110a5614c42dd871305461b3ca0384d30a2249cc44d901b0a6248b46b383850c0e016a2ddc4c70226095c129916d0dc616eca14922c8b770b6c125802f172645c2298c65f0f3d14ae00581130a56131c129916d04ae1c4c15186cd09a616ec5c985308b7707a409a91710bee189a295c113098e094c12b800b0e261b3c36682a3098a14ac21d83d10a2204c40158531a4e2092a295c58f0802255c2ed42a38d5e229421e411380160a8c19184c7285e0aa450e81130956134c50484cb8a76543a089c4c704a61abc4528112898f002c19189dd07f2188422bc00b13b50fe600589d0874f0e9c4f5861d13d10e9e315862514190c8e12793d68553093c9eb82a300160aa41558303880a2842154c25312110a8e00587a685430064b334295aab6205431a42458d2612da114d55b14dd08762ab858a83ff132c4b841fd8956493a0d2d02d207e33b2088d0992209030e28e88fa80cf1b9c1e487c3098e16d46ae9145181e1b5c2d695af00ce48240d0837501d20aa4150901306063694b7b405d8116196c02e83a70186115c05d80cb09f9030e02e92770222030c006849f112a196c1d3808b2ee20bbc08881a5052a1b94005837526aa32e20d2c1110186003424f88950cb60e9c04594432ebd044632d805d1e9a190435440c38cb616fc2f1865b074e022c061811082f34a4452a854714bd023e493808f12ed04462b484fb2ebd030e2b193d70cb6017499686a90c820a8c322808b093e4e8c1cc80590016031c2dd955901861b941ba975f04b20694acf871b0e0d031ea648366801b0174045865b24ee1aa488d84a10c824e8c2f1800d00b2031c2b1821d0b61031ebc28569044635ba02ec08b0cb612542df91c727ae01740068399018e134c26c96df24e24f4c86881792ebd031e04584950b7e4f5c8e3800d0732016419181fd018e471c9eb80590b7e04420fed0f521c904460fe94c9022107f637282231c7d04460fe95e4818f044432d91c706461c4c9eb8495001a16fcb0d83ab093e031c0ff96dd26422ccc1148cb90cce29dc121853107f214ac57842298c8a089e14a86aa83ff0e642df808b0dca567c11492be818f471c19193d70b7e01641cc808b0dca031cacf975c818f471c9eb805d092a003408884d7018e01649769445044e0912063c65b238e044402e8495001a0c8c2df93d700b2022c3728223264235bc0ff80c70d6a19143558b3305291ad670d91c7086a10bc65c8d790d4a186c359cf371a323ecc7e28fc70e8a3d9a191c1110b7e471c9eb805d04461b3c24a800d01164c842b48179053b49c4ac541ff849a07e4aec96908223196c8e384950b7e4f5c00696df09e6017408893d283073cfc28f8e388223088c8a740c9891e000a063c6d903fe0444990405d811616fc02e849f23d249c4905405d892a471c006856327ae01641068399075616fc2b0849f01161b942e780c9039607542c08f0f086a)) (q (ReplayFast.packedGroup 6 0x47c480288f31972085c1a9913f27a5061e99e902d0cf244e481686a52b5d026e32982271971026604c82390631026604d865d089e0e249da8edb0c9a0fcc0bd867b1e1a130404c40eb8cba5c1206cc67314c9026e227865d01b24da4392835506ae15ac2b686cf09e613e404d847b08fa132426881eb13f60f8c02681868137026c32e80d926d21c941ab856b0ada13ec27983690e8e2c1c07593af03d6061e0c388cd03aa189a0c3c56d0da642e2075c65d01b21c9407584d12c690366044865d0d921c8436586c50dde159c06c818708f5036636485670dde1b143658721011203640c3c4cd098253148f440d98d92561c04d865d224e4eba04dc65d06d6063c06c8795265a56dc53682ef030e0adc157809b04ea233426086ac830f036432e836b0e4a4cb4adb8a6d0f2a063c0c38275053e1ae20c3c2ef0d960dac536865d05665ca404d90510d5503660c7836b0cba158c22380d90e4a0dac36582ef1b464de41b292bb013613440c340d9831e112c223856301160dac32e802b002e0c24b108da306ca4aec178827501360adc2858017265a45b406c418f91fe0cca0c3c36b0cba0acc15b954304f24c820b3c7a32a2a144a0afc7a32a2a5712047c08f14950536ba9886482834a3c2284133823a046c4e140d581aa035c760410b809e04140ce8130814313ac05040e9805e006c11d40e7941e0c0a06cd1a928f90346b7993d680ab4ab46e48054816700048c18f92815f02e41689130814716acad84095a7961f7c3d24093a812162a03dc3732b25019600b830924aa028a02ad5150ad1012e2ab9036808304d4099805520cd003e25380ce800f0c84748400181663ab4000800f19dd00060008f2b01663ab402085ab1e5e3cb40258f2d00023cac0598ead000e1eac03d8df9002e0534032404b88661474793404180023cac81c80411bf21eac2198f2700962944796404b81663ab479680011e564a2c826851d1e5d01060598ead1e5a053471b8007128d0096aad8634800300040598ead004a4dc40058f2d033e37e40a68040804b00040598ead009637e43ce8024809702cc7568cef029601060a38e36804b33dc6774001808238dc0008f2501663ab47968cf7029a33bc6fc802520d1010605981471d590096218970e801f3cb467b815922c637e2000c00108363cc2000cd9f08c201041d584ab0002003c025809301163ca423c8391076e002c27f8025002a227409b811f1bf1024e16f8cef00be118402080d901663ab461a80950f3245ec3ab875d0eb2165c3b087f7232a210425b8189050e1a4489995d3035e3c8c162888f204d012e0008cef1b3e1f64057400f800233bc7908d9f0d7a11843b187e70fea2104842828b1e663c7c32287e31e5100066cf84610082000400a804b00923bfc6fc8f310ba6024c790874f0f1e1d8c00783b88127118402080b31d5a025404987d707761404796409388c203640598ead0ec61fd48ca84b50312063c2cb8dcb1d2501960a08e368003367c230804101b23cc4000825b1dfe174c0498f330d2601943fa87d710720eec31b854d1e59024e0598ead1e624ca4003807b000202546cf825b1dfe024c74985d3001601bc2308041095630dc61a93531e5e03443c687d727920eec007838f09fe086c793811f1bf2479cb1e40d188c203643b187f5232a12d40c790970b321dcc0af40958912121c79993531e5d024e99480b31d5a001c0e2809309021224173913927e23cca049c0b31d5a071479885d308c2010406c8095012646542cb876322661e343eb819927920eec6fc800f023e086a04ac0b31d5a071400583ab000e06240f385972df612d49f487f51bf21f5c08e83ba80033cc40058d9f08c201041d580d909563c84131869900023a4c06884b70fe61d848ca809503120a1c1458f1f2df61a249f4927712a237e2068c4ab0912121424184871e663c9c7948f2f073e131c31d847e80031a64994846101b202cc756800701a20b0c84284bb096e3ca479985970902121c3bd8f2f1e46367458c82d70312000478f40d188c2010406c87f50fe61f5c3b09195012a06240c78287051637e478f81350d1213fc2e783ba816702cc71b81511e5902ce3d18df902ae3cb2057c75d01a5024e2309111232900f609f8922800f001c6778f2d19ee05646fc80b72181001e79680070e1a1b7c79580d1016e039c0778d9f1d5a167c01e8f2508c2024c0c48191031a37e474986f323a63ca42ab848306724f1a049c0e71b3e1b7c795803d1e4a118479680ef1d5a167c0788f210e1a03448ca87690fee111425d403d807a5cbc793403d81ce367c0778ead1e5a001c36f8f2b01a2024c792803d08b2117479483992cc2131c2ab8e93031a06c4057816701fa040488e8e36815f167c3ba878503bd00f636f8f2b01de3ab40738d9f1e5a02dc1be87f30ec200f46fc8521218238da049c0ef1d5a039c6cf870d0dbe3cac068846100820df43fa87f30fae1d842908fb91d7e024c71b84ff1bf206249ea406589120912003c0070dbe3cac797859d1d5a03bc07a8268800f3cbc0038f2701d2367c0578ead01de01940db8f2880cb03bc67780350dae1b7c79584870e1a45ec07a8f2101de33bc03e80650dbe3cac243870d01a202dc23086451e4a3c7c15d80b3219e1e843b68771037a38dc9558e9281670a2c15d806504e2) (q (ReplayFast.packedGroup 6 0x15bc7fa8feb0116051477c80f7038e0ec48a595eb02860e7c4f9801120b905160a2810302aa384a056c4931d02123473a8107091e0a1c05683b9164e3912056d637020e02b42f5860f077600dc71d87ef00e61d5486387dd07890eee72982871b9e59a46b983bb1c8e0a2c1e2c6451c850eee12c8645050e2c9c6b24107890e39e424784871fc212347f984931ffe58dc30586051916041a1dcc3b90c8a39021dcc28705160a246b68e31076f01441a743b181ee41521cecfdd1ed60e746dc828b0c8a3d5a1cec287069e01443228f1505123d5a1c9d177020d0e4642f85dc871f1b04883438987123d9434c8f9e87131a4c34a8f5e870733d469585fd1a790dfe3988648835312640d4437d80fa17e424293ac833b0eacaf7419580fa067206dc67701350356372922d035a584c1a8849e81032c6489d407f81b603546cb407daab6002c44c808100fa1e048419319115901f6005889900fa020408d807f03290dce2b8900f09da1bec1f685370a51020644488d901020db41b9434f88d649ca040c08100fe002c459834f11310dee0eb888c86e71b8c392800b08c90d965f38be10d2e2fb21aec7ab2072144a00ac0152de10c8ea4c83231cd50d5632e910286a75a644ec434d8112022c05f80c11bb50d2eaad8e1481b7036c6c1434981160e72164c0311f8204c2099d3bf059204ca1a2c61d0e990ce65f18724801f072c00742b392ba15d415940498a2a0124b7d43359c1e39f40a48ef48667051c6e485ae820f545408386d88643128c42f4133999a056c714411f8266249408f8910863320fcabb8424860b30f48b84303827e0fb429f83231cd61e8c70342f388e2136a178d55b15d90b96aad96f485a34b74b8542c38c3a188455642678bba099a15dc00b13b10ace2b8895e8547045c58f800b01ce046c08f82a32ab60b0c16882bb056614541e882d9255a590c31342d98ffa16d215dd55b022e002c073811b05860b442a18b970576069c4fe836d2ace4c4454e42bb822e002c073811f0546556c15d854317160584271926716f90b4608b800b01ce047caad8ae905a20b6430e97d685b3045c00580e7023e556c71282d185a22ba437e800b01ce0be45748b1f0546051c005942f0a22145427385dd196210c481785ef1c990b465328ae90c3a29ba162c2c50c5204fcbcb42c5827e0d3215dc00b01ce047c151811702ae05240aa955b163e2ba428885152a2a3324729825705750b0e4b589688577332471d84310bf239aa159cb1f1aba0a8eaad9696853f18a4574403d83ba00f2020c10523ee066402042798c3a50f213ad6bf121502a636e80a884e31b7438e81970f721afa0d2c7030349098e29d937c83eb0aec0fa9112848b0be4804931684770bbc3e342398756420ca16422789da15ec421941910fa208c407855b09c9086e98d867c82d318240b4419f8cea067a104c6210761026604c8208820f04340a240a381ee028a003c107000d085e32991de83e300ac18241e7aab628620efc68515f904be097851083b71804bf841c1809e133a035c61100d506f62018474837701e4b6041b78dc2530204dc09b27ad06c61b58348833f1c0c4a6865328a106762728823108a208480e866927ee55cca0c837b0d3903162bf9279018a4d720c7cbc31906102c63e40c5aaa64c142bf818f0e761cf436793a7038a03142bf80f70b59063e2bf8d8d03924c142bf818f0ef60b7425081b10705063e0e48377033a063c0cf82d906fe15fca31800b068a503c36793a7255a05842b3963704c602cc7d2820d15d2039c876834a833f15fca0786cf274e4c140cf80ce831f4c1407a818f23a2072496e81b7281e49340f241b7839215fc25081b1a7be07920c7c0f50afe1cec39e86cf05a2159c250818e833b15fc0ce856b0ace1b3c39d92a9233d06762bf819d0e7a503c36793a7255232e20cfc0cd2dfe05d47c3419d8afe12843458d8d031d06464998912831f4c142bf8a070ef6456c9d34187827e28920b4cee71dba102c6734129ae6e0eac28740eba102272a06cc0d912f9035ea889080810716fcb0d40759cbe3edc2908fc6806b36546c785271ac500361f682a28007000c266927705de003407a80030dca16fc2669145267a002c9d19601290601d41e284fd01d60dd40e481c5006900362df80032b561b948a284cd267a196ca33800d00160bbc9d1960129060bcc1e291df052613f482895bb03a203ac1ba80358c8a031a006c003099a49da001d03b030e196c355933d0d62136478681af121216fc9eb81292bb242bc1ff86e5245a4b9c006864f25125014802834726d20d541ab818f0db206440d890110e12020c2e786910e365bbc12e800302d214fc2e786310a620afc06b8035037618dc41c87a905c900d601a815309161daa0b4c169194e054c6ba41698a3a5fd2001c0830d66204c0018d73033a36fa001c003033e34d2001ccc502d2123c2938e3b1992000c72341699ed639ac7ee8e9b057e035c080816883632424383419f9ea25b220cec5271b71064637285bf245a196c006864f27ae4a241aa8187025257644849405031e1b641498706831f51fc92b400d830e196c355933d0d62136478685bf24e21784094800d2dbe573419a9134830f4cf432d8187031e513c269805d0cf24b742d882f320a1063e0c385bf0cb64f5c2f0800d2dbe) (ReplayFast.packedGroup 6 0x4cba071c0a103161c043828ae900164fe455e8a5516ce2d445b082f9015616e49bf89c081431c04adf818b0e0a2ba40b286eb0d9a028452a82f901c635ac5b040e3957a2d442b886910cae4a4c582819b2a5612cc7f385cb1fc1028632b87012b7e062c3828ae902ca002c9fc86eb0142038c5ba85491705038e380800b27f2195c07187270abe071a071c7050cae1b34949952b0e022ba40b28b1b0c4a545a050c7270b7208140e383ab01c602842b8910b0ba224acb0593b1088207f2050ca5f10761b0c40888010a0a02844b140e3835e297c4d582f901c506be32b855e83171c043828ae900164fe44ec89ff0316079c0d78a11283e27d432b822f0abe2812117c6cd0d9e42e43989224840b08bc9ce41af80161c044ff84e902ca16da0c5c701001627fc0b286cd031628449f393a28317002c38089ff13b21c1457481650d9a19dc32986490882062c4f780ab042e27d4b5984ab29da54ea0c5c62125e505de074830482cb1c049d5405d953208544e74009a7c60f6400440359fee40042ac8e9e802f002c15580350006196c00b8cf929f647a48294017806a0a4c01a81d703aa074405e865b2922000c17e82850782162c02e80171ade568c09a96030e250456675838281fb1474738409d832a224203fcd291cda053c77240358cb601fc01a408f839255ba03fc5bb24dd00d632d86b122ce1c4c36693a30b1e4fac871871b05561aac99e926f046a09741069491001612ac333800324e201fc01a80fd022e1e8c68e8105005a027433095a727a65e0c099811514060c543db881d0a7e170c04782050b51023e5b68303011d04567a88413085634a207ec07f0e261b34938865b0d621aac99e926f0e36097400181150cc203f208ac07f0e261b34938865b0d621c6c355933d24de097400180fd006a1c6c32d926f04ba1ac48b387130d9a4e8c2c7800300fe38b47a894910d564fac2a7927121c61b3c155933d049e1b942ae922509824da45b6817703d25b540c582b2806b01fc38986cd24e21b3c155865b0d564cf438d926f04ba524400586b127d6000c01a80fd2cf25204912854f06da28f40f485db0b8e37c207ecf0f2f064374313403580fe196c35891670e261b349d1858f27d6438c15586ab267a49bc11a871b04ba524400587090006173c34887a31a3a0414016809d2b4e4f4c51e8034813b4fac37283df0a9e44dc09a407f8e261b3493882ab0cb64cf493782350e36002c9f5840322da0bf4be183c1047606bc0bb807f026a0274b39407f868e03f432d86b122ce1c4c36693a30b1e4fac871871b0dd61b44367926f046a093c12e82ab00161aac33387090006173c348811521be051c44d9447065632741a181650ef21df441c87ad0c6e340468d807f10cd0d0e6678cd302ae32aa195c32b2d92002448d8919122e05540ac818b213a24da195d6d502b60eda11dd3eb070a0174ae142058a564b820d6c6fb0409035606a858d03590656579836080ab08ec5618195158201545518625001a28b2167c36d068506561678a2d027e1c0c38a800b13aa08ec56180551546065455f862b0b8a0e4c1959641026a24cc6e9432b8016275411d8ac315462afc3158987042a38d40748d0a832b28b400596c50329015600589d52d8a01546ab8a2c832b355c4ea405580aa0b3a054cfcb0b363b5a02ac05522ce2b0202ac05505562b1a02aca2d0016275417c823b158619a455f861d0b721bf4054813f032a0fac4268e730a2e015473f419587d2002c4ea823b15862afc30e80a9145a230418f8195075610dc2559452847708ecaad82ab15890b569f5809a84770b545608ac70dea08ec55e83cd06564f94b6784ab0cce1cac441881d0a761682195c00b145a0cac10689d5130e085490d8abe879b2b1c11d857515790cae4ea96c524d908ee16786e30656000c55f82d51582002c957823b270e275455183dd079a04d449986211c090cae0018abf130e002c4ea821506562b1416a8ac10b72231451682f928b21bf43da87af2f9a04fc41387bb15760cf433e9529018a29dc1d58aa3085a496438984d30e4651540e586d12f321112195c00b157e0b54560861f06550b560cf82cfaab62b120d6c0d5019e48d435582cf0e71035633f972523ad00d60f485c719ca3becb6480348137026cb099485035a471c1ea868d035a584c24f92a905aa4f4c06a91b88137002c0d6809b27ae027409a409bac26521433b96130b7e4cf49eb93a32906111c04d89092ebe11a424a8b332272074c02e4447a74640dca414445a31a387a04ac20d001655044ff407d80fa0252221c07d21850fce03e876a878b01f499143bb80fa207a1dcc4a70e6a352a1dbc1591be50ec665f88ca874327944f6439f8b061ad21ceca8115dd0e465158d4a83f71a0417486aa838f2b4c1558107aab62b42076c28b051e3c0a056c0ad051a0a3c62240ad98420a2c6114011850e041c0568011164e03b20a2c60d0495050ea8e813481db12340a18f7109020a1c0a2808901da36f41478f1903f6071c776800b02aa38340818d1c838f071c6f740ed85ae022407690e322963bb40aa8e0d009e002c0818167026d0516143919f1eb20a2c1448dbd1e320144b36865700160e820a1c645091e12341ce806f02860e7c24083911e15050e1cf8287076e119a008c0ad020e123424784930902))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c5ea80af17a20f741f8847b17a60e6420883e3009a2e92057c03300c6106c5eb406f815e0234143803300c61b94373871f00de0404078811907e20f740a88155035a2eea0aac42308362efa0a8c6e50dce00cc38f808d050e02bc037810101e204641f883dd00c6097c62e841f0836322a08cc0630dca1b9c38f8c7f083610a463a8119177903c6019806302a203c463a841f19010406037808d0202320c0a8c2cb008200cc38f83f120ba21446ef8e8b2c9d0406037808d0066018c37286e70e3e323464183f107ba31f420c8c9280df00cc03183e9020201bc20b840b2b1203c463e41018202052e5e1814384be31a2080c08d0066018c37286e70e3e1024207810118ee2efc08cc3dd0c022c840268508820300cc0318413081231e4078c0330dca1b1c373871f07ba11a45938648815f023401980630dca1b1c373871f015e0f741f880f10232105c5908101009a076a080cbb1051a2eb2057c0af00661b1c38f810101e24174327411998620a3462741018066018c2038c4d051a30ba078cc29051a3122057cc27051a311a019c0330083022438f86c70116193a019c6e30dce1ba4019804104be02bc09a85f717b62e9c0ad8be8815f00cc020825f01e22eac05792ad020102be020825f01e200cc5d58d77015e04065d48151178103d6aad8ae881e300cc07880f5015e2fbc0a98c1681eb1c845ed81a702964ab45f740f180661c840a7815501e2069c9568bd881e300cc0ad814f17fa02be39086e70dd24ab41c34041806601040578bb5181a1c84373871f0dd207f40aa81cd0672040c0a140af98d21b1c3628255000202bc62f85f90c321b8c574854118c902be37186e708665e9c63240418dc631a401980af008203c412a800102322ba408080f4823300cc63480af00821b94363871f21ba576c5fa8ea1045a0b12057c033008202bc36386c504aa55247504041981a1c8438f8bb503fa05548608338806745dc0208032820317e42fa8c5f094a31aa07ac205019d010636286c90196072c0e282d118ce15a40da81e1042100ce363871f2bb61b8c374917718d203d437286c50e421b9c067822d093a08bc01982230546319c631833921b601048b18135284a2f3c6008bf503120404162876518c2112408c8b3b2f6e118462e4033819602ec06686c70e3e00cc0f8422f8d8e1c7cb57422d819602ec34f42238d922a3a108c6e32ab62e020fec1fd17e906d639086e30dce1c7c37481350369082623483dc815f1b1c36280cd015d0816363871f2bb507f65da814f181907ee533866914c507c68688648836b17dc19c41af991a2f0c031958922f2107463e41ad885231da0b2c2772bb642ea031c06322ce0592031caab00c606d45584063835e07ec16186dd155a19a437a81ad050e4854416839b00c607c20fdc1ad27d62aa20d7c165002e2aa436e86f5035a06d4b67866703f606bca0a816483f7480485a41f18cd21bd443890b52a6a1d34a5f8831108a070c1cd869d058e0f120d6c98303e22aa436e800b035a27420f8c3f90dc221c48418607145106d61558164835f0fe40d78655155106be32c822c835b21c4841938483370e844ec418ba0ba228c2e290c882cb556c55740e38bce0f5411a822315125d7a010c2d5004103861839738816b177413540ab812a19dc6f4865307a50286372865526d1025605080950e02002c4f040958dd648a404a40a1a8d2025204dc7af28ad025604a87012ab6295400580b513fd025602280c500161c049fc87050dd6556c57495bf13fe29543c18b60808b01140b2800b0e024fe49084045814208bc0c5870102ca011452a8a5f149e1c0404a8a650d9a537c1d585e5041a4dca04ac7010e0a2ba42e785b9076a54eca0f87ff0ff229bc41381ad0bb2289410680d903e2197c17781fb04960a9a022c7010e0a2ba40b28045157a2cfc04a8b8b013609e45c1409b808a2af432a86cd0bc20eac05540958e020114366809501362e0a04ac701008a2af40c582f90e0a2ba40b285b900260fda022c0a103161c043828ae90d9a1b3c02280e111de2cdc04a8b6104122704071820d042a268432f82ef03f60a9cbe19011049602dc24882ac81c751d40c540e1a9fe062a022c18b05f2038ca7f870116c22cdc38081650e0a2ba40c5969516ce12c42dc88ed00164fe437583450cda19ac6b59539266e439c0da927509e213bc2bb80450422038422140e38e02062c00580b5a7f2355a055c165273a200c3dc86070315028605087012b7e05940558a5514be29645278571016a140c3fc87fb101a20648078893088202c453740b587560ed48e38a6481571bac380870515d2062cadf85d101560284380816500164fe436680b516a22d8459b8571266e2d9c04ac0951e9902d639381c701564a7c0c540ab8316028438095bf0e0a2ba40b286eb157a2cfc05585b917061c045b88abd02ca53e48e340ab85f24cbc1d583b5238e2e0a050c7010e0a2ba40b286cd0cae028405592932a56026c5be8aad17160fb4366857106e611041bf8fe681374edc04d40ab81421c04adf818b0e0a2ba400593f901562e2c5378b9716fa0be42dc80b48157038c32b87012b7e062c3828ae902ca1bac36680ab0cee23cc4e0864920221104b1b83ed035e3cfc7f58a5f03362e0a0d7c3ed06e6424479f8b7514b2066e2fd83b305f2) (ReplayFast.packedGroup 6 0x1c7c4cb83f0800b001402080330012314c0a58025051240446254025806601040028009191a00e412787210e3e3754057400980120014012805920220a1c05680d301e21b9437186e70dd20a8c5ee90cb009e04dc6038103029e2fc2078c0332ab61b8c37286e901ce08545cb86990d26316c16d824b005600cc37286e30dce1ba4151951b17c1034e0198c5918620a246274059800a4044012803300820024b5880050e421c7c15780af18b230c46278059080606bc9628c9680b300cc00287210e3e009415780af001230c402096b123da1d543cd8058815f1b94371955b2e1901660198c5918624acc6274039804a00cc1354025800a1b1c38f90112c62192a004c009049e2ed2004c0051786556c37186e500662ecc0208bbf0d322e5c37487210e3e2eb46ea9566800b00145e18033008202bc00480050bd61c8438f8c8d0072325c3078c832b120164634824f004900e636386c50cce00e430940af8012001402080d3015e183c6468c97007300e4618824f18d100e634b82c10dca1b9c01c8403083a31f41ee899708b243545eb403980721b8c374869703ce0b0437286e72c6622a410a875d172e2d7c3fb86f1279a12e2057c04101a6091c00480050bd61b943748c8328f2562402c9503186200e445487550fb659446448645015d034e0028bc280b3562421c8062804b0adc6188aa1007222a464490cd22510026002803318b100160048033000a093c6284009801200cc0028bb30082314c21485eb18460fbc14a875a801300cc0028bb30082314c21480630d26316c307843c800b17ac0208139000a1a5434c8c8f0c1e318c0208c7f082e018c21c80332d621b94390871f049e052c01c91ed23861d5c643876107322a845ea82b70e9e455c22c818926c603c2002c1390bd6010402c840300120b04069824f004a00ccb5885eb106e1f4c3ed875d00e647b4002814b1866212c3078c2881a7002416085eb0272010402c840318c6046463588370fa6183c3ed875d18be0ae4002884a801317ac09c804100b2100c37182470dd2079c01996b10dca050c0a5917704d6046441c87d30f521d7417182b901a60a1c01b8008829730b41278c62828700e445496330eb6085431940598dca1b9c0318155082e10a463f8c7721ae183c1ee899700b2323c22c8bd5185a0b0486a413980822efc34c8bc10dc61b9c09d41198bd6043e20180248203187414f40ffa2ee3192078d55b0dca1b1437186e70dd208ac14781ff2e1a191c5ef4041808200cc8bb826a815b00cc0568bcd17920a245e540e98a3e2ffa057c22b189d023652d8c42808345dc020406f82a62fea023c1e1039901060208bb518ba01640238c6900de317c04685eb0be658c4635408d98ba01640378c5f0066314406e86e50e421b9c38f86e9011a30f41cc8c610c7e509419c408d8066314406e8c5d08d202bc9038c6080df1b94373842f21ad011e01982688083010401986e50e421c7c3748c51176a31ac160803b04d231a40fc8695084658cc14383d906720564632404180820eac5da88f90876018a020c0330dca1c8438f86e904d2183c0fc8041179e31445da8c692406563c3ab876118ca140419c83d9050e42ec8ff864518c101060fc86e50dd24f8c10f92bc806700cc02080e900c602340378047094a463c0fe8bba81d3011c019806f296e006cba3406f80de0234023804100661b9436386c50dc6186458f82ef0d4a03a45de8c7f04b603c408c40e9808e00cc37286e3011a2c7c352804100c6103c0808bbe80df0104037408d8082052a023c041008e01be12a82531769011e03780330dca1b8c38f808d04be011c0878b1f18d1011e03780470066018c37286e301d22c7c52d82ef15d218b44d740e98286023602086c70e3e19245e18041006641745de80630dca1b9c20781ad04122efa037c15128f1010601986c70d8a1c7c03780e90b2201041cb803300c603fc2108c64808300cc03180ff084601bc38f905d01d20fc44cb8477232600b4364808d2c16010424b82e70d960a644908e61054a06d4373801b0dd204e41c685910bd61c843078c410d763014be78c4e81ff01bc019871f20ba03a41f8899708ee464c01686c9011a582c020849705ce1b2c14c89211cc20a940da86e700361ba409c838d0b2217ac0c78c4717ca300c30780ff03ee30ea046c06f00661c7c82e80e907e2265c23b808d03e1063e037815180661c7c82e921e81d31b94373803307ba076a057cc5d08e62f3a037c03300c601bc6418415192501be01980630856105c64040478066018c37286c70d8a1b9c3748287008e03a412d947d049a52e41fe818e808f0a1c03780af008e0544b2981f1177600cc0318205978607f620f8bc083e30544b2981da83c310acb5641db8066018c37186e7232e073663c81c58846324a0dac03b0072309a0a8c0470066018c0a890e3031f063c0d68cfd177906b62048417177505465eb8bd3082e2e92023c25504be05440d68bcf008e0d3a0d6c6c50d8e186401986e50dc61c7c6348b1f0d4a19220a8c0f9006657c2057c151015e040612f8c62815f054403780af0066018c0808bbf18fe105c646415180de02bc143803300c603c44aa81018066018c4cb842481e300cc38f95fd01e241744cb847681e3097c62f825f0066018c2078c68815f00cc03186e50dce)) (q (ReplayFast.packedGroup 6 0xcc4c4800b008e018c2a5850713ad01be517813f008e018c29f810722ce0c8c1f68acc80bf406c26d4047820e011c17e81c700aa017c5648687020e005c56781c70cce19a4566934d0349017e083804705fa39cc02a81c7002e2b3c39391670e262b3436683cb0cd228bc29a813f295e15bc2d68655238e130c6994047820e1c6c005810700be275c8b38acb038e1c9c51782f900de134cad79455008e03ea037cacd020e004456783ad2c82262202fc1c70e4e162c0088ac9145e15d429d9351027e29e41b6815f1cf9016633281ef1d1248740b2868e808f44bc9f040418c4a018a01dd167020d00e62a88062806f000489b4033800201ea012c4af00c5004e1d98062802328bc49a800b2892275a004c0012c4d00162e6802b05060c1c0708d4528750006004800500220004219947900661c7c35580ff0dc61b9c09d8deb011a095c6358c510d2a31a2008c009002203fc39086e30dce1ba401281352ad210dc01b83f500265e9c91893aa806f004407f80090dce009421b86e9284a1b8c9d591a30b5900960028009000200cc37186e70e3e1ab407f813b06ca221c9d585ad2b5e01e400886e5086e128c06780130546325c0128c58802300140048001086251e4019871f0d5610d407f86e30dce04ec6f5808d04ae0e2463440098002001437286e7006e002402683dd278a0f8a004c0090002001437286c70d8a1b8c008803b163d004600480050022018c07f80010d8e1b1463e8407190600ec6ef40118012000400286c70d8a00e4008803b84ae185201cc00100661c7c356806301fe1b943719479163e320c2068c8c8013018c07f800918be104c634400980c603fc0048c5d083e31a201bc0010075004e00086c70d8a52f2008c00900c60004019871f0d5a1b9437186e7163e4a0c64b8c59191a31f423b869715f100068bb80012d3e3192000c0050dca1b9c0008c630022018c634841b081e3174b4e8c5e802331a40198c510002318c34c8011000a1b8c38f85b52b5e31940778aed0bc646aa000c0050d8e1b143718013086631a46328c5f006e000430c85f923562ba201bc005002631a421a8c5d18ca1b9437186e70dd2094461285d30a822d84a348a1080270014009903918b9004e37180110dca31a458f800501e6018c019840918be183caba40118dca1b8c373803909a613340318c6907ba317433a81bc800b001436280111e9e00da008c011000a004c02084d300661c7c1dc86aa807700ccb5040378082004c00284d30022126401b86cb0e4247a47798d4b03aa00ec6368bf90a4231ba01dc6e3047d00de019803b0022128c00980050dc61b9c38f86b10d560ac426b8037015a2f045d48bb900fa2ebc19b81788077004c0238041085e016403780470082004c2178059006600ec0a98bf2807700ec00884a3000a004c02084d709a600cc38f86ab015a100c06e805f00e502b639a82dd06f5017e3ad804100be01f600280330e3e2294355405f8f5a0014019871f0d56004c26b80110d22017c61c9329279601f4604405f8076004c00284030d225e4400280330e3e1aac33a805e80fb072c786405f850e004c00284c900661b9437386e902ee099202cc00500661c7c355801309ae00443488c7918aa324c90193290eb641443d68c6f2796473460b4047800a00ccb5a803780220754009800500661b1438f86c909ae134c06a81ce8027004c02f803700c6016420a8427000a011c2668c7e80bf5a7c01b405980c601641028bba80b3010401b80050dca1b8c37383dd099a4eaa01bcbc1002200dc02c8ff918f101660e28062808f018c37286e707ba23e201bcc8100c6105c6494011800a1b9437186e7008202b40088063006e23e41ee84cd2756320420b8232806f0044009c063015a011cb2980408023001402080590026004402080050992100c056805f0d2200cc37286e70dd2324462a8c6f1902037415f81c3091e0eec3aa843b19264554064807300fa30fc01b8527182e579c8a68bd880270044020800509ae00cc38f93290d5645940098bfd1922149c6404013800a01640204011815a01040028011002600cc38f86ab098a135c994877b00b22ff40a78c1680270104002801300b231ba009c005008210bc009805918f1004e00280410022004c05780e9192502be00280410022004c01980af17e6147c62a40af815a00ec00280410026070c362873b0d9200cc38f86ab0992134c20186910dca1b9c37480dd057e447c1f98287091a19d40bb96371856159c2e9863c802701646484011800a00cc38f80410d5610bc26984d7015a1a44009801118ae31ec64a8c7124061d6c3d693cb128e306a009d2f722c900460028691008202b426b84d300661c7c35580af0d8a1cec0088947182100460028691008202b426b84d300661c7c35580af027a100c0e180d30076004c62a80dd057e58cc00883f28027001402084d309ae004c4a38c1e802702b400280330e3e010435584c909a6135c2018013128e302a009c03b03861a4406e82bf24060fcc3ad88150cea1b9437186e71b8e5e242bc80130c6d034e2178947182502be21780af02b631e2057c03302b631546499329240645943ad964b18dd02b60208bc1000a016637186e72756134c8cb4041800a00e601996b4804b1a5c64640058dc61774019800504d1002637386e507ba) (q (ReplayFast.packedGroup 6 0x3c42c784ab26520eac0be8183027e29a44e381750dc229841e383d5276e00444bc934912520494baf93d6831b05f409f81839cd6080c66440f184ee1c6c00588c3022e0aac83e804102a20634078818315de277c51b84ed02fa15ec46a418d87aa2b82078c22102a201043d582ab09be190c57080f103c217cc1018d3881e34edc07841838b5603dc07cd2c9026d03c687187a30f560aac00585970b1e088426f80b901f2190cabe81830bbe0994125820105420624078418380824ca49379491049e347408a809d020a060c74d8ee31b723af40c6878684ef177412a426b81ea05442a94255a07209541358d0d0406594c7c7426ba07209540c181e12ca6341a12ac255207234447d1822f2ca63e4212acf9d04aa3e441198fa284ab463c05d8f9d1f460614b718d1084a3385c2ac8e5482b73e5c684815b02a6393c763423f892a22ea11dc357001908d60a1813880c7103c0314233881a018a118c41100c508be20a806280e301c403142178852018a101c41700c507862098062835312cc0314185884e018a0c1c42b00c505f629f806282f70fb403141758c56018a0b8c5570b2900362b6800c82d3113c006414d88a600320a2c17b0019050622a800c824f160400640ff8b0e003207ec17d001903ce0ba800c81db13ec00640dfad76037a072c0e506f90316a5980c4810316ac04040e3ad9a053206dc0870351032616d8144818b0dac198406980d203146d082891b4d0316076853c818757fc28940bd9f8e148472f40b3817a030c05990aa818717cc06140bd81fa42ac28f8fea8167060c28f85f51fd102c60ef831f03c1010e53f942b14e900260048042815705a4031409b886e295c03140998632018a004c21701320e0405e800912121a9c35283d30e7a162404d80b081330264aae86cd24e1026648480b101f24342022c6fd05a5010e32995e90086011436683da808b23cc1d486530cee192422988f3013237a406d800904fe02ac7a7915d008a162489c97c3292d02ae479827f0ca619dc32480992e861ccc2b080c8813740dc367850f0089010e10b8043206e05c4004850f012a0614a61923280f70bec17c817880d33c0c6cc828b1e11018603d89d8801319dc030806906aa0024be88d5505d23e1a034c2ab00d2076a030c6770ca601a4062800d0556000c2a9800b015647c403081df03c213b40f78215013632147a780e306a212a204dc2ab0e0a03d41ac809a80d30aac22c80ff0cee194c22c80c501660254919937500d203ca059c6770ca6116406291f1016648cc39c971101c502ce3298459018a19dc366870511e6192407a9011207e177405940ff818a194c33b8203024e1b3404a88f30c92143c07f95cc824f03140938185190a0502116c66500e508ae0ef821503c104eea22805280cb0dac002808b013e11bc018813b020a0192112c4ad00c505ce0b9800c8447085418a954d04e1086eaad8b0e80bb556c02e40d9aab603620c3d55b030d0846aad845e8413556c2024207aab6559a102d55b2e6907feaad8a0a83fb556c5bf41f9aab6236a0fbd55b150507c6aad8ada83df556c52741e1aab6266a0efd55b13e9076eaad8ab6839f556c4b641cdaab627820e3d55b139d0716aad8a388387556c4d041c1aab6264a0dfd55b171506f6aad8a5e836b556c5c741afaab629c20d6d55b16d10696aad8a908327556c4c0418faab62a720bcd55b144905deaad8a9282d7556c49f4167aab624ba0b2d55b12e1058eaad891e82b3556c5b34155a632046c0c941518c42018a0a5ce991f9615647de414389e600320a0c65904ee19ec254413d8cae0e940df82ce81a702147448d4929c20dac6a4827d01a504ee0b5936c8273159c0064137a7a6003209ac377059e37da096c5dd1f2104662aa8062820f4e2c00640df86e204b442e8d590a22037c3b39787044903fe14d829700e503ce0628585073d03c602d83b1118e1f347718e2302a6337a075c215043503a6062800c80030004ac940e380020b8206ec0012289035e000955e80d7000403540d5800248b2069c0010ac903260008206816b000481940af8002567a056c001295102460009368811b000491b408580021b6200ed619003901ee3e48a7a809f0e1429882431bc615c47a040498dfe538a00ec00b003a013c1e481670092019e2ee97e6809f195c6ae8663009e007400583ae803b00741e4807b1616195c0b5806680f70f2428a83c9025a045c0b3801d251e0034aad88e30bba50bc03d81631ca501ee0c38b0f10e24be440480ea80e70004392401d800244dc94783c9003a01ec6ae81410a1e0bfc332836b2e465f2427b8073052101f600582a080f74a3c00e858b2ab62e042ee8e1503d23b32039c16b000a2c0a00ec0732ab60072039c001079235748a28c0f06d6070200ec01d00160f248e3807a803b002c21f83c90a2a01f49478073010a41dc00e4073822e01cc005804f075d01ce574800b0b9e4a3c00683c901225fdc039844101ae26ac5c5882913b101f6947800b08b6173c1e4935b0cae077c11894b305060a046ae96fb00920f6458982f5016901ee5088a65170605744b4407381b229bc532949f139501be4ab936e808f3f5c071403b8caa3a2c33a946b291d004609f8a4c801b011c03181070022005c567803b159a18940068a2e80232b2c008806f00aa) (ReplayFast.packedGroup 6 0x5a4bac409784fa5ca4184836b06c6025ca4d406584fa19641a6836b02ca1b54184864f02ce0d8c09d8065012f02dc04b965d0282532209dc27d0daa237474480598cb20d341b582b520ae093482082ed00b21b5413e86590c9e038c09d814482cf09f40b286d511ba3a2432c864f069a0dacabe835b04c2461c09b8065056a415c126805902770ca49ec40658cb2019409d416584fa19641b581b1242e248405c956f05ba5d6482b864d00cb113403241218242532c0d741638b72065cb9b820682b73bbc77585591d1d0286050812a82ab059c090817681a74fe4438908b0e3a1ee42df905f062a0bdc10680d30bd206740bb408b81160032095c00b0256154cb8187b9039a0854a2b81c4825f04bc2d7415380160732097c22102e104ae01981c0824f4f5c2a941038072535a073c36d1f8203cc0a1800d01c204ac0a090a481b30414b2e408181d213b417c93170f5e1eec1ac908f068203d203fc13f211101a61c790888047412401140679a762cb466a403b80763b84778820319c100ee01d823100c6339a01dccdf042e3b9a011c5150b6a16bc81c965f0c4d007e64f820300d1004600f91670021007e00f83d104ed007e00f83cf04ed007e011801100760e64234823f07c2201400f84d502864ca403393d90c2e5ebc0938137229e191435b4067828609241239023229e049c09b403b80ce007e2a9803b02ea10bc00883ab00fe154c0ba97930a22045c005801d09560204255801e8103154c36e822b01b2532c0b2934902c501fe21783bf086a004499495a7048e185c2ee8eca80cf154c01d817500220efc21a932900fe019cad3407f8022154c01d8175085e01fcbc9851080ff154c01d8175085e002c21a850d02620414081800d265217740ad8cd9010209440f181532afd019e123821f04cd00ee01d82f08047019c01d807f09b60f5c23483c303c2154c10280110956594cbc9803901ce15c4011855280ff10bc1e880112f2601fa073c0e70a2101fe01d8067003a4b8c21783bf086a004403f801d2cfa4b9409c8137229e091c0aa40e7a65204e40068093020a1c142e4803080ff0074270968b1f4e05fc2f588bb23d659f407381b50af6437410d807f199635d4afc8e7681cf00740bf857121ba14ec73e93991a4d019e24b80cb007607842a9903901ce43040338175031a08a2033c3bf0196039c86080572072004424b849b0c2e4ca412395a700cd039e81c8011092e126c30b80cb2652039c1e890dd0c4e41b412383bc81cf00ec00882f309b6091c1eb812e8077004401d9653036e039c192825304a900ee0df80e70022077c2a9803b29e5077e2e79647231636a474541bf802211a474541b78c2e1a949d440e780224ca421a83d1085e039c1de82470c2e1a940aac5dd04d1039e00883d1085e5e4c1df84d3086a4ca428891bd048e00c40818066803f1b7442982710fda077c0b28e8502c5004600f8155002207842a980f50016039c1d581b7054603ac0198210836f04040df81cf02ba08a20aac0090042007c0b74021803e00440f8801f0022055413583d503c24fac13583ab036e076c01081c0836f002c37081cc80430084255934902d5055600f83ab079e055407a800b0aa616e40e681c1042a065a0aac01f079e154c07a85b902021b741e8801126520eac0aa8e9703060bc432f8197298208343339429056d060e17782f082ab0ef410f815504f628820aac01d0e4e2d5c2e081b881e300e4295401f80220eac0db80f127ba007c0aa81830dba12ac26541818aea244c0f4853b0302077440b8ee283072b5c00589d9049e24dcb4185110306262a127c2f90012046c98c80eb0f5e262c3dd908f015a090a0aac01f03f603c426484c527ba00240db801109560eac1278b89168216e400589d928ba26b4b4192e112ca4c640aa87b50f5e05843f697cd026e118c2208092849f007c07893dd001206dc1d58aeb0016278c0ae89412d0614440c18994803f03c40db8011002e002c00f41fb81e2005c0db80110956002c0fd801f803e276a104c52d10fd007e0048ae515aa04fc17c800902ba007c6fb901b127107ee0a8800915d62b5c01c857503f61a8c2d388190f62080498c893a83f7002480d8de313ba0be4baa40f181e200440f081fb15ce054457041fb802206dc078801d055605fc8f490dd15b22bbc29d8575273d07861e797da836f03c451b80171466004451884ab0dba00242658a3a8307045c07540f181e2060c30e8a3483070aac07886910022060c1e78a6114ba299c0fd800b036e0aa20c1c0f10d22004402084db07aa2982078c691002203c426d83d502ea010456f40f18022163c1d583d1079e0efc15580f10c3a060c57541a3828614420c1c61d0dba0aac348801d02fe2d5c1c586f9156a2b5c0c18de30346186c49d8859131d060e875856f26c214c2078c2ab08ae1b8456a8ae529622b7a008c58f00220f3c078818303c2115c30e8201801627720f0c4d30016277a0c1c4d303061b8446181172749060e07a85530016082417c94990546177409f83111ca639343d7851906b103c600883cf09a628d4519861d146d00462c7827711861eac3d193dd0556002c99480110006133418d964723165a4c68e8003031a05f407889c714c225e406b8215070a378c78840f182a228ca008c2770016230c3d187ab20fa)))) (q (q (ReplayFast.packedGroup 6 0x48657381a915ad047e82e91a10271040e0818ad6819b0e140664027823e009c0c282331a29047e68b8fb1045e3efa017c9cd13c5009e68c82311f650066017802700320b3a066c5311bc602cc7a0402b805e006401394c90056448414180cd06bd046e2b8857b15b90466251810f880245f427a850e8003067c0004017802e0002086c293000104069ee800081eb4ce400040f3a0fa0002078c713000103b6381800081d300fc147879321de1e2c3d4821902ea1e42071c6e12a1d037609f811e81a70e14515836d0c45033639197ee805b00b407e80ed299e031c0a6823a80bf032c05d80cd0932017a068c0010286143c1df9167064258dc11a40c98022009204fd5772e4d000e00189e300470aac00040038006008c9f780010046459c37b80030cc203244ef89dd13b60e9c334817b0b7217fc1f588310ade211c9104023800603244ec803901a200e42ba89df0352027c07885a113ba199c40c88e5101e008a068c001002e19740699094804711048068168800b5bfc0e581708007000405780c901a20374002964f2da24d8401181eb0006050c3d5850f03f604ca002c005000103762da8e1f01de0262068c0af0192276429d80d101ba08944e940dd8002005c39389d9097e2064069d53513b503464ec81dd03d2136c0cd8ef1182a277c02085750b4a27c2064c00100160324068916713b9034600089df003a274c17e89db044e050c09440c98162000438986cf0a1e0efc1d585110f46002c8b389dd05fa276c4df89d90aea060419081e9027e077471340c59186000205ac00122ce02ec26a9764816300048b381bb046d02be8b38000814b032435540a185f60be4513409f835214e204bd6c7021d017e8688234806f00dc02f409581e6587a046c36b06da09d2045c19903d1020e29d8535157901be02e8dd10d2a38ac77c85211dd101b60288b8c80bb3b9c77d851d1ded014629d85711de9011e38d8000808b000417e801709b5009600087130e060262002c01727ba0c6a001c001055616d4b27812e800300049f580048003002c0fc800500ba00040ed83d5000607b4023400380a205aa000c1cd0dc2001422c800102de009400181f100da0462012c1c1004a05ac0e680a10089009617881cd03f20f9c3f68189000a017403795fb004a3a141d5808309ee5d7c2f440838dc221c4841800500ba144c08b8573062901b602e8083000901ae043808a808f0284023400580d6023400281f700160734095806c8123075c0b8408d8aa6054c0e0805d2e061ee411140818dee1cbc2b7857b026d01b6357816a80d7002402e8001003a01ac58f806d0cca164404680f480db154c035800900ba000400e8b1f0122054c036973d032501b62a9800b001201ac07a81530df60bec2dc86dd00ba058c4388239205d01ae035806d016a0002036c09100da0002035c00b01220174000801d0012154c36e817d00d60734040834b03d221c477b908303fe05d40fe91048103000411682e502364be4040817880d7002c1ba806a81230174000801d2702002c000803700ba007400480f5163e12f402e8001003a02360bd812c810b050c0b4809302d208d203dc7af062501ae06e8000808b07dc022931080bb002c02981cc80b3006ca1f805480a751a402a401b8a6a0152000c0010012002c0f386e10f660004004800b00a6079c00d9101041a081c093405380660004004800b0036079c0fe92f88003002c0e680530036000435782e480a7054c02980d10035014e00d82fb068e002c2a9836f01ea04041d680b12e6e4be49fa83ab022e14540e1401b80a605ac050801a80a7002c028c1cd2892071200dc01b0326002c0e386e11156420c03d8179061e355c02e4045841a0854093401b8cb2023400d800b038e1b8443890830cb247c4172811b0016071c98b81788037069400581c70dc2006c438908b012a05dc275803302aa034c196855280374fac32c855300360694022800b01d229ec004818f0962071c0bc805101ea014c0bb814300b2199c34d8cff2926211202cc65901ea014c0bb81430016071c0748a7b0012063c25880590c92193400686cd25521ce202cc14302f2110402c83ab2aae144a02cd34b09c9014e0748a7b0012507c0c740518cb2154c00d81a5008a03a453d8009031e1a0c38285c52cca06e4220805102ee0ed441e40518016050c042830b021a061c2ee8e56808b03a453d800b038e00240c781010e0a1714b32967d2d02110403d823d008a0eac1da81770286144c057806a808b05e437f84b108c61fac3df8187067d006e2a980e90cb2002404894b300360404178401b80160734a1785530bae0834481805305be060c2fb87b3262e07bc93a81bc800f15ecbab4005815a56e4003801b2afa00cc9f5806504fa19641a6855306d601644819759041a01440028301299200c492a80c5020a03f407a85b90bba57540e68b5b039e08a4022815880b3001c00d8a2b06ee00cc9f5806504fa154c36e800b0246073436a88dd0cce05ac85a81210359001e00d803300ca09f415a9057011e55bc49081d304b609640038cc6803700cc13e836b293625d4b9483630c82128402c827d2e520c1c1848975293612841b583630cb20d3404b80e3028a006c04f83488037029400d88ba81c709f4b94830912ea526c250836b06c61964071965d2082) (ReplayFast.packedGroup 6 0x1440d187a300e6007408b814300d614ec77a8e7d027e01d401e40518072009c1c2949900a25334033805a80a300e4a4c8027003a14ec02883351cfa045c09f803d115e01d650f8a3b01be4be44e64073a99a03c403986cf0022143a033c435008500e6013859701e21b3c0768511013e1e8c01c809901c203dcaff80b9017653ec731868f019900e607880ed013e1b3c28780270b2e0e14033801100e606ac01c8fe880e702a47e34027804e090c01285b500e603143d587a301e21b3c2878011026501ce0138243004a16d407880c50d9e1e8c2878011086a04ca012c049015e027c07880c50d9e00942874049800a010a013c385004e0124a4c807181e21b3c287842f002201d2024c027070a0122033c49923d20e54049404981e21b3c076850f0a22027c0088fb70f4602f2013c049004e02bc2d68119018a026c0028024804f01241c280af0212019c002809f0a62009ca7d96e280cf02bc287814304de08740878530809316d415d85b5070a0c34033807100922b742bd80811f8a3b5443e87b102ae0d4a024c5b502c2012408b80c480e316d409b81a302c2045c02440678ade288c56e807f1461003e02d853b00ae038407b8431001d01862d986a32e6e50d2027c10529690126a66806080875614078403389a6515407c80fa8043043c09d4019803219a43338021001600cc4df8a370ca6005cb6786ab146625cc03380a302a2085478085fd1e2d00860108033803219a4333800b137e28dc32986e1289e28c429d950c8043006433485eb0cce28dc32980a68033002c00c86690cce277c3298021289e1aa44ec84ab002e276c36e84ca8043006433489df002e276c32985eb0e4e199c0a8810d0d521aac01982eb01c2028c7a08729032a023c9e18132803300842fe85f5003216e417c86e10dea17ac0218729066e012442788070a5d0126273804f09da047c7378dc91fd9010e17c86f525d61ef443e833d0086148c3974043803216e4370914880430064010815100e216e417c86e10cd21bd42f587270cce05ec301882f106a213c3a884e709da0cec394807b023e04347f6402180e200642dc82f90dc219a437a87270cce0084024837706f201eca32804f06b22084021805501e21b3c03940438bd650ac0218975130901ce28783ab0599013e27684e900aa068c06887a3009e3fa428d8e6e809f149428c8e7e80931bd419d87bd0f82213c41986030a4a13b4274851900aa39fc3d181a2804301c400c85b905f21b8437a866700920cec3de87510f62213c44284e7004213a402a4021861a17ac39380730a1e144410690ff0042001408b85b506a6013c4c54049803201c42dc82f90dc219a437a85eb0e4e199c03d804900aa03c4367850f004258b2024c4e9109e1ef4024407b86ee26444ba839c80e716e403985d90756143c28a84e7022e0d6403d4073904220ac19387b92682068a038d4a5003319a42f587270cce01cc57086530d561aa425582eb01c2028c00c85f50bfa02440868033022a3fb439481952786050446f90aa8067125c94183fb0746192200cc0730cce19a457087270ca61aac05180e105d61aa446786f5003233d401987291e8e44f489d81d51d6a053c71e4033848a3ce408b93c30282151200cc0730cce00cc3348ae10ca61aac05180e10d5212ac46780190cde19c42f680890426083c048810d05f21b8437a85eb0092049c3de81151e82213c038857d09de13c4221409195c2194ca278ad50a76038a044c2f9061e1ebc3dd804880e7199c30387af0f7640b417c85eb0cce423c09f80492c6e1ca42fa85fd1cde37247f7404f920625d490e827d2ade1b5449040338cd2199c0198ae12d9e2632019c01727d6264200cc8d3002e2322007cf371f7e3f1c7888f671f6617e4b558699012d003604480af0c860b5c317800f0b8216b2002c0c5077e02bc00284010b1e468c2d6826e800b0efc8b1850d022e0f441e783ab015e00cc21a805701ee008c077800b2592003400281a1024a01cc2d682c923de006402780d50c5d01ce0e5809102e203cc0788073299e129c83286d1041609b432c80af022604d404e811114fd04d66f18df701d600ba088c09d02222772089c0af12fe02744c7400d826e00340e58d9d03ca03cc07894390da20c72023c113008d04b6891804681f34f8402340f784ae011a070c25f008d028e129804680cf0964023405784ba011a019c025003a0efc2d1803326c603dc8e680f8806700941df801d006608fc21e4033804a00741df85a300ae0eac9b180f70022473407892c90da21b3407a800b00665bfc03340338046045c05781a10066569c07083850296378c09a802f01d625fa033c00b2592008c8b180af238207a415080b1236a1a3c12595a920160332012c057001604b401283d520d202bc0a980990146012c0334153815e04dc8e68098825b0664a184025815e41a40128098800b07a400285ac804b0094834850d01ee11a400891cd259200d40064025a0d2002c28694950636066400680250146019e0088035806a019c117812c804b41a4012414183920e2a00fc01f1a7d022e0d1808b026d04e609c89d28277004421d41398962277a096cfdf1fda156474e412b8dee13a42ba908682530dac946412787fe02ec065818a823b064408e8054824728ac1ff400380062472048ca2b0121)) (q (ReplayFast.packedGroup 6 0xed44e993ef00090026001800713b601540068013076a274c00294650012199c34389e2801b001400489e3000601542a3800f0255001e00b80058016000c0298005000e008c006800306ee045c08e802f002a277c4df959d13b213a44f1857504c612ac0d4813d027100364df8003000a0ddc003811700460474017836d02be004400d813f015e285c006801d020d003601180f10da239fc1af8047001a38ec2fa8e80803b0db40d3816d025d006e0018023000a001c08e802f06ee03c407686d10402587c04a801902c24422002c0050023000c00d4005804626fc4ef8005015e0044515808f230e051ca9e8147027e391c34a8e80802300144df8147291500160038023000a2764008800301050046001801c800b001c08b8023015e004400283330c4d0046001891900aa03742de94d30a6a57b2002c00500ee03dc02b80f10d9a1b4499980b50046001c08b85af0b6a0b641109643218a074406d8433010e05c445080d302e600c410582d7013a0042002c02313c626fc09f801f02fa0014a698068800b26fc0a380af004600840028a17008204fc0bd8e5f024639ba002c023137e02bc01080af0402051c09f80048043286c509801902f604fc10492de803f000c71689d9000e008c00ec05513c659bc0a4929a802b000c02a4011815e2772007c00b027e26fa003c00300b100162f58019008205ec74192d51cdd000e0578025000603143d185b50202143c00890390265000e0018015000e0384002400782020d72002c0150006015c9b8800707fe003c002801f0d4600740bd8f171b763dbc1478275011a17c200fc0150006015c9b8800707fe009401080271d4a3aec7708d9101ee007a013c0150006015c9b8800707fe0094002834700c6363c7518eb91b0200fc147869901ee3abc12082bd03e607d495890731d6e3b7c3228ee880430054001805726e2001c1ff80251dce3b047558d97183a03dc75a817b2d51007e75882bd03e603a479e401d8082054435080172869001e0018015020202ecb7180c28007003c00a80250202001403380230a1e501c288973101c21e8c02b801d003e030400580f7286204c40d9802d043a000c35180070c7201747548eef1dca0394759400380460054080851101c2019c28783bf280e0074002800f003e002ca1894cf2c6a0304098802d043a03c436893790f46045cb9883ab0b46009400180612e6e1284a1a8dd102b61a6402e401f8016008c00280f10b46003c00a801f00ca03d4080851100ae007401087a301c2045c28783ab0da2501c0338025286201e41b38281019e07642b78027000616cc97083e52869000e0018ae101d624344bd815d1351009e0078101002a015c00e801f0042038403385a3004a1a8c2d989b5000654dc57040218202143c1df8511280e008c002868f2b3602fc16d8317018e4944027401f81c2019c731401d802a03840338e630202143c0118a2b07221444a03800f002a002ca18813701ee0ddc3d180e12e6200948c3801d1e821a8c037806d183250da00ec0231456461c007839102021444a0380150a1e002ca18813701ee1e8cb9880b3000d003e00a800506da3f04021804d001e0ef402b80f7062d003e00a80432e62003c002901b0fd200949b896e32ce203dc05b80bb02c247ac0118643003a046c7a0401d8242040a00ac0150016007c08080050046501c2888099043a007401b9430803b005404f8015003e04042878099019200e401a4015803e040400280f10046143ca0385110da20efc00a96a7087a03040658a2b1d1a0b3c06c928d2492007200ac1010a1e0efc28894070046007c00280150182032c2628a2b059e036400ec02301e228ac06586d10202143c002812906ce09cc29992cc802b0094080851101e21e8c287801f0096008c10e86cd000a008400e901b002a07648ce835101a9005600280f10da2008c946872306d2001405680f1020214442d182a1065e005489c80a504c90076080850f009603c436686d100460074002817f09c24a3432187230c910086080850f077e1444a038023003a001404381050062009c08094070a1e0efc2888105010e00c4078801f00961b3400282832339007e080800500d6008409b823501fa0514b1b801f003a10ec1e88023229e10f4890805f053a009e2708b572afa00aa00fc021046a58dc002813701fa003c0138099018a04b40b480c5001600e408580250156001401484db08da035413a8357003d00e623480452929009e010814d0469008600780250042128c02f80ff094e03ec01d92e10d4605ec00c8ff11fca085c6964021804a008ca7d859303aa021401380fb004204ca013c4dd0131003e07380058046003c024800f004e165c137915f028e0014057838507fe14c2002c043004e14ec00780af0b2e09bc8be915f000a022c0d5811b1fcd003e01385970072007401e8cf9043a050c0d1850f077e003c06f80511605003e0138039007a165c10e81430a1e0eac00785a31bee02bc6f1805b0b72068c08b802f026a02844bf83110f6a209c2ea84e500224f94577405b8dba0064a60400f8072009c2cb803d043a068c3d1838500e2050c007850e807b009c1c28073007a00e400e85a3004e165c6fb857111e215d40a181a3026e08d408b914f00a2037c01780a12ad60c42028c07d034500f601c8385004e) (q (ReplayFast.packedGroup 1 0x16e40a8801902f6175494e85fe801300244ec802313c602bc002800f002202c401984d30b5a035c89f8dc9139a396a001c0030012276400389db00aa) (ReplayFast.packedGroup 0 0x2c00a9469000a002400189bf0046278c37c800713b600340008200801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32791 : (runProg 6 (evenMask 217) (s32791,get4 s32791 0) p32791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h32 h43 h46 h54 h61 h64 h76 h84 h91 h96 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R (R Z7849 u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5381,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z6254 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2635,(R Z7143 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6638 u108 108),Z1977,Z1977⟩,⟨Z2860,(R Z7289 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5666,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z6837 u116 116),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z7499 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨Z1595,Z5837,Z1595,Z1595⟩,⟨Z2431,Z6926,Z2431,Z2431⟩,⟨Z3454,(R (R Z7737 u28 28) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5419 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,Z6354,Z1833,Z1833⟩,⟨Z2669,Z7193,Z2669,Z2669⟩⟩,⟨⟨Z293,Z4276,Z293,Z293⟩,⟨Z1110,(R (R Z5587 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2907,Z7403,Z2907,Z2907⟩⟩,⟨⟨Z459,Z4951,Z459,Z459⟩,⟨Z1322,Z5695,Z1322,Z1322⟩,⟨(R u43 Z2198 43),(R Z6859 u108 108),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3206 126),(R Z7578 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z690,Z5275,Z690,Z690⟩,⟨(R u65 Z1700 65),Z5868,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6975,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3524,(R (R Z7763 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5448 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z6442 u116 116),Z1871,Z1871⟩,⟨(R u117 Z2757 117),Z7231,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4429 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z6754 u28 28),Z2059,Z2059⟩,⟨(R u57 Z2947 57),(R Z7442 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4990 u32 32) u96 96),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1366 u28 28),Z5737,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6885,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z5315 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z6014 u108 108),Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3577,Z7788,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5494 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,(R Z6546 u28 28),Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z7266,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5640 u32 32) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2080,Z6788,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7469,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨(R Z1496 u125 125),Z5777,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,⟨Z3373,(R (R Z7693 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z788,(R (R Z5350 u32 32) u96 96),Z788,Z788⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z7068,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3658,(R Z7823 u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5401,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6298,Z1821,Z1821⟩,⟨Z2655,(R Z7156 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4071 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5526,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z6666 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2865 117),Z7298,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5680,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R Z6842 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨Z652,(R (R Z5239 u32 32) u96 96),Z652,Z652⟩,⟨(R Z1603 u96 96),Z5846,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2443,Z6933,Z2443,Z2443⟩,⟨Z3488,(R Z7743 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R (R (R Z5431 u32 32) u91 91) u96 96),Z899,Z899⟩,⟨Z1837,Z6374,Z1837,Z1837⟩,⟨Z2677,(R Z7200 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z297,Z4310,Z297,Z297⟩,⟨Z1119,(R (R Z5592 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2024,Z6731,Z2024,Z2024⟩,⟨(R (R Z2925 u116 116) u128 128),Z7408,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z483,(R Z4961 u91 91),Z483,Z483⟩,⟨Z1331,Z5700,Z1331,Z1331⟩,⟨(R u43 Z2210 43),Z6866,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3231,(R Z7591 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z702 u110 110),Z5295,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6988 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3547,Z7769,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z5453 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1900 117),Z6466,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7245,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4445 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5625 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2068,(R Z6760 u108 108),Z2068,Z2068⟩,⟨(R u121 Z2952 121),(R Z7448 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4997,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨Z2256,Z6889,Z2256,Z2256⟩,⟨Z3331,Z7631,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z739 71),(R Z5324 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z7042,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7793 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5500 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1951,(R (R Z6562 u28 28) u116 116),Z1951,Z1951⟩,⟨Z2830,Z7272,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z5645 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6794,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7473,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,Z5045,Z625,Z625⟩,⟨(R u126 Z1533 126),Z5788,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6906,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3380,(R Z7703 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5357,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1765,(R Z6154 u108 108),Z1765,Z1765⟩,⟨(R Z2612 u116 116),Z7073,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3670,(R (R Z7828 u108 108) u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,Z5406,Z873,Z873⟩,⟨Z1825,Z6314,Z1825,Z1825⟩,⟨Z2659,(R (R Z7168 u108 108) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z268,(R (R Z4202 u32 32) u96 96),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z5540,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6690 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,(R Z7303 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4937 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5685,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6846 u28 28) u116 116),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7535 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z663,(R (R Z5244 u32 32) u96 96),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5854,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6941,Z2451,Z2451⟩,⟨Z3498,(R (R Z7752 u28 28) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,(R Z6394 u116 116),Z1848,Z1848⟩,⟨(R Z2688 u20 20),Z7208,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4362 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R (R Z5597 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2044,(R Z6738 u28 28),Z2044,Z2044⟩,⟨(R (R Z2930 u116 116) u128 128),Z7418,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4979 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,Z5707,Z1339,Z1339⟩,⟨(R u43 Z2243 43),(R Z6874 u108 108),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3254,(R (R Z7595 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z707 7),Z5300,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z5982,Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6995 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3564,Z7777,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5466 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1909 117),(R Z6494 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7252 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4450 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5630 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,(R Z6769 u28 28),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z7456,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z553 12),Z5013,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1475,Z5766,Z1475,Z1475⟩,⟨(R u12 Z2260 12),Z6893,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3339,(R (R Z7648 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5340 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z6070,Z1753,Z1753⟩,⟨Z2563,Z7050,Z2563,Z2563⟩,⟨Z3611,(R Z7799 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3876,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1046 u53 53),(R Z5508 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1962,Z6590,Z1962,Z1962⟩,⟨Z2843,Z7277,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),Z4624,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R (R Z5652 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6811,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7481 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z631,Z5206,Z631,Z631⟩,⟨(R u126 Z1545 126),Z5821,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u43 Z2402 43),Z6912,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3388,(R Z7719 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z811,Z5368,Z811,Z811⟩,⟨Z1792,Z6178,Z1792,Z1792⟩,⟨Z2617,Z7079,Z2617,Z2617⟩,⟨Z3689,(R Z7832 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5415,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,Z6337,Z1829,Z1829⟩,⟨(R Z2663 u116 116),Z7179,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z286,(R (R Z4263 u32 32) u96 96),Z286,Z286⟩,⟨Z1105,Z5575,Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,(R Z7368 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z446,Z4946,Z446,Z446⟩,⟨Z1316,Z5690,Z1316,Z1316⟩,⟨(R u43 Z2191 43),(R Z6852 u108 108),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7553 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z679,Z5258,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5861,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6952,Z2459,Z2459⟩,⟨Z3506,(R (R Z7757 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R (R Z5441 u32 32) u91 91) u96 96),Z910,Z910⟩,⟨(R Z1867 u116 116),Z6414,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2746 117),Z7220,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4396,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5607 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2055,Z6745,Z2055,Z2055⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z491,(R (R Z4985 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1362 u28 28),Z5716,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2248 43),(R Z6880 u108 108),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7603 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z7018 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7781,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R Z5486 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z6526 u116 116),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7258,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4463 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5635 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R Z6783 u28 28),Z2076,Z2076⟩,⟨(R (R u121 Z2964 121) u125 125),Z7461,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),Z5019,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1484,Z5772,Z1484,Z1484⟩,⟨Z2310,(R Z6897 u108 108),Z2310,Z2310⟩,⟨Z3353,(R Z7674 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z754,(R (R Z5345 u32 32) u96 96),Z754,Z754⟩,⟨Z1757,Z6102,Z1757,Z1757⟩,⟨(R Z2585 u54 54),Z7060,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3641,(R Z7812 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3880,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1054,(R (R Z5513 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z1972 u110 110),(R Z6614 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2854 117),(R Z7283 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5660,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z7485 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z638,(R Z5217 u91 91),Z638,Z638⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨Z2409,Z6920,Z2409,Z2409⟩,⟨Z3445,(R Z7729 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),Z5376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z6198,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2623,(R Z7097 u28 28),Z2623,Z2623⟩,⟨Z3707,(R Z7839 u108 108),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R (R Z7851 u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5390,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6262,Z1818,Z1818⟩,⟨Z2637,(R Z7148 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),(R Z6646 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2862 117),(R Z7292 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5669,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),(R Z6839 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3046 121),Z7505,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z649,(R (R Z5235 u32 32) u96 96),Z649,Z649⟩,⟨(R (R Z1600 u91 91) u96 96),Z5841,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2435,(R Z6928 u108 108),Z2435,Z2435⟩,⟨Z3458,(R Z7738 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5424 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z6358,Z1834,Z1834⟩,⟨Z2671,Z7195,Z2671,Z2671⟩⟩,⟨⟨Z294,Z4283,Z294,Z294⟩,⟨Z1113,(R (R Z5588 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6720,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2908,Z7404,Z2908,Z2908⟩⟩,⟨⟨Z472,(R (R (R Z4953 u32 32) u91 91) u96 96),Z472,Z472⟩,⟨Z1325,Z5696,Z1325,Z1325⟩,⟨(R u43 Z2202 43),(R Z6861 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z692,Z5289,Z692,Z692⟩,⟨(R u65 Z1701 65),Z5872,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6978 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5449 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z6446,Z1893,Z1893⟩,⟨(R u117 Z2758 117),(R Z7234 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4430 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5614 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6755,Z2061,Z2061⟩,⟨(R (R u57 Z2948 57) u61 61),Z7443,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4992,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1435 84),Z5738,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2253,Z6886,Z2253,Z2253⟩,⟨Z3319,(R (R Z7628 u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z5317 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z6022 u116 116),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z7037,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7789 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6550 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7267,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4486,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z5641 u32 32) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2081,(R Z6789 u108 108),Z2081,Z2081⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7470 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨(R Z1497 u125 125),Z5780,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,Z6902,Z2336,Z2336⟩,⟨Z3375,(R (R Z7695 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z799,(R (R Z5351 u32 32) u96 96),Z799,Z799⟩,⟨Z1762,(R Z6130 u28 28),Z1762,Z1762⟩,⟨(R Z2608 u116 116),Z7069,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3661,(R Z7825 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5402,Z859,Z859⟩,⟨Z1822,Z6306,Z1822,Z1822⟩,⟨Z2656,Z7158,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4084,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5527,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z6674 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2866 117),Z7299,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4924 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z5681,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2162 u46 46),(R Z6843 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3092 u64 64),(R Z7518 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z653,(R (R Z5240 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1604 u91 91) u96 96),Z5850,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2448 u107 107),Z6937,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3489,(R (R Z7744 u28 28) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,Z6378,Z1838,Z1838⟩,⟨Z2678,Z7201,Z2678,Z2678⟩⟩,⟨⟨Z298,(R (R (R Z4318 u32 32) u91 91) u96 96),Z298,Z298⟩,⟨Z1121,(R (R Z5593 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7409 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z4964 u91 91),Z484,Z484⟩,⟨Z1336,Z5701,Z1336,Z1336⟩,⟨(R u43 Z2212 43),(R Z6867 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7592 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),Z5296,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2489,(R Z6990 u116 116),Z2489,Z2489⟩,⟨Z3548,Z7771,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R Z5457 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,Z6474,Z1902,Z1902⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7248 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4446 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5626 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z6761,Z2069,Z2069⟩,⟨(R u121 Z2953 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4999,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5745,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z6890,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3333,Z7636,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R Z5325 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,Z6054,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7043 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R Z7794 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5501 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,(R Z6566 u28 28),Z1954,Z1954⟩,⟨Z2831,(R Z7274 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R (R Z5646 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7474,Z3018,Z3018⟩⟩,⟨⟨Z626,Z5049,Z626,Z626⟩,⟨(R u126 Z1535 126),Z5817,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6909,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3382,(R Z7714 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z808 u96 96),Z5358,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u43 Z1770 43),(R Z6162 u116 116),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,⟨Z3674,(R Z7829 u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,Z5409,Z881,Z881⟩,⟨Z1826,Z6318,Z1826,Z1826⟩,⟨(R Z2660 u116 116),(R Z7169 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R (R Z4203 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z5549,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,(R Z7322 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4939 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),Z5686,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2187 u110 110),Z6848,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7537 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5245 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u107 107),(R Z6942 u108 108),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u84 Z905 84),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,Z6398,Z1851,Z1851⟩,⟨(R Z2689 u20 20),(R Z7211 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4371 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R (R Z5598 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2047,Z6741,Z2047,Z2047⟩,⟨(R u57 Z2933 57),Z7420,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4981 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1340,Z5712,Z1340,Z1340⟩,⟨(R u43 Z2245 43),(R Z6876 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3256,(R Z7596 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z710 7),Z5301,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z5986,Z1726,Z1726⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6997 u28 28) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3566,(R Z7778 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z5468 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1911 117),Z6514,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4457 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5631 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2073,(R Z6775 u108 108),Z2073,Z2073⟩,⟨(R u121 Z2961 121),(R Z7457 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z555 12),Z5015,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1476,Z5768,Z1476,Z1476⟩,⟨(R u12 Z2261 12),Z6894,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3341,(R Z7656 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5341 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z6074,Z1754,Z1754⟩,⟨Z2576,(R Z7051 u116 116),Z2576,Z2576⟩,⟨Z3613,(R Z7801 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3877,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1049 u53 53),(R (R Z5509 u32 32) u96 96),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1963,(R Z6593 u116 116),Z1963,Z1963⟩,⟨(R Z2848 u53 53),Z7278,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z367 71),Z4646,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),Z5655,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2115 121),(R Z6814 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7482,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R (R Z5209 u32 32) u91 91) u96 96),Z632,Z632⟩,⟨(R u126 Z1546 126),Z5825,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,(R Z6913 u108 108),Z2404,Z2404⟩,⟨Z3433,(R Z7723 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z814 1),Z5370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6190,Z1794,Z1794⟩,⟨Z2619,(R Z7080 u116 116),Z2619,Z2619⟩,⟨Z3690,(R Z7833 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z5416,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1830,Z6338,Z1830,Z1830⟩,⟨(R Z2664 u116 116),Z7185,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z289,Z4271,Z289,Z289⟩,⟨Z1106,Z5578,Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z6715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7379 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4947,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1317,Z5691,Z1317,Z1317⟩,⟨(R u43 Z2193 43),(R Z6854 u116 116),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7561 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨(R u65 Z1694 65),Z5862,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6955 u108 108),Z2461,Z2461⟩,⟨Z3517,(R (R Z7759 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R (R (R Z5442 u32 32) u91 91) u96 96),Z915,Z915⟩,⟨(R (R Z1868 u108 108) u116 116),Z6418,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u117 Z2748 117),(R Z7223 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4418,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,(R Z6746 u116 116),Z2056,Z2056⟩,⟨(R u57 Z2941 57),Z7439,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4986 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1363 u28 28),Z5730,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6881 u116 116),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7604,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z5311,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z5998,Z1738,Z1738⟩,⟨(R u57 Z2515 57),(R Z7020 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7783 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R u84 Z1008 84),(R Z5487 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6530,Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R Z7261 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4464 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5636 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2077,Z6784,Z2077,Z2077⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7464 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z5020,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1485,Z5773,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z6898,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,(R (R Z7683 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z5346 u32 32) u96 96),Z758,Z758⟩,⟨Z1758,Z6110,Z1758,Z1758⟩,⟨(R Z2586 u54 54),Z7061,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3642,(R (R Z7813 u108 108) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1056 117),(R (R Z5514 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),Z6618,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2855 117),(R Z7285 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z386,Z4666,Z386,Z386⟩,⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z6825 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7486 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z641,(R Z5219 u91 91),Z641,Z641⟩,⟨Z1571,Z5831,Z1571,Z1571⟩,⟨(R u43 Z2413 43),Z6923,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3446,(R Z7733 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),Z5377,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6202,Z1814,Z1814⟩,⟨Z2626,(R Z7128 u28 28),Z2626,Z2626⟩,⟨Z3708,(R Z7843 u108 108),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7852 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5395,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z6286 u116 116),Z1819,Z1819⟩,⟨Z2651,(R Z7150 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5520 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2863 117),Z7293,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5670,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),(R Z6840 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3055 121),(R Z7508 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z650,(R (R Z5236 u32 32) u96 96),Z650,Z650⟩,⟨(R (R Z1601 u91 91) u96 96),Z5842,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2437,(R Z6930 u116 116),Z2437,Z2437⟩,⟨Z3469,(R (R Z7739 u28 28) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R Z5429 u91 91),Z895,Z895⟩,⟨Z1835,(R Z6362 u28 28),Z1835,Z1835⟩,⟨Z2672,(R Z7198 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z295,Z4291,Z295,Z295⟩,⟨Z1114,(R (R Z5590 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6727 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z7406,Z2914,Z2914⟩⟩,⟨⟨Z473,(R Z4956 u91 91),Z473,Z473⟩,⟨Z1326,Z5697,Z1326,Z1326⟩,⟨(R u43 Z2204 43),Z6864,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),Z5290,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6980 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,(R (R Z7766 u28 28) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z5451 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1894 u53 53),Z6450,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),Z7241,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4432 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2062,Z6757,Z2062,Z2062⟩,⟨(R u121 Z2949 121),(R Z7444 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4994,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5740,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,⟨Z3322,(R Z7629 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R Z5321 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z6029,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,(R Z7791 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5497 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6554 u28 28) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z7268 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4491,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5642 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2082,Z6790,Z2082,Z2082⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7471,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,Z5041,Z620,Z620⟩,⟨(R Z1498 u125 125),Z5781,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,Z6903,Z2339,Z2339⟩,⟨Z3376,(R Z7696 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5352,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R Z2610 u116 116),Z7071,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3663,Z7826,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5403,Z864,Z864⟩,⟨Z1823,(R Z6310 u28 28),Z1823,Z1823⟩,⟨Z2657,(R Z7159 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,⟨Z1082,Z5529,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z6682 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,Z7300,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z427 65),Z4934,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5682,Z1288,Z1288⟩,⟨Z2171,(R (R Z6844 u28 28) u108 108),Z2171,Z2171⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7520 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R (R Z5241 u32 32) u96 96),Z654,Z654⟩,⟨Z1659,Z5851,Z1659,Z1659⟩,⟨(R Z2449 u107 107),Z6938,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3491,(R (R Z7746 u28 28) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1839,Z6382,Z1839,Z1839⟩,⟨Z2680,Z7203,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,(R (R Z5595 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2041,Z6733,Z2041,Z2041⟩,⟨(R Z2928 u128 128),(R Z7413 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z485,(R (R Z4966 u32 32) u96 96),Z485,Z485⟩,⟨Z1337,Z5705,Z1337,Z1337⟩,⟨(R u43 Z2213 43),Z6868,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7593 u28 28) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u110 110),Z5297,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1718,Z5974,Z1718,Z1718⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6992 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3550,(R Z7772 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5459 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1903 117),(R Z6478 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7250 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4447 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5627 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z6762 u116 116),Z2070,Z2070⟩,⟨(R u121 Z2955 121),(R Z7450 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z550 12),Z5001,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5750,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),(R Z6891 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3335,(R Z7639 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5327 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z6058,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7048,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3608,(R Z7796 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5502 u91 91),Z1023,Z1023⟩,⟨Z1956,Z6574,Z1956,Z1956⟩,⟨Z2832,Z7275,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z364 71),Z4581,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R (R Z5650 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6802 u108 108),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3019 57),(R Z7475 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z628,Z5054,Z628,Z628⟩,⟨(R u126 Z1536 126),Z5818,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6910,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3384,Z7715,Z3384,Z3384⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5360,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u43 Z1773 43),Z6166,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2614,Z7075,Z2614,Z2614⟩,⟨Z3675,(R Z7830 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z5410,Z882,Z882⟩,⟨Z1827,Z6329,Z1827,Z1827⟩,⟨(R Z2661 u116 116),Z7173,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,Z4234,Z270,Z270⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z6702 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,(R (R Z7358 u28 28) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z436,Z4940,Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),Z5687,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6849,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7548 u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5246 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),Z5856,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2453 u107 107),Z6943,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,(R Z6409 u28 28),Z1857,Z1857⟩,⟨(R Z2691 u20 20),(R Z7213 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4372 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R (R Z5603 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2052,Z6743,Z2052,Z2052⟩,⟨(R u57 Z2937 57),(R Z7421 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4983 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1352,Z5714,Z1352,Z1352⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6878 u108 108),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3257,Z7598,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),Z5304,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5990 u28 28),Z1729,Z1729⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7005 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3568,Z7779,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R Z5471 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1914 117),(R Z6518 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7254 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4458 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z5632 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z6777 u116 116),Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z7458,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z557 12),Z5016,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1478,Z5769,Z1478,Z1478⟩,⟨(R u12 Z2262 12),Z6895,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3351,(R Z7658 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5342 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6082,Z1755,Z1755⟩,⟨(R Z2581 u54 54),Z7055,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3620,(R Z7808 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3878,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1051,(R (R Z5510 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1966,Z6602,Z1966,Z1966⟩,⟨(R u117 Z2852 117),(R Z7279 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4648,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),Z5656,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),(R Z6816 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z7483 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z635,(R Z5210 u91 91),Z635,Z635⟩,⟨(R Z1547 u96 96),Z5826,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u43 Z2407 43),Z6914,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3441,(R Z7727 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),Z5371,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z6194 u28 28),Z1797,Z1797⟩,⟨Z2620,Z7081,Z2620,Z2620⟩,⟨Z3691,(R Z7837 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,Z5417,Z889,Z889⟩,⟨Z1831,(R Z6341 u116 116),Z1831,Z1831⟩,⟨Z2667,Z7191,Z2667,Z2667⟩⟩,⟨⟨Z291,Z4272,Z291,Z291⟩,⟨Z1107,Z5584,Z1107,Z1107⟩,⟨(R u71 Z2016 71),Z6716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7381 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4949,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1319,Z5692,Z1319,Z1319⟩,⟨(R u43 Z2194 43),Z6856,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7562 u108 108) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z683,Z5270,Z683,Z683⟩,⟨(R u65 Z1695 65),Z5866,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z6957 u116 116),Z2463,Z2463⟩,⟨Z3519,(R (R Z7761 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5444 u91 91),Z917,Z917⟩,⟨(R (R Z1869 u108 108) u116 116),Z6422,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u117 Z2749 117),(R Z7225 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4420,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z6749,Z2057,Z2057⟩,⟨(R u57 Z2945 57),(R Z7440 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R (R Z4988 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1364 u28 28),Z5732,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2250 43),(R Z6883 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7608 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z5312,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z6002,Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R Z7023 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7785 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z5488 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R Z6538 u28 28),Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z7262,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4466 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5637 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6785,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7466 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5029,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6899 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5347 u32 32) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1759,Z6114,Z1759,Z1759⟩,⟨Z2596,(R Z7064 u108 108),Z2596,Z2596⟩,⟨Z3645,(R Z7819 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u110 110),(R Z6622 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2856,(R Z7287 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R u57 Z1245 57),Z5662,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),Z6832,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),(R Z7488 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,(R Z5220 u91 91),Z644,Z644⟩,⟨(R Z1574 u32 32),Z5835,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u43 Z2420 43),Z6924,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3447,(R Z7734 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),Z5379,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z6218 u108 108),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,(R (R Z7133 u28 28) u108 108),Z2632,Z2632⟩,⟨Z3710,(R (R Z7844 u108 108) u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5396,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6294,Z1820,Z1820⟩,⟨Z2652,(R Z7154 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4060,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5522,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6654,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2864 117),Z7294,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4724,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5671,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,(R Z6841 u28 28),Z2160,Z2160⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7510 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z651,(R (R Z5237 u32 32) u96 96),Z651,Z651⟩,⟨(R (R Z1602 u91 91) u96 96),Z5845,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2441,Z6932,Z2441,Z2441⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5430 u91 91),Z897,Z897⟩,⟨Z1836,Z6370,Z1836,Z1836⟩,⟨Z2674,Z7199,Z2674,Z2674⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨Z1118,(R (R Z5591 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,(R Z7407 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z476,(R Z4959 u91 91),Z476,Z476⟩,⟨Z1328,Z5699,Z1328,Z1328⟩,⟨(R u43 Z2207 43),(R Z6865 u108 108),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z701 u110 110),Z5292,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2479 u64 64),Z6985,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3546,(R (R Z7768 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5452 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z6462,Z1899,Z1899⟩,⟨(R u117 Z2764 117),(R Z7244 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4442 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5616 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,⟨(R u121 Z2951 121),(R Z7447 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4995,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R u12 Z2255 12),Z6888,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3326,(R Z7630 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),(R Z5322 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z6041,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7039,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R (R Z7792 u108 108) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5498 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6558 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,(R Z7270 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4506,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z6791 u116 116),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7472 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,Z5044,Z621,Z621⟩,⟨(R Z1499 u125 125),Z5786,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6905,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3378,(R Z7701 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z806 u76 76),Z5353,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,Z6150,Z1764,Z1764⟩,⟨Z2611,(R Z7072 u28 28),Z2611,Z2611⟩,⟨Z3665,(R Z7827 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,Z5405,Z869,Z869⟩,⟨Z1824,Z6313,Z1824,Z1824⟩,⟨Z2658,(R Z7167 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨Z1088,Z5530,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6686,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,Z7302,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5684,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6845 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7522 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z657,(R (R Z5242 u32 32) u96 96),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u107 107),Z6939,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3495,(R (R Z7750 u28 28) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,(R Z6386 u108 108),Z1845,Z1845⟩,⟨Z2683,Z7204,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R (R Z5596 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2042,Z6737,Z2042,Z2042⟩,⟨(R (R Z2929 u116 116) u128 128),Z7416,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4977,Z486,Z486⟩,⟨Z1338,Z5706,Z1338,Z1338⟩,⟨(R u43 Z2215 43),(R Z6872 u116 116),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z5298,Z705,Z705⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6993 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3563,(R Z7774 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z5462 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1905 117),(R Z6486 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7251 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4448 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z5629 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6764,Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z551 12),Z5006,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5752,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z6892,Z2259,Z2259⟩,⟨Z3337,(R Z7641 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z5338,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z6062 u28 28),Z1752,Z1752⟩,⟨Z2560,(R Z7049 u108 108),Z2560,Z2560⟩,⟨Z3609,Z7798,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1044,(R Z5506 u91 91),Z1044,Z1044⟩,⟨Z1957,(R Z6586 u108 108),Z1957,Z1957⟩,⟨Z2842,(R Z7276 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),Z4584,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),(R (R Z5651 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6808 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z3020 57),Z7480,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z5056,Z629,Z629⟩,⟨(R u126 Z1544 126),Z5820,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3385,(R Z7716 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5361,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1788,Z6174,Z1788,Z1788⟩,⟨Z2616,(R Z7078 u108 108),Z2616,Z2616⟩,⟨Z3677,Z7831,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5411,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R Z6334 u108 108),Z1828,Z1828⟩,⟨(R Z2662 u116 116),(R Z7178 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z285,(R (R Z4262 u32 32) u96 96),Z285,Z285⟩,⟨Z1104,Z5574,Z1104,Z1104⟩,⟨(R u71 Z2010 71),(R Z6710 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z7367,Z2888,Z2888⟩⟩,⟨⟨Z440,Z4944,Z440,Z440⟩,⟨Z1315,Z5688,Z1315,Z1315⟩,⟨(R u43 Z2190 43),Z6851,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7550 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5257,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5860,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6944 u116 116),Z2454,Z2454⟩,⟨Z3505,(R (R Z7755 u28 28) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R (R (R Z5440 u32 32) u91 91) u96 96),Z907,Z907⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6410 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2692 u20 20),(R Z7217 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4392,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z5606 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2053,(R Z6744 u108 108),Z2053,Z2053⟩,⟨(R u57 Z2939 57),Z7427,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4984 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1358,Z5715,Z1358,Z1358⟩,⟨(R u43 Z2247 43),(R (R Z6879 u108 108) u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7601 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z5993,Z1734,Z1734⟩,⟨Z2507,(R Z7007 u116 116),Z2507,Z2507⟩,⟨Z3569,(R Z7780 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5472 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1919,Z6522,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4462 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5633 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2075,Z6782,Z2075,Z2075⟩,⟨(R u121 Z2963 121),(R Z7459 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z559 12),Z5018,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1481,Z5771,Z1481,Z1481⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3352,(R Z7669 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5344 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z6094 u116 116),Z1756,Z1756⟩,⟨(R Z2582 u54 54),Z7059,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3635,(R Z7810 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3879,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1053 117),(R (R Z5511 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1971 u110 110),Z6610,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2853 117),Z7280,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4650,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5658,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z7484 u108 108) u116 116),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z637,(R Z5215 u91 91),Z637,Z637⟩,⟨Z1553,Z5827,Z1553,Z1553⟩,⟨(R u43 Z2408 43),Z6919,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3443,(R (R Z7728 u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z5374,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z6197,Z1803,Z1803⟩,⟨Z2622,(R Z7091 u108 108),Z2622,Z2622⟩,⟨Z3696,(R (R Z7838 u108 108) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R Z6342 u116 116),Z1832,Z1832⟩,⟨Z2668,(R Z7192 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z292,Z4275,Z292,Z292⟩,⟨Z1108,Z5586,Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7393 u108 108) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4950,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1320,Z5693,Z1320,Z1320⟩,⟨(R u43 Z2196 43),Z6858,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3204 126),(R Z7568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z689,Z5274,Z689,Z689⟩,⟨(R u65 Z1698 65),Z5867,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z6961 u28 28),Z2472,Z2472⟩,⟨Z3521,(R Z7762 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5447 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6434 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u117 Z2755 117),Z7227,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4422 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6753,Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z7441,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z4989 u32 32) u96 96),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1365 u28 28),Z5736,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6884,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3263 u125 125),(R Z7614 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z6010,Z1740,Z1740⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7031 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,(R Z7787 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5492 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,⟨(R u126 Z2813 126),(R Z7263 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4468 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5638 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2079,Z6786,Z2079,Z2079⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7468,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5035,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1495 u125 125),Z5776,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6900,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,(R Z7692 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5349 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1760,Z6122,Z1760,Z1760⟩,⟨Z2605,Z7067,Z2605,Z2605⟩,⟨Z3649,(R Z7821 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u110 110),Z6634,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,(R (R Z7288 u108 108) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z4672,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5665,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z6835 u108 108),Z2136,Z2136⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7491 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z646,(R (R Z5222 u32 32) u96 96),Z646,Z646⟩,⟨Z1594,Z5836,Z1594,Z1594⟩,⟨Z2430,Z6925,Z2430,Z2430⟩,⟨Z3449,(R Z7736 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),Z5380,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z6226 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2634,(R Z7141 u108 108),Z2634,Z2634⟩,⟨Z3712,(R Z7845 u108 108),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32791 ok32791)
